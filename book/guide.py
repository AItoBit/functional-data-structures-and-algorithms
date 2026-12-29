"""Print the study path separately from the complete source atlas."""
from html import escape
import re
from functools import lru_cache
from io import BytesIO

from lxml import html
from reportlab.lib.colors import HexColor
from reportlab.lib.styles import ParagraphStyle
from reportlab.pdfbase import pdfmetrics
from reportlab.platypus import Paragraph, Table, TableStyle

import print_source
import study

W, H, M, TW = 594, 810, 54, 486
NAVY, TEAL, MUTED, GRAY = "#10283B", "#006E6A", "#506775", "#EEF5F5"
MINT, GOLD = "#8AE2CB", "#FFB459"


@lru_cache(None)
def face(ch, font):
    if ch.isascii() or pdfmetrics.getFont(font).face.charToGlyph.get(ord(ch)):
        return font
    return print_source._face(ch)


def typeset(text, font):
    out = []
    for ch in text:
        f = face(ch, font)
        s = escape(ch, quote=False)
        out.append(s if f == font else f'<font name="{f}">{s}</font>')
    return "".join(out)


def inline(e, font):
    parts = [typeset(e.text or "", font)]
    for child in e:
        family = {"strong": "Bold", "em": "Strong", "code": "Mono"}.get(child.tag, font)
        text = inline(child, family)
        if font != family:
            text = f'<font name="{family}" color="{TEAL}">{text}</font>'
        if child.tag == "a" and child.get("href", "").startswith("https://"):
            text = f'<a href="{escape(child.get("href"))}" color="{TEAL}">{text}</a>'
        parts.extend([text, typeset(child.tail or "", font)])
    return "".join(parts)


def paragraph(text, font="Body", size=11.1, color=NAVY, leading=1.43):
    style = ParagraphStyle("guide", fontName=font, fontSize=size, leading=size*leading,
                           textColor=HexColor(color), splitLongWords=True)
    return Paragraph(text, style)


class Guide:
    """Measure first so that the printed contents and cross references agree."""
    def __init__(self, printer, pages):
        self.p = printer
        self.pages = pages
        self.y = 0
        self.section = ""

    def begin(self, key, name, section):
        if self.p.pg:
            self.p.c.showPage()
        self.section = section
        self.p.start(key, name, section)
        if key:
            self.pages[key] = self.p.pg
        self.y = 68

    def reserve(self, height):
        if self.y + height > 747:
            self.begin(None, None, self.section)

    def put(self, obj, gap=10, keep=0):
        _, h = obj.wrap(TW, H)
        if h > 675:
            raise ValueError(f"Oversized block on page {self.p.pg} ({h})")
        self.reserve(h + keep)
        obj.drawOn(self.p.c, M, H-self.y-h)
        self.y += h + gap

    def heading(self, title, big=False):
        self.y += 4
        self.put(paragraph(typeset(title, "Bold"), "Bold", 23 if big else 15,
                           NAVY if big else TEAL, 1.22), keep=68)

    def code(self, source):
        rows = []
        for line in source.rstrip().splitlines():
            rows.extend(" "*r.indent + r.text for r in print_source._wrap(1, line))
        while rows:
            if len(rows) <= 16:
                self.reserve(20 + len(rows)*13)
            else:
                self.reserve(20 + 7*13)
            count = min(len(rows), int((747 - self.y - 20)/13))
            if 0 < len(rows) - count < 4:
                count = len(rows)-4
            self.p.rect(M, self.y, TW, count*13+18, GRAY)
            self.p.rect(M, self.y, 2.4, count*13+18, TEAL)
            for row in rows[:count]:
                runs = list(print_source._runs(row))
                length = sum(pdfmetrics.stringWidth(s, f, 1) for f, s in runs)
                size = min(9.05, (TW-22)/max(1, length))
                x = M+11
                for f,s in runs:
                    self.p.txt(x, self.y+17, s, f, size)
                    x += pdfmetrics.stringWidth(s, f, size)
                self.y += 13
            self.y += 30
            rows = rows[count:]

    def table(self, e):
        rows = [list(r) for r in e.xpath(".//tr")]
        cols = len(rows[0])
        # Let dense coverage tables give their descriptive column most space.
        weights = [min(15, max(len(cell.text_content()) for cell in column)**.65)
                   for column in zip(*rows, strict=True)]
        base = min(80, TW/cols*.58)
        widths = [base + (TW-base*cols)*w/sum(weights) for w in weights]
        if cols == 8 and rows[0][0].text_content() == "Growth":
            widths = [44, 44, 48, 51, 64, 72, 79, 84]
        font = 8.1 if cols > 5 else 9.3
        matrix = [[paragraph(inline(c, "Bold" if i == 0 else "Sans"),
                             "Bold" if i == 0 else "Sans", font,
                             "#FFFFFF" if i == 0 else NAVY, 1.33) for c in r]
                  for i, r in enumerate(rows)]
        style = TableStyle([
            ("BACKGROUND",(0,0),(-1,0),HexColor(TEAL)),
            ("ROWBACKGROUNDS",(0,1),(-1,-1),[HexColor(GRAY),HexColor("#F8FAFA")]),
            ("VALIGN",(0,0),(-1,-1),"TOP"),
            *[(name+"PADDING",(0,0),(-1,-1),4 if cols > 5 else 6)
              for name in ("TOP","BOTTOM","LEFT","RIGHT")],
        ])
        t = Table(matrix, colWidths=widths, style=style, repeatRows=1)
        _, h = t.wrap(TW,H)
        if h < 290:
            self.reserve(h)
        while self.y + h > 747:
            split = t.split(TW, 747-self.y)
            if split:
                self.put(split[0], gap=0)
                t = split[1]
            elif self.y == 68:
                raise ValueError("Table row does not fit")
            self.begin(None, None, self.section)
            _, h = t.wrap(TW,H)
        self.put(t, gap=14)

    def render_html(self, markup):
        for e in html.fragment_fromstring(markup, create_parent="div"):
            if e.tag in ("h1", "h2", "h3"):
                self.heading(e.text_content(), e.tag == "h1")
            elif e.tag == "p":
                self.put(paragraph(inline(e, "Body")))
            elif e.tag == "pre":
                self.code(e.text_content())
            elif e.tag == "figure":
                self.label(e.find("figcaption").text_content())
                self.code(e.find("pre").text_content())
            elif e.tag == "table":
                self.table(e)
            elif e.tag == "ul":
                for item in e:
                    self.put(paragraph("•  " + inline(item, "Body")))
            else:
                raise ValueError(f"Unsupported block {e.tag}")

    def label(self, text, target=None):
        self.reserve(120)
        size = min(9, TW/max(1,pdfmetrics.stringWidth(text, "Bold", 1)))
        self.p.txt(M, self.y+10, text, "Bold", size, TEAL)
        if target:
            self.p.jump(target, M, self.y-3, TW, 20)
        self.y += 21

    def cover(self):
        p = self.p
        p.start("cover", "Study guide")
        p.rect(0,0,W,H,NAVY)
        p.txt(M, 63, "AItoBit", "Bold", 17, "#FFFFFF")
        p.txt(W-M, 62, "STUDY GUIDE     /     35 CHAPTERS", "Bold", 9, MINT, "right")
        p.rule(82, color="#466171")
        for i, s in enumerate(["Functional Data", "Structures and", "Algorithms", "in Lean 4"]):
            p.txt(M-3,156+i*53,s,"Bold",47,MINT if i==3 else "#FFFFFF")
        p.txt(M,365,"A verified companion to CLRS","Body",19,"#FFFFFF")
        p.txt(M,396,"Selected results, worked traces and proofs","Sans",12,MINT)
        # Same records at every level. A stable merge never swaps the two 3s.
        orders = [[0,1,2,3], [1,0,3,2], [1,3,0,2]]
        labels = ["3a","1","3b","2"]
        for i, order in enumerate(orders):
            y = 490 + 78*i
            p.txt(M, y+4, ["Input","Sorted pairs","Stable merge"][i], "Bold", 11, "#FFFFFF")
            for j, record in enumerate(order):
                x = 252+84*j
                ink = GOLD if record in (0,2) else MINT
                if i < 2:
                    xx = 252+84*orders[i+1].index(record)
                    p.c.setLineWidth(1.6)
                    p.c.setStrokeColor(HexColor(ink))
                    p.c.bezier(x,H-y-17,x,H-y-42,xx,H-y-36,xx,H-y-61)
                p.c.setFillColor(HexColor(ink))
                p.c.circle(x,H-y,17,fill=1,stroke=0)
                p.txt(x,y+4,labels[record],"Bold",12,NAVY,"center")
        p.txt(M,708,"The letters distinguish records. Only the numbers determine order.","Sans",10,"#FFFFFF")
        p.rule(735,color="#466171")
        p.txt(M,762,study.DATE+"   /   Verification report","Sans",10,MINT)
        p.jump(study.CHECKS,M,744,240,25)
        p.txt(W-M,762,"CONTENTS  >","Bold",10,MINT,"right")
        p.jump("contents",W-M-100,744,100,25)

    def contents(self, chapters):
        p = self.p
        for k,group in enumerate([chapters[:17], chapters[17:]]):
            self.begin("contents" if not k else "later", f"Contents · {k+1}", "Contents and theorem index")
            p.txt(M,94,"Contents", "Bold",26)
            p.txt(W-M,92,"18–35  >" if not k else "<  01–17","Bold",10,TEAL,"right")
            p.jump("later" if not k else "contents", W-M-100,70,100,30)
            p.txt(M,123,"00   Foundations, notation and reading routes", "Bold",10,TEAL)
            p.jump("part0",M,105,350,26)
            p.txt(W-M,123,str(self.pages.get("part0",4)),"Bold",10,TEAL,"right")
            for x, title in [(397,"READ"),(460,"HINTS"),(535,"SCOPE")]:
                p.txt(x,147,title,"Bold",8,TEAL,"right")
            for i,d in enumerate(group):
                y = 155+33*i
                n = d["n"]
                p.rule(y)
                p.txt(M,y+15,f"{n:02}","Bold",10,TEAL)
                p.txt(M+29,y+14,d["topic"],"Bold",min(10.1,275/pdfmetrics.stringWidth(d["topic"],"Bold",1)))
                p.txt(M+29,y+26,d["theorem"],"Mono",8.7,MUTED)
                p.jump(f"c{n}",M,y,306,32)
                for x,prefix in [(397,"c"),(460,"a"),(535,"m")]:
                    dest=f"{prefix}{n}"
                    p.txt(x,y+19,str(self.pages.get(dest,0)),"Bold",10,TEAL,"right")
                    p.jump(dest,x-34,y,40,32)

    def chapter(self, d):
        n = d["n"]
        self.begin(f"c{n}", f'{n:02}   {d["topic"]}', d["topic"])
        self.label(f"CHAPTER  {n:02}     /     CLRS, THIRD EDITION")
        self.heading(d["title"], True)
        self.render_html(f'<p><strong>{d["lead"]}</strong></p><p><strong>Prerequisites.</strong> '
                         + escape(d["note"]["prerequisites"]) + "</p>")
        for s in d["concept"]:
            self.render_html(f"<p>{s}</p>")
        self.render_html(study.walkthrough(d))
        self.heading(d["exampleTitle"])
        for s in d["example"]:
            self.render_html(f"<p>{s}</p>")
        self.label(d["checked"].upper()+"     /     LEAN 4 · VERSO")
        self.code(d["lean"])
        self.render_html(study.argument(d))
        self.label(f'{d["featured"]}    /    {d["theorem"]}   >', d["tlink"])
        self.code(d["fullProof"])
        self.render_html(study.limits(d))
        if ex := d["project"]:
            self.heading("In the chapter project")
            self.put(paragraph(typeset(ex["explanation"],"Body")))
            self.label(f'{ex["path"]}    /    LINES {ex["first"]}–{ex["last"]}   >', ex["url"])
            self.code(ex["code"])
        self.reserve(275)
        self.heading("Practice")
        self.render_html(f'<p><strong>1.</strong> {d["exercise"]}</p>')
        for i,x in enumerate(d["practice"], 2):
            self.render_html(f'<p><strong>{i}. {escape(x["kind"])}.</strong> {escape(x["question"])}</p>')
        self.reserve(32)
        for x,prefix,title in [(M,"a","HINT AND SOLUTIONS"),(M+246,"m","COVERAGE AND LIMITS")]:
            dest=f"{prefix}{n}"
            self.p.txt(x,self.y+14,f"{title}  /  {self.pages.get(dest,0)}  >","Bold",9,TEAL)
            self.p.jump(dest,x,self.y,220,25)

    def build(self, chapters):
        self.cover()
        self.contents(chapters)
        self.begin("part0","Part 0 · Foundations","Mathematics and Lean")
        self.render_html(study.foundations())
        for d in chapters:
            self.chapter(d)
        for d in chapters:
            n = d["n"]
            self.begin(f"a{n}",f"Solutions · {n:02}",d["topic"])
            self.label(f"CHAPTER  {n:02}     /     RETURN TO THE QUESTIONS  >", f"c{n}")
            self.heading("Hint and solutions", True)
            self.render_html(f'<p><strong>1.</strong> {d["exercise"]}</p>'
                             f'<p><strong>Hint.</strong> {escape(d["note"]["hint"])}</p>'
                             f'<p>{d["answer"]}</p>')
            for i,x in enumerate(d["practice"],2):
                self.render_html(f'<p><strong>{i}. {escape(x["kind"])}.</strong> {escape(x["question"])}</p>'
                                 f'<p>{escape(x["answer"])}</p>')
        for d in chapters:
            n = d["n"]
            self.begin(f"m{n}",f"Coverage · {n:02}",d["topic"])
            self.label(f"CHAPTER  {n:02}     /     RETURN TO THE WALKTHROUGH  >",f"c{n}")
            self.heading("Coverage and limitations",True)
            self.put(paragraph(typeset(d["guide"],"Body")))
            self.render_html(d["coverage"])
        self.p.c.save()


def build(chapters, printer, dest):
    print_source.prepare()
    pages = {}
    for path in [dest.with_suffix(".tmp"), dest]:
        p = printer(path)
        p.c.setTitle("Functional Data Structures and Algorithms in Lean 4 · Study guide")
        p.c.setSubject("A verified companion to CLRS · Selected results in 35 chapters")
        p.c.setKeywords("Lean 4, Mathlib, algorithms, data structures, induction, cost models")
        before = pages.copy()
        Guide(p, pages).build(chapters)
        if path != dest:
            path.unlink()
        elif before != pages:
            raise ValueError("Guide pagination changed between passes")
    print(f"Study guide · {p.pg} pages", flush=True)
