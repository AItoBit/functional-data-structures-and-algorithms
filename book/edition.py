"""Build a portable reader and typeset PDF from Verso's elaborated document."""
from pathlib import Path
from html import escape
from importlib.util import find_spec
import json
import re
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
from reportlab.lib.styles import ParagraphStyle
from reportlab.pdfbase import pdfmetrics as fm
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.platypus import Paragraph

HERE = Path(__file__).resolve().parent
OUT = HERE / "_out"
TITLE = "Functional Data Structures and Algorithms in Lean 4"
REPO = "https://github.com/AItoBit/functional-data-structures-and-algorithms"
PDF = REPO + "/blob/main/book/Algorithms.pdf"

def inline(nodes):
    out = []
    for item in nodes:
        kind, data = next(iter(item.items()))
        if kind == "text":
            out.append(escape(data, quote=False))
        elif kind == "code":
            out.append("<code>" + escape(data, quote=False) + "</code>")
        elif kind == "link":
            out.append(f'<a href="{escape(data["url"])}">{inline(data["content"])}</a>')
        elif kind == "linebreak":
            out.append(" ")
        elif kind in ("bold", "emph"):
            out.append("<strong>" + inline(data) + "</strong>")
        elif kind == "concat":
            out.append(inline(data))
        else:
            raise ValueError(f"Unknown inline element {kind}")
    return "".join(out)

def blocks(part):
    def unpack(items):
        for x in items:
            kind, data = next(iter(x.items()))
            if kind == "para":
                yield inline(data).strip()
            elif kind == "code":
                yield data.strip("\r\n")
            elif kind == "other":
                yield from unpack(data["content"])
            elif kind == "concat":
                yield from unpack(data)
            else:
                raise ValueError(f"Unknown block {kind}")
    return list(unpack(part["blocks"]))

def link(s):
    return re.search(r'href="([^"]+)"', s)[1], re.sub(r"<[^>]+>", "", s)

def read_book():
    root = json.loads((OUT / "book.json").read_text(encoding="utf-8"))
    intro = blocks(root)
    chapters = []
    for n, part in enumerate(root["sections"], 1):
        a, b, c = part["sections"]
        topic, lead, p, q = blocks(part)
        x, y, code = blocks(a)
        theorem, sig, m, k, scope = blocks(b)
        question, answer = blocks(c)
        tc, name = link(topic)
        ts, thm = link(theorem)
        assert thm in sig and "example" in code, (n, thm)
        chapters.append(dict(n=n, title=part["title"], topic=name,
            lead=lead, concept=[p, q], exampleTitle=a["title"], example=[x, y],
            lean=code, proofTitle=b["title"], proof=[m, k], limit=scope,
            exercise=question, answer=answer.removeprefix("<strong>Solution.</strong> "),
            theorem=thm, sig=sig, clink=tc, tlink=ts))
    assert len(chapters) == 35 and len(intro) == 12
    return intro, chapters

def reader(intro, chapters):
    contents, body = [], []
    def paras(lines):
        return "".join(f"<p>{s}</p>" for s in lines)
    def block(code, label):
        return f'<figure><figcaption>{label}</figcaption><pre><code>{escape(code)}</code></pre></figure>'
    for d in chapters:
        n = d['n']
        contents.append(f'<a href="#ch{n:02}"><b>{n:02}</b> {d["topic"]}</a>')
        after = (f'<a href="#ch{n+1:02}">Next · {chapters[n]["topic"]} →</a>'
                 if n < len(chapters) else '<a href="#start">Return to the introduction ↑</a>')
        body.append(f'''
<article id="ch{n:02}">
  <div class="label"><a href="{d['clink']}">{n:02} &nbsp; {d['topic']}</a></div>
  <h2>{d['title']}</h2>
  <p class="lead">{d['lead']}</p>
  {paras(d['concept'])}
  <h3>{d['exampleTitle']}</h3>
  {paras(d['example'])}
  {block(d['lean'], "Checked example · Lean 4")}
  <h3>{d['proofTitle']}</h3>
  {block(d['sig'], f'<a href="{d["tlink"]}">Source · {d["theorem"]} ↗</a>')}
  {paras(d['proof'])}
  <p class="scope"><strong>Scope.</strong> {d['limit']}</p>
  <h3>Practice</h3>
  <p>{d['exercise']}</p>
  <details><summary>Show solution</summary><p>{d['answer']}</p></details>
  <footer><a href="#contents">Contents ↑</a> {after}</footer>
</article>''')
    doc = f'''<!doctype html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>{TITLE}</title>
<style>
{(HERE / "reader.css").read_text(encoding="utf-8")}
</style></head>
<body>
<header><a href="#start">AItoBit &nbsp; / &nbsp; Lean 4</a>
<nav><a href="#contents">Contents</a><a href="{PDF}">PDF</a><a href="https://aitobit.github.io/functional-data-structures-and-algorithms/verso/">Verso</a><a href="{REPO}/tree/main/book">Source ↗</a></nav></header>
<div class="layout"><aside id="contents"><h2>Contents</h2>
<a href="#start"><b>00</b> Reading the book</a>{''.join(contents)}</aside>
<main id="start">
<div class="label">A companion to the AItoBit formalization</div>
<h1>Functional Data Structures and Algorithms <em>in Lean 4</em></h1>
<p class="lead">{intro[0]}</p>
{paras(intro[1:4])}
<h3>{intro[4]}</h3><p>{intro[5]}</p>{block(intro[6], 'A proof by induction')}
{paras(intro[7:9])}<h3>{intro[9]}</h3>{paras(intro[10:])}
<footer><a href="#contents">Contents ↑</a><a href="#ch01">Begin chapter 1 →</a></footer>
{''.join(body)}
</main></div></body></html>'''
    (OUT / 'index.html').write_text(doc, encoding='utf-8')

W, H, M = 594, 810, 54
TW = W - 2*M
NAVY, INK, TEAL = '#10283B', '#203447', '#006E6A'
MUTED, RULE, MINT, GOLD = '#506775', '#D1DEDE', '#8AE2CB', '#FFB459'
CREAM, GRAY, WHITE = '#FCF1DF', '#EEF5F5', '#FFFFFF'

def fonts():
    base = Path(find_spec('matplotlib').origin).parent / "mpl-data/fonts/ttf"
    for tag, name in [('Body','DejaVuSerif'), ('Sans','DejaVuSans'),
                      ('Bold','DejaVuSans-Bold'), ('Mono','DejaVuSansMono'),
                      ('Math','STIXGeneral'), ('Strong','DejaVuSerif-Bold')]:
        fm.registerFont(TTFont(tag, str(base / (name + '.ttf'))))
    fm.registerFontFamily("Body",normal="Body", bold="Strong")
    fm.registerFontFamily("Sans",normal="Sans", bold="Bold")
    fm.registerFontFamily("Bold",normal="Bold", bold="Bold")

def width(s, font, size):
    return fm.stringWidth(s, font, size)

class Print:
    def __init__(self, path):
        fonts()
        self.c = canvas.Canvas(str(path), pagesize=(W,H), pageCompression=1, invariant=1)
        self.c.setTitle(TITLE)
        self.c.setAuthor("AItoBit")
        self.c.setSubject("Worked examples and proof techniques from 35 Lean projects")
        self.c.setCreator("Verso and ReportLab")
        self.on = True
        self.pg = 0

    def txt(self, x, y, s, f='Sans', size=10, color=NAVY, align='left'):
        if not self.on:
            return
        self.c.setFont(f,size)
        self.c.setFillColor(HexColor(color))
        draw = {'left':self.c.drawString,'right':self.c.drawRightString,
                'center':self.c.drawCentredString}[align]
        draw(x,H-y,s)

    def rule(self, y, x=M, end=W-M, color=RULE, weight=0.7):
        if self.on:
            self.c.setStrokeColor(HexColor(color))
            self.c.setLineWidth(weight)
            self.c.line(x,H-y,end,H-y)

    def rect(self, x,y,w,h,color):
        if self.on:
            self.c.setFillColor(HexColor(color))
            self.c.rect(x,H-y-h,w,h,fill=1,stroke=0)

    def jump(self, dest, x,y,w,h):
        if not self.on:
            return
        r=(x,H-y-h,x+w,H-y)
        if dest.startswith('https://'):
            self.c.linkURL(dest, r, relative=0, thickness=0)
        else:
            self.c.linkRect('', dest, r, relative=0, thickness=0)

    def start(self, key, name, right=None, level=0):
        self.pg += 1
        self.c.bookmarkPage(key)
        self.c.addOutlineEntry(name, key, level, closed=False)
        if right is None:
            return
        self.txt(M,35,'FUNCTIONAL ALGORITHMS     /     LEAN 4','Bold',8.4,TEAL)
        self.txt(W-M,35,right,'Sans',9,MUTED,'right')
        self.rule(47)
        self.rule(H-48)
        self.txt(M,H-28,'AItoBit','Bold',9,NAVY)
        self.txt(W/2,H-28,'CONTENTS','Bold',8,TEAL,'center')
        self.jump('contents',W/2-42,H-44,84,25)
        self.txt(W-M,H-27,f'{self.pg:02}','Bold',10,NAVY,'right')

    def para(self, s,y, size=11.4, leading=1.48, font='Body',color=INK,x=M,w=TW):
        s = (s.replace('<strong>','<b>').replace('</strong>','</b>')
            .replace('<code>',f'<font name="Mono" size="{size*.95}" color="{TEAL}">')
            .replace('</code>','</font>').replace('<a href=',f'<a color="{TEAL}" href='))
        style=ParagraphStyle('p',fontName=font,fontSize=size,leading=size*leading,
                             textColor=HexColor(color),splitLongWords=1)
        p=Paragraph(s,style)
        _,h=p.wrap(w,H)
        if self.on:
            p.drawOn(self.c,x,H-y-h)
        return y+h

    def code(self, y, src, label, target=None):
        lines=src.splitlines()
        sz=min(10.4, (TW-26)/max(width(x,'Mono',1) for x in lines))
        assert sz >= 9.2, src
        dy=sz*1.42
        h=40+len(lines)*dy
        self.rect(M,y,TW,h,GRAY)
        self.rect(M,y,2.5,h,TEAL)
        self.txt(M+13,y+17,label,'Bold',8.4,TEAL)
        if target:
            self.txt(W-M-12,y+17,'VIEW SOURCE  >','Bold',8.2,TEAL,'right')
            self.jump(target,M,y,TW,h)
        for i,line in enumerate(lines):
            x=M+13
            for tok in re.split(r'(\b(?:example|theorem|lemma|by|induction|decide|simp|def|with|generalizing|fun)\b|⬝)',line):
                if not tok:
                    continue
                f = 'Math' if tok == '⬝' else 'Mono'
                self.txt(x,y+35+i*dy,tok,f,sz,TEAL if tok.isalpha() else NAVY)
                x += width(tok,f,sz)
        return y+h

    def cover(self):
        self.start('cover',TITLE)
        self.rect(0,0,W,H,NAVY)
        self.txt(M,60,'AItoBit','Bold',17,WHITE)
        self.txt(W-M,59,'VERSO EDITION     /     35 CHAPTERS','Bold',9,MINT,'right')
        self.rule(80,color='#466171')
        for i,s in enumerate(['Functional Data','Structures and','Algorithms']):
            self.txt(M-3,158+i*55,s,'Bold',48,WHITE)
        self.txt(M-2,323,'in Lean 4','Bold',48,MINT)
        self.txt(M,374,'Worked examples, invariants and proofs','Body',17,WHITE)
        # Every coloured path tracks a single key through a stable merge sort.
        values=[7,3,8,1,5,3,6,2]
        orders=[]
        for k in [1,2,4,8]:
            orders.append([i for base in range(0,8,k)
                           for i in sorted(range(base,base+k),key=values.__getitem__)])
        xs=[M+19+i*(TW-38)/7 for i in range(8)]
        ys=[449,528,607,686]
        for r in range(3):
            for i in sorted(range(8),key=lambda k:values[k]==3):
                a,b=xs[orders[r].index(i)],xs[orders[r+1].index(i)]
                ya,yb=H-ys[r],H-ys[r+1]
                self.c.setStrokeColor(HexColor(GOLD if values[i]==3 else '#538E98'))
                self.c.setLineWidth(2.6 if values[i]==3 else 1.6)
                self.c.bezier(a,ya,a,ya-45,b,yb+45,b,yb)
        for row,order in enumerate(orders):
            for j,i in enumerate(order):
                x,y=xs[j],ys[row]
                self.c.setFillColor(HexColor(GOLD if values[i]==3 else MINT if row==3 else '#25495C'))
                self.c.circle(x,H-y,16,fill=1,stroke=0)
                self.txt(x,y+4.8,str(values[i]),'Bold',14,NAVY if values[i]==3 or row==3 else WHITE,'center')
        self.rule(735,color='#466171')
        self.txt(M,762,'Stable merge sort preserves both copies of 3 in order.','Sans',10.5,WHITE)
        self.txt(W-M,762,'CONTENTS  >','Bold',9,MINT,'right')
        self.jump('contents',W-M-90,740,90,35)
        self.c.showPage()

    def front(self, intro):
        self.start('intro','How to read a claim','Introduction')
        self.txt(M,92,'BEFORE YOU BEGIN','Bold',10,TEAL)
        self.txt(M,141,'How to read a claim','Bold',31)
        y=self.para(intro[0],171,15,1.44,'Body',TEAL)
        for s in intro[1:4]:
            y=self.para(s,y+20,12.2,1.54)
        self.rule(y+26)
        y=self.para(intro[9],y+43,15,1.3,'Bold',NAVY)
        for s in intro[10:]:
            y=self.para(s,y+12,10.7,1.44,'Sans',MUTED)
        assert y<750, y
        self.c.showPage()
        self.start('proof','An accumulator that changes','A first proof')
        self.txt(M,92,'A FIRST PROOF','Bold',10,TEAL)
        y=self.para(intro[4],111,26,1.2,'Bold',NAVY)
        y=self.para(intro[5],y+18,12.2,1.55)
        y=self.code(y+23,intro[6],'LEAN 4     /     INDUCTION')
        for s in intro[7:9]:
            y=self.para(s,y+21,12.2,1.52)
        assert y<748, y
        self.c.showPage()

    def contents(self, ds):
        for i, subset in enumerate((ds[:17],ds[17:])):
            self.start('contents' if i==0 else 'contents2',f'Contents · {i+1}',f'Contents     /     {i+1} of 2')
            self.txt(M,100,'Contents','Bold',28)
            if i==0:
                self.txt(M,130,'How to read a claim   ·   02','Bold',10,TEAL)
                self.jump('intro',M,111,162,25)
                self.txt(M+191,130,'A first proof   ·   03','Bold',10,TEAL)
                self.jump('proof',M+191,111,160,25)
                self.txt(W-M,130,'18–35   >','Bold',10,TEAL,'right')
                self.jump('contents2',W-M-75,111,75,25)
            for j,d in enumerate(subset):
                n=d['n']
                y=153+35*j if i==0 else 118+35*j
                self.rule(y)
                self.txt(M,y+22,f'{n:02}','Bold',11.2,TEAL)
                self.txt(M+36,y+22,d['topic'],'Sans',11.3)
                self.txt(W-M,y+22,str(4+2*n).zfill(2),'Bold',10.4,MUTED,'right')
                self.jump(f'c{n}',M,y,TW,34)
            self.c.showPage()

    def fit(self, fn):
        self.on=False
        for i in range(23):
            size=12.15-.1*i
            y=fn(size)
            if y<=742:
                break
        self.on=True
        assert y<=742, (self.pg,y)
        y=fn(size)
        if size<10.55 or y<575:
            print(f'Layout check on p. {self.pg} / body {size:.1f} pt / end {y:.1f}')

    def chapter(self,d):
        n=d['n']
        self.start(f'c{n}',f'{n:02}   {d["topic"]}',d['topic'])
        def first(s):
            self.txt(M,80,f'CHAPTER  {n:02}     /     WORKED EXAMPLE','Bold',9.5,TEAL)
            self.txt(W-M,80,'CHAPTER FILES  >','Bold',8.1,TEAL,'right')
            self.jump(d['clink'],W-M-111,60,111,32)
            size=min(25.5, (TW-2)/width(d['title'],'Bold',1))
            y=self.para(d['title'],95,size,1.18,'Bold',NAVY)
            y=self.para(d['lead'],y+13,s+1.45,1.4,'Body',TEAL)
            for p in d['concept']:
                y=self.para(p,y+11,s)
            y=self.para(d['exampleTitle'],y+18,15.3,1.21,'Bold',NAVY)
            for p in d['example']:
                y=self.para(p,y+10,s)
            return self.code(y+17,d['lean'],'CHECKED EXAMPLE     /     LEAN 4')
        self.fit(first)
        self.c.showPage()
        self.start(f'p{n}',d['proofTitle'],d['topic'],1)
        def second(s):
            self.txt(M,80,f'CHAPTER  {n:02}     /     PROOF AND PRACTICE','Bold',9.5,TEAL)
            size=min(21.5, (TW-2)/width(d['proofTitle'],'Bold',1))
            y=self.para(d['proofTitle'],95,size,1.17,'Bold',NAVY)
            y=self.code(y+16,d['sig'],'THEOREM     /     '+d['theorem'],d['tlink'])
            for p in d['proof']:
                y=self.para(p,y+13,s)
            y=self.para('<strong>Scope.</strong> '+d['limit'],y+15,s-.65,1.46,'Sans',TEAL)
            self.rule(y+19)
            self.txt(M,y+44,'Practice','Bold',15.3,NAVY)
            y=self.para(d['exercise'],y+54,s)
            y=self.para('<strong>Solution.</strong> '+d['answer'],y+12,s-.65,1.45,'Sans',INK)
            return y
        self.fit(second)
        self.c.showPage()

    def render(self, intro, ds):
        self.cover()
        self.front(intro)
        self.contents(ds)
        for d in ds:
            self.chapter(d)
        self.c.save()

if __name__ == '__main__':
    intro, chapters = read_book()
    reader(intro, chapters)
    Print(OUT / 'Algorithms.pdf').render(intro, chapters)
    print("Rendered 35 chapters from Verso into _out/Algorithms.pdf and _out/index.html")
