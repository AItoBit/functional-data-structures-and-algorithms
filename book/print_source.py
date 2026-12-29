"""Typeset the Lean modules. Page planning needs only the original source text."""

from functools import lru_cache
import re
from typing import NamedTuple

from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics, ttfonts


# The printable region on an edition.Print page spans x=54..540 and y=47..762.
_SIZE = 8.8
_STEP = 11.95
_TOP = 117
_ROWS = 53
_COLUMNS = 85
_LEFT = 83

_INK = '#10283B'
_TEAL = '#006E6A'
_MUTED = '#536B75'
_PROOF = '#714182'
_LITERAL = '#8D491F'
_COLORS = {s: HexColor(s) for s in (_INK, _TEAL, _MUTED, _PROOF, _LITERAL)}


def prepare():
    """Keep mathematical letters outside the BMP selectable and searchable.

    ReportLab 4.4.9 writes such code points as a single five-digit hex number.
    PDF ToUnicode CMaps require UTF-16BE instead. Newer, fixed versions can
    keep their own encoder. This only affects the PDF writer in this process.
    """
    original = ttfonts.makeToUnicodeCMap
    if '<1D4DD>' not in original('Probe', [0x1D4DD]):
        return

    def cmap(name, subset):
        data = original(name, subset)
        for value in set(subset):
            if value > 0xFFFF:
                pair = chr(value).encode('utf-16-be').hex().upper()
                data = data.replace(f'<{value:X}>', f'<{pair}>')
        return data
    ttfonts.makeToUnicodeCMap = cmap


class Row(NamedTuple):
    line: int
    start: int             # Column in the original source line, zero based.
    indent: int            # Visual indent for continuations, outside the source.
    text: str


def _wrap(number, line):
    """Wrap at token boundaries where possible. Preserve every source character."""
    start = indent = 0
    hanging = min(len(line) - len(line.lstrip(' ')) + 3, 15)
    while len(line) - start > _COLUMNS - indent:
        end = start + _COLUMNS - indent
        split = line.rfind(' ', end - 25, end)
        if split >= 0:
            end = split + 1
        yield Row(number, start, indent, line[start:end])
        start, indent = end, hanging
    yield Row(number, start, indent, line[start:])


_DECL = re.compile(
    r'^(?:(?:private|protected|noncomputable|unsafe|partial|local|scoped)\s+)*'
    r'(?:theorem|lemma|def|structure|abbrev|instance|inductive|example|class|namespace|section)\b'
)


def _penalty(prev, nxt):
    # Prefer the boundary before an independent declaration, including its docs.
    if not prev.strip():
        return 0
    if prev.rstrip().endswith('-/') or prev.startswith('@['):
        return 330
    if _DECL.match(prev) or prev.rstrip().endswith((':= by', '=>', 'where')):
        return 270
    if _DECL.match(nxt) or nxt.startswith(('/-', '@[', 'end ')):
        return 8
    if not nxt.strip():
        return 95
    return 80 + 4 * min(12, len(nxt) - len(nxt.lstrip(' ')))


def plan(module):
    """Partition a file into pages without ever splitting a physical source line.

    Dynamic programming trades unused lines for better breaks. A small penalty
    for an underfilled last page avoids a page containing just one closing line.
    """
    lines = module['source'].split('\n')
    if len(lines) > 1 and not lines[-1]:
        lines.pop()
    rows = []
    offsets = [0]
    for number, line in enumerate(lines, 1):
        rows.extend(_wrap(number, line))
        offsets.append(len(rows))
    if len(rows) <= _ROWS:
        return [rows]
    count = len(lines)
    costs = [0] * (count + 1)
    ends = [0] * (count + 1)
    for end in range(1, count + 1):
        best = float('inf')
        last = end == count
        for start in range(end - 1, -1, -1):
            left = _ROWS - offsets[end] + offsets[start]
            if left < 0:
                break
            score = costs[start] + (left * left // 3 if last else left * left)
            if score < best:
                best = score
                ends[end] = start
        if not ends[end] and offsets[end] > _ROWS:
            raise ValueError(f"Line {end} in {module['path']} exceeds one page")
        costs[end] = best + 2200 + (0 if last else _penalty(lines[end-1], lines[end]))
    pages = []
    while count:
        before = ends[count]
        pages.append(rows[offsets[before]:offsets[count]])
        count = before
    pages.reverse()
    return pages


# Color only complete tokens. Comments can be nested across page boundaries.
_TOKEN = re.compile(
    r'(?P<comment>/\-|--.*)|(?P<string>"(?:[^"\\]|\\.)*")|'
    r'\b(?P<keyword>theorem|lemma|def|example|structure|abbrev|instance|inductive|class|'
    r'namespace|section|end|import|open|variable|private|protected|noncomputable|'
    r'where|deriving|partial|match|if|then|else|with|fun|let|in|do|return)\b|'
    r'\b(?P<proof>by|simp|simpa|exact|apply|rw|refine|induction|cases|obtain|'
    r'have|show|constructor|intro|rfl|decide|omega|linarith|calc)\b'
)
_DELIM = re.compile(r'/-|-/')
_COLOR = {'comment': _MUTED, 'string': _LITERAL, 'keyword': _TEAL, 'proof': _PROOF}


def _tokens(line, depth):
    spans = []
    pos = 0
    while pos < len(line):
        if depth:
            match = _DELIM.search(line, pos)
            if match is None:
                spans.append((pos, len(line), _MUTED))
                break
            depth += 1 if match[0] == '/-' else -1
            spans.append((pos, match.end(), _MUTED))
        else:
            match = _TOKEN.search(line, pos)
            if match is None:
                spans.append((pos, len(line), _INK))
                break
            if pos < match.start():
                spans.append((pos, match.start(), _INK))
            spans.append((match.start(), match.end(), _COLOR[match.lastgroup]))
            if match[0] == '/-':
                depth = 1
        pos = match.end()
    return spans, depth


@lru_cache(maxsize=1024)
def _face(ch):
    for name in ('Mono', 'Sans', 'Math', 'Body'):
        if pdfmetrics.getFont(name).face.charToGlyph.get(ord(ch), 0):
            return name
    raise ValueError(f'No embedded font for {ch!r} (U+{ord(ch):04X})')


def _runs(text):
    if text.isascii():
        yield 'Mono', text
        return
    start = 0
    face = 'Mono'
    for at, char in enumerate(text):
        next_face = 'Mono' if char.isascii() else _face(char)
        if face != next_face:
            if at > start:
                yield face, text[start:at]
            start, face = at, next_face
    if start < len(text):
        yield face, text[start:]


def _draw(printer, rows, lines, depth):
    cv = printer.c
    h = cv._pagesize[1]
    numbers = cv.beginText(54, h - _TOP)
    numbers.setFillColor(HexColor('#59717B'))
    numbers.setFont('Mono', 7.15, _STEP)
    code = cv.beginText(_LEFT, h - _TOP)
    code.setFont('Mono', _SIZE, _STEP)
    code.setFillColor(_COLORS[_INK])
    color, font = _INK, 'Mono'
    for row in rows:
        number = '↪' if row.start else str(row.line)
        numbers.textLine(number.rjust(4))
        if not row.start:
            spans, depth = _tokens(lines[row.line - 1], depth)
        if row.indent:
            code.textOut(' ' * row.indent)
        for start, end, ink in spans:
            i = max(0, start - row.start)
            j = min(len(row.text), end - row.start)
            if i >= j:
                continue
            if ink != color:
                code.setFillColor(_COLORS[ink])
                color = ink
            for face, chars in _runs(row.text[i:j]):
                if face != font:
                    code.setFont(face, _SIZE, _STEP)
                    font = face
                code.textOut(chars)
        code.textLine()
    cv.drawText(numbers)
    cv.drawText(code)
    return depth


def render(printer, chapter, module, pages):
    """Draw all pages for a planned module using the book's Print canvas."""
    prepare()
    lines = module['source'].split('\n')
    n = chapter['n']
    path = module['path']
    title_size = min(14.5, 390 / pdfmetrics.stringWidth(path, 'Bold', 1))
    depth = 0
    for index, rows in enumerate(pages, 1):
        if index == 1:
            printer.start(module['id'], path, chapter['topic'], 1)
        else:
            printer.start(None, None, chapter['topic'])
        if printer.pg == chapter['proofpage']:
            printer.c.bookmarkPage(f'full{n}')
        printer.txt(54, 66, f'CHAPTER  {n:02}     /     MODULE INDEX', 'Bold', 8.35, _TEAL)
        printer.jump(f'map{n}', 54, 51, 170, 22)
        first, last = rows[0].line, rows[-1].line
        label = f'LINES  {first}–{last}      /      {index} OF {len(pages)}'
        printer.txt(540, 66, label, 'Bold', 8.2, _MUTED, 'right')
        printer.txt(54, 89, path, 'Bold', title_size, _INK)
        printer.txt(540, 88, 'OPEN SOURCE  >', 'Bold', 8.2, _TEAL, 'right')
        printer.jump(module['url'] + f'#L{first}', 455, 71, 85, 25)
        printer.rule(100)
        printer.rect(76, 106, .65, len(rows) * _STEP + 3, '#D1DEDE')
        depth = _draw(printer, rows, lines, depth)
        printer.c.showPage()
