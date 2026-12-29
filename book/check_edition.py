"""Check every source listing in the three materialized editions.

Run after edition.py, with lxml and PyMuPDF installed. This is a publication
check, independent of checking a mathematical proof in its own Lake project.
"""
import json
from hashlib import sha256
from pathlib import Path

from lxml import html
import pymupdf
import library
import print_source


def check_links(root):
    anchors = set(root.xpath('//*[@id]/@id'))
    for url in root.xpath('//a/@href'):
        if url.startswith('#') and url[1:] not in anchors:
            raise ValueError(f'Broken link {url}')


def native_sources(root):
    in_module = False
    for element in root.xpath('//h4|//pre'):
        if element.tag == 'h4':
            in_module = True
        elif in_module:
            yield element.text_content()
            in_module = False


def verify():
    out = Path(__file__).resolve().parent / '_out'
    coverage = json.loads(library.read(out/'coverage.json'))
    document = json.loads(library.read(out/'book.json'))
    modules = library.load_sources(document)
    native = html.fromstring(library.read(out/'html-single/index.html'))
    portable = html.fromstring(library.read(out/'index.html'))
    check_links(native)
    check_links(portable)
    index = json.loads(portable.xpath('//script[@id="index"]')[0].text_content())
    portable_files = {x.get('data-source-id'): x.text_content()
                      for x in portable.xpath('//code[@data-source-id]')}
    native_files = list(native_sources(native))
    total = sum(map(len, modules.values()))
    if len(native_files) != total or len(portable_files) != total or len(index) != total:
        raise ValueError("HTML inventory mismatch")
    count = source_pages = links = 0
    with pymupdf.open(out/'Algorithms.pdf') as pdf:
        outline = pdf.get_toc()
        if len(pdf) != coverage['totals']['pages']:
            raise ValueError('Unexpected PDF length')
        for chapter in coverage['chapters']:
            n = chapter['chapter']
            for entry, mod in zip(chapter['modules'], modules[n], strict=True):
                src, key = mod['source'], mod['id']
                if not (src == native_files[count] == portable_files[key]):
                    raise ValueError(f'HTML text mismatch in {key}')
                if sha256(src.encode()).hexdigest() != entry['sha256']:
                    raise ValueError(f'File mismatch in {key}')
                if [2, mod['path'], entry['page']] not in outline:
                    raise ValueError(f'Bookmark mismatch in {key}')
                count += 1
                planned = print_source.plan(mod)
                if len(planned) != entry['pages']:
                    raise ValueError(f'Page range mismatch in {key}')
                for j, rows in enumerate(planned):
                    page = pdf[entry['page'] + j - 1]
                    words = page.get_text('words')
                    actual = ''.join(w[4] for w in words if w[0] >= 80 and 107 < w[1] < 750)
                    expected = ''.join(''.join(row.text.split()) for row in rows)
                    if actual != expected:
                        raise ValueError(f'PDF text mismatch in {key} at page {page.number+1}')
                    github = mod['url'] + f'#L{rows[0].line}'
                    if not any(a.get('uri') == github for a in page.get_links()):
                        raise ValueError(f'Source link mismatch on page {page.number+1}')
                    source_pages += 1
        for page in pdf:
            for a in page.get_links():
                if not (a.get('uri','').startswith('https://') or 0 <= a.get('page',-1) < len(pdf)):
                    raise ValueError(f'Bad link on page {page.number+1}')
                links += 1
    if count != total:
        raise ValueError('Partial coverage')
    print(f'Checked {count:,} files in both HTML editions, {source_pages:,} pages of code '
          f'and {links:,} PDF links.')


if __name__ == '__main__':
    verify()
