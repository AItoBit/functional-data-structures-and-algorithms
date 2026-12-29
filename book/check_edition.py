"""Check every source listing in the three materialized editions.

Run after edition.py, with lxml and PyMuPDF installed. This is a publication
check, independent of checking a mathematical proof in its own Lake project.
"""
import json
from hashlib import sha256
from pathlib import Path
import argparse

from lxml import html
import pymupdf
import library
import print_source
import edition
import study


def check_links(root):
    anchors = set(root.xpath('//*[@id]/@id'))
    for url in root.xpath('//a/@href'):
        if url.startswith('#') and url[1:] not in anchors:
            raise ValueError(f'Broken link {url}')


def check_guide(out, portable, chapters):
    def compact(string):
        return ''.join(string.split())

    with pymupdf.open(out/'StudyGuide.pdf') as pdf:
        outline = {title: page-1 for _, title, page in pdf.get_toc()}
        text = []
        for page in pdf:
            for a in page.get_links():
                if not (a.get('uri','').startswith('https://') or 0 <= a.get('page',-1) < len(pdf)):
                    raise ValueError(f'Bad study link on page {page.number+1}')
            words = page.get_text('words')
            if any(w[0] < 45 or w[2] > 546 or w[1] < 0 or w[3] > 810 for w in words):
                raise ValueError(f'Content outside the page margins on {page.number+1}')
            text.append(''.join(w[4] for w in words if 50 < w[1] < 755))
        for i,d in enumerate(chapters):
            n = d["n"]
            start = outline[f'{n:02}   {d["topic"]}']
            end = (outline[f'{n+1:02}   {chapters[i+1]["topic"]}'] if n < 35
                   else outline['Solutions · 01'])
            chapter = ''.join(text[start:end])
            solutions = text[outline[f'Solutions · {n:02}']]
            section = portable.get_element_by_id(f'ch{n:02}')
            body = compact(section.text_content())
            ordered = [d['note']['specification'],d['note']['pseudocode'],d['note']['trace'],
                       d['statement'],d['note']['proof'],d['fullProof']]
            if d['project']:
                ordered.append(d['project']['code'])
            for content in [body, chapter]:
                pos = 0
                for item in ordered:
                    needle = compact(item)
                    found = content.find(needle,pos)
                    if found < 0:
                        raise ValueError(f'Missing or misplaced passage in chapter {n}: {item[:60]}')
                    pos = found + len(needle)
            for x in d['practice']:
                if compact(x['question']) not in chapter or compact(x['answer']) not in solutions:
                    raise ValueError(f'Practice mismatch in chapter {n}')
            if len(section.xpath('.//details[@class="solution"]')) < 4:
                raise ValueError(f'Expected hidden answers in chapter {n}')
            if not section.xpath(f'.//details[@id="map{n:02}"]//table'):
                raise ValueError(f'Missing project coverage in chapter {n}')
            if 'Coverageandlimitations' not in text[outline[f'Coverage · {n:02}']]:
                raise ValueError(f'Wrong coverage destination in chapter {n}')
        print(f'Checked {len(pdf)} guide pages, all featured proofs, practice sets and coverage maps.')


def native_sources(root):
    in_module = False
    for element in root.xpath('//h4|//pre'):
        if element.tag == 'h4':
            in_module = True
        elif in_module:
            yield element.text_content()
            in_module = False


def verify(published=False):
    out = Path(__file__).resolve().parent / '_out'
    coverage = json.loads(library.read(out/'coverage.json'))
    _, chapters, modules = edition.read_book()
    study.attach(chapters, modules)
    native = html.fromstring(library.read(out/'html-single/index.html'))
    portable = html.fromstring(library.read(out/'index.html'))
    check_links(native)
    check_links(portable)
    notes = json.loads(portable.get_element_by_id("notes").text_content())
    if notes != study.annotations(chapters, modules):
        raise ValueError("Declaration notes are missing or stale")
    print(f'Checked {sum(map(len, notes.values()))} declaration notes in {len(notes)} modules.')
    check_guide(out, portable, chapters)
    index = json.loads(portable.xpath('//script[@id="index"]')[0].text_content())
    portable_files = {x.get('data-source-id'): x.text_content()
                      for x in portable.xpath('//code[@data-source-id]')}
    native_files = dict(zip((m['id'] for ms in modules.values() for m in ms),
                            native_sources(native), strict=True))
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
            featured = chapters[n-1]['featured']
            order = sorted(modules[n], key=lambda m: m['path'] != featured)
            for entry, mod in zip(chapter['modules'], order, strict=True):
                src, key = mod['source'], mod['id']
                if entry['id'] != key or entry['path'] != mod['path']:
                    raise ValueError(f'Atlas order mismatch in {key}')
                if not (src == native_files[key] == portable_files[key]):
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
    if published:
        book = out.parent
        for src, dest in [(out/'index.html', book.parent/'docs/index.html'),
                          (out/'coverage.json', book/'coverage.json')]:
            if library.read(src) != library.read(dest):
                raise ValueError(f'Republish {dest}')
        # Platform font subsetting and compression can change PDF bytes.
        # Compare visible text, page boundaries and link targets instead.
        for name in ('Algorithms.pdf','StudyGuide.pdf'):
            with pymupdf.open(out/name) as built, pymupdf.open(book/name) as posted:
                if built.get_toc() != posted.get_toc():
                    raise ValueError(f'Stale outline in {name}')
                for a,b in zip(built, posted, strict=True):
                    def targets(page):
                        return [(l.get('page'),l.get('uri')) for l in page.get_links()]
                    if a.get_text() != b.get_text() or targets(a) != targets(b):
                        raise ValueError(f'Republish {name} at page {a.number+1}')
        posted = html.fromstring(library.read(book.parent/'docs/verso/index.html'))
        check_links(posted)
        if native.xpath('//main//text()') != posted.xpath('//main//text()') or (
                list(native_sources(posted)) != list(native_files.values())):
            raise ValueError('Republish the native Verso book')
        print('Published files match the rebuilt editions.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--published', action='store_true', help='also compare the checked-in editions')
    verify(parser.parse_args().published)
