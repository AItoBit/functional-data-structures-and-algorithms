"""Make the Verso catalogue and check each exported listing against the source tree."""
from collections import Counter
from pathlib import Path
from urllib.parse import quote
from hashlib import sha256
import json
import re

HERE = Path(__file__).resolve().parent
PROJECTS = HERE.parent / 'chapters'
CATALOGUE = HERE / 'chapters.json'
REVISION = 'e5524e72ac9570e4d6be70cb91c6598af8ccc420'
REPOSITORY = 'https://github.com/AItoBit/functional-data-structures-and-algorithms'
PREFIX = f'{REPOSITORY}/blob/{REVISION}/chapters/'

def read(path):
    return path.read_text(encoding='utf-8')

def files_in(folder):
    return sorted((p for p in folder.rglob('*.lean')
                   if not any(part.startswith('.') for part in p.relative_to(folder).parts)),
                  key=lambda p:p.as_posix())

def reading_order(folder):
    """Use local imports as a prerequisite graph, with examples and audits last."""
    paths = {p.relative_to(folder).with_suffix('').as_posix().replace('/', '.'):p
             for p in files_in(folder)}
    seen = set()
    order = []
    def visit(name):
        if name in seen or name not in paths:
            return
        seen.add(name)
        for imp in re.findall(r'(?m)^[ \t]*(?:public\s+)?import\s+([^\s-]+)', read(paths[name])):
            visit(imp)
        order.append(paths[name])
    def key(name):
        return (name in ('Audit','Examples','Benchmark'), name=='Audit', name)
    for name in sorted(paths,key=key):
        visit(name)
    assert len(order) == len(files_in(folder))
    return order

def catalogue(guides):
    folders = sorted(d for d in PROJECTS.iterdir() if d.is_dir() and re.match(r'^\d\d - ',d.name))
    assert len(folders)==len(guides)==35
    chapters = []
    for n,(folder, guide) in enumerate(zip(folders,guides),1):
        assert guide['n']==n==int(folder.name[:2])
        files = []
        for pos,p in enumerate(reading_order(folder),1):
            files.append({'path':p.relative_to(folder).as_posix(),
                          'anchor':f'm{n:02}-{pos:03}',
                          'url':PREFIX+quote(p.relative_to(PROJECTS).as_posix())})
        chapters.append({'directory':folder.name,'guide':guide['guide'],
                         'anchor':f'files{n:02}','files':files})
    CATALOGUE.write_text(json.dumps(chapters,ensure_ascii=False,indent=2)+'\n',encoding='utf-8',newline='\n')
    return chapters

# This is a search aid for written declarations. File coverage does not depend
# on matching a declaration or on whether it is named, generated or anonymous.
DEC = re.compile(
    r'^[ \t]*(?:(?:private|protected|noncomputable|partial|unsafe|local|scoped|nonrec|'
    r'@\[[^\]]*\])[ \t]+)*(theorem|lemma|def|abbrev|structure|inductive|class|instance|opaque)'
    r'[ \t]+(«[^»]+»|[^\s\[\]\(\){}⦃⦄:;,]+)')
COMMENT = re.compile(r'/-|-/|--|"(?:\\.|[^"\\])*"')

def declarations(text):
    depth = 0
    for line_no, line in enumerate(text.splitlines(),1):
        if depth or '/-' in line or '-/' in line:
            # Preserve column offsets and handle nested /- ... -/ comments.
            pieces = []
            i = 0
            for token in COMMENT.finditer(line):
                k=token.group()
                if not depth and k=='--':
                    pieces.append(line[i:token.start()])
                    i=len(line)
                    break
                if k=='/-':
                    if not depth:
                        pieces.append(line[i:token.start()])
                    depth+=1
                elif depth and k=='-/':
                    depth-=1
                    if not depth:
                        pieces.append(' ')
                        i=token.end()
            if not depth:
                pieces.append(line[i:])
            line=''.join(pieces)
        if (m:=DEC.match(line)):
            kind,name=m.groups()
            if name not in ('where','extends','by','|','='):
                yield (line_no,kind,name)

def load_sources(document):
    """Use the post-traversal Verso tree as input, retaining all whitespace."""
    plan = json.loads(read(CATALOGUE))
    assert len(document['sections'])==len(plan)==35
    scanned=set()
    modules={}
    for n,(ch,expected) in enumerate(zip(document['sections'],plan),1):
        body=ch['sections'][3]
        folder=PROJECTS/expected['directory']
        assert int(folder.name[:2])==n
        assert len(body['sections'])==len(expected['files'])
        assert body['blocks'][0]['para'][0]['text']==expected['guide']
        ms=[]
        for part, entry in zip(body['sections'],expected['files']):
            src=part['blocks'][-1]['code']
            path=part['title']
            linked=part['blocks'][0]['para'][0]['link']['url']
            p=folder/path
            if (path!=entry['path'] or p in scanned or src!=read(p) or
                linked!=PREFIX+quote(p.relative_to(PROJECTS).as_posix())):
                raise ValueError(f'File, order, link or source mismatch in {p}')
            scanned.add(p)
            symbols=list(declarations(src))
            stats=Counter(kind for _,kind,_ in symbols)
            ms.append(dict(path=path,source=src,url=linked,id=entry['anchor'],
                           defs=stats['def']+stats['abbrev'],proofs=stats['theorem']+stats['lemma'],
                           symbols=symbols,lines=len(src.splitlines()),
                           sha256=sha256(src.encode('utf-8')).hexdigest()))
        modules[n]=ms
    originals=set(files_in(PROJECTS))
    if originals!=scanned:
        raise ValueError(f'Source coverage mismatch: {originals ^ scanned}')
    print(f'Checked {len(scanned):,} whole files against the Verso document.')
    return modules

if __name__ == '__main__':
    old = json.loads(read(CATALOGUE))
    catalogue([dict(n=i,guide=item['guide']) for i,item in enumerate(old,1)])
