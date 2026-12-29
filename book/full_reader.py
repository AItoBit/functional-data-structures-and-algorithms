"""Offline reader for the expanded Verso document, with the original Lean text in the HTML."""
from html import escape
import json
import re
from pathlib import Path
from urllib.parse import unquote
import study

ROOT = Path(__file__).resolve().parent
REPO = "https://github.com/AItoBit/functional-data-structures-and-algorithms"
VERSO = "https://aitobit.github.io/functional-data-structures-and-algorithms/verso/"
PDF = REPO + "/raw/refs/heads/main/book/Algorithms.pdf"
GUIDE = REPO + "/raw/refs/heads/main/book/StudyGuide.pdf"


def _paras(lines):
    return "".join(f"<p>{s}</p>" for s in lines)


def _figure(code, label):
    return (f'<figure><figcaption>{label}</figcaption>'
            f'<pre><code>{escape(code, quote=False)}</code></pre></figure>')


def _module(item, notes):
    path = escape(item["path"])
    key = escape(item["id"])
    source = item["source"]
    lines = source.count("\n") + int(bool(source) and not source.endswith("\n"))
    counts = f'{lines:,} lines'
    if key in notes:
        counts += ' · ' + _plural(len(notes[key]), 'note')
    if item["defs"]:
        counts += f' · {item["defs"]:,} def'
        if item['defs'] != 1:
            counts += 's'
    if item["proofs"]:
        counts += ' · ' + _plural(item['proofs'], 'proof')
    # Preserve trailing spaces inside verbatim sources without introducing
    # trailing whitespace on generated HTML lines.
    listing = re.sub(r" +(?=\n)", lambda x: "&#32;" * len(x[0]), escape(source, quote=False))
    return f'''
<details class="module" id="{key}">
<summary><span>{path}</span><small>{counts}</small></summary>
<div class="source-area">
<div class="tools"><a href="{escape(item['url'])}">GitHub ↗</a></div>
<pre tabindex="0" aria-label="{path}"><code data-source-id="{key}">{listing}</code></pre>
</div>
</details>'''


def _plural(value, noun):
    return f'{value:,} {noun}' + ('s' if value != 1 else '')


def _proof_link(chapter, files):
    """Resolve the highlighted theorem locally, even when the revision in the link changed."""
    path, _, line = unquote(chapter["tlink"]).partition("#L")
    target = next((f for f in files if path.endswith("/" + f["path"])), None)
    name = escape(chapter["theorem"])
    if target and line.isdecimal():
        return (f'<a href="#{target["id"]}" data-line="{line}">'
                f'Full proof · {name} ↓</a>'
                f'<a href="{escape(chapter["tlink"])}">GitHub ↗</a>')
    return f'<a href="{escape(chapter["tlink"])}">{name} ↗</a>'


def _chapter(d, files, nxt, notes):
    n = d["n"]
    following = (f'<a href="#ch{nxt["n"]:02}">Next · {escape(nxt["topic"])} →</a>'
                 if nxt else '<a href="#start">Return to the introduction ↑</a>')
    body = "".join(_module(m, notes) for m in files)
    guide = '<p>' + escape(d["guide"]) + '</p>' if d.get("guide") else ''
    project = ''
    if ex := d["project"]:
        project = (f'<h3>In the project</h3><p>{escape(ex["explanation"])}</p>'
                   + _figure(ex["code"], f'<a href="#{ex["anchor"]}" data-line="{ex["first"]}">'
                             f'{escape(ex["path"])} · line {ex["first"]} ↓</a>'))
    problems = ''.join(
        f'<p><strong>{escape(x["kind"])}.</strong> {escape(x["question"])}</p>'
        f'<details class="solution"><summary>Show solution</summary><p>{escape(x["answer"])}</p></details>'
        for x in d["practice"])
    return f'''
<article id="ch{n:02}">
  <div class="overline"><a href="{escape(d['clink'])}">{n:02} &nbsp; {escape(d['topic'])} ↗</a></div>
  <h2>{escape(d['title'])}</h2>
  <p class="lead">{d['lead']}</p>
  <p><strong>Prerequisites.</strong> {escape(d["note"]["prerequisites"])}</p>
  <nav class="jump" aria-label="In chapter {n}">
    <a href="#files{n:02}">Browse {_plural(len(files), 'Lean file')} ↓</a>
    <a href="#practice{n:02}">Practice ↓</a>
    <a href="#map{n:02}">Coverage and limitations ↓</a>
  </nav>
  {_paras(d['concept'])}
  {study.walkthrough(d)}
  <h3>{escape(d['exampleTitle'])}</h3>
  {_paras(d['example'])}
  {_figure(d['lean'], d["checked"] + ' · checked by Verso')}
  {study.argument(d)}
  {_figure(d["fullProof"], _proof_link(d, files))}
  <details class="solution"><summary>Reading the Lean argument</summary>{_paras(d['proof'])}</details>
  {study.limits(d)}
  {project}
  <h3 id="practice{n:02}">Practice</h3>
  <p>{d['exercise']}</p>
  <details class="solution"><summary>Hint</summary><p>{escape(d["note"]["hint"])}</p></details>
  <details class="solution"><summary>Show solution</summary><p>{d['answer']}</p></details>
  {problems}
  <details class="coverage" id="map{n:02}"><summary>CLRS coverage, assumptions and open work</summary>
  {d["coverage"]}</details>
  <nav class="jump">{following}</nav>
  <section class="modules" id="files{n:02}" aria-labelledby="label{n:02}">
    <div class="overline">Chapter {n:02} &nbsp; / &nbsp; {_plural(len(files), 'file')}</div>
    <h3 id="label{n:02}">Lean sources and proofs</h3>
    {guide}
    <div class="actions enhanced">
      <button type="button" data-action="find" data-chapter="{n}">Search this chapter</button>
      <button type="button" data-action="expand">Expand all</button>
      <button type="button" data-action="collapse">Collapse all</button>
    </div>
    {body}
  </section>
  <footer><a href="#ch{n:02}">Chapter {n} ↑</a> {following}</footer>
</article>'''


def build(intro, chapters, modules, dest):
    """Write a portable HTML document. No fetches, library imports or server are needed to read it."""
    nav, body, options = [], [], []
    index = {}
    notes = study.annotations(chapters, modules)
    for i, d in enumerate(chapters):
        n = d["n"]
        files = modules[n]
        topic = escape(d['topic'])
        nav.append(f'<a href="#ch{n:02}"><b>{n:02}</b><span>{topic}</span></a>')
        options.append(f'<option value="{n}">{n:02} · {topic}</option>')
        body.append(_chapter(d, files, chapters[i + 1] if i + 1 < len(chapters) else None, notes))
        for m in files:
            if m['id'] in index:
                raise ValueError(f"Duplicate module ID {m['id']}")
            index[m['id']] = [n, m['path'], m['symbols']]
    # Avoid an accidental closing script tag even in a quoted Lean identifier.
    data = json.dumps(index, ensure_ascii=False, separators=(",", ":")).replace("<", r"\u003c")
    annotations = json.dumps(notes, ensure_ascii=False, separators=(",", ":")).replace("<", r"\u003c")
    css = (ROOT / "reader.css").read_text(encoding="utf-8")
    html = f'''<!doctype html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta name="color-scheme" content="light dark">
<title>Functional Data Structures and Algorithms in Lean 4</title>
<style>{css}</style></head>
<body>
<a class="skip" href="#start">Skip to the book</a>
<header>
 <a class="brand" href="#start">AItoBit <span>/ Lean 4</span></a>
 <nav aria-label="Book">
 <button type="button" class="enhanced" data-action="find" aria-haspopup="dialog">Search <kbd>/</kbd></button>
 <a href="#contents">Contents</a><a href="{GUIDE}">Guide PDF</a><a href="{PDF}">Atlas</a><a href="{VERSO}">Verso</a>
 <a class="github" href="{REPO}/tree/main/book">Source ↗</a></nav>
</header>
<div class="layout">
<aside id="contents"><h2>Contents</h2>
<a href="#start"><b>00</b><span>Reading the book</span></a>
<a href="#foundations"><b>§</b><span>Notation and prerequisites</span></a>{''.join(nav)}</aside>
<main id="start">
<div class="overline">Study edition · {study.DATE} &nbsp; / &nbsp; {_plural(len(chapters), 'chapter')} &nbsp; / &nbsp; {_plural(len(index), 'Lean file')}</div>
<h1>Functional Data Structures and Algorithms <em>in Lean 4</em></h1>
<p class="overline">A verified companion to CLRS · Selective coverage</p>
<p class="lead">{intro[0]}</p>
{_paras(intro[1:4])}
<div class="guide">
<strong>From a statement to its proof</strong>
<p>Open a chapter’s file list to read the Lean code in context.
<span class="enhanced">Use Search to find a file or declaration, then choose a result to jump to its line.
Inside a file, select a line number to link to it. Files marked with notes put the explanation above the corresponding declaration. Toggle notes to see the source alone.</span></p>
<a href="#foundations">Learn the notation</a> · <a href="{study.CHECKS}">Verification report</a>
</div>
<h2 class="minor">{intro[4]}</h2><p>{intro[5]}</p>{_figure(intro[6], 'A proof by induction')}
{_paras(intro[7:9])}
<h2 class="minor">{intro[9]}</h2>{_paras(intro[10:])}
<article id="foundations">{study.foundations().replace("<h1>", "<h2>").replace("</h1>", "</h2>")}</article>
<footer><a href="#contents">Contents ↑</a><a href="#ch01">Begin chapter 1 →</a></footer>
{''.join(body)}
</main>
</div>
<dialog id="search" aria-labelledby="search-title">
 <div class="topline"><h2 id="search-title">Find Lean code</h2>
 <button type="button" data-action="close">Close</button></div>
 <input id="query" type="search" spellcheck="false" autocomplete="off" autofocus
   aria-label="File or declaration" placeholder="Type a file, definition or theorem name">
 <div class="filters">
 <select id="chapter" aria-label="Chapter"><option value="">All chapters</option>{''.join(options)}</select>
 <select id="kind" aria-label="Result type">
 <option value="">All results</option><option value="file">Files</option>
 <option value="def">Definitions</option><option value="proof">Proofs</option>
 </select></div>
 <div role="status" id="matches"></div>
 <div id="hits"></div>
</dialog>
<script type="application/json" id="index">{data}</script>
<script type="application/json" id="notes">{annotations}</script>
<script>{_SCRIPT}</script>
</body></html>'''
    Path(dest).write_text(html, encoding="utf-8", newline="\n")


_SCRIPT = r"""
(() => {
  'use strict';
  const el = id => document.getElementById(id);
  const book = JSON.parse(el('index').textContent);
  const notes = JSON.parse(el('notes').textContent);
  const search = el('search'), query = el('query'), scope = el('chapter'), kind = el('kind');
  const hits = el('hits'), count = el('matches');
  let activeLine = null, results = [], shown = 0, marked = null;
  const make = (tag, content, cls) => {
    const node = document.createElement(tag);
    if (content != null) node.textContent = content;
    if (cls) node.className = cls;
    return node;
  };

  // Store one copy of each listing. Only opened files get line spans and a jump menu.
  function enhance(box) {
    if (box.dataset.ready) return;
    const [, path, symbols] = book[box.id];
    const tools = box.querySelector('.tools');
    const code = box.querySelector('code');
    const raw = code.textContent, lines = raw.split('\n');
    const frag = document.createDocumentFragment();
    const commentary = notes[box.id];
    if (commentary) {
      const toggle = make('button', 'Hide notes');
      toggle.type = 'button';
      toggle.setAttribute('aria-pressed', 'true');
      toggle.onclick = () => {
        const off = code.classList.toggle('plain');
        toggle.setAttribute('aria-pressed', String(!off));
        toggle.textContent = off ? 'Show notes' : 'Hide notes';
        if (activeLine && box.contains(activeLine)) go();
      };
      tools.append(toggle);
    }
    for (let i = 0; i < lines.length; i++) {
      if (i === lines.length - 1 && !lines[i]) break;
      const note = commentary?.[i + 1];
      if (note) {
        const block = make('span', null, 'explanation');
        block.setAttribute('role', 'note');
        for (const [key, label] of [['specification','Specification'],['statement','Theorem'],['proof','Proof']]) {
          if (!note[key]) continue;
          const para = make('span');
          para.append(make('strong', label + '. '), note[key]);
          block.append(para);
        }
        frag.append(block);
      }
      const line = make('span', null, 'row');
      line.id = box.id + '-L' + (i + 1);
      const link = make('a', null, 'num');
      link.href = '#' + line.id;
      link.dataset.number = i + 1;
      link.setAttribute('aria-label', 'Line ' + (i + 1));
      link.tabIndex = -1;
      line.append(link);
      const text = lines[i];
      const marker = text.match(/^(\s*)(theorem|lemma|def|noncomputable def|private theorem|inductive|structure|example|instance|abbrev|namespace|import|end|class|opaque)\b/u);
      if (/^\s*(--|\/-)/.test(text)) {
        line.append(make('span', text, 'comment'));
      } else if (marker) {
        line.append(marker[1], make('span', marker[2], 'keyword'), text.slice(marker[0].length));
      } else line.append(text);
      if (i < lines.length - 1) line.append('\n');
      frag.append(line);
    }
    code.replaceChildren(frag);
    if (symbols.length) {
      const menu = make('select');
      menu.setAttribute('aria-label', 'Declarations in ' + path);
      menu.append(new Option('Jump to declaration', ''));
      for (const [number, type, name] of symbols)
        menu.append(new Option(number + ' · ' + type + ' ' + name, number));
      menu.onchange = () => {
        if (menu.value) jump(box.id + '-L' + menu.value);
        menu.value = '';
      };
      tools.prepend(menu);
    }
    const wrap = make('button', 'Wrap lines');
    wrap.type = 'button';
    wrap.setAttribute('aria-pressed', 'false');
    wrap.onclick = () => {
      const on = code.classList.toggle('wrap');
      wrap.setAttribute('aria-pressed', String(on));
      wrap.textContent = on ? 'Unwrap' : 'Wrap lines';
    };
    const copy = make('button', 'Copy file');
    copy.type = 'button';
    copy.setAttribute('aria-live', 'polite');
    copy.onclick = async () => {
      try {
        await navigator.clipboard.writeText(raw);
        copy.textContent = 'Copied';
      } catch {
        const selection = window.getSelection(), range = document.createRange();
        if (commentary && !code.classList.contains('plain'))
          tools.querySelector('button[aria-pressed]').click();
        range.selectNodeContents(code);
        selection.removeAllRanges();
        selection.addRange(range);
        copy.textContent = 'Selected · copy now';
        try { if (document.execCommand('copy')) copy.textContent = 'Copied'; } catch {}
      }
      setTimeout(() => { copy.textContent = 'Copy file'; }, 2200);
    };
    tools.append(wrap, copy);
    box.dataset.ready = 'true';
  }

  function go() {
    const key = location.hash.slice(1);
    const match = key.match(/^(.+)-L(\d+)$/);
    const box = el(match ? match[1] : key);
    if (activeLine) activeLine.classList.remove('selected');
    activeLine = null;
    if (box?.classList.contains('coverage')) box.open = true;
    if (!box || !box.classList.contains('module')) return;
    box.open = true;
    enhance(box);
    if (match) activeLine = el(key);
    if (activeLine) activeLine.classList.add('selected');
    const pre = box.querySelector('pre');
    box.scrollIntoView({block:'start'});
    const note = activeLine?.previousElementSibling;
    const showNote = note?.classList.contains('explanation') && note.offsetHeight;
    const target = showNote ? note : activeLine;
    pre.scrollTop = target
      ? target.getBoundingClientRect().top - pre.getBoundingClientRect().top + pre.scrollTop
        - (showNote ? 10 : pre.clientHeight * .22)
      : 0;
    pre.scrollLeft = 0;
  }
  function jump(id) {
    if (location.hash === '#' + id) go();
    else location.hash = id;
  }
  window.addEventListener('hashchange', go);
  document.addEventListener('toggle', e => {
    if (e.target.open && e.target.classList.contains('module')) enhance(e.target);
  }, true);

  function more() {
    const frag = document.createDocumentFragment();
    const limit = Math.min(shown + 60, results.length);
    for (; shown < limit; shown++) {
      const [id, number, type, name] = results[shown];
      const [n, path] = book[id];
      const link = make('a');
      link.href = '#' + id + (number ? '-L' + number : '');
      link.append(make('strong', name));
      link.append(make('small', 'Ch. ' + String(n).padStart(2,'0') + ' · ' +
        (number ? type + ' · ' + path + ' · line ' + number : 'file')));
      frag.append(link);
    }
    if (shown < results.length) {
      const button = make('button', 'More results ↓');
      button.type = 'button';
      button.onclick = () => { button.remove(); more(); };
      frag.append(button);
    }
    hits.append(frag);
  }
  function find() {
    const terms = query.value.toLowerCase().trim().split(/\s+/).filter(Boolean);
    const category = kind.value;
    const matches = text => terms.every(word => text.includes(word));
    results = [];
    const prefix = [], other = [];
    for (const [id, [n, path, symbols]] of Object.entries(book)) {
      if (scope.value && n !== Number(scope.value)) continue;
      const file = path.toLowerCase();
      if ((!category || category === 'file') && matches(file)) results.push([id, 0, 'file', path]);
      if (category === 'file' || (!terms.length && !category)) continue;
      for (const [number, type, name] of symbols) {
        const proof = /\b(theorem|lemma|example)\b/.test(type);
        if (category === 'def' && proof || category === 'proof' && !proof) continue;
        const label = name.toLowerCase();
        if (!matches(label + ' ' + type + ' ' + file)) continue;
        const target = label === terms[0] ? results : label.startsWith(terms[0]) ? prefix : other;
        target.push([id, number, type, name]);
      }
    }
    results = results.concat(prefix, other);
    count.textContent = results.length
      ? results.length.toLocaleString('en') + (results.length === 1 ? ' result' : ' results')
      : 'No matches. Try a shorter name or choose all chapters.';
    hits.replaceChildren();
    shown = 0;
    more();
    hits.scrollTop = 0;
  }

  function openSearch(n) {
    scope.value = n || '';
    kind.value = '';
    query.value = '';
    find();
    search.showModal();
    query.focus();
  }
  query.oninput = find;
  scope.onchange = kind.onchange = find;
  query.onkeydown = e => {
    if (e.key === 'Enter') {
      e.preventDefault();
      hits.querySelector('a')?.click();
    }
  };
  document.addEventListener('keydown', e => {
    if (e.key === '/' && !e.altKey && !e.metaKey && !e.ctrlKey && !search.open &&
        !e.target.closest('input,textarea,select,[contenteditable]')) {
      e.preventDefault();
      openSearch();
    }
  });
  document.addEventListener('click', e => {
    if (e.metaKey || e.ctrlKey || e.shiftKey || e.altKey) return;
    const a = e.target.closest('a');
    if (a && a.hash && (a.dataset.line || a.closest('#hits') || a.classList.contains('num'))) {
      e.preventDefault();
      if (search.open) search.close();
      jump(a.hash.slice(1) + (a.dataset.line ? '-L' + a.dataset.line : ''));
      return;
    }
    const button = e.target.closest('button[data-action]');
    if (!button) return;
    const action = button.dataset.action;
    if (action === 'find') openSearch(button.dataset.chapter);
    else if (action === 'close') search.close();
    else if (action === 'expand' || action === 'collapse') {
      const section = button.closest('.modules');
      for (const box of section.querySelectorAll('details.module')) {
        box.open = action === 'expand';
        if (box.open) enhance(box);
      }
    }
  });

  const nav = el('contents'), articles = [...document.querySelectorAll('article')];
  let pending = false;
  function track() {
    pending = false;
    let id = 'start';
    for (const chapter of articles) {
      if (chapter.getBoundingClientRect().top > 140) break;
      id = chapter.id;
    }
    const next = nav.querySelector('[href="#' + id + '"]');
    if (marked === next) return;
    if (marked) marked.removeAttribute('aria-current');
    marked = next;
    if (!marked) return;
    marked.setAttribute('aria-current', 'true');
    if (nav.scrollHeight > nav.clientHeight) {
      const top = marked.offsetTop;
      if (top < nav.scrollTop || top + marked.offsetHeight > nav.scrollTop + nav.clientHeight)
        nav.scrollTop = top - nav.clientHeight * .32;
    }
  }
  window.addEventListener('scroll', () => {
    if (!pending) { pending = true; requestAnimationFrame(track); }
  }, {passive:true});
  document.documentElement.classList.add('js');
  go();
  track();
})();
"""
