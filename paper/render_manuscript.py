#!/usr/bin/env python3
"""Deterministically typeset the arithmetic-flag-control manuscript Markdown as LaTeX."""
from pathlib import Path
import re
import sys

AUDIT_BASE = 'https://github.com/kummahiih/python-lattice-filtration-equations/blob/a497aac3b557363cc52b976ebc0c3658be7e4fcc/paper/'
PREAMBLE = r'''\documentclass[11pt,a4paper]{article}
\usepackage[T1]{fontenc}
\usepackage[utf8]{inputenc}
\usepackage{lmodern}
\usepackage[a4paper,margin=25mm,headheight=14pt]{geometry}
\usepackage{amsmath,amssymb,mathtools}
\usepackage{microtype}
\usepackage{booktabs,caption,needspace,fancyhdr}
\usepackage[hidelinks]{hyperref}
\captionsetup{hypcap=false}
\hypersetup{pdftitle={Arithmetic Control of Canonical Filtrations in Lattice Agreement Domains},pdfauthor={Pauli Rikula},pdfsubject={Unsubmitted publication candidate}}
\setlength{\parindent}{0pt}
\setlength{\parskip}{0.35em}
\setlength{\abovedisplayskip}{8pt plus 2pt minus 2pt}
\setlength{\belowdisplayskip}{8pt plus 2pt minus 2pt}
\setlength{\emergencystretch}{2em}
\pagestyle{fancy}
\fancyhf{}
\fancyhead[L]{\small Arithmetic control of canonical filtrations}
\fancyhead[R]{\small Publication candidate}
\fancyfoot[C]{\thepage}
\renewcommand{\headrulewidth}{0.3pt}
\title{Arithmetic Control of Canonical Filtrations\\in Lattice Agreement Domains}
\author{Pauli Rikula\\\small Independent researcher}
\date{13 December 2026\\[3pt]\small Unsubmitted publication candidate -- not a published preprint}
\begin{document}
\maketitle
'''
ESCAPES = {'\\': r'\textbackslash{}', '&': r'\&', '%': r'\%', '#': r'\#', '_': r'\_', '$': r'\$', '{': r'\{', '}': r'\}', '~': r'\textasciitilde{}', '^': r'\textasciicircum{}'}

def escape(text):
    return ''.join(ESCAPES.get(c, c) for c in text)


def math(text):
    text = re.sub(r'_\(([^)]+)\)', r'_{\1}', text)
    text = re.sub(r'_([A-Za-z0-9*]{2,})', r'_{\1}', text)
    text = re.sub(r'([A-Z])\*', r'\1^{*}', text)
    text = re.sub(r'\bdet\b', r'\\det', text)
    text = re.sub(r'\brank\b', r'\\operatorname{rank}', text)
    text = re.sub(r'\bintersect\b', r'\\cap', text)
    return text


def display(text):
    text = text.replace(r'\lt', '<').replace(r'\gt', '>').replace(r'\cr', r'\\')
    return re.sub(r'(?<![A-Za-z\\])l(?![A-Za-z])', r'\\ell', text)


# Explicit typesetting equivalents for the original manuscript's plaintext formulas.
# Substitutions preserve the mathematical content and are only applied outside
# pre-existing math spans, citations, links and code spans.
EXACT = {
    'D(L)=det G': r'D(L)=\det G', 'D=det G': r'D=\det G',
    'A_i=L intersect V_i': r'A_i=L\cap V_i', 's_i=rank A_i': r's_i=\operatorname{rank} A_i',
    'r_i=s_i-s_(i-1)': r'r_i=s_i-s_{i-1}', 'L_i=A_i/A_(i-1)': r'L_i=A_i/A_{i-1}',
    'M_i=M intersect V_i': r'M_i=M\cap V_i', 'q_i=det B_i': r'q_i=\det B_i',
    'M_i/M_(i-1)': r'M_i/M_{i-1}', "[A:A'][B:B']": "[A:A'][B:B']",
    'T=I+J': 'T=I+J', 'e_i-e_(n+1)': r'e_i-e_{n+1}', 'C^TGC=T': 'C^TGC=T',
    'det F=(det H)^2 det G': r'\det F=(\det H)^2\det G', 'F=H^TGH': 'F=H^TGH',
    'tCx': 'tCx', 'tC': 'tC', 'log(1+x)': r'\log(1+x)',
    'S_i(q)>0': 'S_i(q)>0', 'S_i(q)=1': 'S_i(q)=1', 'r_i=1': 'r_i=1',
    'a_i=D_i': 'a_i=D_i', 'a_i=1': 'a_i=1', 'g_i=i': 'g_i=i',
    'v=(s,t)': 'v=(s,t)', 'gcd(s,t)=1': r'\gcd(s,t)=1',
    '-t x+s y=0 modulo m_*': r'-tx+sy\equiv0\pmod{m_*}',
    'a=D_1': 'a=D_1', 'D=D_2': 'D=D_2', 'D=D(L)': 'D=D(L)', 'D/a': 'D/a',
    'a squared less than q squared times D': 'a^2<q^2D',
    'floor(a divided by the square root of D) plus one': r'\lfloor a/\sqrt D\rfloor+1',
    'a_0(1)=1': 'a_0(1)=1', 'a_0(b)=0': 'a_0(b)=0', '[P:R]': '[P:R]',
    'K/(K intersect R)': r'K/(K\cap R)', 'K intersect R': r'K\cap R',
    'R=M direct sum C': r'R=M\oplus C', 'N_K(u)=0': 'N_K(u)=0', 'a_(N-k)(1)=1': r'a_{N-k}(1)=1',
    'diag(1,4)': r'\operatorname{diag}(1,4)', 'd=2f': 'd=2f', 'x_5=0': 'x_5=0',
    'x_1-x_2=0 modulo two': r'x_1-x_2\equiv0\pmod 2', 'x_4=0 modulo two': r'x_4\equiv0\pmod 2',
    '16 + 64 = 80': '16+64=80', '225/16': '225/16', '16/225': '16/225', '8/15': '8/15',
    '(5/4)H': '(5/4)H', 'A2/A3/A4': 'A_2/A_3/A_4', 'n!': 'n!', 'G inverse': 'G^{-1}',
    'B=P/A': 'B=P/A', 'q_i squared times D_i': 'q_i^2D_i', 'h squared': 'h^2',
    'c=t_b squared times (1-epsilon) squared': r'c=t_b^2(1-\epsilon)^2',
    'g_i squared times a_i': 'g_i^2a_i', 'v to v wedge w': r'v\mapsto v\wedge w',
    'D(U)/D(L)': 'D(U)/D(L)', 'D(L)/D(U)': 'D(L)/D(U)',
    'Q_k(w)^n': 'Q_k(w)^n', 'D^k': 'D^k', 'N_K(m_*)': 'N_K(m_*)',
    'm=m_*': 'm=m_*', 'n/2': 'n/2', '(n/2)': '(n/2)', 'r_i=1': 'r_i=1',
}
TOKEN = r"(?:[A-Za-z](?:_(?:\([A-Za-z0-9*+\-]+\)|[A-Za-z0-9*]+))?(?:\^[A-Za-z0-9])?(?:['*])?(?:\([A-Za-z0-9_*,+\-]+\))?)"
COMPACT = re.compile(r"(?<![\w'’])" + TOKEN + r"(?:[=+/\-](?:" + TOKEN + r"|\d+))+(?![\w'’])")
INDEXED = re.compile(r"(?<![\w'’])(?:[A-Za-z]_(?:\([A-Za-z0-9*+\-]+\)|[A-Za-z0-9*]+)(?:\^[A-Za-z0-9])?(?:\([A-Za-z0-9_*,+\-]+\))?|[A-Za-z]\^[A-Za-z0-9]|[A-Z][*']|[A-Z]\([A-Za-z0-9_*,+\-]+\))(?![\w'’])")


def inline(text, use_math=True):
    slots = []
    def keep(value):
        slots.append(value)
        return '\x01' + str(len(slots)-1) + '\x02'
    def im(value):
        return keep(r'\(' + value + r'\)')
    text = re.sub(r'\$([^$\n]+)\$', lambda m: im(display(m[1]).replace(r'\mathrm{diag}', r'\operatorname{diag}')), text)
    text = re.sub(r'`([^`\n]+)`', lambda m: keep(r'\nolinkurl{' + m[1] + '}'), text)
    def link(m):
        label, url = m[1], m[2]
        if label == 'DOI' and url.startswith('https://doi.org/'):
            label = 'doi:' + url.removeprefix('https://doi.org/')
        elif label.lower() == 'preprint' and url.startswith('https://arxiv.org/abs/'):
            label = 'arXiv:' + url.removeprefix('https://arxiv.org/abs/')
        result = r'\href{' + (url if url.startswith('http') else AUDIT_BASE+url) + '}{' + escape(label) + '}'
        if label == 'verification companion':
            result += r'\footnote{\url{' + url + '}}'
        return keep(result)
    text = re.sub(r'\[([^\]\n]+)\]\(([^)\n]+)\)', link, text)
    text = re.sub(r'\*\*([^*\n]+)\*\*', lambda m: keep(r'\textbf{' + escape(m[1]) + '}'), text)
    text = re.sub(r'^\*Proof\.\*', lambda m: keep(r'\textit{Proof.}'), text)
    text = re.sub(r'\[\d[^\]\n]*\]', lambda m: keep(escape(m[0])), text)
    if use_math:
        for original, equivalent in sorted(EXACT.items(), key=lambda item: -len(item[0])):
            text = re.sub(r"(?<![\w'])" + re.escape(original) + r"(?![\w'])", lambda m: im(equivalent), text)
        text = re.sub(r'\bepsilon\b', lambda m: im(r'\epsilon'), text)
        text = re.sub(r'(?<![\w])([A-Za-z]_\([A-Za-z0-9+\-]+\))(?![\w])', lambda m: im(math(m[0])), text)
        text = COMPACT.sub(lambda m: im(math(m[0])), text)
        text = INDEXED.sub(lambda m: im(math(m[0])), text)
        text = re.sub(r"(?<![\w'’])([B-Zb-z])(?!(?:[\w'’]))", lambda m: im(r'\ell' if m[1]=='l' else m[1]), text)
        text = re.sub(r'\b(Let|let|Fix|fix|subgroup|group|of|in|onto|with|from|into|and|to|is) A\b', lambda m: m[1]+' '+im('A'), text)
        text = re.sub(r'\b(put|Put|with|where) a\b(?=\s+(?:equal|squared|and|as|be|is))', lambda m: m[1]+' '+im('a'), text)
    else:
        text = re.sub(r'\*([^*\n]+)\*', lambda m: keep(r'\textit{'+escape(m[1])+'}'), text)
    text = text.replace('□', keep(r'\hfill\(\square\)')) if '□' in text else text
    return re.sub(r'\x01(\d+)\x02', lambda m: slots[int(m[1])], escape(text))

TAGS = [(r'(q_i^2D_i)^{r_{i+1}}',1),('W(q)=',2),(r'g_{i+1}=\min',3),(r'm_*=\prod',4),('N(m_*)=',5),(r'|w_j|\le R_j',6),('N_K(m_*)m_*',7),(r'\sum_{u\mid m}',8)]


def render(md):
    body=md[md.index('## Abstract'):].strip()
    blocks = re.split(r'\n[ \t]*\n', body)
    out=[PREAMBLE]
    refs=False
    tags=set()
    table_count=0
    math_count=0
    for b in blocks:
        b=b.strip()
        if not b: continue
        if b=='## Abstract':
            out.append(r'\begin{abstract}')
        elif b.startswith('**Keywords:**'):
            out.extend([r'\end{abstract}',r'\noindent '+inline(b,False)+r'\par'])
        elif b=='## References':
            refs=True
            out.append(r'\begin{thebibliography}{11}')
        elif refs:
            m=re.fullmatch(r'\[(\d+)\] ([\s\S]*)',b)
            if not m: raise ValueError(f'Bad reference: {b}')
            out.append(r'\bibitem{ref'+m[1]+'} '+inline(m[2],False))
        elif (h:=re.fullmatch(r'(##|###) \d+(?:\.\d+)?\. (.+)', b)):
            out.append(r'\Needspace{7\baselineskip}')
            out.append(('\\section' if h[1]=='##' else '\\subsection')+'{'+inline(h[2],False)+'}')
        elif b.startswith('```math\n'):
            if not b.endswith('\n```'): raise ValueError(f'Bad display: {b}')
            content=display(b[8:-4].strip())
            tag=next((number for prefix,number in TAGS if b[8:].startswith(prefix) and number not in tags),None)
            if tag: tags.add(tag)
            out.append('\\begin{equation*}\n'+content+(r'\tag{'+str(tag)+'}' if tag else '')+'\n\\end{equation*}')
            math_count+=1
        elif b.startswith('|'):
            table_count+=1
            rows=[[v.strip() for v in row.split('|')[1:-1]] for row in b.splitlines()]
            rows=[row for row in rows if not all(re.fullmatch(r':?-+:?',v) for v in row)]
            caption=(r'Semistable sublattices of the lattice with Gram matrix $\operatorname{diag}(1,1,2)$.' if table_count==1 else 'Full HNF enumeration in the kernel and ambient lattice.')
            headers=[]
            for i,h in enumerate(rows[0]):
                if table_count==2 and i>0:
                    left,right=h.rsplit(' ',1)
                    headers.append(r'\shortstack{'+escape(left)+r'\\'+escape(right)+'}')
                else: headers.append(escape(h))
            out.extend([r'\Needspace{10\baselineskip}',r'\begin{center}',r'\captionof{table}{'+caption+'}',r'\small',r'\begin{tabular}{'+'r'*len(headers)+'}',r'\toprule',' & '.join(headers)+r' \\',r'\midrule'])
            out.extend(' & '.join(map(escape,row))+r' \\' for row in rows[1:])
            out.extend([r'\bottomrule',r'\end{tabular}',r'\end{center}'])
        else:
            if b.startswith('**Theorem 4.2 '): out.append(r'\Needspace{18\baselineskip}')
            elif re.match(r'^\*\*(Lemma|Theorem|Corollary|Proposition) ',b): out.append(r'\Needspace{6\baselineskip}')
            out.append(inline(b))
    out.extend([r'\end{thebibliography}',r'\end{document}'])
    result='\n\n'.join(out)+'\n'
    if '```' in result or '## ' in result or '\x01' in result: raise ValueError('Unconverted markup')
    if table_count!=2 or len(tags)!=8 or math_count!=md.count('```math'): raise ValueError(f'Structure mismatch: tables={table_count}, tags={tags}, math={math_count}')
    return result

if __name__=='__main__':
    src,dest=map(Path,sys.argv[1:3])
    dest.write_text(render(src.read_text(encoding='utf-8')),encoding='utf-8')
