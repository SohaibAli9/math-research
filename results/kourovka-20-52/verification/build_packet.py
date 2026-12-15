#!/usr/bin/env python3
"""Optional typeset reading copy. Requires Pandoc and typst 0.14.6 (Python)."""
import os
from pathlib import Path
import re
import subprocess

os.environ.setdefault("RAYON_NUM_THREADS", "1")
import typst

base = Path(__file__).resolve().parents[1]
parts = [
    ('PROOF', '20.52. The least missing multiplier'),
    ('CLASS_THEOREM', '20.51. Every odd class number above three'),
    ('PRIMES', 'Prime targets through 100 billion'),
    ('FIELD', 'The middle range by a seven-dimensional form'),
    ('SWEEP', 'The final finite interval'),
    ('SKEW', 'Alternating forms and two shorter bounds'),
    ('CHAIN', 'Two independent integers in base nine'),
    ('BANDS', 'Coefficient sieves and signed matrices'),
    ('LARGE', 'Two large-target theorems'),
    ('SUPER', 'Cyclic normal subgroups suffice for every odd class count'),
    ('POWERS', 'The complete power-of-two classification'),
    ('LOW', 'The sole exception below 1,654,784'),
    ('SOLVABILITY', 'An alternative to the odd-order theorem'),
    ('P_GROUPS', 'A sharp bound in nilpotency class two'),
    ('CLASS_COUNTS', 'Groups using only 3 and 7'),
    ('FINITE', 'An additional prime-pair theorem'),
]

front = r'''
#set document(title: "Class counts and conjugate deficiency in odd-order groups")
#let ink = rgb("#172c40")
#let teal = rgb("#16675f")
#let pale = rgb("#edf5f4")
#let rule = rgb("#aec6c6")
#let label(body) = text(font:"DejaVu Sans",size:8pt,weight:"bold",tracking:0.6pt,fill:teal,body)
#set text(size:10.8pt, fill:ink, lang:"en")
#set par(justify:true,leading:0.64em,spacing:0.82em)
#set page(paper:"a4",margin:(x:22mm,y:21mm),
  header: context if counter(page).get().first() > 1 {
    set text(size:8pt, fill:teal)
    [KOUROVKA NOTEBOOK #h(4pt) / #h(4pt) 20.51 AND 20.52 #h(1fr) RESEARCH DRAFT]
    v(-5pt)
    line(length:100%,stroke:0.45pt+rule)
  },
  footer: context {
    set text(size:9pt, fill:teal)
    [Odd-order groups #h(1fr) #counter(page).display("1")]
  })
#show heading.where(level:1): set text(size:18.3pt,weight:"bold", fill:ink)
#show heading.where(level:2): set text(size:14pt,weight:"bold", fill:teal)
#show heading.where(level:3): set text(size:11.5pt,weight:"bold", fill:ink)
#show link: set text(fill:teal)
#show raw: set text(size:8.2pt)
#show raw.where(block:true): set text(size:7pt)
#show math.equation.where(block:true): set text(size:10pt)
#show figure: set text(size:9.6pt)
#set table(stroke:(x,y)=>(bottom:0.4pt+rule),fill:(x,y)=>if y==0 {pale})
#v(2mm)
#label[KOUROVKA NOTEBOOK     /     PROBLEMS 20.51 AND 20.52]
#v(3mm)
#text(size:29pt,weight:"bold")[Class counts and conjugate\
deficiency in odd-order groups]
#v(2mm)
#line(length:100%,stroke:1.3pt+teal)
#v(2mm)
#text(size:12.5pt)[D. MacHale’s two realization questions]
#v(3mm)
#text(size:11.6pt)[
Write $k(G)$ for the number of conjugacy classes of a finite group $G$.
For odd order, Burnside’s congruence gives $16 divides lr(|G|)-k(G)$.
Which positive multiples occur, and which odd values of $k(G)$ occur
for nonabelian groups?
]
#v(3mm)
#block(fill:pale, inset:13pt, width:100%)[
  #label[20.52     /     NEGATIVE ANSWER]
  #v(3pt)
  No odd-order group has $lr(|G|)-k(G)=2^18$. This excludes the least
  missing multiplier, $m=16 thin 384$, the sole exception below
  $1 thin 654 thin 784$. Every other power of two occurs as a multiplier,
  and every multiple of 16 at least $9^120$ occurs as a deficiency.
  #v(7pt)
  #label[20.51     /     AFFIRMATIVE ANSWER]
  #v(3pt)
  Every odd $t>3$ occurs as the class number of a nonabelian group of odd
  order. The group may be supersolvable and metabelian, of order $O(t log t)$.
]
#v(2mm)
#label[CONTENTS]
#v(1mm)
#set par(spacing:5pt)
#set text(size:10.7pt)
'''
front += "\n".join(
    '#block(width:100%%)[#link(<part%d>)[%02d #h(9pt) %s] #h(1fr) #context counter(page).at(<part%d>).first()]#v(4pt)'
    % (i, i, title, i) for i, (_, title) in enumerate(parts, 1)
)
front += r'''
#set text(size:10.8pt)
#set par(spacing:0.82em)
#v(1fr)
#line(length:100%,stroke:0.45pt+rule)
#text(size:9pt)[
Research draft, 15 December 2026. The attached source package
contains the code, verification receipts and audit notes. The finite
calculations are computer-assisted. No Lean formalization or independent
referee review is claimed. Equation numbers are local to each part.
]
'''


def convert(stem):
    src = (base / (stem+'.md')).read_text()
    src = re.sub(r'\\tag\{(\d+)\}', r'\\qquad\\text{(\1)}', src)
    src = re.sub(r'\[([^\]]+)\]\((?!https?://)([^)]+)\)', r'\1', src)
    src = src.replace(r'\begin{smallmatrix}',r'\begin{matrix}').replace(r'\end{smallmatrix}',r'\end{matrix}')
    src = src.replace(r'\mathrm{prime}', r'\text{prime}')
    src = src.replace(r'\substack{u,v\in H\\uv=vu}', r'u,v\in H,\ uv=vu')
    src = src.replace(r'\mathbf1_', r'\mathbf{1}_')
    # The full reproduction commands live in the source package.
    if stem == 'SUPER':
        src = src.split('For explicit examples')[0].rstrip() + '\n'
    if stem == 'FIELD':
        src = src.split('## 7. Reproduction')[0] + """## Verification

The source package gives reproduction commands and a program for individual
witnesses. The rectangle checks cover 3,889,200,695 entries including
overlaps. The interval calculation verifies all eight odd residues from
$10^{11}$ to $45\\cdot10^{15}$. See AUDIT.md for separate rank and
orbit controls.
"""
    if stem == 'SWEEP':
        src = src.split('Run the following from the verification directory')[0] + """The complete checks used 72,416 centers at length six and 76,167
at length seven. The source package includes the verification program,
the 738 words and a separate witness search by trial division.
"""
    if stem == 'FINITE':
        src = src.split('## Reproduction and receipt')[0] + '## Scope of the arithmetic obstacle\n\n' + src.split('## Scope of the arithmetic obstacle')[-1].strip() + '''\n
## Verification receipt

The complete log and reproduction commands are supplied with FINITE.md.
The exact run tested 3,333,333,333 targets. After processing the primes
through 1109, it finished the last 19,998 targets by trial division.
All were covered. Independent trial division gives the limiting example
$t=7\\,784\\,282\\,725$ with $p=3433$, $q=26\\,723\\,430\\,809\\,437$.
'''
    if stem == 'PRIMES':
        src = src.split('To reproduce, set')[0] + 'Commands and logs are supplied with PRIMES.md.'
    if stem == 'POWERS':
        src = src.split('## Replay')[0] + '## Certificate search\n\n' + src.split('## How the witnesses were found')[-1].strip()
    out = subprocess.run(['pandoc','-f','markdown','-t','typst','--wrap=none'],
                         input=src, text=True, capture_output=True, check=True)
    if out.stderr:
        raise RuntimeError(out.stderr)
    doc = re.sub(r'^<[^>\n]+>$', '', out.stdout, flags=re.M)
    doc = doc.replace(" sect ", " inter ").replace("angle.l", "chevron.l").replace("angle.r", "chevron.r")
    return doc.replace("times.circle", "times.o").replace("inset: 6pt", "inset: (x:6pt,y:3.5pt)")


def main():
    source = front
    for i, (name, title) in enumerate(parts, 1):
        source += f'\n#pagebreak()\n#label[PART {i:02}     /     {name}.md] <part{i}>\n\n'
        if name in ('CLASS_THEOREM', 'SWEEP'):
            source += '#set text(size:10pt)\n#set par(leading:0.51em,spacing:0.65em)\n'
        else:
            source += '#set text(size:10.8pt)\n#set par(leading:0.64em,spacing:0.82em)\n'
        source += convert(name)
    data, warnings = typst.compile_with_warnings(source.encode(), root=str(base))
    if warnings:
        raise RuntimeError([str(w) for w in warnings])
    # Omit the optional default-false Suspects key. Poppler 25.03 complains
    # about the boolean. Keep all byte offsets, including xref, unchanged.
    optional = b"/Suspects false"
    if data.count(optional) == 1:
        data = data.replace(optional, b" "*len(optional))
    (base / 'Kourovka.pdf').write_bytes(data)
    print("PASS typeset reading copy")


if __name__ == '__main__':
    main()
