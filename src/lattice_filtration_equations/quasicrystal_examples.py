"""Reproducible quasicrystal picture and parent-filtration experiment."""
import argparse
from math import floor, sqrt, sin, pi
from pathlib import Path
from .quasicrystal import quasicrystal, _oct_coords, _pent_coords


def _pixel(model,n):
    if model.kind=="octagonal":
        X,Y=_oct_coords(n)
        x,y=((v[0]+v[1]*sqrt(2))/2 for v in (X,Y))
        cx=278
    else:
        X,Y=_pent_coords(n)
        x=(X[0]+X[1]*sqrt(5))/4
        y=(Y[0]+Y[1]*sqrt(5))*sin(pi/5)/2
        cx=822
    return floor(cx+19*x+0.5),floor(313-19*y+0.5)


def render_svg(radius=5):
    out=[
        '<svg xmlns="http://www.w3.org/2000/svg" width="1100" height="590" viewBox="0 0 1100 590">',
        '<title>Quasicrystals from rank-four cut-and-project lattices</title>',
        '<desc>Finite octagonal and pentagonal model sets with rotation-symmetric coefficient boxes. Pale segments are selected parent-neighbor guides, not chemical bonds.</desc>',
        '<rect width="1100" height="590" fill="#f3f6fa"/>',
        '<g font-family="Arial, Helvetica, sans-serif">',
        '<text x="20" y="37" font-size="26" font-weight="700" fill="#193049">Quasicrystals from higher-dimensional lattices</text>',
        '<text x="20" y="63" font-size="15" fill="#466078">An internal-space window selects points before projection into the physical plane.</text>',
    ]
    for j,(kind,title,subtitle,color) in enumerate((
            ("octagonal","Eightfold · Ammann–Beenker model","Z⁴ parent · octagonal window","#087f8c"),
            ("pentagonal","Fivefold · circular-window model","A₄ parent · circular window","#6950a1"))):
        model=quasicrystal(kind)
        indices=tuple(model.indices(radius))
        screen={n:_pixel(model,n) for n in indices}
        x=14+544*j
        out.extend([
            f'<rect x="{x}" y="82" width="528" height="492" rx="14" fill="white" stroke="#dbe3eb"/>',
            f'<text x="{x+16}" y="113" font-size="20" font-weight="700" fill="#193049">{title}</text>',
            f'<text x="{x+16}" y="136" font-size="14" fill="#466078">{subtitle}</text>',
            f'<g transform="translate({278+544*j} 313) scale({0.78 if j==0 else 0.72}) translate({-278-544*j} -313)">',
            '<g stroke="#c1d0dd" stroke-width="1" fill="none">',
        ])
        if j==0:
            steps=tuple(tuple(int(i==k) for i in range(4)) for k in range(4))
        else:
            steps=tuple(tuple(int(i==k)-int(i==(k+1)%5) for i in range(5)) for k in range(5))
        edges=[]
        for n in indices:
            for v in steps:
                m=tuple(a+b for a,b in zip(n,v))
                if m in screen:
                    edges.append((*min(screen[n],screen[m]),*max(screen[n],screen[m])))
        out.extend(f'<line x1="{a}" y1="{b}" x2="{c}" y2="{d}"/>' for a,b,c,d in sorted(edges))
        out.append('</g>')
        out.extend(f'<circle cx="{a}" cy="{b}" r="2.5" fill="{color}"/>' for a,b in sorted(screen.values()))
        out.append('</g>')
        out.append(f'<text x="{x+16}" y="554" font-size="14" fill="#466078">{len(indices)} points · parent canonical ranks 0 → 4</text>')
    out.extend(['</g>','</svg>'])
    return "\n".join(out)+"\n"


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--svg",type=Path)
    args=parser.parse_args()
    for kind in ("octagonal","pentagonal"):
        Q=quasicrystal(kind)
        print(kind, "points:",len(tuple(Q.indices(5))),
              "parent:",Q.canonical_parent_ranks(),
              "weighted parent:",Q.canonical_parent_ranks(1,16))
    if args.svg is not None:
        args.svg.write_text(render_svg(),encoding="utf-8")


if __name__=="__main__":
    main()
