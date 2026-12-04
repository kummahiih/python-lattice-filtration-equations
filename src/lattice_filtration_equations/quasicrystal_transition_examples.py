"""Executable transition controls and deterministic SVG (display floats only)."""
import argparse
from fractions import Fraction as F
from pathlib import Path
from math import sqrt
from sympy import Matrix
from .quasicrystal import quasicrystal, _oct_coords
from .dual_examples import rational_filtration
from .quasicrystal_transitions import paired_parent_filtration, ScaledWindow, RationalParentDeformation


def render_svg():
    Q = quasicrystal("octagonal")
    panels = [(F(0),F(1)),(F(1,2),F(1)),(F(3,4),F(1)),(F(3,4),F(1,2))]
    out = ['<svg xmlns="http://www.w3.org/2000/svg" width="1000" height="340" viewBox="0 0 1000 340">',
           '<title>Independent parent and acceptance-window transitions</title>',
           '<desc>First three panels retain exactly the same projected points while the parent metric changes; fourth shrinks the window. Coefficient radius 3.</desc>',
           '<rect width="1000" height="340" fill="#f3f6fa"/>',
           '<g font-family="Arial, Helvetica, sans-serif" fill="#193049">',
           '<text x="15" y="26" font-size="21" font-weight="bold">Parent filtration and window are independent</text>',
           '<text x="15" y="48" font-size="13">Octagonal cut and project · fixed physical projection · coefficient box radius 3</text>']
    for i,(t,s) in enumerate(panels):
        x = i*250+5
        result = paired_parent_filtration((t,t))
        indices = tuple(ScaledWindow(Q,s).indices(3))
        ranks = " → ".join(map(str,result.vertices))
        out += [f'<rect x="{x}" y="62" width="240" height="265" rx="8" fill="white" stroke="#dbe3eb"/>',
                f'<text x="{x+10}" y="83" font-size="14">t = {t}, window scale = {s}</text>',
                f'<text x="{x+10}" y="101" font-size="13">Ranks: {ranks}</text>']
        for n in indices:
            X,Y = _oct_coords(n)
            a,b = ((v[0]+v[1]*sqrt(2))/2 for v in (X,Y))
            px,py = x+120+14*a,207-14*b
            out.append(f'<circle cx="{px:.2f}" cy="{py:.2f}" r="2" fill="#087f8c"/>')
        out.append(f'<text x="{x+10}" y="316" font-size="12">{len(indices)} accepted points</text>')
    return "\n".join(out+['</g>','</svg>'])+"\n"



def render_deformation_svg():
    Q = quasicrystal("octagonal")
    panels = [(Matrix.eye(4),"Undeformed parent"),
              (Matrix.diag(F(1,2),F(1,2),2,2),"Determinant-one deformation")]
    out = ['<svg xmlns="http://www.w3.org/2000/svg" width="640" height="340" viewBox="0 0 640 340">',
           '<title>Actual rational parent deformation at fixed density</title>',
           '<desc>Finite coefficient boxes in the original and deformed bases with a fixed internal window and unchanged infinite density.</desc>',
           '<rect width="640" height="340" fill="#f3f6fa"/>',
           '<g font-family="Arial, Helvetica, sans-serif" fill="#193049">',
           '<text x="15" y="26" font-size="21" font-weight="bold">Same density, different projected pattern</text>',
           '<text x="15" y="48" font-size="13">Fixed window · determinant one · coefficient radius 3 · common display scale</text>']
    for i,(A,title) in enumerate(panels):
        x = i*320+5
        D = RationalParentDeformation(Q,A.tolist())
        indices = tuple(D.indices(3))
        g = tuple(tuple(F(int(v.p),int(v.q)) for v in row) for row in D.parent_gram().tolist())
        ranks = "Ranks: " + " → ".join(str(stage.rank) for stage in rational_filtration(g))
        out += [f'<rect x="{x}" y="62" width="310" height="265" rx="8" fill="white" stroke="#dbe3eb"/>',
                f'<text x="{x+10}" y="83" font-size="15">{title}</text>',
                f'<text x="{x+10}" y="101" font-size="13">{ranks} · relative density {D.relative_density()}</text>']
        for n in indices:
            X,Y = _oct_coords(D.lifted_index(n))
            a,b = ((v[0]+v[1]*sqrt(2))/(2*D._denominator) for v in (X,Y))
            px,py = x+155+9*a,207-9*b
            out.append(f'<circle cx="{px:.2f}" cy="{py:.2f}" r="2" fill="#087f8c"/>')
        out.append(f'<text x="{x+10}" y="316" font-size="12">{len(indices)} accepted points (finite box)</text>')
    return "\n".join(out+['</g>','</svg>'])+"\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--svg",type=Path)
    parser.add_argument("--deformed-svg",type=Path)
    args = parser.parse_args()
    Q = quasicrystal("octagonal")
    for t in (F(0),F(1,2),F(3,5),F(3,4)):
        f = paired_parent_filtration((t,t))
        print(t,f.vertices,f.rank_minima)
    for s in (F(1,2),F(1),F(2)):
        print("window",s,"points",len(tuple(ScaledWindow(Q,s).indices(3))))
    D = RationalParentDeformation(Q,Matrix.diag(F(1,2),F(1,2),2,2).tolist())
    print("determinant-one deformation:",D.parent_gram().det(),
          "density ratio:",D.relative_density(),"selected point:",D.projection((1,0,0,0)))
    if args.deformed_svg is not None:
        args.deformed_svg.write_text(render_deformation_svg(),encoding="utf-8")
    if args.svg is not None:
        args.svg.write_text(render_svg(),encoding="utf-8")


if __name__ == "__main__":
    main()
