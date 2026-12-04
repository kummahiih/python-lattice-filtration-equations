"""Illustrated crystal motifs; exact category operations, standard-library SVG."""
import argparse
from math import floor
from pathlib import Path
from sympy import pi, Rational, sqrt
from .geometry import geometric_from_operator, generator_labels, d, l
from .crystal import p


def examples():
    _, _, C3 = geometric_from_operator(3)
    a = C3((0,0,0))
    h = Rational(1,2)
    cscl = p(l(a,"Cs")+d(l(a,"Cl"),(h,h,h)),
             ((1,0,0),(0,1,0),(0,0,1)))
    _, _, C2 = geometric_from_operator(2)
    b = C2((0,0))
    # Unit nearest-neighbor separation, two sites in a triangular cell.
    graphene = p(l(b,"C")+d(l(b,"C"),(0,1)),
                 ((sqrt(3),0),(sqrt(3)/2,Rational(3,2))))
    return cscl, graphene


def _screen(site, panel):
    if panel == 0:
        x,y,z = map(float, site.coordinates)
        return floor(130+155*x+105*y+0.5),floor(340-45*x+35*y-135*z+0.5)
    x,y = map(float, site.coordinates)
    return floor(598+49*x+0.5),floor(370-49*y+0.5)


def render_svg():
    cscl, graphene = examples()
    patches = (cscl.patch_ranges(range(2),range(2),range(2)),
               graphene.patch_ranges(range(3),range(3)))
    out = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1080" height="490" viewBox="0 0 1080 490">',
        '<title>Crystal motifs built with labeled category terms</title>',
        '<desc>One closed conventional cell of caesium chloride and a finite honeycomb carbon sheet. The dots are exact motif translations projected onto the page.</desc>',
        '<rect width="1080" height="490" fill="#f3f6fa"/>',
        '<g font-family="Arial, Helvetica, sans-serif">',
        '<text x="24" y="37" font-size="26" font-weight="700" fill="#193049">Crystals from labeled periodic category terms</text>',
        '<text x="24" y="64" font-size="15" fill="#466078">Translate a motif along independent period vectors. No chemical bonds are inferred.</text>',
        '<rect x="24" y="86" width="506" height="380" rx="14" fill="white" stroke="#dbe3eb"/>',
        '<rect x="550" y="86" width="506" height="380" rx="14" fill="white" stroke="#dbe3eb"/>',
        '<text x="44" y="118" font-size="20" font-weight="700" fill="#193049">Caesium chloride · cubic motif</text>',
        '<text x="570" y="118" font-size="20" font-weight="700" fill="#193049">Graphene · honeycomb motif</text>',
        '<text x="44" y="142" font-size="14" fill="#466078">Two species · one closed cell · oblique projection</text>',
        '<text x="570" y="142" font-size="14" fill="#466078">Two carbon sites · 9 cells · planar view</text>',
    ]
    colors = {"Cs":"#6950a1", "Cl":"#087f8c", "C":"#254b66"}
    for panel, patch in enumerate(patches):
        sites = generator_labels(patch)
        if panel == 0:
            # Closed conventional cell: eight corners and the body center.
            sites = tuple(site for site in sites
                          if all(0 <= v <= 1 for v in site.coordinates))
        guides = []
        for j,a in enumerate(sites):
            for b in sites[j+1:]:
                # Cs corner-cell edges or carbon nearest-neighbor guides.
                if panel == 0 and (a.label != "Cs" or b.label != "Cs"):
                    continue
                if sum((x-y)**2 for x,y in zip(a.coordinates,b.coordinates)).simplify() == 1:
                    sa, sb = _screen(a,panel), _screen(b,panel)
                    guides.append((*min(sa,sb),*max(sa,sb)))
        out.extend(f'<line x1="{a}" y1="{b}" x2="{c}" y2="{d}" stroke="#c1d0dd" stroke-width="2"/>' for a,b,c,d in sorted(guides))
        rows = sorted((*_screen(site,panel),site.label) for site in sites)
        for x,y,label in rows:
            out.append(f'<circle cx="{x}" cy="{y}" r="8" fill="{colors[label]}" stroke="white" stroke-width="1.5"/>')
    out.extend([
        '<circle cx="49" cy="438" r="6" fill="#6950a1"/><text x="61" y="443" font-size="14" fill="#466078">Cs</text>',
        '<circle cx="114" cy="438" r="6" fill="#087f8c"/><text x="126" y="443" font-size="14" fill="#466078">Cl</text>',
        '<text x="200" y="443" font-size="14" fill="#466078">9 sites · cell guides</text>',
        '<circle cx="575" cy="438" r="6" fill="#254b66"/><text x="587" y="443" font-size="14" fill="#466078">C · 18 sites · pale lines are distance guides</text>',
        '</g>','</svg>',
    ])
    return "\n".join(out)+"\n"


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--svg",type=Path)
    args=parser.parse_args()
    for name,X in zip(("CsCl","graphene"),examples()):
        print(name, "rank:", X.rank, "dimension:", X.dimension,
              "sites in radius-one patch:",len(generator_labels(X.patch(1))))
    if args.svg is not None:
        args.svg.write_text(render_svg(),encoding="utf-8")


if __name__ == "__main__":
    main()
