"""CXX: exact cut-and-project quasicrystal moire using geometric terms."""
import argparse
from functools import lru_cache
from math import floor
from pathlib import Path

from sympy import Rational, atan2, expand

from .geometry import Site, geometric_from_operator, generator_labels, t
from .quasicrystal import quasicrystal


def _label(n):
    return ",".join(map(str, n))


def _coordinates(term):
    return {site.label: tuple(expand(x) for x in site.coordinates)
            for site in generator_labels(term)}


@lru_cache(maxsize=2)
def moire_terms(radius=4):
    """Two finite exact octagonal terms; labels retain parent indices."""
    if type(radius) is not int or not 1 <= radius <= 5:
        raise ValueError("Expected a coefficient radius from one to five")
    q = quasicrystal("octagonal")
    indices = tuple(q.indices(radius))
    _, _, C = geometric_from_operator(2)
    original = C(*(Site(_label(n), q.projection(n)) for n in indices))
    angle = atan2(Rational(7, 25), Rational(24, 25))
    rotated = t(original, angle)
    a, b = _coordinates(original), _coordinates(rotated)
    if a.keys() != b.keys() or len(a) != len(indices):
        raise ArithmeticError("Geometric turn lost parent labels")
    # Check actual coordinates, not only norms or an apparent symmetry.
    for key, (x, y) in a.items():
        expected = (expand((24*x-7*y)/25), expand((7*x+24*y)/25))
        if b[key] != expected:
            raise ArithmeticError("Unexpected rational rotation")
    return indices, original, rotated


def overlay_data(radius=4):
    indices, original, rotated = moire_terms(radius)
    a, b = _coordinates(original), _coordinates(rotated)
    shared = set(a.values()) & set(b.values())
    available = set(indices)
    edges = []
    for n in indices:
        for i in range(4):
            m = tuple(x+int(j == i) for j,x in enumerate(n))
            if m in available:
                edges.append((n,m))
    return indices, a, b, tuple(edges), shared


def render_svg(radius=4):
    indices, a, b, edges, shared = overlay_data(radius)
    # Convert only the final drawing to screen coordinates. Exact overlaps
    # were identified above; near-site marks below are visual pixel distances.
    def pixel(v):
        x,y = map(float, v)
        return floor(450+32*x+0.5), floor(454-32*y+0.5)

    screens = [{n:pixel(layer[_label(n)]) for n in indices} for layer in (a,b)]
    def guides(screen):
        return " ".join(f"M{screen[n][0]} {screen[n][1]}L{screen[m][0]} {screen[m][1]}"
                        for n,m in edges)

    def sites(screen):
        return " ".join(f"M{x} {y}h0" for x,y in screen.values())

    # A small visual proximity threshold of 5 pixels, not an arithmetic test.
    pa,pb = screens
    near = sorted({((x+u)//2, (y+v)//2) for x,y in pa.values() for u,v in pb.values()
                   if 0 < (x-u)**2+(y-v)**2 <= 25})
    exact = sorted(pixel(p) for p in shared)
    near_path = " ".join(f"M{x} {y}h0" for x,y in near)
    exact_path = " ".join(f"M{x} {y}h0" for x,y in exact)
    return f'''<svg xmlns="http://www.w3.org/2000/svg" width="900" height="940" viewBox="0 0 900 940">
<title>Eightfold quasicrystal moire from exact geometric API terms</title>
<desc>Two finite octagonal cut-and-project point patches, one rotated by atan2(7,24). Pale gold marks indicate nearby displayed sites, dark gold marks exact shared sites. Lines are parent-neighbor guides, not tiles.</desc>
<defs><clipPath id="window"><rect x="34" y="92" width="832" height="724" rx="8"/></clipPath></defs>
<rect width="900" height="940" fill="#f7f5ef"/>
<g font-family="DejaVu Sans, sans-serif" fill="#192b3d">
<text x="34" y="43" font-size="29" font-weight="bold">Quasicrystal moiré</text>
<text x="34" y="70" font-size="16">Octagonal cut-and-project model · exact turn ≈ 16.26°</text>
</g>
<rect x="34" y="92" width="832" height="724" rx="8" fill="#fffdf8" stroke="#d3d5d4"/>
<g clip-path="url(#window)" fill="none" stroke-linecap="round" stroke-linejoin="round">
<path d="{near_path}" stroke="#e9b94e" stroke-width="14" opacity=".36"/>
<path d="{guides(pa)}" stroke="#226487" stroke-width="1.25" opacity=".70"/>
<path d="{guides(pb)}" stroke="#ba4e37" stroke-width="1.25" opacity=".70"/>
<path d="{sites(pa)}" stroke="#226487" stroke-width="3.6"/>
<path d="{sites(pb)}" stroke="#ba4e37" stroke-width="3.6"/>
<path d="{exact_path}" stroke="#4c3514" stroke-width="10"/>
<path d="{exact_path}" stroke="#ffc34c" stroke-width="7"/>
</g>
<g font-family="DejaVu Sans, sans-serif" font-size="15" fill="#192b3d">
<path d="M35 849H65" stroke="#226487" stroke-width="3"/><text x="75" y="854">Original patch</text>
<path d="M235 849H265" stroke="#ba4e37" stroke-width="3"/><text x="275" y="854">Rotated patch</text>
<circle cx="455" cy="849" r="7" fill="#e9b94e" opacity=".55"/><text x="468" y="854">Near sites (visual)</text>
<circle cx="681" cy="849" r="5" fill="#ffc34c" stroke="#4c3514"/><text x="694" y="854">Exact shared sites</text>
<text x="34" y="888" font-size="16" font-weight="bold">{len(indices)} sites per layer · {len(shared)} exact shared sites in the finite patches</text>
<text x="34" y="913" font-size="14">Parent-neighbor guides, not inferred tiles. No physical period or optical intensity is asserted.</text>
</g>
</svg>
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--svg", type=Path)
    args = parser.parse_args()
    if args.svg is not None:
        args.svg.write_text(render_svg(), encoding="utf-8")
    else:
        indices, _, _, edges, shared = overlay_data(2)
        print("Octagonal moire:", len(indices), "sites per layer;",
              len(edges), "parent-neighbor guides;", len(shared), "shared sites")


if __name__ == "__main__":
    main()
