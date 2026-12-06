"""CXIX: reproducible moire overlay of two rationally rotated square grids."""
import argparse
from fractions import Fraction as F
from pathlib import Path

from .arithmetic_deformation import arithmetic_deformation
from .arithmetic_rotation import arithmetic_rotation
from .geometry import geometric_lattice


def moire_data():
    r = arithmetic_rotation(F(399, 401), F(40, 401))
    common = arithmetic_deformation(r.model, ((401, ("I", "T")),))
    if (not r.verify() or not common.verify()
            or common.level.kernel != r.source_level.kernel):
        raise ArithmeticError("Rotation and common-kernel certificates disagree")
    original, rotated = map(geometric_lattice, r.geometric_terms())
    if original.gram != rotated.gram or rotated.determinant != 1:
        raise ArithmeticError("Expected congruent square grids")
    return r, common


def coincidence_points(level, radius):
    """Integer points in the physical image intersection, not the source kernel."""
    if type(radius) is not int or not 1 <= radius <= 100:
        raise ValueError("Expected a small positive integer radius")
    return tuple((x, y) for y in range(-radius, radius+1)
                 for x in range(-radius, radius+1)
                 if level.label((x, y)) == (0, 0))


def render_svg():
    r, common = moire_data()
    points = coincidence_points(r.image_level, 32)
    # A short orthogonal basis of the physical coincidence lattice.
    u, v = (20, 1), (-1, 20)
    if (any(r.image_level.label(w) != (0, 0) for w in (u, v))
            or abs(u[0]*v[1]-u[1]*v[0]) != r.index):
        raise ArithmeticError("Incorrect illustrated coincidence cell")
    grid = " ".join(f"M{i},-50V50 M-50,{i}H50" for i in range(-50, 51))
    c, s = float(r.cosine), float(r.sine)
    # Decimal conversion only at the drawing boundary.
    transform = f"matrix({c:.9f} {s:.9f} {-s:.9f} {c:.9f} 0 0)"
    dots = "\n".join(f'<circle cx="{x}" cy="{y}" r="0.31"/>' for x,y in points)
    return f'''<svg xmlns="http://www.w3.org/2000/svg" width="900" height="960" viewBox="0 0 900 960">
<title>Rational rotation moire and exact coincidence lattice</title>
<desc>Two unit square grids at a rational rotation of 5.72 degrees. Gold circles mark their exact common vertices, not line crossings. The outlined cell has area 401.</desc>
<defs><clipPath id="window"><rect x="-32" y="-32" width="64" height="64"/></clipPath></defs>
<rect width="900" height="960" fill="#f8f6f0"/>
<g font-family="DejaVu Sans, sans-serif" fill="#17283c">
<text x="66" y="46" font-size="29" font-weight="bold">Two square grids, one coincidence lattice</text>
<text x="66" y="76" font-size="17">Exact rational rotation · cos θ = 399/401 · sin θ = 40/401</text>
</g>
<rect x="66" y="98" width="768" height="768" fill="#fffdf7"/>
<g transform="translate(450 482) scale(12 -12)" clip-path="url(#window)">
<path d="{grid}" fill="none" stroke="#255c87" stroke-width=".046" opacity=".83"/>
<g transform="{transform}"><path d="{grid}" fill="none" stroke="#b94a36" stroke-width=".046" opacity=".83"/></g>
<path d="M0,0 L20,1 L19,21 L-1,20 Z" fill="#e2aa24" fill-opacity=".09" stroke="#a56a00" stroke-width=".19" stroke-linejoin="round"/>
<g fill="#ffc34c" stroke="#5b3800" stroke-width=".095">
{dots}
</g></g>
<rect x="66" y="98" width="768" height="768" fill="none" stroke="#a6aeb2"/>
<g font-family="DejaVu Sans, sans-serif" font-size="15" fill="#17283c">
<path d="M66 893H95" stroke="#255c87" stroke-width="2"/><text x="103" y="898">Original grid</text>
<path d="M265 893H294" stroke="#b94a36" stroke-width="2"/><text x="302" y="898">Rotated grid</text>
<circle cx="485" cy="893" r="5" fill="#ffc34c" stroke="#5b3800"/><text x="498" y="898">Exact shared sites</text>
<rect x="677" y="886" width="15" height="15" fill="none" stroke="#a56a00" stroke-width="2"/><text x="702" y="898">Coincidence cell</text>
<text x="66" y="932" font-size="16" font-weight="bold">Angle ≈ 5.72°   |   Index = {common.index}   |   Cell area = 401   |   Prime loss: v₄₀₁ = 1</text>
</g>
</svg>
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--svg", type=Path)
    args = parser.parse_args()
    svg = render_svg()
    if args.svg is not None:
        args.svg.write_text(svg, encoding="utf-8")
    else:
        print("Exact rational moire: index 401; use --svg to render.")


if __name__ == "__main__":
    main()
