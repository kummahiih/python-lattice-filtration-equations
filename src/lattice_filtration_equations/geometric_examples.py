"""Exact lattice examples and a reproducible SVG figure (no extra dependency)."""
import argparse
from itertools import product
from math import floor
from pathlib import Path

from sympy import pi
from .geometry import geometric_from_operator, geometric_lattice, t, s
from .geometric_analysis import simplify_geometry


def example_terms():
    _, _, C = geometric_from_operator(2)
    a = C((1, 0))
    _, _, C3 = geometric_from_operator(3)
    b = C3((1, 0, 0))
    return (
        ("square", a*t(a, pi/2)),
        ("triangle", a*t(a, pi/3)),
        ("rectangle", a*s(t(a, pi/2), 2)),
        ("cube", b*t(b, pi/2, plane=(1, 2))*t(b, pi/2, plane=(1, 3))),
    )


_PANELS = (
    ("Square lattice", "a * t(a, π/2)", 24, 96, 3, 32, "49 points · Gram determinant 1"),
    ("Triangular lattice", "a * t(a, π/3)", 566, 96, 3, 32, "49 points · Gram determinant 3/4"),
    ("Rectangular lattice", "a * s(t(a, π/2), 2)", 24, 480, 2, 32, "25 points · Gram determinant 4"),
    ("Cubic lattice", "b * t(b, π/2, (1,2)) * t(b, π/2, (1,3))", 566, 480, 1, 68,
     "27 points · Gram determinant 1 · oblique view"),
)
_COLORS = ("#087f8c", "#c06a27", "#6950a1")


def _project(point, cx, cy, scale):
    x, y = map(float, point[:2])
    if len(point) == 3:
        z = float(point[2])
        x, y = 0.86*x-0.64*y, 0.42*x+0.35*y-0.9*z
    else:
        y = -y
    # Screen coordinates only; all lattice points are exact before projection.
    return floor(cx+scale*x+0.5), floor(cy+scale*y+0.5)


def _line(a, b, attrs):
    return (f'<line x1="{a[0]}" y1="{a[1]}" '
            f'x2="{b[0]}" y2="{b[1]}" {attrs}/>')


def _panel(lattice, spec, *, triangular=False):
    title, expression, x, y, radius, scale, caption = spec
    cx, cy = x+265, y+205
    keys = list(product(range(-radius, radius+1), repeat=lattice.rank))
    screen = {key: _project(point, cx, cy, scale)
              for key, point in zip(keys, lattice.points(radius))}
    lines = [
        f'<rect x="{x}" y="{y}" width="530" height="364" rx="14" fill="#ffffff" stroke="#dbe3eb"/>',
        f'<text x="{x+20}" y="{y+33}" font-size="21" font-weight="700" fill="#193049">{title}</text>',
        f'<text x="{x+20}" y="{y+59}" font-size="15" font-family="monospace" fill="#466078">{expression}</text>',
        '<g stroke="#c1d0dd" stroke-width="1.25" fill="none">',
    ]
    steps = [tuple(int(i == j) for i in range(lattice.rank))
             for j in range(lattice.rank)]
    if triangular:
        steps.append((1, -1))
    for key in keys:
        for step in steps:
            neighbor = tuple(a+b for a, b in zip(key, step))
            if neighbor in screen:
                lines.append(_line(screen[key], screen[neighbor], 'stroke-linecap="round"'))
    lines.append('</g>')
    for key in keys:
        px, py = screen[key]
        lines.append(f'<circle cx="{px}" cy="{py}" r="3.1" fill="#254b66"/>')
    origin = (0,)*lattice.rank
    for j in range(lattice.rank):
        tip = tuple(int(i == j) for i in range(lattice.rank))
        lines.append(_line(screen[origin], screen[tip],
                           f'stroke="{_COLORS[j]}" stroke-width="3" marker-end="url(#arrow{j})"'))
    lines.append(f'<circle cx="{cx}" cy="{cy}" r="4.3" fill="#193049" stroke="white" stroke-width="1.2"/>')
    lines.append(f'<text x="{x+20}" y="{y+345}" font-size="14" fill="#466078">{caption}</text>')
    return lines


def render_svg():
    """Finite point samples; grid guides are not the category connections."""
    lines = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1120" height="868" viewBox="0 0 1120 868" role="img" aria-labelledby="title description">',
        '<title id="title">Lattices from turning and scaling category terms</title>',
        '<desc id="description">Four finite point samples: square, triangular, rectangular and a cubic lattice in an oblique projection. Colored arrows show basis vectors; pale segments are lattice guides.</desc>',
        '<defs>',
    ]
    for j, color in enumerate(_COLORS):
        lines.append(f'<marker id="arrow{j}" markerWidth="7" markerHeight="7" refX="6" refY="3" orient="auto" markerUnits="strokeWidth"><path d="M0,0 L6,3 L0,6 Z" fill="{color}"/></marker>')
    lines.extend([
        '</defs>',
        '<rect width="1120" height="868" fill="#f3f6fa"/>',
        '<g font-family="Arial, Helvetica, sans-serif">',
        '<text x="24" y="40" font-size="29" font-weight="700" fill="#193049">Turning and scaling construct lattice geometry</text>',
        '<text x="24" y="69" font-size="16" fill="#466078">Start with a = C((1, 0)) or b = C((1, 0, 0)); change only the turning angle or scale.</text>',
    ])
    for (name, term), spec in zip(example_terms(), _PANELS):
        lines.extend(_panel(geometric_lattice(term), spec, triangular=name == "triangle"))
    lines.extend(['</g>', '</svg>'])
    return "\n".join(lines)+"\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--svg", type=Path, help="write the illustrated examples to this SVG file")
    args = parser.parse_args()
    for label, term in example_terms():
        L = geometric_lattice(term)
        print(label, L.gram, "Gram determinant:", L.determinant)
    _, _, C = geometric_from_operator(2)
    a = C((1, 0))
    print("simplified:", simplify_geometry(t(t(a, pi/6), pi/6)))
    if args.svg is not None:
        args.svg.write_text(render_svg(), encoding="utf-8")


if __name__ == "__main__":
    main()
