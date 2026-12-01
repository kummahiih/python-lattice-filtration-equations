import argparse
import json
from .filtration import canonical_filtration
from .equations import filtration_equations


def main():
    parser = argparse.ArgumentParser(description="Exact small canonical lattice filtration")
    parser.add_argument("--gram", default="[[1,0,0],[0,4,0],[0,0,16]]",
                        help="Integer Gram matrix as JSON")
    args = parser.parse_args()
    stages = canonical_filtration(json.loads(args.gram))
    equations = filtration_equations(stages)
    for name, stage in equations.stages.items():
        print(f"{name}: rank={stage.rank}, basis={stage.basis}, "
              f"det^2={stage.det_squared}, quotient det^2={stage.quotient_det_squared}")
    print("Chain:", equations.chain)
    print("Adjacent:", equations.adjacent)
    print("All inclusions:", equations.transitive)
    print("Chain edges:", sorted(equations.chain_edges))
    print("All edges:", sorted(equations.transitive_edges))
    assert equations.chain_edges == equations.adjacent_edges


if __name__ == "__main__":
    main()
