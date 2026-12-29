"""An auxiliary ABBA model. No SAT output is used in the papers.

Run with Python 3.10+ for the certificates, or use --search after
installing python-sat==1.9.dev28 to reproduce a short exploratory search.
"""

from itertools import product
from sys import argv


def edges(n, r, cyclic):
    """Layer pair and mask for each requested constraint."""
    for a in product(range(r), repeat=n):
        for d in range(1, 1 << n):
            b = tuple(x + ((d >> i) & 1) for i, x in enumerate(a))
            if cyclic:
                b = tuple(x % r for x in b)
            if max(b) < r:
                yield a, b, d


def check(n, r, cyclic, table):
    """Validate all edges and all sign vectors, with arbitrary colour rows."""
    count = 0
    for a, b, d in edges(n, r, cyclic):
        for v in range(1 << n):
            assert table[a][v] != table[a][v ^ d] or table[b][v] != table[b][v ^ d]
            count += 1
    return count


def certificates():
    examples = [
        (5, 2, False, """10000 01011 01110 11101 00101 00110 10011 01001
                        01100 10001 00111 10010 01010 01111 11001 10100
                        10010 11111 11100 00111 11100 11001 01011 11010
                        11010 00011 11001 01101 10101 10110 00111 00011"""),
        (4, 2, True, """1111 1000 1101 0110 0001 0100 1010 0011
                        0100 0001 0011 1010 1000 1111 0110 1101"""),
        (2, 3, True, "11 11 10 11 10 01 01 01 10"),
    ]
    for n, r, cyclic, rows in examples:
        table = {}
        for a, row in zip(product(range(r), repeat=n), rows.split(), strict=True):
            assert len(row) == n
            mask = int(row[::-1], 2)
            table[a] = [(v & mask).bit_count() % 2 for v in range(1 << n)]
        print("checked", n, r, cyclic, check(n, r, cyclic, table), "conditions")


def search(n, r, cyclic, bits=1, linear=True, budget=20000):
    """SAT test. None means undecided. Validate any SAT model independently."""
    from pysat.solvers import Solver
    from pysat.formula import IDPool

    pool = IDPool()
    with Solver(name="cadical195") as solver:
        def variable(*key):
            return pool.id(key)

        def xor(u, v, w):
            for clause in ([u, v, -w], [u, -v, w], [-u, v, w], [-u, -v, -w]):
                solver.add_clause(clause)

        made = set()

        def apply(a, d, j):
            k = d & -d
            end = variable("h", a, d, j)
            if d != k and end not in made:
                xor(apply(a, k, j), apply(a, d ^ k, j), end)
                made.add(end)
            return end

        def diff(a, v, d, j):
            w = v ^ d
            end = variable("diff", a, v, w, j)
            if end not in made:
                xor(variable("c", a, v, j), variable("c", a, w, j), end)
                made.add(end)
            return end

        if not linear:
            for a in product(range(r), repeat=n):
                for j in range(bits):
                    solver.add_clause([-variable("c", a, 0, j)])
        for a, b, d in edges(n, r, cyclic):
            if linear:
                solver.add_clause([apply(t, d, j) for t in (a, b) for j in range(bits)])
            else:
                for v in range(1 << n):
                    if v < (v ^ d):
                        solver.add_clause([diff(t, v, d, j) for t in (a, b) for j in range(bits)])
        solver.conf_budget(budget)
        ok = solver.solve_limited()
        if ok:
            ones = set(solver.get_model())
            table = {}
            for a in product(range(r), repeat=n):
                if linear:
                    masks = [sum(1 << i for i in range(n) if variable("h", a, 1 << i, j) in ones)
                             for j in range(bits)]
                    row = [tuple((v & mask).bit_count() % 2 for mask in masks)
                           for v in range(1 << n)]
                else:
                    row = [tuple(variable("c", a, v, j) in ones for j in range(bits))
                           for v in range(1 << n)]
                table[a] = row
            check(n, r, cyclic, table)
        print("search", n, r, cyclic, bits, "linear" if linear else "all",
              {True: "SAT", False: "UNSAT", None: "undecided"}[ok], flush=True)


if __name__ == "__main__":
    certificates()
    if "--search" in argv:
        for inputs in [(5, 2, False), (6, 2, False), (4, 2, True), (5, 2, True),
                       (2, 3, True), (3, 3, True), (3, 5, True), (4, 2, False, 1, False),
                       (8, 2, False, 2)]:
            search(*inputs)
