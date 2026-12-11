# Self-avoiding play with an east-moving first player

This note concerns the three-direction geography game in [MathOverflow 363120](https://mathoverflow.net/questions/363120) and the [Left to Solve reduction H1](https://lefttosolve.com/p/mo-363120.R2.H1). Moves are east `E=(1,0)`, north `N=(0,1)` and southwest `SW=(-1,-1)`. A visited square may never be used again. The first player unable to move loses.

## Exact characterization on one line of play

Suppose player 1 plays east on every turn, starting with the empty board apart from the initial square. On the integer lattice, the resulting play is self-avoiding exactly when player 2's reply word contains neither `N,SW` nor `SW,N` as consecutive replies. On a finite rectangle also check that each individual move stays on the board.

**Proof.** Give `(x,y)` weight `2x−y`. An east move raises the weight by 2. A whole round raises it by 4, 1 or 1 for an east, north or southwest reply. The weight of the positions before consecutive east moves therefore strictly increases. Each east move sets a new record. The current reply also has greater weight than every square present before the previous round's east step. It differs from both its own round's starting square and its east step. The only possible repeat is the previous round's east step. Of the nine ordered pairs of replies, exactly `N,SW` and `SW,N` return to that square. The first round has no repeats.

**Traps on a rectangle.** Immediately after a legal east step, player 2 can be stranded only at the bottom-right corner following a previous southwest reply, or at the top-right following a previous north reply. Each condition is sufficient. Indeed, away from the right edge, east remains legal. On the right edge, the north and southwest candidates are subject to the geometric boundary and to the one-previous-reply restriction. The rectangle must have positive height. On the very first turn there is no previous reply.

**Counting histories.** On the unrestricted lattice let `c(n)` be the number of legal reply histories of `n` rounds. The initial values are `c(0)=1` and `c(1)=3`, and `c(n+2)=2c(n+1)+c(n)`. After east either of the other directions may follow; after north the possible continuations are east and north; after southwest they are east and southwest. The first counts are `1,3,7,17,41,99,239,577,1393`. Equivalently, `c(n)=((1+√2)^(n+1)+(1−√2)^(n+1))/2`.

`FixedEast.lean` contains the exact collision criterion `whole_history_iff`, the finite-board result `corner_trap_iff` and the recurrence `count_recurrence`. `Tablero.lean` supplies the weight invariant. `verify_fixed_east.py` independently compares the rule with explicit lattice paths for all reply words of up to ten rounds.

## Unrestricted optimal play on finite boards

H1 concerns starts `(x,y)` with both coordinates even, `x+4 ≤ y` and an east or north opening on an odd square board. A certificate provides a legal reply at every turn assigned to the winner and covers *every* legal move at a turn assigned to the loser. The fixed-east rule above is not imposed in these certificates.

| Board side | H1 openings with a verified player-2 win | Coverage |
|---|---:|---|
| 5 | 1 | All |
| 7 | 4 | All |
| 9 | 9 | All |
| 11 | 16 | All |
| 13 | 6 | Out of 25 |

On 13×13 the six openings all go east, from `(0,4)`, `(0,6)`, `(0,8)`, `(0,10)`, `(0,12)` and `(8,12)`. The first five are also instances of a known edge strategy by [Vamshi Jandhyala, Theorem 5, after transposition](https://vamshij.com/research/wandering-over-divisors/). The original MathOverflow post includes computations through 11×11.

**Complete first-reply classification for one 13×13 opening.** After `(8,12) → (9,12)` there are exactly two legal replies. Both win for player 2. The reply `(10,12)` occurs in the strategy certificate for the opening, comprising 2,069,740 distinct states counting from `(9,12)`. The separate southwest certificate starts after the reply to `(8,11)` and checks 10,081,777 distinct states. The two counts use different roots. They should not be added as a count of mutually distinct positions.

For comparison, on 9×9 after `(0,4) → (1,4)`, the replies to `(1,5)` and `(0,3)` win for player 2, while `(2,4)` allows player 1 to win. The universal H1 claim, with arbitrary moves for both players and all odd board sizes, remains open.

## Reproduction

Run from this directory. The Lean files use the Lean 4.33.1 standard distribution; the scripts require only Python 3.

```sh
lean -o Tablero.olean Tablero.lean
LEAN_PATH=. lean FixedEast.lean
python3 verify_fixed_east.py
python3 verificar_tablero.py
python3 verificar_grandes.py
python3 verify_southwest.py
```

The larger checkers reuse a state only when the position and the full set of still reachable free squares agree. Deleting more vertices cannot restore reachability to a previously unreachable square. The southwest verifier stores over ten million states; allow several GB of RAM. These are replayable finite computational certificates. The general fixed-east lemmas above are separately checked by Lean.

## Independent OEIS check

`A159619.lean` verifies `A159619(n)=A026491(n+1)−1` for every positive `n` from the greedy sequence definitions. See [A159619](https://oeis.org/A159619), [A026491](https://oeis.org/A026491) and the [previously published proof](https://github.com/lefttosolve2/open-math-agents/issues/163928). This file independently reproduces that identity. Run `lean A159619.lean` to check it.
