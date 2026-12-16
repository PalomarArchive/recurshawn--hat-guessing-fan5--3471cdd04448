# The proper hat guessing number of the 5-vertex fan is 7

[![CI](https://github.com/recurshawn/hat-guessing-fan5/actions/workflows/ci.yml/badge.svg)](https://github.com/recurshawn/hat-guessing-fan5/actions/workflows/ci.yml)

A Lean 4 proof that `properHatGuessingNumber fan5 = 7`. This settles the 5-Fan entry of Table 1
in Adriaensen et al., *Hat guessing with proper colorings*
([arXiv:2603.04909](https://arxiv.org/abs/2603.04909)), which gives `5 ≤ HG_P ≤ 7`.

## Repository map

- `Challenge.lean`: the statement and the definitions it uses. Read this file to audit the claim.
- `Solution.lean`: the same theorem, proved.
- `HatGuessingFan5/Basic.lean`: the proof development.
- `computation/`: the SAT search that found the 7-colour strategy and checks it on every proper
  colouring.
- `comparator.json`, `formalization.yaml`: metadata for the
  [Palomar registry](https://palomar-registry.org/). Submissions go through
  https://submit.palomar-registry.org/.

## Build

```text
lake exe cache get
lake build
./scripts/verify-comparator.sh   # Linux only; needs bwrap
```

Built with Lean v4.37.0 and Mathlib v4.37.0. The theorem depends only on `propext`,
`Classical.choice` and `Quot.sound`. Finite checks use `decide +kernel`, not `native_decide`.

## Statement
Let F5 be the 5-vertex fan K1 + P4 (the gem), the graph drawn as "5-Fan" in Table 1: a path 0-1-2-3 together with a vertex 4 adjacent to all of 0, 1, 2, 3 (7 edges). In the notation of Adriaensen et al., "Hat guessing with proper colorings" (arXiv:2603.04909), Table 1 gives 5 <= HG_P(F5) <= 7.

**Theorem.** HG_P(F5) = 7.

## Upper bound
This is Lemma 1.2 of the paper, HG_P(G) <= n + chi(G) - 1, with n = 5 and chi(F5) = 3. Concretely, with 8 colours: take the colour classes {0,2}, {1,3}, {4}, and consider the 8*7*6 = 336 proper colourings that give each class a single colour, the three colours distinct. Fixing the colours of the other two classes, each vertex guesses correctly for at most one colour of its own class, so each vertex is correct on at most 56 of the 336 colourings. Together the five vertices are correct at most 280 < 336 times, so some colouring defeats every vertex. Since winning is monotone in q, the players lose for all q >= 8.

## Lower bound
There is a winning strategy with 7 colours. It was found with a SAT solver, restricted to strategies that commute with the colour maps x -> 6x + t (mod 7), which keeps the search small. The strategy is given as five lookup tables, one per vertex, in `computation/fan5_strategy_7_colours.json`. It guesses correctly on at least one vertex for every one of the 5,250 proper 7-colourings of F5.

## Computation

Run from `computation/` (needs `pip install python-sat`): `python3 find_and_check_strategy.py Fan5 7 6`
finds the strategy and checks it on all 5,250 proper 7-colourings.
