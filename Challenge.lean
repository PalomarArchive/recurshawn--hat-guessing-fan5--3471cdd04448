module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Tactic

@[expose] public section

/-!
# The proper hat guessing number of the 5-vertex fan is 7

In the proper hat guessing game on a graph `G` with `q` colours, an adversary gives every vertex a
colour so that adjacent vertices get different colours. Each vertex sees the colours of its
neighbours and guesses its own colour. The players fix their strategy in advance and win if, for
every proper colouring, at least one vertex guesses correctly. The proper hat guessing number
`HG_P(G)` is the largest `q` for which the players win.

Adriaensen, Bentley, Bishnoi, Cames van Batenburg, Kreiger, van der Kuil, Mandal, Ramachandran
and Tuite, *Hat guessing with proper colorings* (arXiv:2603.04909), Table 1, give
`5 ≤ HG_P ≤ 7` for the 5-fan `K₁ + P₄` (the gem). The theorem below states that the value is `7`.

The definitions `Strategy`, `Strategy.IsWinning` and `properHatGuessingNumber` are copied
verbatim from `FormalConjectures/Arxiv/2603.04909/ProperHatGuessing.lean` in the Google DeepMind
formal-conjectures repository.
-/

namespace HatGuessingFan5

/-- A strategy for the `q`-colour hat guessing game on `G`: each vertex guesses its own colour from
the colours of its neighbours. -/
def Strategy {V : Type*} (G : SimpleGraph V) (q : ℕ) : Type _ :=
  (v : V) → (G.neighborSet v → Fin q) → Fin q

/-- A strategy is winning if, for every proper colouring, some vertex guesses its own colour. -/
def Strategy.IsWinning {V : Type*} {G : SimpleGraph V} {q : ℕ} (s : Strategy G q) : Prop :=
  ∀ c : V → Fin q, (∀ u v, G.Adj u v → c u ≠ c v) → ∃ v, s v (fun u => c u) = c v

/-- The proper hat guessing number of `G`: the largest `q` such that the players have a winning
strategy against an adversary who only plays proper `q`-colourings. -/
noncomputable def properHatGuessingNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sSup {q | ∃ s : Strategy G q, s.IsWinning}

/-- Vertex `4` is joined to every other vertex, and `0 - 1 - 2 - 3` is a path. -/
def fanRel (a b : Fin 5) : Prop := a = 4 ∨ b = 4 ∨ a.val + 1 = b.val ∨ b.val + 1 = a.val

/-- The 5-fan: a path on 4 vertices plus a vertex adjacent to all of them. Its seven edges are
`01, 12, 23, 04, 14, 24, 34`. -/
def fan5 : SimpleGraph (Fin 5) := SimpleGraph.fromRel fanRel

/-- **The proper hat guessing number of the 5-fan is 7.** -/
theorem properHatGuessingNumber_fan5 : properHatGuessingNumber fan5 = 7 := by
  sorry

end HatGuessingFan5
