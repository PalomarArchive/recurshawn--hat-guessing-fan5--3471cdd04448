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

Adriaensen, Bentley, Bishnoi, Cames van Batenburg, Kreiger, van der Kuil, Mandal, Ramachandran
and Tuite, *Hat guessing with proper colorings* (arXiv:2603.04909), Table 1, list the proper hat
guessing number of the 5-fan (a path on 4 vertices plus a vertex joined to all of them) only as
`5 ≤ HG_P ≤ 7`. This file proves that the value is `7`.

* Lower bound: an explicit winning strategy with 7 colours (found by a SAT solver), checked by
  the kernel on every proper colouring.
* Upper bound: if the players won with `q ≥ 8` colours they would also win with exactly 8
  colours; with 8 colours a counting argument over colourings that are constant on the three
  classes of a proper 3-colouring of the fan shows they cannot win (the argument of Lemma 1.2 of
  the paper).

The definitions `Strategy`, `Strategy.IsWinning` and `properHatGuessingNumber` are copied
verbatim from `FormalConjectures/Arxiv/2603.04909/ProperHatGuessing.lean` in the Google DeepMind
formal-conjectures repository. The headline theorem `HatGuessingFan5.properHatGuessingNumber_fan5`
is stated in `Challenge.lean` and proved in `Solution.lean`.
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

/-! ### Monotonicity in the number of colours -/

/-- A winning strategy with `q` colours gives one with any smaller positive number of colours:
guess as before, and replace a guess that is out of range by `0`. -/
theorem exists_winning_of_le {V : Type*} {G : SimpleGraph V} {q q' : ℕ} (hq : q' ≤ q)
    (hq' : 0 < q') (s : Strategy G q) (hs : s.IsWinning) :
    ∃ s' : Strategy G q', s'.IsWinning := by
  refine ⟨fun v view =>
    if h : (s v (fun u => Fin.castLE hq (view u))).val < q' then ⟨_, h⟩ else ⟨0, hq'⟩, ?_⟩
  intro c hc
  obtain ⟨v, hv⟩ := hs (fun u => Fin.castLE hq (c u)) (by
    intro u w huw h
    exact hc u w huw (Fin.castLE_injective hq h))
  refine ⟨v, ?_⟩
  have h1 : (s v (fun u => Fin.castLE hq (c u))).val < q' := by rw [hv]; simp
  simp only [h1, ↓reduceDIte]
  ext
  simp [hv]

/-! ### The 5-fan -/

/-- Vertex `4` is joined to every other vertex, and `0 - 1 - 2 - 3` is a path. -/
def fanRel (a b : Fin 5) : Prop := a = 4 ∨ b = 4 ∨ a.val + 1 = b.val ∨ b.val + 1 = a.val

instance : DecidableRel fanRel := fun a b => by unfold fanRel; infer_instance

/-- The 5-fan: a path on 4 vertices plus a vertex adjacent to all of them. -/
def fan5 : SimpleGraph (Fin 5) := SimpleGraph.fromRel fanRel

instance : DecidableRel fan5.Adj := fun a b =>
  decidable_of_iff (a ≠ b ∧ (fanRel a b ∨ fanRel b a)) (by simp [fan5])

/-- Sanity check: the edges of `fan5` are exactly the path `0-1-2-3` and the spokes from `4`. -/
theorem fan5_adj_iff (a b : Fin 5) :
    fan5.Adj a b ↔ ({a, b} : Finset (Fin 5)) ∈
      ({{0, 1}, {1, 2}, {2, 3}, {0, 4}, {1, 4}, {2, 4}, {3, 4}} : Finset (Finset (Fin 5))) := by
  revert a b; decide

/-! ### Lower bound: an explicit winning strategy with 7 colours -/

/-- Guess table of vertex 0, base 8, one digit per view. -/
def tab0 : ℕ := 455086130760866556134782413145802677762416

/-- Guess table of vertex 1, base 8, one digit per view. -/
def tab1 : ℕ := 382956155630452020513616240158284256175561717507029823822332066279337258148511741780169514562365220438179432756349492057384519516938369779748088415196214357635961478538685443703009324775549262373338871405358932828016133166499936344553980229061572700980670535323956391734493692688426483492183289770187712470288

/-- Guess table of vertex 2, base 8, one digit per view. -/
def tab2 : ℕ := 130668504099961793780398570539586149180147845881279811096486329887766667719155163408446461546788314218062357660787344339156661881084577235766335336383575986880052835533129088148962763152565708461622143846046941793345085485035137039570029606470346058901010107274096411094952569219121475410929396074987643364072

/-- Guess table of vertex 3, base 8, one digit per view. -/
def tab3 : ℕ := 455086130760866556134782413145802677762416

/-- Guess table of vertex 4, base 8, one digit per view. -/
def tab4 : ℕ := 55112044873619234192484421400224260403865425038062243006430798022778144878122385288991266438710979336431077838558261984612051957779630608803201013945123351548359736319967695058817039047022574480268445314846928620339510101095594158080136481317577171012270215042894868112982306653853246966125666842390758161119908339373258028578666338769046705049508969760212087311727511716689277948291666251864060366294030189410398715797375765115312090277905423360350128257357890046043435935952371212073547760881246389929597239163550346107453263950308074554083355074690334053278409634764250920446882823388663959783147579298490365652932833473693880016732863820942313231366232829455287134807279513915094385273487922772201608919026608752742290119296556331343081048246719675995758413065533965579291730578141688292188980984300117847172854688799203043596120076801780780888363222224937484957237357079901036021957082776228224748117634741094054088137617325864176696590423409028220516989324019833809578316746537328999070935078216458302279608921660973338122387568024635518410515302511217673086520956831789420288753212065027687414355465067585917070593949164322946679311623771144821382613025301884842365748191233312153340417195155616914559944124207614249008962402076660368167462509141462351095938746087182288830030873407325894007276749849610624412302230179886922924609977080821967466890012781754946436797834885220419015814195173222161270578356091733813785888519001551465670831902324816916569707679084708633750157759441758792945937634721000217999709323976747485970563109253537445008685486555044457209783021664272955095956045824898529556296478424426808957051109722263482183311500624764100434083112790801805081017368766700336331455208075929662697972287663755314320635712885447741797290340527842159846607758311830877007757709717066273257868019836422828799669241967476736474130678483783360221384629126733686093330841479965579041631306127144986443821363997599538375956709072569017345192341075368361988874926552746582133541158372689420558901400534644743142024786122989942042883257774940195446698769598910498510033347825489064699972221957479319358277816913231872

/-- The guess tables, indexed by vertex. -/
def tab : Fin 5 → ℕ := ![tab0, tab1, tab2, tab3, tab4]

/-- The neighbours of each vertex, in increasing order. -/
def nbrs : Fin 5 → List (Fin 5) :=
  ![[1, 4], [0, 2, 4], [1, 3, 4], [2, 4], [0, 1, 2, 3]]

/-- The position of a view in the table of vertex `v`: the colours of the neighbours of `v`, in
increasing order of vertex, read as the digits of a base-7 number. -/
def idx (v : Fin 5) (f : Fin 5 → ℕ) : ℕ := (nbrs v).foldl (fun i u => i * 7 + f u) 0

/-- The guess of vertex `v` when its neighbours' colours are given by `f`. -/
def guessN (v : Fin 5) (f : Fin 5 → ℕ) : ℕ := (tab v >>> (3 * idx v f)) % 8

/-- The explicit strategy with 7 colours. -/
def strat : Strategy fan5 7 := fun v view =>
  ⟨guessN v (fun u => if h : fan5.Adj v u then (view ⟨u, h⟩).val else 0) % 7,
    Nat.mod_lt _ (by norm_num)⟩

/-- Kernel check of the strategy on all proper colourings. -/
theorem check : ∀ a b c d e : Fin 7,
    (∀ u w : Fin 5, fan5.Adj u w → ![a, b, c, d, e] u ≠ ![a, b, c, d, e] w) →
    ∃ v : Fin 5, guessN v (fun u => if fan5.Adj v u then (![a, b, c, d, e] u).val else 0) % 7 =
      (![a, b, c, d, e] v).val := by
  decide +kernel

theorem strat_winning : strat.IsWinning := by
  intro col hcol
  have key := check (col 0) (col 1) (col 2) (col 3) (col 4)
  have hc : ![col 0, col 1, col 2, col 3, col 4] = col := by
    funext i; fin_cases i <;> rfl
  rw [hc] at key
  obtain ⟨v, hv⟩ := key hcol
  exact ⟨v, Fin.ext (by simpa [strat] using hv)⟩

/-! ### Upper bound: no winning strategy with 8 colours -/

/-- A proper 3-colouring of the fan. -/
def cls : Fin 5 → Fin 3 := ![0, 1, 0, 1, 2]

theorem cls_proper : ∀ u v, fan5.Adj u v → cls u ≠ cls v := by decide

/-- Injective assignments of colours to the three classes. -/
def D : Finset (Fin 3 → Fin 8) := Finset.univ.filter Function.Injective

theorem card_D : D.card = 336 := by decide +kernel

/-- Assignments with class `i` blanked out (set to `0`) and the other two classes different. -/
def B (i : Fin 3) : Finset (Fin 3 → Fin 8) :=
  Finset.univ.filter (fun f => f i = 0 ∧ ∀ j k, j ≠ i → k ≠ i → j ≠ k → f j ≠ f k)

theorem card_B : ∀ i, (B i).card = 56 := by decide +kernel

theorem no_winning_8 (s : Strategy fan5 8) : ¬ s.IsWinning := by
  intro hs
  classical
  let A : Fin 5 → Finset (Fin 3 → Fin 8) := fun v =>
    D.filter (fun t => s v (fun u => t (cls u)) = t (cls v))
  have hA : ∀ v, (A v).card ≤ 56 := by
    intro v
    rw [← card_B (cls v)]
    apply Finset.card_le_card_of_injOn (fun t => Function.update t (cls v) 0)
    · intro t ht
      have ht' := (Finset.mem_filter.1 ht).1
      have hinj : Function.Injective t := (Finset.mem_filter.1 ht').2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp, ?_⟩
      intro j k hj hk hjk
      simp only [Function.update_of_ne hj, Function.update_of_ne hk]
      exact fun h => hjk (hinj h)
    · intro t ht t' ht' heq
      have ht1 := Finset.mem_filter.1 ht
      have ht2 := Finset.mem_filter.1 ht'
      have hoff : ∀ j, j ≠ cls v → t j = t' j := by
        intro j hj
        have := congrFun heq j
        simpa [Function.update_of_ne hj] using this
      have hview : (fun u : fan5.neighborSet v => t (cls u)) =
          (fun u : fan5.neighborSet v => t' (cls u)) := by
        funext u
        exact hoff _ (cls_proper v u u.2).symm
      have hmid : t (cls v) = t' (cls v) := by
        rw [← ht1.2, ← ht2.2, hview]
      funext j
      by_cases hj : j = cls v
      · subst hj; exact hmid
      · exact hoff j hj
  have hcover : D ⊆ Finset.univ.biUnion A := by
    intro t ht
    obtain ⟨v, hv⟩ := hs (fun u => t (cls u)) (by
      intro u w h e
      exact cls_proper u w h ((Finset.mem_filter.1 ht).2 e))
    exact Finset.mem_biUnion.2 ⟨v, Finset.mem_univ _, Finset.mem_filter.2 ⟨ht, hv⟩⟩
  have h1 := (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  have h2 : ∑ v, (A v).card ≤ ∑ _v : Fin 5, 56 := Finset.sum_le_sum (fun v _ => hA v)
  rw [card_D] at h1
  simp at h2
  omega

/-! ### All larger numbers of colours -/

/-- The players have no winning strategy with more than 7 colours. With `strat_winning` for 7
colours this gives the value; see `Solution.lean`. -/
theorem winning_le_7 : ∀ q ∈ {q | ∃ s : Strategy fan5 q, s.IsWinning}, q ≤ 7 := by
  rintro q ⟨s, hs⟩
  by_contra h
  obtain ⟨s', hs'⟩ := exists_winning_of_le (q' := 8) (by omega) (by norm_num) s hs
  exact no_winning_8 s' hs'

end HatGuessingFan5
