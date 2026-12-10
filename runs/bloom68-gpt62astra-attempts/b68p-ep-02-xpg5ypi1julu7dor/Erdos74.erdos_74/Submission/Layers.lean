import Submission.Certificate
import Submission.Balls
import Submission.Palette

/-!
# From cuts at successive scales to bipartite layers

At scale `i` a single cut of at most `i` edges suffices on small vertex sets. Keep
all endpoints of the cuts seen so far as seeds, and take their radius-`i` neighborhood.
The new part added at the next step misses the endpoints of the current cut. Moreover,
even after deleting that cut it is still covered by the prescribed balls: a walk to
a seed can be truncated at the first deleted edge. This lets us two-color the new part.
-/

open SimpleGraph Filter

namespace Erdos74Aux

variable {V : Type*}

/-- Upper bound on the total number of endpoints of cuts of sizes `0, ..., i`. -/
private def seedBudget : ℕ → ℕ
  | 0 => 0
  | i + 1 => seedBudget i + (i + 1) * 2

/-- How much local bipartiteness we require at scale `i`. -/
private def scale (i : ℕ) := max i (ballBudget (seedBudget (i + 1)) (i + 1))

/-- Sizes on which we must be able to spend only `i` deletions. -/
def testBudget (i : ℕ) := certBudget i (scale i)

private def endpoints [DecidableEq V] (T : Finset (Sym2 V)) : Finset V :=
  T.biUnion Sym2.toFinset

private lemma card_endpoints_le [DecidableEq V] (T : Finset (Sym2 V)) :
    (endpoints T).card ≤ T.card * 2 := by
  apply Finset.card_biUnion_le_card_mul
  intro e _
  rw [Sym2.card_toFinset]
  split <;> decide

private def seeds [DecidableEq V] (T : ℕ → Finset (Sym2 V)) : ℕ → Finset V
  | 0 => ∅
  | i + 1 => seeds T i ∪ endpoints (T (i + 1))

private lemma card_seeds_le [DecidableEq V] (T : ℕ → Finset (Sym2 V))
    (hT : ∀ i, (T i).card ≤ i) (i : ℕ) : (seeds T i).card ≤ seedBudget i := by
  induction i with
  | zero => simp [seeds, seedBudget]
  | succ i ih =>
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add ih
      ((card_endpoints_le _).trans (Nat.mul_le_mul_right 2 (hT _))))

private lemma endpoint_mem_seeds [DecidableEq V] (T : ℕ → Finset (Sym2 V))
    (hT : ∀ i, (T i).card ≤ i) (i : ℕ) {x y : V} (he : s(x, y) ∈ T i) : x ∈ seeds T i := by
  cases i with
  | zero =>
    have h : T 0 = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp (hT 0))
    simp [h] at he
  | succ i =>
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨s(x, y), he, Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _)⟩)

/-- Follow a walk to a seed, stopping early if we would traverse a deleted edge. -/
private lemma near_after_cut {G : SimpleGraph V} {T : Finset (Sym2 V)} {S : Finset V}
    (hs : ∀ ⦃a b : V⦄, s(a, b) ∈ T → a ∈ S) {x y : V} (p : G.Walk x y) (hy : y ∈ S) :
    Near (G.deleteEdges (T : Set _)) S p.length x := by
  classical
  induction p with
  | nil => exact ⟨_, hy, .nil, le_rfl⟩
  | @cons a b c hab q ih =>
    by_cases he : s(a, b) ∈ T
    · exact ⟨a, hs he, .nil, Nat.zero_le _⟩
    · obtain ⟨d, hd, t, ht⟩ := ih hy
      refine ⟨d, hd, t.cons (deleteEdges_adj.mpr ⟨hab, he⟩), ?_⟩
      simpa only [Walk.length_cons] using Nat.succ_le_succ ht

private lemma self_near {G : SimpleGraph V} {S : Finset V} {r : ℕ} {x : V} (hx : x ∈ S) :
    Near G S r x := ⟨x, hx, .nil, Nat.zero_le r⟩

/-- Local cuts with these budgets force finite chromatic number, without a bound on the
size of the whole graph or on vertex degrees. -/
theorem ne_top_of_local_cuts (G : SimpleGraph V)
    (htest : ∀ (i : ℕ) (X : Finset V), X.card ≤ testBudget i →
      ∃ T : Finset (Sym2 V), T.card ≤ i ∧ BipOn (G.deleteEdges (T : Set _)) (X : Set V)) :
    G.chromaticNumber ≠ ⊤ := by
  classical
  choose T hT hsmall using fun i ↦ global_cut_of_local G i (scale i) (htest i)
  let S := seeds T
  let B (i : ℕ) : Set V := {x | Near G (S i) i x}
  have hs (i : ℕ) : S i ⊆ S (i + 1) := Finset.subset_union_left
  have heS (i : ℕ) {x y : V} (he : s(x, y) ∈ T i) : x ∈ S i := endpoint_mem_seeds T hT i he
  apply colorable_of_layers G B
  · ext x
    simp [B, Near, S, seeds]
  · apply monotone_nat_of_le_succ
    intro i x hx
    obtain ⟨a, ha, p, hp⟩ := hx
    exact ⟨a, hs i ha, p, Nat.le_succ_of_le hp⟩
  · rintro i x y ⟨a, ha, p, hp⟩ hxy
    exact ⟨a, hs i ha, p.cons hxy.symm, Nat.succ_le_succ hp⟩
  · intro i
    let J := G.deleteEdges (T i : Set _)
    have hj : SmallBip J (ballBudget (seedBudget (i + 1)) (i + 1)) :=
      fun X hX ↦ hsmall i X (hX.trans (le_max_right _ _))
    obtain ⟨c, hc⟩ := bipOn_near J (S (i + 1)) _ _ (card_seeds_le T hT _) hj
    -- The cut's endpoints are seeds both before and after the step.
    have hcov {x : V} (hx : x ∈ B (i + 1)) : Near J (S (i + 1)) (i + 1) x := by
      obtain ⟨a, ha, p, hp⟩ := hx
      obtain ⟨b, hb, q, hq⟩ := near_after_cut (T := T i) (S := S (i + 1))
        (fun {_ _} he ↦ hs i (heS i he)) p ha
      exact ⟨b, hb, q, hq.trans hp⟩
    refine ⟨c, ?_⟩
    intro x y hx hy hxy
    apply hc (hcov hx.1) (hcov hy.1) (deleteEdges_adj.mpr ⟨hxy, ?_⟩)
    intro he
    exact hx.2 (self_near (heS i he))
  · intro X hX
    let i := X.card
    obtain ⟨c, hc⟩ := hsmall i X (le_max_left _ _)
    refine ⟨c, ?_⟩
    intro x y hx hy hxy
    apply hc hx hy (deleteEdges_adj.mpr ⟨hxy, ?_⟩)
    intro he
    exact hX hx (Set.mem_iUnion.mpr ⟨i, self_near (heS i he)⟩)

/-- Choose a divergent sequence, slowly enough that its values through `b i` do not
exceed `i`. No monotonicity hypothesis on the budgets is needed. -/
theorem slow_sequence (b : ℕ → ℕ) : ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧
    ∀ i n, n ≤ b i → f n ≤ i := by
  classical
  have h (n : ℕ) : ∃ i, n ≤ i + b i := ⟨n, Nat.le_add_right _ _⟩
  let f (n : ℕ) := Nat.find (h n)
  refine ⟨f, tendsto_atTop_atTop.mpr ?_, ?_⟩
  · intro k
    let M := (Finset.range k).sup fun i ↦ i + b i
    refine ⟨M + 1, ?_⟩
    intro n hn
    by_contra! hlt
    have hle : f n + b (f n) ≤ M := Finset.le_sup (f := fun i ↦ i + b i) (Finset.mem_range.mpr hlt)
    have hnf : n ≤ f n + b (f n) := Nat.find_spec (h n)
    omega
  · intro i n hn
    exact Nat.find_min' (h n) (by omega : n ≤ i + b i)

end Erdos74Aux
