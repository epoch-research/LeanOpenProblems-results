import Submission.CoronaFrontierBasic

/-!
# Literal spiders, with the leaves and no other vertices designated as roots

`arms a` has one centre and, for each label `i`, an arm with `a i` vertices.
`spider a` has a leaf root for each `i`, joined to the end of that arm.
Thus its leg lengths are **`a i + 1`**, not `a i`.  Zero-length internal
arms are allowed: their root is adjacent directly to the centre.

The construction has no extremal or counting hypotheses.  In particular it
can be used for the actual Jiang--Qiu spiders, not merely trees with the same
numbers of vertices and edges.
-/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

namespace Erdos571.SpiderUpper
open SimpleGraph Finset StationaryTree

variable {I : Type*}

/-- The internal vertices on the arms, labelled by the leg and distance minus one. -/
abbrev Arm (a : I → ℕ) := (i : I) × Fin (a i)

/-- `none` is the centre; `some (i,j)` is at distance `j+1` from it. -/
abbrev CoreVertex (a : I → ℕ) := Option (Arm a)

/-- Actual edges of the internal spider.  Even with unequal lengths there are
no identifications between two different legs. -/
def arms (a : I → ℕ) : SimpleGraph (CoreVertex a) where
  Adj
    | none, none => False
    | none, some y => y.2.val = 0
    | some x, none => x.2.val = 0
    | some x, some y => x.1 = y.1 ∧
        (x.2.val + 1 = y.2.val ∨ y.2.val + 1 = x.2.val)
  symm.symm := by
    rintro (_ | x) (_ | y) h
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl := by
    rintro (_ | x) h
    · exact h
    · rcases h.2 with h | h <;> omega

/-- The vertex armPoint a given distance from the centre on one internal arm. -/
def armPoint (a : I → ℕ) (i : I) (j : ℕ) (hj : j ≤ a i) : CoreVertex a :=
  if h : j = 0 then none else some ⟨i, ⟨j - 1, by omega⟩⟩

@[simp] theorem at_zero (a : I → ℕ) (i : I) (h : 0 ≤ a i) : armPoint a i 0 h = none := by
  simp [armPoint]

@[simp] theorem at_succ (a : I → ℕ) (i : I) (j : ℕ) (h : j + 1 ≤ a i) :
    armPoint a i (j+1) h = some ⟨i, ⟨j, by omega⟩⟩ := by simp [armPoint]

/-- The predecessor of an arm vertex. -/
def previous (a : I → ℕ) (x : Arm a) : CoreVertex a := armPoint a x.1 x.2.val x.2.isLt.le

theorem previous_adj (a : I → ℕ) (x : Arm a) : (arms a).Adj (previous a x) (some x) := by
  rcases x with ⟨i,j⟩
  by_cases hj : j.val = 0
  · simp [previous, armPoint, hj, arms]
  · simp only [previous, armPoint, dif_neg hj, arms, true_and]
    exact Or.inl (by omega)

/-- The natural distance is a strict rank along predecessor edges. -/
def depth (a : I → ℕ) : CoreVertex a → ℕ
  | none => 0
  | some x => x.2.val + 1

@[simp] theorem depth_previous (a : I → ℕ) (x : Arm a) : depth a (previous a x) = x.2.val := by
  rcases x with ⟨i,j⟩
  by_cases hj : j.val = 0
  · simp [previous, armPoint, hj, depth]
  · simp only [previous, armPoint, dif_neg hj, depth]
    omega

/-- Each arm position indexes exactly its edge to its predecessor. -/
def armEdge (a : I → ℕ) (x : Arm a) : (arms a).edgeSet :=
  ⟨s(previous a x, some x), previous_adj a x⟩

theorem armEdge_injective (a : I → ℕ) : Function.Injective (armEdge a) := by
  intro x y h
  have he := congrArg Subtype.val h
  change s(previous a x, some x) = s(previous a y, some y) at he
  rcases Sym2.eq_iff.mp he with he | he
  · exact Option.some.inj he.2
  · have h₁ := congrArg (depth a) he.1
    have h₂ := congrArg (depth a) he.2
    rw [depth_previous] at h₁ h₂
    change x.2.val = y.2.val+1 at h₁
    change x.2.val+1 = y.2.val at h₂
    omega

theorem armEdge_surjective (a : I → ℕ) : Function.Surjective (armEdge a) := by
  rintro ⟨⟨_ | x, _ | y⟩, h⟩
  · exact h.elim
  · refine ⟨y, Subtype.ext ?_⟩
    change y.2.val = 0 at h
    simp [armEdge, previous, armPoint, h]
  · refine ⟨x, Subtype.ext ?_⟩
    change x.2.val = 0 at h
    simp [armEdge, previous, armPoint, h, Sym2.eq_swap]
  · rcases x with ⟨i,j⟩
    rcases y with ⟨i',j'⟩
    change i = i' ∧ (j.val+1 = j'.val ∨ j'.val+1 = j.val) at h
    rcases h with ⟨rfl, h | h⟩
    · refine ⟨⟨i,j'⟩, Subtype.ext ?_⟩
      have hn : j'.val ≠ 0 := by omega
      have hp : previous a ⟨i,j'⟩ = some ⟨i,j⟩ := by
        simp only [previous, armPoint, dif_neg hn]
        congr 2
        apply Fin.ext
        simp only [Fin.val_mk]
        omega
      simp only [armEdge, hp]
    · refine ⟨⟨i,j⟩, Subtype.ext ?_⟩
      have hn : j.val ≠ 0 := by omega
      have hp : previous a ⟨i,j⟩ = some ⟨i,j'⟩ := by
        simp only [previous, armPoint, dif_neg hn]
        congr 2
        apply Fin.ext
        simp only [Fin.val_mk]
        omega
      simp only [armEdge, hp, Sym2.eq_swap]

def armEdgeEquiv (a : I → ℕ) : Arm a ≃ (arms a).edgeSet :=
  Equiv.ofBijective (armEdge a) ⟨armEdge_injective a, armEdge_surjective a⟩

theorem arms_reachable (a : I → ℕ) (v : CoreVertex a) : (arms a).Reachable none v := by
  suffices ∀ n, ∀ x : CoreVertex a, depth a x = n → (arms a).Reachable none x by
    exact this (depth a v) v rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rintro (_ | x) hx
    · exact Reachable.refl _
    · have hp : (arms a).Reachable none (previous a x) :=
        ih x.2.val (by simp only [depth] at hx; omega) _ (depth_previous a x)
      exact hp.trans (previous_adj a x).reachable

theorem arms_connected (a : I → ℕ) : (arms a).Connected := by
  exact (connected_iff_exists_forall_reachable _).mpr ⟨none, arms_reachable a⟩

variable [Fintype I]

@[simp] theorem card_arm (a : I → ℕ) : Fintype.card (Arm a) = ∑ i, a i := by
  simp [Arm]

@[simp] theorem card_core (a : I → ℕ) : Fintype.card (CoreVertex a) = 1 + ∑ i, a i := by
  simp [CoreVertex, Nat.add_comm]

theorem arms_edge_count (a : I → ℕ) : (arms a).edgeFinset.card = ∑ i, a i := by
  rw [edgeFinset_card, ← Fintype.card_congr (armEdgeEquiv a), card_arm]

theorem arms_isTree (a : I → ℕ) : (arms a).IsTree := by
  apply isTree_iff_connected_and_card.mpr
  refine ⟨arms_connected a, ?_⟩
  simp only [Nat.card_eq_fintype_card, ← edgeFinset_card, arms_edge_count, card_core]
  omega

/-- Each original root is attached to the LAST vertex of its own arm. -/
def rootParent (a : I → ℕ) (i : I) : CoreVertex a := armPoint a i (a i) le_rfl

/-- Leaf-rooted spider: roots are `I`, nonroots are `CoreVertex a`. -/
def spider (a : I → ℕ) : SimpleGraph (I ⊕ CoreVertex a) :=
  CoronaFrontier.withLeaves (arms a) (rootParent a)

@[simp] theorem spider_root_adj (a : I → ℕ) (i : I) (u : CoreVertex a) :
    (spider a).Adj (.inl i) (.inr u) ↔ u = rootParent a i := Iff.rfl

@[simp] theorem spider_core_adj (a : I → ℕ) (u v : CoreVertex a) :
    (spider a).Adj (.inr u) (.inr v) ↔ (arms a).Adj u v := Iff.rfl

theorem spider_rootsIndependent (a : I → ℕ) : RootedGraph.RootsIndependent (spider a) :=
  fun _ _ => not_false

theorem spider_root_leaf (a : I → ℕ) (i : I) :
    Leaf (spider a) (.inl i) (.inr (rootParent a i)) :=
  CoronaFrontier.withLeaves_leaf _ _ _

theorem spider_isTree (a : I → ℕ) : (spider a).IsTree :=
  CoronaFrontier.withLeaves_isTree (arms_isTree a) _

theorem spider_edge_count (a : I → ℕ) :
    (spider a).edgeFinset.card = ∑ i, (a i + 1) := by
  have h := (spider_isTree a).card_edgeFinset
  rw [Fintype.card_sum, card_core] at h
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_one]
  omega

theorem spider_isBipartite (a : I → ℕ) : (spider a).IsBipartite :=
  (spider_isTree a).isBipartite

/-- The exact tree ledger, including the shared centre once. -/
theorem spider_ledger (a : I → ℕ) :
    Fintype.card (CoreVertex a) + Fintype.card I = (spider a).edgeFinset.card + 1 := by
  have h := (spider_isTree a).card_edgeFinset
  simpa only [Fintype.card_sum, Nat.add_comm] using h.symm

end Erdos571.SpiderUpper
