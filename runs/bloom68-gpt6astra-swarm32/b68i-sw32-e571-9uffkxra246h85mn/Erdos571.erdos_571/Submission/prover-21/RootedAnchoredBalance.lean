import Submission.RootedAnchored
import Submission.AnchoredBalance

/-! Fractional balance for the root-aware anchored-subdivision graph. -/

open Function Finset SimpleGraph
open scoped Classical

set_option maxHeartbeats 1000000

namespace Erdos571.RootedAnchored

variable {A B : Type*}

/-- Suppress a root and retain every nonroot with its membership certificate. -/
noncomputable def nonrootOption (R : Set (A ⊕ B)) (v : A ⊕ B) : Option (OldNonroot R) :=
  if hv : v ∈ R then none else some ⟨v, hv⟩

@[simp] theorem nonrootOption_eq_some (R : Set (A ⊕ B)) (v : A ⊕ B) (a : OldNonroot R) :
    nonrootOption R v = some a ↔ v = a.val := by
  by_cases hv : v ∈ R
  · simp only [nonrootOption, dif_pos hv, reduceCtorEq, false_iff]
    intro h
    exact a.prop (h ▸ hv)
  · simp only [nonrootOption, dif_neg hv, Option.some.injEq, Subtype.ext_iff]

@[simp] theorem nonrootOption_eq_none (R : Set (A ⊕ B)) (v : A ⊕ B) :
    nonrootOption R v = none ↔ v ∈ R := by
  by_cases hv : v ∈ R <;> simp [nonrootOption, hv]

noncomputable def oldLeft (F : SimpleGraph (A ⊕ B)) (R : Set (A ⊕ B)) :
    AnchoredPaths.Edge F → Option (OldNonroot R) :=
  fun e => nonrootOption R (.inl e.val.1)

noncomputable def oldRight (F : SimpleGraph (A ⊕ B)) (R : Set (A ⊕ B)) :
    AnchoredPaths.Edge F → Option (OldNonroot R) :=
  fun e => nonrootOption R (.inr e.val.2)

theorem old_endpoints_no_loop (F : SimpleGraph (A ⊕ B)) (R : Set (A ⊕ B))
    (e : AnchoredPaths.Edge F) (a : OldNonroot R) (hl : oldLeft F R e = some a) :
    oldRight F R e ≠ some a := by
  intro hr
  have hl' := (nonrootOption_eq_some R _ a).mp hl
  have hr' := (nonrootOption_eq_some R _ a).mp hr
  exact Sum.inl_ne_inr (hl'.trans hr'.symm)

@[simp] theorem nonrootEmbedding_old (F : SimpleGraph (A ⊕ B)) (R : Set (A ⊕ B))
    (k : ℕ) (a : OldNonroot R) :
    nonrootEmbedding F R k (.inl a) = .inl a.val := rfl

@[simp] theorem nonrootEmbedding_new (F : SimpleGraph (A ⊕ B)) (R : Set (A ⊕ B))
    (k : ℕ) (z : AnchoredPaths.Edge F × Fin k) :
    nonrootEmbedding F R k (.inr z) = .inr (.inr z) := rfl

theorem old_incidence_iff (F : SimpleGraph (A ⊕ B)) (R : Set (A ⊕ B))
    (a : OldNonroot R) (e : AnchoredPaths.Edge F) :
    AnchoredBalance.Incidence (oldLeft F R) (oldRight F R) a e ↔
      a.val ∈ (AnchoredPaths.edgeEmbedding F e).val := by
  change AnchoredBalance.Incidence (oldLeft F R) (oldRight F R) a e ↔
    a.val ∈ s(Sum.inl e.val.1, Sum.inr e.val.2)
  simp only [AnchoredBalance.Incidence, oldLeft, oldRight, nonrootOption_eq_some, Sym2.mem_iff]
  exact or_congr eq_comm eq_comm

/-- Suppressing roots in a left endpoint agrees with the abstract allocation construction. -/
theorem left_eq_nonrootEmbedding_iff (F : SimpleGraph (A ⊕ B)) (R : Set (A ⊕ B))
    (k : ℕ) (e : Enew F R k) (a : Vnew F R k) :
    AnchoredBalance.left k (oldLeft F R) e = some a ↔
      left F R k e = nonrootEmbedding F R k a := by
  rcases e with ⟨e, i⟩ | v
  · induction i using Fin.cases with
    | zero =>
      rcases a with a | z
      · simp [AnchoredBalance.left, oldLeft, left]
      · simp [AnchoredBalance.left, oldLeft, left]
    | succ i =>
      rcases a with a | z <;>
        simp [AnchoredBalance.left, left]
  · rcases a with a | z
    · simp [AnchoredBalance.left, left, Subtype.ext_iff]
    · simp [AnchoredBalance.left, left]

/-- Suppressing roots in a right endpoint agrees with the abstract allocation construction. -/
theorem right_eq_nonrootEmbedding_iff (F : SimpleGraph (A ⊕ B)) (R : Set (A ⊕ B))
    (k : ℕ) (e : Enew F R k) (a : Vnew F R k) :
    AnchoredBalance.right k (oldRight F R) e = some a ↔
      right F R k e = nonrootEmbedding F R k a := by
  rcases e with ⟨e, i⟩ | v
  · induction i using Fin.lastCases with
    | last =>
      rcases a with a | z <;>
        simp [AnchoredBalance.right, oldRight, right]
    | cast i =>
      rcases a with a | z <;>
        simp [AnchoredBalance.right, right]
  · rcases a with a | z
    · cases hv : v.val <;> simp [AnchoredBalance.right, right, anchor, hv]
    · cases hv : v.val <;> simp [AnchoredBalance.right, right, anchor, hv]

theorem incidence_iff (F : SimpleGraph (A ⊕ B)) (R : Set (A ⊕ B)) (k : ℕ)
    (a : Vnew F R k) (e : Enew F R k) :
    AnchoredBalance.Incidence (AnchoredBalance.left k (oldLeft F R))
      (AnchoredBalance.right k (oldRight F R)) a e ↔
        nonrootEmbedding F R k a ∈ edgeEmbedding F R k e := by
  rw [AnchoredBalance.Incidence, left_eq_nonrootEmbedding_iff,
    right_eq_nonrootEmbedding_iff, nonrootEmbedding_mem_iff]

/-- A root-aware anchored subdivision is balanced at the transformed density. -/
theorem balanced_of_allocation [Fintype A] [Fintype B]
    (F : SimpleGraph (A ⊕ B)) (R : Set (A ⊕ B)) {ρ : ℚ}
    (alloc : AnchoredBalance.Allocation (oldLeft F R) (oldRight F R) ρ)
    (hρ : 0 ≤ ρ) (k : ℕ) :
    ∀ X : Finset (AnchoredPaths.Vertex F k), X ⊆ Finset.univ \ (rootSet F R k).toFinset →
      AnchoredBalance.density ρ k * X.card ≤
        (((graph F R k).edgeFinset.filter (fun e => ∃ v ∈ X, v ∈ e)).card : ℚ) := by
  convert! (alloc.anchored hρ k).graph_balanced (graph F R k) (rootSet F R k).toFinset
    (nonrootEmbedding F R k) (edgeEmbedding F R k)
    (map_nonrootEmbedding F R k) (map_edgeEmbedding F R k) (incidence_iff F R k) using 1
  apply Iff.of_eq
  congr 8

end Erdos571.RootedAnchored
