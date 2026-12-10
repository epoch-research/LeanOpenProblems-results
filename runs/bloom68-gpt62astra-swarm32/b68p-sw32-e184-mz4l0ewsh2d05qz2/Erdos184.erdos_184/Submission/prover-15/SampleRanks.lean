import FormalConjecturesUtil

/-! # Sampling large predecessor sets in a ranked search forest

A deterministic search forest records predecessor quotas for each source in a
finite set of high-degree terminals. Sampling a common reservoir leaves large
predecessor quotas for every source simultaneously. Only `2n²` tests are needed.
-/
namespace Erdos184Aux
open SimpleGraph Finset
open scoped Classical

/-- Search layers for a family of terminal pairs. `pred` counts predecessors
without reference to the paths to be chosen later. -/
structure SearchRanks {V K : Type*} [Fintype V] (G : SimpleGraph V) (f : V → K)
    (E : Finset V) (s L : ℕ) where
  T : V → Finset V
  r : V → V → ℕ
  block : ∀ x ∈ E, ∀ z ∈ T x, f z = f x
  bound : ∀ x ∈ E, ∀ z ∈ T x, r x z ≤ L
  root : ∀ x ∈ E, ∀ z ∈ T x, r x z = 0 → G.Adj z x
  pred : ∀ x ∈ E, ∀ z ∈ T x, 0 < r x z →
      s ≤ ((T x).filter (fun w ↦ G.Adj z w ∧ r x w < r x z)).card
  target : ∀ x ∈ E, ∀ y ∈ E, f x = f y → s ≤ ((T x).filter (G.Adj y)).card

/-- A sampler for arbitrary large sets gives simultaneous predecessor and
terminal quotas in a common reservoir. The number of tests is exactly `2n²`. -/
lemma SearchRanks.thin {V K : Type*} [Fintype V] {G : SimpleGraph V} {f : V → K} {E : Finset V}
    {s L k u : ℕ} (h : SearchRanks G f E s L) (hs : s ≤ Fintype.card V)
    (sample : ∀ F : Bool × V × V → Finset V, (∀ i, s ≤ (F i).card) →
      ∃ U : Finset V, U.card ≤ u ∧ ∀ i, k ≤ ((F i) ∩ U).card) :
    ∃ U : Finset V, ∃ h' : SearchRanks G f E k L, U.card ≤ u ∧ ∀ x, h'.T x ⊆ U := by
  classical
  let P (x z : V) := (h.T x).filter (fun w ↦ G.Adj z w ∧ h.r x w < h.r x z)
  let T (x y : V) := (h.T x).filter (G.Adj y)
  let pad (A : Finset V) := if s ≤ A.card then A else Finset.univ
  let F (i : Bool × V × V) : Finset V := pad (if i.1 then P i.2.1 i.2.2 else T i.2.1 i.2.2)
  have hpad (A : Finset V) : s ≤ (pad A).card := by
    unfold pad
    split
    · assumption
    · simpa using hs
  obtain ⟨U, hu, hU⟩ := sample F (fun i ↦ hpad _)
  let h' : SearchRanks G f E k L := {
    T := fun x ↦ h.T x ∩ U
    r := h.r
    block := fun x hx z hz ↦ h.block x hx z (Finset.mem_inter.mp hz).1
    bound := fun x hx z hz ↦ h.bound x hx z (Finset.mem_inter.mp hz).1
    root := fun x hx z hz ↦ h.root x hx z (Finset.mem_inter.mp hz).1
    pred := by
      intro x hx z hz hr
      have hP : s ≤ (P x z).card := h.pred x hx z (Finset.mem_inter.mp hz).1 hr
      apply le_trans (hU (true, x, z)) (le_of_eq ?_)
      apply congrArg Finset.card
      ext w
      simp [F, pad, hP, P, and_assoc, and_left_comm, and_comm]
    target := by
      intro x hx y hy heq
      have hT : s ≤ (T x y).card := h.target x hx y hy heq
      apply le_trans (hU (false, x, y)) (le_of_eq ?_)
      apply congrArg Finset.card
      ext w
      simp [F, pad, hT, T, and_assoc, and_left_comm, and_comm] }
  exact ⟨U, h', hu, fun x ↦ Finset.inter_subset_right⟩

end Erdos184Aux
