import Submission.HeavyGamma713

/-! Bounded physical closed patches; even overlapping patches are allowed. -/
namespace HeavyTag713.PatchFamily
open SimpleGraph Finset Core
open scoped Classical
variable {V : Type*} [Fintype V]

/-- The patch indexed by its own physical center. -/
noncomputable def closedPatch (Γ : SimpleGraph V) (x : V) := insert x (Γ.neighborFinset x)

@[simp] theorem card_closedPatch (Γ : SimpleGraph V) (x : V) : (closedPatch Γ x).card = Γ.degree x + 1 := by
  simp [closedPatch]

theorem mem_closedPatch_comm (Γ : SimpleGraph V) (x y : V) : x ∈ closedPatch Γ y ↔ y ∈ closedPatch Γ x := by
  simp only [closedPatch,mem_insert,mem_neighborFinset,eq_comm (a := x) (b := y),Γ.adj_comm (u := y) (v := x)]

/-- Centers at distance at most two, allowing a step to stay at its center. -/
noncomputable def halo (Γ : SimpleGraph V) (x : V) := (closedPatch Γ x).biUnion (closedPatch Γ)

theorem mem_halo_iff (Γ : SimpleGraph V) (x y : V) : y ∈ halo Γ x ↔ ¬Disjoint (closedPatch Γ x) (closedPatch Γ y) := by
  rw [halo,mem_biUnion,not_disjoint_iff]
  exact exists_congr fun z => and_congr_right' (mem_closedPatch_comm Γ y z)

theorem card_halo_le (Γ : SimpleGraph V) {C : ℕ} (hC : ∀ x, Γ.degree x ≤ C) (x : V) :
    (halo Γ x).card ≤ (C+1)^2 := calc
  _ ≤ ∑ z ∈ closedPatch Γ x, (closedPatch Γ z).card := card_biUnion_le
  _ ≤ ∑ _z ∈ closedPatch Γ x, (C+1) := sum_le_sum fun z _ => (card_closedPatch Γ z).le.trans (Nat.add_le_add_right (hC z) _)
  _ = (Γ.degree x+1)*(C+1) := by simp
  _ ≤ _ := by rw [sq]; exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (hC x) _)

/-- Only linearly many actual oriented edges have intersecting patches. -/
theorem intersecting_arcs_le (G Γ : SimpleGraph V) {C : ℕ} (hC : ∀ x, Γ.degree x ≤ C) :
    (univ.filter fun a : V × V => G.Adj a.1 a.2 ∧ ¬Disjoint (closedPatch Γ a.1) (closedPatch Γ a.2)).card ≤
      Fintype.card V * (C+1)^2 := by
  classical
  let R (a : V × V) := G.Adj a.1 a.2 ∧ ¬Disjoint (closedPatch Γ a.1) (closedPatch Γ a.2)
  calc
    _ = ∑ a : V × V, bit (R a) := by convert! (sum_bit R).symm using 7
    _ = ∑ x, ∑ y, bit (G.Adj x y ∧ ¬Disjoint (closedPatch Γ x) (closedPatch Γ y)) := Fintype.sum_prod_type _
    _ ≤ ∑ x, ∑ y, bit (y ∈ halo Γ x) := mass_mono (fun x y h => (mem_halo_iff Γ x y).2 h.2)
    _ ≤ ∑ _x : V, (C+1)^2 := sum_le_sum fun x _ => (sum_bit_mem (halo Γ x)).le.trans (card_halo_le Γ hC x)
    _ = _ := by simp

end HeavyTag713.PatchFamily
