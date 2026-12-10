import Submission.FanDefs

/-! # A coordinate host for the fan gadget

The two coordinates are a point of the affine plane, and the last index is
one of `s` clones. The count below works over any finite field and does not
require the host to be free of a particular forbidden graph.
-/

namespace Erdos713.Fan
open SimpleGraph Finset

/-- Distinct clones are joined precisely when their coordinate pairs are incident. -/
def host (s : ℕ) (K : Type*) [Field K] : SimpleGraph ((K × K) × Fin s) where
  Adj p q := p ≠ q ∧ p.1.2 + q.1.2 = p.1.1 * q.1.1
  symm.symm _ _ h := ⟨h.1.symm, by simpa only [add_comm, mul_comm] using h.2⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp] theorem host_adj {s : ℕ} {K : Type*} [Field K] (p q : (K × K) × Fin s) :
    (host s K).Adj p q ↔ p ≠ q ∧ p.1.2 + q.1.2 = p.1.1 * q.1.1 := Iff.rfl

section Finite
variable (s : ℕ) (K : Type*) [Field K] [Fintype K]

omit [Field K] in
/-- Order of the coordinate host. -/
theorem host_card : Fintype.card ((K × K) × Fin s) = s * Fintype.card K ^ 2 := by
  simp only [Fintype.card_prod, Fintype.card_fin, sq, mul_comm s]

open scoped Classical in
/-- Each choice of a slope `z` and a clone gives a different neighbor, with
ordinate `x*z-y`. Discarding the starting slope-and-clone costs at most one. -/
theorem host_degree_lower (p : (K × K) × Fin s) :
    s * Fintype.card K - 1 ≤ (host s K).degree p := by
  classical
  let make (a : K × Fin s) : (K × K) × Fin s := ((a.1, p.1.1 * a.1 - p.1.2), a.2)
  let key (v : (K × K) × Fin s) : K × Fin s := (v.1.1, v.2)
  have hinj : Function.Injective make := fun _ _ h ↦ congrArg key h
  let T := (univ : Finset (K × Fin s)).erase (key p)
  have hsub : T.image make ⊆ (host s K).neighborFinset p := by
    intro v hv
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hv
    apply (mem_neighborFinset ..).mpr
    exact ⟨fun h ↦ (mem_erase.mp ha).1 (congrArg key h.symm), by simp [make]⟩
  simpa only [card_image_of_injective T hinj, T, card_erase_of_mem (mem_univ _),
    card_univ, Fintype.card_prod, Fintype.card_fin, mul_comm s, card_neighborFinset_eq_degree]
    using card_le_card hsub

open scoped Classical in
/-- Minimum degree version, including the empty host when `s = 0`. -/
theorem host_minDegree_lower : s * Fintype.card K - 1 ≤ (host s K).minDegree := by
  cases s with
  | zero => simp
  | succ s => exact le_minDegree_of_forall_le_degree _ _ (host_degree_lower _ K)

open scoped Classical in
/-- The handshaking lower bound at the exact field order. -/
theorem host_edge_lower :
    (s * Fintype.card K ^ 2) * (s * Fintype.card K - 1) ≤ 2 * (host s K).edgeFinset.card := by
  rw [← sum_degrees_eq_twice_card_edges]
  simpa only [sum_const, card_univ, nsmul_eq_mul, Nat.cast_id, host_card] using
    (sum_le_sum (fun v _ ↦ host_degree_lower s K v) (s := univ))

/-- Every graph excluded from this host has the same extremal lower bound. -/
theorem host_extremal_lower {W : Type*} {F : SimpleGraph W} (hf : F.Free (host s K)) :
    (s * Fintype.card K ^ 2) * (s * Fintype.card K - 1) ≤
      2 * extremalNumber (s * Fintype.card K ^ 2) F := by
  classical
  apply (host_edge_lower s K).trans
  exact Nat.mul_le_mul_left 2 (by simpa only [host_card] using card_edgeFinset_le_extremalNumber hf)

end Finite

#print axioms host_minDegree_lower
#print axioms host_extremal_lower

end Erdos713.Fan

