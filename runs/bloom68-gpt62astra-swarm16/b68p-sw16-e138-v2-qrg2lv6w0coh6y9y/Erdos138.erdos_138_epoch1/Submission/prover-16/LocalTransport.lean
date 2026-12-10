import Submission.LocalQuad

/-! # Transferring quadratic estimates from a local parameter back to row sites -/

open scoped Classical BigOperators
open Finset

namespace Erdos138.LocalQuad

/-- Count on an arbitrary row by pulling back to its natural `0..n−1` parametrization. -/
theorem row_count {ι : Type*} {n : ℕ} {s : Finset ι} (e : Fin n ≃ ↥s)
    (P : ι → Prop) (Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (he : ∀ t : Fin n, P (e t).val ↔ Q t.val) :
    (s.filter P).card = ((range n).filter Q).card := by
  have h := sum_boole (R := ℕ) P s
  have h' := sum_boole (R := ℕ) Q (range n)
  simp only [Nat.cast_id] at h h'
  rw [← h, ← h']
  rw [← Fin.sum_univ_eq_sum_range _ n, ← sum_attach s (fun i => if P i then (1:ℕ) else 0)]
  symm
  apply Fintype.sum_equiv e
  intro t
  simp only [he]

/-- Size of each color on a real medium row (arbitrary labels can enter the bit predicate). -/
theorem GoodH.row_count_le {ι : Type*} {ell n0 k L n : ℕ} {h : ZMod ell → Fin L}
    (hh : GoodH ell n0 k L h) (hl : n0 ≤ n) (hu : n ≤ k) {s : Finset ι} (e : Fin n ≃ ↥s)
    (A B E : ZMod ell) (hne : E ≠ 0) (b : Bool) (P : ι → Prop) [DecidablePred P]
    (he : ∀ t : Fin n, P (e t).val ↔ hit h (eval A B E ((t.val : ℕ) : ZMod ell)) = b) :
    (n : ℝ) / (8 * L) ≤ (s.filter P).card := by
  rw [row_count e P (fun t : ℕ => hit h (eval A B E (t:ZMod ell)) = b) he]
  exact hh n hl hu A B E hne b

/-- Multiplicity on a row when a detailed test implies a single quadratic-level equation. -/
theorem row_fiber_le_two {ι R : Type*} [CommRing R] [IsDomain R] [DecidableEq R]
    {n : ℕ} {s : Finset ι} (e : Fin n ≃ ↥s) (param : ℕ → R)
    (hinj : Set.InjOn param (range n : Set ℕ)) (A B E y : R) (hne : E ≠ 0)
    (P : ι → Prop) [DecidablePred P]
    (he : ∀ t : Fin n, P (e t).val → eval A B E (param t.val) = y) :
    (s.filter P).card ≤ 2 := by
  let Q (t : ℕ) := ∃ ti : Fin n, ti.val=t ∧ P (e ti).val
  rw [row_count e P Q ?_]
  · apply le_trans _ (fiber_card_le_two (range n) param hinj A B E y hne)
    apply card_le_card
    intro i hi
    obtain ⟨hi,ti,rfl,hp⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi,he ti hp⟩
  · intro t
    exact ⟨fun hp => ⟨t,rfl,hp⟩, fun ⟨i,hv,hp⟩ => Fin.ext hv ▸ hp⟩

end Erdos138.LocalQuad
