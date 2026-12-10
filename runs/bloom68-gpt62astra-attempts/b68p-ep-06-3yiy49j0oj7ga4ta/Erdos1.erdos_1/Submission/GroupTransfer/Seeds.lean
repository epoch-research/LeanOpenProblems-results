import Submission.GroupTransfer.Rows

/-! # From finite abelian group labels to cyclic-coordinate tests -/
namespace Erdos1.GroupTransfer
open Finset

variable {m k : ℕ} {G : Type*} [AddCommGroup G]

/-- Balanced means equality of *integer* counts, not a congruence on the counts. -/
def NoBalanced (g : Fin m → G) : Prop :=
  ∀ e : Fin m → ℤ, (∀ i, |e i| ≤ 1) → (∑ i, e i) = 0 →
    (∑ i, e i • g i) = 0 → ∀ i, e i = 0

/-- Constructive input to the downstream encoder is just this coordinate table;
for an abstract finite abelian group, existence uses the standard structure theorem. -/
theorem cyclic_coordinates (G : Type*) [AddCommGroup G] [Finite G] :
    ∃ (k : ℕ) (q : Fin k → ℕ), (∀ j, 1 < q j) ∧ Nonempty (G ≃+ ((j : Fin k) → ZMod (q j))) := by
  classical
  obtain ⟨ι, fι, q, hq, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' G
  let f := Fintype.equivFin ι
  exact ⟨Fintype.card ι, fun j => q (f.symm j), fun j => hq _,
    ⟨(e.trans (DirectSum.addEquivProd _)).trans ((RingEquiv.piCongrLeft' _ f).toAddEquiv)⟩⟩

theorem modularSeparated_val (g : Fin m → G) (hg : NoBalanced g) (q : Fin k → ℕ)
    (hq : ∀ j, 0 < q j) (E : G ≃+ ((j : Fin k) → ZMod (q j))) :
    ModularSeparated q (fun i j => (E (g i) j).val) := by
  let (j : Fin k) : NeZero (q j) := ⟨(hq j).ne'⟩
  intro e he hc hd
  apply hg e he hc
  apply E.injective
  rw [map_sum, map_zero]
  funext j
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (hd j)
  simpa [Finset.sum_apply, map_zsmul, Pi.smul_apply, zsmul_eq_mul, ZMod.natCast_zmod_val] using hz

end Erdos1.GroupTransfer
