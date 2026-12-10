import Mathlib.GroupTheory.FiniteAbelian.Basic
import Submission.RadixLift

/-!
# Lifting a balanced encoder on a finite abelian group

A cyclic decomposition gives bounded natural digits for the weights. Divisibility of the
weighted digit sums by their respective moduli means that the encoder evaluates to zero.
-/

namespace DSS

/-- Lift a balanced encoder by taking radix digits in the cyclic factors of its group. -/
theorem finite_lift {ι : Type} [Fintype ι] (e : Enc ι) (he : Balanced e) :
    ∃ (A : Finset ℕ) (N : ℕ), Good A N ∧ 0 < N ∧
      N * 2 ^ Fintype.card ι ≤ 4 * Fintype.card e.G * 2 ^ A.card := by
  classical
  obtain ⟨κ, inst, n, hn, ⟨d⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' e.G
  let r := Fintype.card κ
  let s := Fintype.equivFin κ
  let m (j : Fin r) := n (s.symm j)
  let c : e.G ≃+ ((j : Fin r) → ZMod (m j)) :=
    (d.trans (DirectSum.addEquivProd _)).trans
      (RingEquiv.piCongrLeft' (fun k => ZMod (n k)) s).toAddEquiv
  have hm (j : Fin r) : 0 < m j := Nat.zero_lt_one.trans (hn (s.symm j))
  have (j : Fin r) : NeZero (m j) := ⟨(hm j).ne'⟩
  have hcard : Fintype.card e.G = ∏ j, m j := by
    simpa only [Fintype.card_pi, ZMod.card] using Fintype.card_congr c.toEquiv
  rw [hcard]
  let u (j : Fin r) (i : ι) := (c (e.g i) j).val
  refine radix_lift r m hm u (fun j i => ZMod.val_lt (c (e.g i) j)) ?_
  intro w hw hsum hdvd
  refine he w hw (c.injective ?_) hsum
  rw [map_zero]
  funext j
  simp only [Enc.eval, map_sum, map_zsmul, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply]
  simpa only [u, Int.cast_sum, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, zsmul_eq_mul] using
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ (m j)).2 (hdvd j)

end DSS
