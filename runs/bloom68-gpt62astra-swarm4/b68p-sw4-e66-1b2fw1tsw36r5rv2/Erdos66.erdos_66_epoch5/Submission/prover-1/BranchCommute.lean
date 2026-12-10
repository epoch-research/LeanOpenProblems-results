import Submission.BranchPhases

/-! # Commutation of sample differences in common bins -/

namespace Erdos66.Branch.Rows

variable {R : Type} [CommRing R] {b p r d : ℕ} [Fact p.Prime] [Fact r.Prime]
  {e : Module.Basis (Fin b) ℤ R} {φ : R →+* ZMod p} {ψ : R →+* ZMod r}

/-- Difference of the unscaled phase representatives, taken over the integers. -/
private noncomputable def phaseDiff (S : Rows e φ ψ d) (u v : ZMod p) (j : Fin d) (l : Fin b) : ℤ :=
  ((S.phase u j l).val : ℤ) - (S.phase v j l).val

private theorem coarse_eq_at {S : Rows e φ ψ d} {T : ℕ} {hT : 0 < T} {u v : ZMod p}
    (hb : S.bins T hT u = S.bins T hT v) (j : Fin d) (l : Fin b) :
    coarse T (S.phase u j l) = coarse T (S.phase v j l) :=
  congrArg Fin.val (congrFun (congrFun hb j) l)

private theorem samples_sub_eq (S : Rows e φ ψ d) {T : ℕ} {hT : 0 < T} {u v : ZMod p}
    (hb : S.bins T hT u = S.bins T hT v) (j : Fin d) :
    S.samples T u j - S.samples T v j =
      (T : ZMod r) * S.L (fun l ↦ (phaseDiff S u v j l : ZMod r)) := by
  change S.L _ - S.L _ = _
  rw [← map_sub]
  calc
    _ = S.L ((T : ZMod r) • fun l ↦ (phaseDiff S u v j l : ZMod r)) := by
      apply congrArg S.L
      funext l
      simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, phaseDiff, Int.coe_castRingHom,
        Int.cast_sub, Int.cast_mul, Int.cast_natCast] using
        congrArg (Int.castRingHom (ZMod r)) (resid_sub_of_coarse_eq (coarse_eq_at hb j l))
    _ = _ := S.L.map_smul _ _

/-- Pullback of a multiple of basis evaluation is evaluation after multiplication. -/
private theorem cast_mulVec_of_eval {δ : Fin b → ℤ} {c : ZMod p}
    (hδ : ∀ l, (δ l : ZMod p) = c * φ (e l)) (A : R) (i : Fin b) :
    ((mulMat e A).mulVec δ i : ZMod p) = c * (φ A * φ (e i)) := by
  have he : (∑ l, (mulMat e A i l : ZMod p) * φ (e l)) = φ A * φ (e i) := by
    simpa only [mulMat, map_sum, zsmul_eq_mul, map_mul, map_intCast] using
      congrArg φ (e.sum_repr (A * e i))
  simp only [Matrix.mulVec_apply_eq_sum, Int.cast_sum, Int.cast_mul, hδ]
  rw [← he, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ mul_left_comm ..

private theorem apply_cast_mulVec (S : Rows e φ ψ d) (A : R) (δ : Fin b → ℤ) :
    S.L (fun i ↦ ((mulMat e A).mulVec δ i : ZMod r)) = ψ A * S.L (fun l ↦ (δ l : ZMod r)) := by
  rw [← S.equivariance]
  exact congrArg S.L (funext ((Int.castRingHom (ZMod r)).map_mulVec (mulMat e A) δ))

/-- If both pairs of symmetric endpoints share bins, their sample differences commute
with multiplication by the opposite branch coefficients. -/
theorem samples_commute (S : Rows e φ ψ d) (T B : ℕ) (hT : 0 < T) (hBT : 2 * B < T)
    (P Q : R) (hP : ∀ i, (∑ l, (mulMat e P i l).natAbs) ≤ B)
    (hQ : ∀ i, (∑ l, (mulMat e Q i l).natAbs) ≤ B) (X W : ZMod p)
    (hbP : S.bins T hT (X + φ P * W) = S.bins T hT (X - φ P * W))
    (hbQ : S.bins T hT (X + φ Q * W) = S.bins T hT (X - φ Q * W)) :
    (ψ Q) • (S.samples T (X + φ P * W) - S.samples T (X - φ P * W)) =
      (ψ P) • (S.samples T (X + φ Q * W) - S.samples T (X - φ Q * W)) := by
  funext j
  let u (A : R) := X + φ A * W
  let v (A : R) := X - φ A * W
  let δ (A : R) := phaseDiff S (u A) (v A) j
  have hshort (A : R) (hb : S.bins T hT (u A) = S.bins T hT (v A)) (l : Fin b) :
      T * (δ A l).natAbs < p := short_of_coarse_eq (coarse_eq_at hb j l)
  have hcast (A : R) (l : Fin b) : (δ A l : ZMod p) = (2 * S.a j * φ A * W) * φ (e l) := by
    simp only [δ, phaseDiff, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, phase, u, v]
    ring
  -- First commute the two pullbacks modulo p, then lift by the strict size bound.
  have hint : (mulMat e Q).mulVec (δ P) = (mulMat e P).mulVec (δ Q) := by
    apply mulVec_eq_of_short_zmod_eq hBT hQ hP (hshort P hbP) (hshort Q hbQ)
    intro i
    rw [cast_mulVec_of_eval (hcast P), cast_mulVec_of_eval (hcast Q)]
    ring
  -- Now change characteristic: row equivariance reads the lifted identity in ZMod r.
  have hL : ψ Q * S.L (fun l ↦ (δ P l : ZMod r)) = ψ P * S.L (fun l ↦ (δ Q l : ZMod r)) := by
    rw [← apply_cast_mulVec S Q (δ P), ← apply_cast_mulVec S P (δ Q), hint]
  change ψ Q * (S.samples T (u P) j - S.samples T (v P) j) =
    ψ P * (S.samples T (u Q) j - S.samples T (v Q) j)
  rw [samples_sub_eq S hbP j, samples_sub_eq S hbQ j, mul_left_comm (ψ Q), mul_left_comm (ψ P)]
  exact congrArg (fun z : ZMod r ↦ (T : ZMod r) * z) hL

end Erdos66.Branch.Rows
