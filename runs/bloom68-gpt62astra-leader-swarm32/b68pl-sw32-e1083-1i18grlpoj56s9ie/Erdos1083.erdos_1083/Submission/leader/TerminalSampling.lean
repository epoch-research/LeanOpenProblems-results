import Submission.RegularTerminal
import Submission.ExceptionalTerminal

/-! Terminal charges for the weighted component recursion.  The sampling inequality
may be supplied either by ordinary point selectors or by selectors along whole rays.
It is tested in the source coordinates via any affine coordinate recovery; all
normalization and field-degree comparisons take place in the moving chart quotient.
For a rank-defective leaf, only the number of labels on its single geometrically
classified carrier is used.  The coefficient is uniform over all leaf dimensions. -/
namespace Erdos1083.TerminalSampling
open MvPolynomial Module KummerPieces
noncomputable section

variable {k σ ρ : Type*} [Field k] [Fintype σ]
local notation "S" => MvPolynomial σ k

abbrev Hilb {τ A : Type*} [CommRing A] [Algebra k A]
    (φ : MvPolynomial τ k →ₐ[k] A) (s : ℕ) : ℕ :=
  finrank k ((restrictTotalDegree τ k s).map φ.toLinearMap)

/-- Interpret a physical test in chart coordinates, and restrict it to a candidate leaf. -/
def physical (I : Ideal S) (r : ρ → S) : MvPolynomial ρ k →ₐ[k] S ⧸ I :=
  (Ideal.Quotient.mkₐ k I).comp (aeval r)

omit [Fintype σ] in
/-- If the leaf owns a sample, every relation on its recovered physical coordinates
holds on that sample, even for a sample with values in a function ring. -/
theorem ker_physical_le {A : Type*} [CommRing A] [Algebra k A]
    (I : Ideal S) (r : ρ → S) (e : S →ₐ[k] A) (he : I ≤ RingHom.ker e.toRingHom) :
    RingHom.ker (physical I r).toRingHom ≤ RingHom.ker (e.comp (aeval r)).toRingHom := by
  intro p hp
  exact he (Ideal.Quotient.eq_zero_iff_mem.mp hp)

/-- Rank can only decrease under affine pullback, including rectangular coordinate
recovery maps and affine translations for the Kummer shift. -/
theorem physical_hilb_le (I : Ideal S) (r : ρ → S) (hr : ∀ i, (r i).totalDegree ≤ 1)
    {s t : ℕ} (hst : s ≤ t) : Hilb (physical I r) s ≤ Hilb (Ideal.Quotient.mkₐ k I) t := by
  apply Submodule.finrank_mono
  rintro _ ⟨p,hp,rfl⟩
  refine ⟨aeval r p,?_,rfl⟩
  exact (mem_restrictTotalDegree ..).mpr (((FiberRank.subst_totalDegree_le r hr p).trans
    ((mem_restrictTotalDegree ..).mp hp)).trans hst)

/-- The light projection acts on the coordinates of the actual leaf function field. -/
structure LightChart (I : Ideal S) [I.IsPrime] (w : σ → ℕ) (j : ℕ) where
  base : Fin j → S
  light : ∀ i, (lift w (base i)).totalDegree ≤ 1
  independent : AlgebraicIndependent k (genericEval (L := NormField.funcField k I) I ∘ base)
  finite : FiniteDimensional (lightBase (L := NormField.funcField k I) I base) (NormField.funcField k I)
  scaled : ∀ u i, IsIntegral (LinearNormalization.scaledAdjoin (K := k) u
    (genericEval (L := NormField.funcField k I) I ∘ base))
    (u * genericEval (L := NormField.funcField k I) I (X i))

/-- Independent light coordinates on a deficient leaf; no integral-projection assumption. -/
structure LightTrace (I : Ideal S) [I.IsPrime] (w : σ → ℕ) (r : ℕ) where
  base : Fin r → S
  light : ∀ i, (lift w (base i)).totalDegree ≤ 1
  independent : AlgebraicIndependent k (genericEval (L := NormField.funcField k I) I ∘ base)

/-- A common coefficient valid independently of the particular leaf and the scale `D`. -/
def boundCoeff (ambient hiddenN C mult : ℕ) : ℕ :=
  mult * ((C+1)^ambient + ExceptionalTerminal.coeff ambient hiddenN)

private theorem scale_simplex {s C D j ambient : ℕ} (hs : s ≤ C*D) (hD : 1 ≤ D) (hj : j ≤ ambient) :
    (s+j).choose j ≤ (C+1)^ambient * D^j := by
  have h : s+1 ≤ (C+1)*D := by rw [Nat.add_mul, Nat.one_mul]; omega
  calc
    _ ≤ (s+1)^j := Nat.choose_add_le_add_one_pow ..
    _ ≤ ((C+1)*D)^j := Nat.pow_le_pow_left h _
    _ = _ := mul_pow ..
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.succ_pos _) hj)

variable [IsAlgClosed k] [CharZero k]

/-- The regular case, in the `ht` format of the descending charge argument. The
multiplicity can be the clipped ray multiplicity even when rays are repeated. -/
theorem regular_charge (I : Ideal S) [I.IsPrime] (w : σ → ℕ) (hw : ∀ i, 0 < w i)
    (hIw : ∀ i, w i ≠ 1 → X i ∉ I) {j D hiddenN ambient C dκ mult bag toll s : ℕ}
    (hD : 1 ≤ D) (hj : j ≤ ambient) (hs : s ≤ C*D)
    (U : ∀ n, finrank k (ordinaryValues (zeroLocus k (I.map (lift w).toRingHom)) n) ≤
      dκ * (n+j).choose j) (A : LightChart I w j)
    (hbag : bag*toll ≤ mult * Hilb (Ideal.Quotient.mkₐ k I) s) :
    bag * ((∏ i, w i)*toll) ≤ boundCoeff ambient hiddenN C mult * dκ * D^j := by
  let L := NormField.funcField k I
  let : FiniteDimensional (lightBase (L := L) I A.base) L := A.finite
  have h' := RegularTerminal.occupancy (L:=L) I w hw hIw A.base A.light A.independent
    (RegularTerminal.transfers_of_scaledAdjoin A.scaled)
    (fun n => by simpa only [Fintype.card_fin] using U n) s
  rw [RegularTerminal.ordinary_eq_quotient] at h'
  simp only [Fintype.card_fin] at h'
  calc
    _ = (∏ i, w i) * (bag*toll) := by ac_rfl
    _ ≤ (∏ i, w i) * (mult * Hilb (Ideal.Quotient.mkₐ k I) s) := Nat.mul_le_mul_left _ hbag
    _ = mult * ((∏ i, w i) * Hilb (Ideal.Quotient.mkₐ k I) s) := mul_left_comm ..
    _ ≤ mult * (dκ * (s+j).choose j) := Nat.mul_le_mul_left _ h'
    _ ≤ mult * (dκ * ((C+1)^ambient * D^j)) := by gcongr; exact scale_simplex hs hD hj
    _ = (mult * (C+1)^ambient) * dκ * D^j := by ac_rfl
    _ ≤ _ := by unfold boundCoeff; gcongr; exact Nat.le_add_right ..

/-- The uniform stationary charge, for either type of leaf. A (point or ray) rank lower
at affine-recovered coordinates pays the regular branch. One-carrier clipping pays
the other branch. No implicit base-change, ramification, or asymptotic charge is used. -/
theorem charge (I : Ideal S) [I.IsPrime] (w : σ → ℕ) (hw : ∀ i, 0 < w i)
    (hIw : ∀ i, w i ≠ 1 → X i ∉ I) {j D hiddenN ambient C dκ mult bag toll s : ℕ}
    (hD : 1 ≤ D) (hj : j ≤ ambient) (hoff : ∑ i, (w i-1) ≤ hiddenN*D) (hs : s ≤ C*D)
    (U : ∀ n, finrank k (ordinaryValues (zeroLocus k (I.map (lift w).toRingHom)) n) ≤
      dκ * (n+j).choose j) (r : ρ → S) (hr : ∀ i, (r i).totalDegree ≤ 1)
    (hreg : bag*toll ≤ mult*Hilb (physical I r) s)
    (cases : Nonempty (LightChart I w j) ∨ (Nonempty (LightTrace I w (j-1)) ∧
      bag*toll ≤ mult*D^(j-1))) :
    bag * ((∏ i, w i)*toll) ≤ boundCoeff ambient hiddenN C mult * dκ * D^j := by
  rcases cases with h|h
  · rcases h with ⟨A⟩
    exact regular_charge I w hw hIw hD hj hs U A
      (hreg.trans (Nat.mul_le_mul_left _ (physical_hilb_le I r hr le_rfl)))
  · rcases h with ⟨⟨B⟩, hbag⟩
    have h := ExceptionalTerminal.occupancy (L := NormField.funcField k I) I w hIw
      B.base B.light B.independent (Fintype.card_fin _) hD hoff U hbag
    calc
      _ = (∏ i, w i)*toll*bag := by ac_rfl
      _ ≤ _ := h
      _ ≤ _ := by
        unfold boundCoeff
        gcongr
        exact (ExceptionalTerminal.coeff_mono hj le_rfl).trans (Nat.le_add_left ..)
end
end Erdos1083.TerminalSampling
