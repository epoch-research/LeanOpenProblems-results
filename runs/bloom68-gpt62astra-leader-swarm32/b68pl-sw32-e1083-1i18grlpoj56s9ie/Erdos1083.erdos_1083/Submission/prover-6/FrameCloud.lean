import Submission.KummerFrameCut
import Submission.ReducedUnion
import Submission.LocalCharge

/-! # Frame Cloud and its supporting estimates -/

section File_RegularTerminal
/-  # Hilbert bounds on a regular terminal component -/
namespace Erdos1083.RegularTerminal
noncomputable section
open MvPolynomial Module KummerPieces
open scoped NormField
section Transfers
variable {k L σ τ : Type*} [Field k] [CommRing L] [Algebra k L]
theorem transfers_of_scaled_mem {x : σ → L} {y : τ → L}
    (h : ∀ (u : L) (S : Subalgebra k L), u ∈ S → (∀ j, u * y j ∈ S) →
      ∀ i, IsIntegral S (u * x i)) : Chardin.Transfers (K := k) x y := by
  intro S u hu hy i
  let B := (integralClosure S L).restrictScalars k
  have hu' : u ∈ B := isIntegral_algebraMap (x := (⟨u, hu⟩ : S))
  have h' : IsIntegral (integralClosure S L) (u * x i) := h u B hu' hy i
  exact isIntegral_trans (R := S) (A := integralClosure S L) _ h'
theorem transfers_of_scaledAdjoin {x : σ → L} {y : τ → L}
    (h : ∀ u i, IsIntegral (LinearNormalization.scaledAdjoin (K := k) u y) (u * x i)) :
    Chardin.Transfers (K := k) x y := by
  apply transfers_of_scaled_mem
  intro u S hu hy i
  have hle : LinearNormalization.scaledAdjoin (K := k) u y ≤ S := by
    apply Algebra.adjoin_le
    rintro _ (rfl | ⟨j, rfl⟩)
    · exact hu
    · exact hy j
  exact (h u i).map_of_comp_eq (T := S) (Subalgebra.inclusion hle) (RingHom.id _) rfl
end Transfers
section Fields
variable {k L σ τ : Type*} [Field k] [Field L] [Algebra k L] [Finite σ] [Fintype τ]
theorem field_hilbert_upper [Infinite k] (x : σ → L) (y : τ → L)
    (hy : AlgebraicIndependent k y) [FiniteDimensional (NormField.base k y) L]
    (T : Chardin.Transfers (K := k) x y) (s : ℕ) :
    finrank k ((restrictTotalDegree σ k s).map (aeval x).toLinearMap) ≤
      finrank (NormField.base k y) L * (s + Fintype.card τ).choose (Fintype.card τ) := by
  let F := NormField.base k y
  let : IsFractionRing (MvPolynomial τ k) F := NormField.fractionBase k y hy
  let : Algebra (MvPolynomial τ k) L := (aeval y).toRingHom.toAlgebra
  let : IsScalarTower (MvPolynomial τ k) F L :=
    .of_algebraMap_eq fun p => (NormField.coe_polyMap k y p).symm
  have hT : Chardin.Transfers (K := k) x (fun j : τ => algebraMap (MvPolynomial τ k) L (X j)) := by
    change Chardin.Transfers x (fun j : τ => aeval y (X j : MvPolynomial τ k))
    simpa only [aeval_X] using T
  simpa only [Nat.add_comm s (Fintype.card τ), Nat.choose_symm_add (a := Fintype.card τ) (b := s)]
    using Chardin.hilbert_le_of_transfers (F := F) x hT s
end Fields
section Locus
variable {σ k : Type*} [Fintype σ] [Field k]
theorem ordinary_eq_quotient [IsAlgClosed k] (I : Ideal (MvPolynomial σ k)) [I.IsPrime] (s : ℕ) :
    finrank k (ordinaryValues (zeroLocus k I) s) =
      finrank k ((restrictTotalDegree σ k s).map (Ideal.Quotient.mkₐ k I).toLinearMap) := by
  let E := Ideal.Quotient.liftₐ I (evalSet (zeroLocus k I)) fun p hp =>
    funext fun z => z.property p hp
  have hE : Function.Injective E := by
    apply (injective_iff_map_eq_zero E).mpr
    intro a ha
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective k I a
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [← IsPrime.vanishingIdeal_zeroLocus (K := k) I]
    intro z hz
    exact congrFun ha ⟨z, hz⟩
  let V := (restrictTotalDegree σ k s).map (Ideal.Quotient.mkₐ k I).toLinearMap
  have hV : V.map E.toLinearMap = ordinaryValues (zeroLocus k I) s := by
    dsimp only [V]
    rw [← Submodule.map_comp]
    rfl
  rw [← hV]
  exact (V.equivMapOfInjective E.toLinearMap hE).finrank_eq.symm
end Locus
open Filter Topology in
theorem le_of_shifted_choose {a d r c : ℕ}
    (h : ∀ t : ℕ, a * (t + r).choose r ≤ d * (t + c + r).choose r) : a ≤ d := by
  have hpow (t : ℕ) : a * (t + 1) ^ r ≤ d * (t + c + r) ^ r := by
    calc
      _ ≤ a * (t + 1).ascFactorial r := Nat.mul_le_mul_left a (Nat.pow_succ_le_ascFactorial _ r)
      _ = r.factorial * (a * (t + r).choose r) := by
        rw [Nat.ascFactorial_eq_factorial_mul_choose, mul_left_comm a]
      _ ≤ r.factorial * (d * (t + c + r).choose r) := Nat.mul_le_mul_left _ (h t)
      _ = d * (t + c + 1).ascFactorial r := by
        rw [Nat.ascFactorial_eq_factorial_mul_choose, mul_left_comm d]
      _ ≤ _ := Nat.mul_le_mul_left d (Nat.ascFactorial_le_pow_add _ r)
  have hlim : Tendsto (fun t : ℕ => (((t + c + r : ℕ) : ℝ) / (t + 1 : ℕ))) atTop (𝓝 1) := by
    simpa only [Nat.cast_add, Nat.cast_one, one_mul, add_comm (1 : ℝ), add_comm ((c : ℝ) + r),
      ← add_assoc, div_one] using
      (tendsto_add_mul_div_add_mul_atTop_nhds ((c : ℝ) + r) 1 1 (d := 1) one_ne_zero)
  have hle : (a : ℝ) ≤ (d : ℝ) * (1 : ℝ) ^ r := by
    apply ge_of_tendsto' ((hlim.pow r).const_mul (d : ℝ))
    intro t
    have hp : 0 < ((t + 1 : ℕ) : ℝ) ^ r := by positivity
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ hp]
    exact_mod_cast hpow t
  simpa using hle
section Prime
variable {k σ τ L : Type*} [Field k] [Fintype σ] [Fintype τ] [Field L] [Algebra k L]
variable (I : Ideal (MvPolynomial σ k)) [I.IsPrime]
variable [Algebra (MvPolynomial σ k ⧸ I) L] [IsScalarTower k (MvPolynomial σ k ⧸ I) L]
variable [IsFractionRing (MvPolynomial σ k ⧸ I) L]
omit [I.IsPrime] in
theorem quotient_upper [Infinite k] (b : τ → MvPolynomial σ k)
    (hy : AlgebraicIndependent k (fun j => genericEval (L := L) I (b j)))
    [FiniteDimensional (lightBase (L := L) I b) L]
    (T : Chardin.Transfers (K := k) (fun i => genericEval (L := L) I (X i))
      (fun j => genericEval (L := L) I (b j))) (s : ℕ) :
    finrank k ((restrictTotalDegree σ k s).map (Ideal.Quotient.mkₐ k I).toLinearMap) ≤
      finrank (lightBase (L := L) I b) L * (s + Fintype.card τ).choose (Fintype.card τ) := by
  let ψ := genericEval (L := L) I
  let x : σ → L := fun i => ψ (X i)
  let φ := IsScalarTower.toAlgHom k (MvPolynomial σ k ⧸ I) L
  let V := (restrictTotalDegree σ k s).map (Ideal.Quotient.mkₐ k I).toLinearMap
  have hφ : Function.Injective φ := IsFractionRing.injective _ _
  have he : (aeval x : MvPolynomial σ k →ₐ[k] L) = ψ := by ext i; exact aeval_X x i
  have hV : V.map φ.toLinearMap = (restrictTotalDegree σ k s).map (aeval x).toLinearMap := by
    dsimp only [V]
    rw [← Submodule.map_comp, he]
    rfl
  have h := (V.equivMapOfInjective φ.toLinearMap hφ).finrank_eq
  rw [hV] at h
  exact h.trans_le (field_hilbert_upper x _ hy T s)
theorem ordinary_upper [IsAlgClosed k] (b : τ → MvPolynomial σ k)
    (hy : AlgebraicIndependent k (fun j => genericEval (L := L) I (b j)))
    [FiniteDimensional (lightBase (L := L) I b) L]
    (T : Chardin.Transfers (K := k) (fun i => genericEval (L := L) I (X i))
      (fun j => genericEval (L := L) I (b j))) (s : ℕ) :
    finrank k (ordinaryValues (zeroLocus k I) s) ≤
      finrank (lightBase (L := L) I b) L * (s + Fintype.card τ).choose (Fintype.card τ) := by
  rw [ordinary_eq_quotient]
  exact quotient_upper I b hy T s
theorem lift_degree_le [IsAlgClosed k] [CharZero k]
    (w : σ → ℕ) (hw : ∀ i, 0 < w i) (hIw : ∀ i, w i ≠ 1 → X i ∉ I)
    (b : τ → MvPolynomial σ k) (hb : ∀ j, (lift w (b j)).totalDegree ≤ 1)
    (hy : AlgebraicIndependent k (fun j => genericEval (L := L) I (b j)))
    [FiniteDimensional (lightBase (L := L) I b) L] {dκ : ℕ}
    (U : ∀ t : ℕ, finrank k (ordinaryValues (zeroLocus k (I.map (lift w).toRingHom)) t) ≤
      dκ * (t + Fintype.card τ).choose (Fintype.card τ)) :
    (∏ i, w i) * finrank (lightBase (L := L) I b) L ≤ dκ := by
  obtain ⟨c, hc⟩ := lightBase_lift_lower (L := L) I w hw hIw b hb hy
  exact le_of_shifted_choose (c := c) fun t => (hc t).trans (U (t + c))
theorem occupancy [IsAlgClosed k] [CharZero k]
    (w : σ → ℕ) (hw : ∀ i, 0 < w i) (hIw : ∀ i, w i ≠ 1 → X i ∉ I)
    (b : τ → MvPolynomial σ k) (hb : ∀ j, (lift w (b j)).totalDegree ≤ 1)
    (hy : AlgebraicIndependent k (fun j => genericEval (L := L) I (b j)))
    [FiniteDimensional (lightBase (L := L) I b) L]
    (T : Chardin.Transfers (K := k) (fun i => genericEval (L := L) I (X i))
      (fun j => genericEval (L := L) I (b j))) {dκ : ℕ}
    (U : ∀ t : ℕ, finrank k (ordinaryValues (zeroLocus k (I.map (lift w).toRingHom)) t) ≤
      dκ * (t + Fintype.card τ).choose (Fintype.card τ)) (s : ℕ) :
    (∏ i, w i) * finrank k (ordinaryValues (zeroLocus k I) s) ≤
      dκ * (s + Fintype.card τ).choose (Fintype.card τ) := by
  calc
    _ ≤ _ := Nat.mul_le_mul_left (∏ i, w i) (ordinary_upper I b hy T s)
    _ = _ := (Nat.mul_assoc ..).symm
    _ ≤ _ := Nat.mul_le_mul_right _ (lift_degree_le I w hw hIw b hb hy U)
end Prime
end
end Erdos1083.RegularTerminal
end File_RegularTerminal

section File_ExceptionalTerminal
/-  # A finite-scale bound on an exceptional terminal component -/
namespace Erdos1083.ExceptionalTerminal
noncomputable section
open MvPolynomial Module KummerPieces
def coeff (j hiddenN : ℕ) : ℕ := (j - 1).factorial * (hiddenN + 2) ^ j
theorem coeff_mono {j d h H : ℕ} (hj : j ≤ d) (hh : h ≤ H) : coeff j h ≤ coeff d H :=
  Nat.mul_le_mul (Nat.factorial_le (Nat.sub_le_sub_right hj 1))
    ((Nat.pow_le_pow_left (Nat.add_le_add_right hh 2) j).trans
      (Nat.pow_le_pow_right (by omega : 0 < H + 2) hj))
private theorem pow_le_factorial_mul_simplex (t r : ℕ) :
    t ^ r ≤ r.factorial * (t + r).choose r := calc
  t ^ r ≤ (t + 1) ^ r := Nat.pow_le_pow_left (Nat.le_succ t) r
  _ ≤ (t + 1).ascFactorial r := Nat.pow_succ_le_ascFactorial _ _
  _ = _ := Nat.ascFactorial_eq_factorial_mul_choose _ _
section Prime
variable {k σ τ L : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Fintype σ] [Fintype τ]
variable [Field L] [Algebra k L] (I : Ideal (MvPolynomial σ k)) [I.IsPrime]
variable [Algebra (MvPolynomial σ k ⧸ I) L] [IsScalarTower k (MvPolynomial σ k ⧸ I) L]
variable (w : σ → ℕ) (hIw : ∀ i, w i ≠ 1 → X i ∉ I)
variable (b : τ → MvPolynomial σ k) (hb : ∀ a, (lift w (b a)).totalDegree ≤ 1)
variable (hu : AlgebraicIndependent k (fun a => genericEval (L := L) I (b a)))
include hIw hb hu
theorem lift_simplex_lower (t : ℕ) :
    (∏ i, w i) * (t + Fintype.card τ).choose (Fintype.card τ) ≤
      finrank k (ordinaryValues (zeroLocus k (I.map (lift w).toRingHom))
        (t + ∑ i, (w i - 1))) := by
  classical
  by_cases hzero : ∏ i, w i = 0
  · simp [hzero]
  have hw (i : σ) : 0 < w i :=
    Nat.pos_of_ne_zero fun hi => hzero (Finset.prod_eq_zero (Finset.mem_univ i) hi)
  let ψ := genericEval (L := L) I
  let Y := zeroLocus k I ∩ {y | offBranch w y}
  have hker : RingHom.ker (evalSet Y).toRingHom ≤ RingHom.ker ψ.toRingHom := by
    rw [show RingHom.ker (evalSet Y).toRingHom = I from ker_offBranch_locus I w hIw]
    intro p hp
    change algebraMap (MvPolynomial σ k ⧸ I) L (Ideal.Quotient.mk I p) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero]
  have hs := choose_weighted_slice_lower (F := L) ψ Y hker w hw b hb (fun a => ψ (b a)) hu
    (fun _ => rfl) (fun _ : Unit => (1 : MvPolynomial σ k)) 0 t (fun _ => by simp)
    (linearIndependent_unique_iff.mpr (by simp))
  rw [Nat.zero_add, Fintype.card_unit, one_mul] at hs
  have hs' : (t + Fintype.card τ).choose (Fintype.card τ) ≤
      finrank k (weightedValues Y w 0 t) := by
    simpa only [Nat.add_comm t (Fintype.card τ),
      Nat.choose_symm_add (a := Fintype.card τ) (b := t)] using hs
  rw [zeroLocus_map_lift]
  exact (Nat.mul_le_mul_left _ hs').trans
    ((mul_finrank_weighted_le_lift_offBranch Y w hw (fun _ hy => hy.2) t).trans
      (finrank_ordinaryValues_mono (Set.preimage_mono (Set.inter_subset_left (s := zeroLocus k I))) _))
variable {j D hiddenN dκ : ℕ}
variable (hcard : Fintype.card τ = j - 1) (hD : 1 ≤ D)
variable (hoff : ∑ i, (w i - 1) ≤ hiddenN * D)
include hcard hD hoff
theorem finite_scale_at
    (hκD : finrank k (ordinaryValues (zeroLocus k (I.map (lift w).toRingHom))
      (D + ∑ i, (w i - 1))) ≤ dκ * ((D + ∑ i, (w i - 1)) + j).choose j) :
    (∏ i, w i) * D ^ (j - 1) ≤ coeff j hiddenN * dκ * D ^ j := by
  let s := ∑ i, (w i - 1)
  have hchoose : (∏ i, w i) * (D + (j - 1)).choose (j - 1) ≤ dκ * (D + s + j).choose j := by
    rw [← hcard]
    exact (lift_simplex_lower I w hIw b hb hu D).trans hκD
  have hscale : D + s + 1 ≤ (hiddenN + 2) * D := by
    change s ≤ hiddenN * D at hoff
    rw [Nat.add_mul, Nat.two_mul]
    omega
  have hupp := (Nat.choose_add_le_add_one_pow (D + s) j).trans (Nat.pow_le_pow_left hscale j)
  calc
    _ ≤ (∏ i, w i) * ((j - 1).factorial * (D + (j - 1)).choose (j - 1)) :=
      Nat.mul_le_mul_left _ (pow_le_factorial_mul_simplex _ _)
    _ = (j - 1).factorial * ((∏ i, w i) * (D + (j - 1)).choose (j - 1)) := mul_left_comm ..
    _ ≤ (j - 1).factorial * (dκ * ((hiddenN + 2) * D) ^ j) :=
      Nat.mul_le_mul_left _ (hchoose.trans (Nat.mul_le_mul_left dκ hupp))
    _ = coeff j hiddenN * dκ * D ^ j := by unfold coeff; rw [mul_pow]; ac_rfl
variable (hκup : ∀ t : ℕ, finrank k (ordinaryValues (zeroLocus k (I.map (lift w).toRingHom)) t) ≤
  dκ * (t + j).choose j)
include hκup
theorem finite_scale :
    (∏ i, w i) * D ^ (j - 1) ≤ coeff j hiddenN * dκ * D ^ j :=
  finite_scale_at I w hIw b hb hu hcard hD hoff (hκup _)
theorem occupancy {bag mult toll : ℕ} (hbag : bag * toll ≤ mult * D ^ (j - 1)) :
    (∏ i, w i) * toll * bag ≤ mult * coeff j hiddenN * dκ * D ^ j := calc
  _ = (∏ i, w i) * (bag * toll) := by ac_rfl
  _ ≤ (∏ i, w i) * (mult * D ^ (j - 1)) := Nat.mul_le_mul_left _ hbag
  _ = mult * ((∏ i, w i) * D ^ (j - 1)) := mul_left_comm ..
  _ ≤ mult * (coeff j hiddenN * dκ * D ^ j) :=
    Nat.mul_le_mul_left _ (finite_scale I w hIw b hb hu hcard hD hoff hκup)
  _ = _ := by ac_rfl
end Prime
end
end Erdos1083.ExceptionalTerminal
end File_ExceptionalTerminal

section File_TerminalSampling
/-  Terminal charges for the weighted component recursion.  The sampling inequality -/
namespace Erdos1083.TerminalSampling
open MvPolynomial Module KummerPieces
noncomputable section
variable {k σ ρ : Type*} [Field k] [Fintype σ]
local notation "S" => MvPolynomial σ k
abbrev Hilb {τ A : Type*} [CommRing A] [Algebra k A]
    (φ : MvPolynomial τ k →ₐ[k] A) (s : ℕ) : ℕ :=
  finrank k ((restrictTotalDegree τ k s).map φ.toLinearMap)
def physical (I : Ideal S) (r : ρ → S) : MvPolynomial ρ k →ₐ[k] S ⧸ I :=
  (Ideal.Quotient.mkₐ k I).comp (aeval r)
omit [Fintype σ] in
theorem ker_physical_le {A : Type*} [CommRing A] [Algebra k A]
    (I : Ideal S) (r : ρ → S) (e : S →ₐ[k] A) (he : I ≤ RingHom.ker e.toRingHom) :
    RingHom.ker (physical I r).toRingHom ≤ RingHom.ker (e.comp (aeval r)).toRingHom := by
  intro p hp
  exact he (Ideal.Quotient.eq_zero_iff_mem.mp hp)
theorem physical_hilb_le (I : Ideal S) (r : ρ → S) (hr : ∀ i, (r i).totalDegree ≤ 1)
    {s t : ℕ} (hst : s ≤ t) : Hilb (physical I r) s ≤ Hilb (Ideal.Quotient.mkₐ k I) t := by
  apply Submodule.finrank_mono
  rintro _ ⟨p,hp,rfl⟩
  refine ⟨aeval r p,?_,rfl⟩
  exact (mem_restrictTotalDegree ..).mpr (((FiberRank.subst_totalDegree_le r hr p).trans
    ((mem_restrictTotalDegree ..).mp hp)).trans hst)
structure LightChart (I : Ideal S) [I.IsPrime] (w : σ → ℕ) (j : ℕ) where
  base : Fin j → S
  light : ∀ i, (lift w (base i)).totalDegree ≤ 1
  independent : AlgebraicIndependent k (genericEval (L := NormField.funcField k I) I ∘ base)
  finite : FiniteDimensional (lightBase (L := NormField.funcField k I) I base) (NormField.funcField k I)
  scaled : ∀ u i, IsIntegral (LinearNormalization.scaledAdjoin (K := k) u
    (genericEval (L := NormField.funcField k I) I ∘ base))
    (u * genericEval (L := NormField.funcField k I) I (X i))
structure LightTrace (I : Ideal S) [I.IsPrime] (w : σ → ℕ) (r : ℕ) where
  base : Fin r → S
  light : ∀ i, (lift w (base i)).totalDegree ≤ 1
  independent : AlgebraicIndependent k (genericEval (L := NormField.funcField k I) I ∘ base)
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
end File_TerminalSampling

section File_WeightedDegree
/-  # Weighted degree on a prime via the whole Kummer preimage -/
namespace Erdos1083.Affine
open Module MvPolynomial KummerPieces BezoutCut
section Integral
variable {k σ τ : Type*} [Field k] [Fintype τ]
variable (φ : MvPolynomial σ k →ₐ[k] MvPolynomial τ k) (hi : Function.Injective φ) (hint : φ.IsIntegral)
variable (I : Ideal (MvPolynomial σ k)) [I.IsPrime]
include hi hint
omit [Fintype τ] in
theorem dim_component_map {q : Ideal (MvPolynomial τ k)} (hq : q ∈ (I.map φ.toRingHom).minimalPrimes) :
    dim k q = dim k I := by
  let R := MvPolynomial σ k
  let T := MvPolynomial τ k
  let : Algebra R T := φ.toRingHom.toAlgebra
  have hint' : Algebra.IsIntegral R T := ⟨hint⟩
  have hfaith : FaithfulSMul R T := (faithfulSMul_iff_algebraMap_injective R T).mpr hi
  have hsc : IsScalarTower k R T := IsScalarTower.of_algebraMap_eq fun c => (φ.commutes c).symm
  have hq' : q.IsPrime := hq.isPrime
  have hu : q.under R = I := under_eq_of_mem_components hq
  exact (dim_under (R := R) k q).symm.trans (congrArg (dim k) hu)
theorem hilb_liftWeight_upper [Infinite k] (D : ℕ) :
    hilb (I.map φ.toRingHom).radical D ≤ liftWeight φ.toRingHom degree I *
      (D+dim k I).choose (dim k I) := by
  unfold liftWeight
  rw [Finset.sum_mul]
  refine (hilb_radical_le_sum_components _ _).trans (Finset.sum_le_sum fun Q hQ => ?_)
  have h := mem_components.mp hQ
  have : Q.IsPrime := h.isPrime
  simpa only [dim_component_map φ hi hint I h] using (hasDegree_of_prime Q).upper D
end Integral
variable {k σ τ L : Type*} [Field k] [Fintype σ] [IsAlgClosed k]
theorem ordinaryValues_eq_hilb_radical (J : Ideal (MvPolynomial σ k)) (D : ℕ) :
    finrank k (ordinaryValues (zeroLocus k J) D) = hilb J.radical D := by
  let φ := evalSet (zeroLocus k J)
  have hk : RingHom.ker φ.toRingHom = J.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := k) J]
    ext p
    constructor
    · intro hp y hy
      exact congrFun (show φ p = 0 from hp) ⟨y,hy⟩
    · intro hp
      change φ p = 0
      funext y
      exact hp y.val y.property
  rw [← hk]
  exact (hilb_ker_eq φ D).symm
variable (I : Ideal (MvPolynomial σ k)) [I.IsPrime] (w : σ → ℕ) (hw : ∀ i, 0 < w i)
include hw in
theorem kummer_values_upper (D : ℕ) :
    finrank k (ordinaryValues (zeroLocus k (I.map (lift w).toRingHom)) D) ≤
      liftWeight (lift w).toRingHom degree I * (D+dim k I).choose (dim k I) := by
  rw [ordinaryValues_eq_hilb_radical]
  obtain ⟨hi,hint⟩ := kummer_properties (lift (K:=k) w) w (fun _ => 0) hw (by simp)
  exact hilb_liftWeight_upper _ hi hint I D
variable [Fintype τ] [Field L] [Algebra k L]
variable [Algebra (MvPolynomial σ k ⧸ I) L] [IsScalarTower k (MvPolynomial σ k ⧸ I) L]
variable [IsFractionRing (MvPolynomial σ k ⧸ I) L]
end Erdos1083.Affine
end File_WeightedDegree

section File_KummerTerminal
/-  # Terminal charge for the visible/hidden Kummer lift -/
namespace Erdos1083.KummerTerminal
open MvPolynomial KummerPieces TerminalSampling
noncomputable section
abbrev weight (V H : Type*) (D : ℕ) : V ⊕ H → ℕ :=
  Sum.elim (fun _ : V => 1) (fun _ : H => D)
theorem weight_pos (V H : Type*) {D : ℕ} (hD : 1 ≤ D) : ∀ i, 0 < weight V H D i
  | .inl _ => Nat.zero_lt_one
  | .inr _ => hD
theorem weight_prod (V H : Type*) [Fintype V] [Fintype H] (D : ℕ) :
    (∏ i, weight V H D i) = D ^ Fintype.card H := by
  simp [Fintype.prod_sum_type, weight]
theorem weight_offset (V H : Type*) [Fintype V] [Fintype H] (D : ℕ) :
    (∑ i, (weight V H D i - 1)) = Fintype.card H * (D - 1) := by
  simp [Fintype.sum_sum_type, weight]
theorem weight_offset_le (V H : Type*) [Fintype V] [Fintype H] (D : ℕ) :
    (∑ i, (weight V H D i - 1)) ≤ Fintype.card H * D := by
  rw [weight_offset]; exact Nat.mul_le_mul_left _ (Nat.sub_le ..)
theorem dim_le_card {E σ : Type*} [Field E] [Fintype σ] (P : Ideal (MvPolynomial σ E)) :
    Affine.dim E P ≤ Fintype.card σ := by
  have h := trdeg_le_of_surjective (Ideal.Quotient.mkₐ E P) (Ideal.Quotient.mkₐ_surjective E P)
  simpa [Affine.dim] using Cardinal.toNat_le_toNat h (trdeg_lt_aleph0_of_finiteType (R := E))
abbrev coeff (visible hidden C mult : ℕ) : ℕ := boundCoeff (visible + hidden) hidden C mult
variable {E V H ρ : Type*} [Field E]
local notation "S" => MvPolynomial (V ⊕ H) E
theorem offBranch_iff (P : Ideal S) (D : ℕ) :
    (∀ i, weight V H D i ≠ 1 → X i ∉ P) ↔ (D ≠ 1 → ∀ i : H, X (.inr i) ∉ P) := by
  constructor
  · intro h hD i; exact h (.inr i) hD
  · intro h i hi
    cases i with
    | inl _ => exact (hi rfl).elim
    | inr i => exact h hi i
variable [Fintype V] [Fintype H]
abbrev liftDegree (D : ℕ) (P : Ideal S) : ℕ :=
  Affine.liftWeight (lift (weight V H D)).toRingHom Affine.degree P
variable [IsAlgClosed E] [CharZero E]
variable (P : Ideal (MvPolynomial (V ⊕ H) E)) [P.IsPrime] {D C mult bag toll s : ℕ}
local notation "w" => weight V H D
local notation "j" => Affine.dim E P
local notation "B" => coeff (Fintype.card V) (Fintype.card H) C mult
variable (hD : 1 ≤ D) (hIw : ∀ i, weight V H D i ≠ 1 → X i ∉ P)
variable (r : ρ → MvPolynomial (V ⊕ H) E) (hr : ∀ i, (r i).totalDegree ≤ 1) (hs : s ≤ C * D)
include hD hIw hr hs
theorem charge (hreg : bag * toll ≤ mult * Hilb (physical P r) s)
    (cases : Nonempty (LightChart P w j) ∨
      (Nonempty (LightTrace P w (j - 1)) ∧ bag * toll ≤ mult * D ^ (j - 1))) :
    bag * (D ^ Fintype.card H * toll) ≤ B * liftDegree D P * D ^ j := by
  have hw := weight_pos V H hD
  have h := TerminalSampling.charge P w hw hIw hD (dim_le_card P) (weight_offset_le V H D) hs
    (Affine.kummer_values_upper P w hw) r hr hreg cases
  simpa only [weight_prod, Fintype.card_sum] using h
theorem charge_ht (hreg : bag * toll ≤ mult * Hilb (physical P r) s)
    (cases : Nonempty (LightChart P w j) ∨
      (Nonempty (LightTrace P w (j - 1)) ∧ bag * toll ≤ mult * D ^ (j - 1))) :
    D ^ Fintype.card H * toll * bag ≤ B * D ^ j * liftDegree D P := by
  simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using charge P hD hIw r hr hs hreg cases
end
end Erdos1083.KummerTerminal
end File_KummerTerminal

section File_KummerMixed
/-  # Dimension-matched rank bounds with unequal parameter costs -/
namespace Erdos1083.KummerPieces
noncomputable section
open MvPolynomial Module
variable {k σ τ : Type*} [Field k] [Fintype σ] [Fintype τ]
omit [Fintype σ] in
theorem subst_totalDegree_weighted (a : τ → ℕ) (b : τ → MvPolynomial σ k)
    (hb : ∀ j, (b j).totalDegree ≤ a j) {p : MvPolynomial τ k} {t : ℕ}
    (hp : p ∈ weightedSpace a 0 t) : (aeval b p).totalDegree ≤ t := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  apply (totalDegree_finsetSum _ _).trans
  apply Finset.sup_le
  intro m hm
  change ((bind₁ b) (monomial m (coeff m p))).totalDegree ≤ t
  rw [bind₁_monomial]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, zero_add]
  apply (totalDegree_finsetProd _ _).trans
  have H : 0 + ∑ i, a i * m i ≤ t := hp hm
  rw [zero_add] at H
  apply le_trans _ H
  calc
    _ ≤ ∑ i ∈ m.support, a i * m i := by
      exact Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans <| by
        have := Nat.mul_le_mul_left (m i) (hb i)
        simpa only [Nat.mul_comm] using this
    _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
end
end Erdos1083.KummerPieces
end File_KummerMixed

section File_KummerShift
/-  # Uniform unramified coordinates for a finite incidence sample -/
namespace Erdos1083.KummerShift
noncomputable section
open MvPolynomial KummerPieces
variable {k K σ : Type*} [Field k] [Field K] [Algebra k K]
theorem bad_subsingleton (I : Ideal (MvPolynomial σ K)) (hI : I ≠ ⊤) (i : σ) :
    {a : k | X i - C (algebraMap k K a) ∈ I}.Subsingleton := by
  have : Nontrivial (MvPolynomial σ K ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  let φ := Ideal.Quotient.mkₐ K I
  intro a ha b hb
  have h (t : k) (ht : X i - C (algebraMap k K t) ∈ I) : φ (X i) = (algebraMap K _) (algebraMap k K t) := by
    have hz : φ (X i - C (algebraMap k K t)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ht
    rw [map_sub] at hz
    exact sub_eq_zero.mp hz
  exact (algebraMap k K).injective ((algebraMap K _).injective ((h a ha).symm.trans (h b hb)))
theorem exists_shift [Infinite k] [Finite σ] {ι : Type*} [Finite ι]
    (m : ι → Ideal (MvPolynomial σ K)) (hm : ∀ z, m z ≠ ⊤) :
    ∃ c : k, ∀ (z : ι) (i : σ), X i - C (algebraMap k K c) ∉ m z := by
  let bad (z : ι) (i : σ) := {c : k | X i - C (algebraMap k K c) ∈ m z}
  have h : (⋃ z, ⋃ i, bad z i).Finite :=
    Set.finite_iUnion fun z => Set.finite_iUnion fun i => (bad_subsingleton (m z) (hm z) i).finite
  obtain ⟨c, hc⟩ := h.exists_notMem
  exact ⟨c, fun z i hi => hc (Set.mem_iUnion_of_mem z (Set.mem_iUnion_of_mem i hi))⟩
def translate (c : σ → K) : MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
  aeval fun i => X i + C (c i)
@[simp] theorem translate_X (c : σ → K) (i : σ) : translate c (X i) = X i + C (c i) := by simp [translate]
theorem translate_neg_comp (c : σ → K) : (translate c).comp (translate (-c)) = AlgHom.id K _ := by
  ext i
  simp
def coordEquiv (c : σ → K) : MvPolynomial σ K ≃ₐ[K] MvPolynomial σ K :=
  AlgEquiv.ofAlgHom (translate c) (translate (-c)) (translate_neg_comp c)
    (by simpa only [neg_neg] using translate_neg_comp (-c))
def shiftedLift [Fintype σ] (w : σ → ℕ) (c : σ → K) := (KummerPieces.lift w).comp (translate c)
@[simp] theorem shiftedLift_X [Fintype σ] (w : σ → ℕ) (c : σ → K) (i : σ) :
    shiftedLift w c (X i) = X i ^ w i + C (c i) := by simp [shiftedLift]
theorem shiftedLift_degree [Fintype σ] (w : σ → ℕ) (hw : ∀ i, 0 < w i) (c : σ → K)
    (p : MvPolynomial σ K) : (shiftedLift w c p).totalDegree = (KummerPieces.lift w p).totalDegree := by
  have le (c : σ → K) (p : MvPolynomial σ K) : (shiftedLift w c p).totalDegree ≤ (KummerPieces.lift w p).totalDegree := by
    change ((KummerPieces.lift w).comp (aeval (fun i => X i + C (c i))) p).totalDegree ≤ _
    rw [comp_aeval]
    apply subst_totalDegree_weighted w
    · intro j
      simp only [map_add, KummerPieces.lift_X, algHom_C]
      exact (totalDegree_add _ _).trans (by simp)
    · exact (mem_weightedSpace_iff hw _ _).mpr le_rfl
  apply (le c p).antisymm
  have h := le (-c) (translate c p)
  have e : translate (-c) (translate c p) = p := by
    simpa only [neg_neg, AlgHom.comp_apply, AlgHom.id_apply] using DFunLike.congr_fun (translate_neg_comp (-c)) p
  change (KummerPieces.lift w (translate (-c) (translate c p))).totalDegree ≤ _ at h
  rw [e] at h
  exact h
theorem eval_translate {L : Type*} [CommRing L] [Algebra K L] (c : σ → K) (z : σ → L)
    (p : MvPolynomial σ K) :
    aeval z (translate c p) = aeval (fun i => z i + algebraMap K L (c i)) p := by
  have e : (aeval z).comp (translate c) = aeval (fun i => z i + algebraMap K L (c i)) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp
  exact DFunLike.congr_fun e p
theorem commute_of_constant (c : σ → k) (D D' : Derivation k (MvPolynomial σ K) (MvPolynomial σ K))
    (hc : ∀ a : K, D' (C a) = translate (algebraMap k K ∘ c) (D (C a)))
    (hx : ∀ i, D' (X i) = translate (algebraMap k K ∘ c) (D (X i)))
    (p : MvPolynomial σ K) :
    D' (translate (algebraMap k K ∘ c) p) = translate (algebraMap k K ∘ c) (D p) := by
  have hzero (a : k) : D' (C (algebraMap k K a)) = 0 := by
    have h := D'.map_algebraMap a
    rw [IsScalarTower.algebraMap_apply k K (MvPolynomial σ K) a] at h
    exact h
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hc a
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp => simp [Derivation.leibniz, smul_eq_mul, hzero, hp, hx]
end
end Erdos1083.KummerShift
end File_KummerShift

section File_P21FrameSamples
/-  # Horizontal samples and their visible kernels in the moving translation chart -/
namespace Erdos1083.P21FrameSamples
open MvPolynomial TranslationFrame FrameDerivation WeightedDescent
noncomputable section
variable {k K H V ι τ : Type*} [Field k] [Field K] [Algebra k K] [Fintype H]
def Horizontal (ders : ι → Derivation k K K) (M : V → H → K) (P : Ideal (Pol H V K)) : Prop :=
  ∀ i p, p ∈ P → lift (ders i) (velocity (ders i) M) p ∈ P
def visibleProduct {A : Type*} [CommRing A] [Algebra K A] {T : τ → Type*}
    [∀ z, CommRing (T z)] [∀ z, Algebra K (T z)] (ev : ∀ z, A →ₐ[K] T z)
    (j : MvPolynomial V K →ₐ[K] A) (E : Finset τ) : MvPolynomial V K →ₐ[K] ((z : E) → T z) :=
  AlgHom.pi fun z => (ev z.1).comp j
section FieldSamples
variable {F : τ → Type*} [∀ z, Field (F z)] [∀ z, Algebra K (F z)]
    [∀ z, Algebra k (F z)] [∀ z, IsScalarTower k K (F z)]
def fieldSamples (ders : ι → Derivation k K K) (M : V → H → K)
    (extD : ∀ z, ι → Derivation k (F z) (F z))
    (hD : ∀ z i c, extD z i (algebraMap K (F z) c) = algebraMap K (F z) (ders i c))
    (a : ∀ z, H → F z) (b : ∀ z, V → F z)
    (ha : ∀ z i j, extD z i (a z j) = 0) (hb : ∀ z i j, extD z i (b z j) = 0) :
    Samples (Pol H V K) τ where
  ideal z := RingHom.ker (aeval (R := K) (sample M (a z) (b z)))
  prime _ := RingHom.ker_isPrime _
  horizontal := Horizontal ders M
  fixed z i p hp := by
    change aeval (sample M (a z) (b z)) (lift (ders i) (velocity (ders i) M) p) = 0
    rw [chain_rule_at_sample (ders i) (extD z i) (hD z i) M (a z) (b z) (ha z i) (hb z i),
      (show aeval (R := K) (sample M (a z) (b z)) p = 0 from hp), map_zero]
end FieldSamples
def pointSamples (ders : ι → Derivation k K K) (M : V → H → K) (a : τ → H → k) (b : τ → V → k) :
    Samples (Pol H V K) τ :=
  fieldSamples (F := fun _ : τ => K) ders M (fun _ => ders) (fun _ _ _ => by simp)
    (fun z => algebraMap k K ∘ a z) (fun z => algebraMap k K ∘ b z)
    (fun z i j => (ders i).map_algebraMap (a z j)) (fun z i j => (ders i).map_algebraMap (b z j))
def visiblePoint (M : V → H → K) (a : H → k) (b : V → k) : V → K :=
  sample M (algebraMap k K ∘ a) (algebraMap k K ∘ b) ∘ Sum.inl
end
end Erdos1083.P21FrameSamples
end File_P21FrameSamples

section File_P21ParamSamples
/-  # Horizontal samples consisting of entire parametrized sets -/
namespace Erdos1083.P21FrameSamples
open MvPolynomial TranslationFrame FrameDerivation WeightedDescent
noncomputable section
variable {k K H V ι τ ρ : Type*} [Field k] [Field K] [Algebra k K] [Fintype H]
lemma lift_map_constants (d : Derivation k K K) (p : MvPolynomial ρ k) :
    lift d 0 (MvPolynomial.map (algebraMap k K) p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [Derivation.leibniz, hp]
lemma aeval_lift_constants {σ : Type*} (d : Derivation k K K) (x : σ → MvPolynomial ρ k)
    (p : MvPolynomial σ K) :
    aeval (MvPolynomial.map (algebraMap k K) ∘ x) (lift d 0 p) =
      lift d 0 (aeval (MvPolynomial.map (algebraMap k K) ∘ x) p) := by
  induction p using MvPolynomial.induction_on with
  | C => simp [MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp_all [Derivation.leibniz, smul_eq_mul, lift_map_constants]
lemma undo_lift (d : Derivation k K K) (M : V → H → K) (p : Pol H V K) :
    shear (-M) (lift d (velocity d M) p) = lift d 0 (shear (-M) p) := by
  have canc (q : Pol H V K) : shear M (shear (-M) q) = q := DFunLike.congr_fun (shear_neg_comp M) q
  apply (equi M).injective
  change shear M (shear (-M) _) = shear M (lift d 0 _)
  rw [canc, ← commute_shear, canc]
def paramEval (M : V → H → K) (x : V ⊕ H → MvPolynomial ρ k) :
    Pol H V K →ₐ[K] MvPolynomial ρ K :=
  (aeval (MvPolynomial.map (algebraMap k K) ∘ x)).comp (shear (-M))
@[simp] theorem paramEval_hidden (M : V → H → K) (x : V ⊕ H → MvPolynomial ρ k) (j : H) :
    paramEval M x (X (.inr j)) = MvPolynomial.map (algebraMap k K) (x (.inr j)) := by
  simp [paramEval]
theorem paramEval_visible (M : V → H → K) (x : V ⊕ H → MvPolynomial ρ k) (i : V) :
    paramEval M x (X (.inl i)) = MvPolynomial.map (algebraMap k K) (x (.inl i)) -
      ∑ j, C (M i j) * MvPolynomial.map (algebraMap k K) (x (.inr j)) := by
  simp [paramEval, hiddenLinear, sub_eq_add_neg, MvPolynomial.algebraMap_eq]
theorem paramEval_frame (d : Derivation k K K) (M : V → H → K) (x : V ⊕ H → MvPolynomial ρ k)
    (p : Pol H V K) : paramEval M x (lift d (velocity d M) p) = lift d 0 (paramEval M x p) := by
  simp only [paramEval, AlgHom.comp_apply, undo_lift, aeval_lift_constants]
def paramSamples (ders : ι → Derivation k K K) (M : V → H → K) (x : τ → V ⊕ H → MvPolynomial ρ k) :
    Samples (Pol H V K) τ where
  ideal z := RingHom.ker (paramEval M (x z))
  prime _ := RingHom.ker_isPrime _
  horizontal := Horizontal ders M
  fixed z i p hp := by
    change paramEval M (x z) (lift (ders i) (velocity (ders i) M) p) = 0
    rw [paramEval_frame, (show paramEval M (x z) p = 0 from hp), map_zero]
def lineParams (o u : V ⊕ H → k) (j : V ⊕ H) : MvPolynomial Unit k := C (o j) + C (u j) * X ()
abbrev lineSamples (ders : ι → Derivation k K K) (M : V → H → K) (o u : τ → V ⊕ H → k) :
    Samples (Pol H V K) τ := paramSamples ders M (fun z => lineParams (o z) (u z))
def linePoint (o u : V ⊕ H → k) (t : K) (j : V ⊕ H) : K :=
  algebraMap k K (o j) + algebraMap k K (u j) * t
theorem eval_line (M : V → H → K) (o u : V ⊕ H → k) (r : Unit → K) (p : Pol H V K) :
    aeval r (paramEval M (lineParams o u) p) = aeval (sample M
      (linePoint o u (r ()) ∘ Sum.inr) (linePoint o u (r ()) ∘ Sum.inl)) p := by
  have e : (aeval (R := K) r).comp (paramEval M (lineParams o u)) =
      aeval (sample M (linePoint o u (r ()) ∘ Sum.inr) (linePoint o u (r ()) ∘ Sum.inl)) := by
    apply MvPolynomial.algHom_ext
    rintro (i | j)
    · simp [paramEval_visible, sample, linePoint, lineParams]
    · simp [sample, linePoint, lineParams]
  exact DFunLike.congr_fun e p
theorem mem_lineSamples_iff [Infinite K] (ders : ι → Derivation k K K) (M : V → H → K)
    (o u : τ → V ⊕ H → k) (z : τ) (p : Pol H V K) :
    p ∈ (lineSamples ders M o u).ideal z ↔ ∀ t : K, aeval (sample M
      (linePoint (o z) (u z) t ∘ Sum.inr) (linePoint (o z) (u z) t ∘ Sum.inl)) p = 0 := by
  change paramEval M (lineParams (o z) (u z)) p = 0 ↔ _
  constructor
  · intro h t
    rw [← eval_line M (o z) (u z) (fun _ => t) p, h, map_zero]
  · intro h
    apply MvPolynomial.funext
    intro r
    change aeval r (paramEval M (lineParams (o z) (u z)) p) = aeval r (0 : MvPolynomial Unit K)
    rw [eval_line, map_zero]
    exact h (r ())
end
end Erdos1083.P21FrameSamples
end File_P21ParamSamples

section File_ShiftedSamples
/-  # Constant hidden-coordinate shift in actual moving-frame samples -/
namespace Erdos1083.ShiftedSamples
noncomputable section
open MvPolynomial FrameDerivation WeightedDescent KummerShift
open TranslationFrame (Pol hiddenLinear)
variable {k K H V ι τ : Type*} [Field k] [Field K] [Algebra k K]
abbrev constants (c : H → k) : V ⊕ H → k := Sum.elim 0 c
abbrev plus (c : H → k) : Pol H V K →ₐ[K] Pol H V K := translate (algebraMap k K ∘ constants c)
abbrev minus (c : H → k) : Pol H V K →ₐ[K] Pol H V K := translate (-(algebraMap k K ∘ constants c))
@[simp] theorem plus_minus (c : H → k) (p : Pol H V K) : plus c (minus c p) = p :=
  DFunLike.congr_fun (translate_neg_comp (algebraMap k K ∘ constants c)) p
@[simp] theorem minus_plus (c : H → k) (p : Pol H V K) : minus c (plus c p) = p := by
  simpa only [neg_neg, AlgHom.comp_apply, AlgHom.id_apply] using
    DFunLike.congr_fun (translate_neg_comp (-(algebraMap k K ∘ constants c))) p
variable [Fintype H]
def shear (M : V → H → K) (c : H → k) : Pol H V K →ₐ[K] Pol H V K :=
  (plus c).comp (TranslationFrame.shear M)
@[simp] theorem shear_hidden (M : V → H → K) (c : H → k) (i : H) :
    shear M c (X (.inr i)) = X (.inr i) + C (algebraMap k K (c i)) := by
  simp [shear, plus, constants]
@[simp] theorem shear_visible (M : V → H → K) (c : H → k) (j : V) :
    shear M c (X (.inl j)) = X (.inl j) + ∑ i, C (M j i) * (X (.inr i) + C (algebraMap k K (c i))) := by
  simp [shear, plus, constants, hiddenLinear]
def velocity (d : Derivation k K K) (M : V → H → K) (c : H → k) : V ⊕ H → Pol H V K :=
  plus c ∘ TranslationFrame.velocity d M
@[simp] theorem velocity_hidden (d : Derivation k K K) (M : V → H → K) (c : H → k) (i : H) :
    velocity d M c (.inr i) = 0 := by simp [velocity, TranslationFrame.velocity]
@[simp] theorem velocity_visible (d : Derivation k K K) (M : V → H → K) (c : H → k) (j : V) :
    velocity d M c (.inl j) = -∑ i, C (d (M j i)) * (X (.inr i) + C (algebraMap k K (c i))) := by
  simp [velocity, plus, constants, TranslationFrame.velocity, hiddenLinear]
theorem commute (d : Derivation k K K) (M : V → H → K) (c : H → k) (p : Pol H V K) :
    lift d (velocity d M c) (plus c p) = plus c (lift d (TranslationFrame.velocity d M) p) :=
  commute_of_constant (constants c) _ _ (fun a => by simp) (fun i => by simp [velocity]) _
theorem undo_commute (d : Derivation k K K) (M : V → H → K) (c : H → k) (p : Pol H V K) :
    minus c (lift d (velocity d M c) p) = lift d (TranslationFrame.velocity d M) (minus c p) := by
  rw [← minus_plus c (lift d (TranslationFrame.velocity d M) (minus c p)), ← commute, plus_minus]
def Horizontal (ders : ι → Derivation k K K) (M : V → H → K) (c : H → k) (P : Ideal (Pol H V K)) : Prop :=
  ∀ i p, p ∈ P → lift (ders i) (velocity (ders i) M c) p ∈ P
theorem invariant_chart_descends (ders : ι → Derivation k K K)
    (hker : ∀ a : K, (∀ i, ders i a = 0) → a ∈ Set.range (algebraMap k K))
    (M : V → H → K) (c : H → k) (I : Ideal (Pol H V K)) (hst : Horizontal ders M c I) :
    ∃ J : Ideal (Pol H V k), (J.map (MvPolynomial.map (algebraMap k K))).map (shear M c) = I := by
  let T := plus (V:=V) (K:=K) c
  let P := I.comap T
  have hP : P21FrameSamples.Horizontal ders M P := by
    intro i p hp
    change plus c (lift (ders i) (TranslationFrame.velocity (ders i) M) p) ∈ I
    rw [← commute]
    exact hst i _ hp
  obtain ⟨J, hJ⟩ := TranslationFrame.invariant_chart_descends ders hker M P hP
  use J
  have hh := Ideal.map_map (I := J.map (MvPolynomial.map (σ:=V⊕H) (algebraMap k K)))
    (f := (TranslationFrame.shear M).toRingHom) (g := T.toRingHom)
  rw [← show ((J.map _).map (TranslationFrame.shear M)).map T = (J.map _).map (shear M c) from hh, hJ]
  exact Ideal.map_comap_of_surjective T (fun p => ⟨minus c p, plus_minus c _⟩) I
theorem deg_lift_eq_weightedTotalDegree {σ : Type*} [Fintype σ] (w : σ → ℕ)
    (hw : ∀ i, 0 < w i) (p : MvPolynomial σ K) :
    (KummerPieces.lift w p).totalDegree = weightedTotalDegree w p := by
  have hh (D : ℕ) : p ∈ KummerPieces.weightedSpace w 0 D ↔ weightedTotalDegree w p ≤ D := by
    change _ ↔ p.support.sup (Finsupp.weight w) ≤ D
    rw [Finset.sup_le_iff]
    have he (m : σ →₀ ℕ) : Finsupp.weight w m = ∑ i, w i * m i := by
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
      simp only [nsmul_eq_mul, Nat.cast_id, Nat.mul_comm]
    change (∀ m ∈ p.support, 0 + ∑ i, w i * m i ≤ D) ↔ _
    simp only [he, zero_add]
  exact Nat.le_antisymm ((KummerPieces.mem_weightedSpace_iff hw _ _).mp ((hh _).mpr le_rfl))
    ((hh _).mp ((KummerPieces.mem_weightedSpace_iff hw _ _).mpr le_rfl))
theorem frame_degree [Fintype V] (d : Derivation k K K) (M : V → H → K) (c : H → k)
    (R : ℕ) (hR : 0 < R) (p : Pol H V K) :
    (KummerPieces.lift (TranslationFrame.weight H V R) (lift d (velocity d M c) p)).totalDegree ≤
      (KummerPieces.lift (TranslationFrame.weight H V R) p).totalDegree + R := by
  let w := TranslationFrame.weight H V R
  have hw : ∀ i, 0 < w i := fun i => Sum.recOn i (fun _ => Nat.zero_lt_one) (fun _ => hR)
  have hdg (q : Pol H V K) : (KummerPieces.lift w (plus c q)).totalDegree = (KummerPieces.lift w q).totalDegree :=
    shiftedLift_degree w hw _ q
  have h := TranslationFrame.weightedTotalDegree_frame d M R (minus c p)
  rw [← deg_lift_eq_weightedTotalDegree w hw, ← deg_lift_eq_weightedTotalDegree w hw] at h
  calc
    _ = (KummerPieces.lift w (plus c (lift d (TranslationFrame.velocity d M) (minus c p)))).totalDegree := by
      rw [← commute, plus_minus]
    _ ≤ (KummerPieces.lift w (minus c p)).totalDegree + R := (hdg _).trans_le h
    _ = _ := by rw [← hdg (minus c p), plus_minus]
def shiftSamples (ders : ι → Derivation k K K) (M : V → H → K) (c : H → k)
    (s : Samples (Pol H V K) τ) (hf : ∀ z, P21FrameSamples.Horizontal ders M (s.ideal z)) :
    Samples (Pol H V K) τ where
  ideal z := (s.ideal z).comap (minus c)
  prime z := (s.prime z).comap _
  horizontal := Horizontal ders M c
  fixed z i p hp := by
    change minus c (lift (ders i) (velocity (ders i) M c) p) ∈ s.ideal z
    rw [undo_commute]
    exact hf z i _ hp
theorem exists_unramified [Infinite k] [Finite V] [Finite τ]
    (ders : ι → Derivation k K K) (M : V → H → K) (s : Samples (Pol H V K) τ)
    (hf : ∀ z, P21FrameSamples.Horizontal ders M (s.ideal z)) :
    ∃ c : H → k, ∀ z i, X (Sum.inr i) ∉ (shiftSamples ders M c s hf).ideal z := by
  obtain ⟨a, ha⟩ := KummerShift.exists_shift (k:=k) (σ:=V⊕H) s.ideal (fun z => (s.prime z).ne_top)
  refine ⟨fun _ => a, fun z i => ?_⟩
  change minus (fun _ : H => a) (X (.inr i)) ∉ s.ideal z
  simpa [minus, constants, sub_eq_add_neg] using ha z (Sum.inr i)
abbrev pointSamples (ders : ι → Derivation k K K) (M : V → H → K) (c : H → k)
    (a : τ → H → k) (b : τ → V → k) : Samples (Pol H V K) τ :=
  shiftSamples ders M c (P21FrameSamples.pointSamples ders M a b) (P21FrameSamples.pointSamples ders M a b).fixed
abbrev paramSamples {ρ : Type*} (ders : ι → Derivation k K K) (M : V → H → K) (c : H → k)
    (x : τ → V ⊕ H → MvPolynomial ρ k) : Samples (Pol H V K) τ :=
  shiftSamples ders M c (P21FrameSamples.paramSamples ders M x) (P21FrameSamples.paramSamples ders M x).fixed
abbrev raySamples (ders : ι → Derivation k K K) (M : V → H → K) (c : H → k)
    (u : τ → V ⊕ H → k) : Samples (Pol H V K) τ :=
  paramSamples ders M c (fun z => P21FrameSamples.lineParams 0 (u z))
def chartPoint (M : V → H → K) (c : H → k) (a : H → K) (b : V → K) : V ⊕ H → K :=
  TranslationFrame.sample M a b - algebraMap k K ∘ constants c
@[simp] theorem chartPoint_hidden (M : V → H → K) (c : H → k) (a : H → K) (b : V → K) (i : H) :
    chartPoint M c a b (.inr i) = a i - algebraMap k K (c i) := rfl
@[simp] theorem chartPoint_visible (M : V → H → K) (c : H → k) (a : H → K) (b : V → K) (i : V) :
    chartPoint M c a b (.inl i) = b i - ∑ j, M i j * a j := by
  simp [chartPoint, TranslationFrame.sample, constants]
theorem eval_minus (M : V → H → K) (c : H → k) (a : H → K) (b : V → K) (p : Pol H V K) :
    aeval (TranslationFrame.sample M a b) (minus c p) = aeval (chartPoint M c a b) p := by
  rw [minus, eval_translate]
  congr 2
  funext i
  simp [chartPoint, sub_eq_add_neg]
theorem mem_point_iff (ders : ι → Derivation k K K) (M : V → H → K) (c : H → k)
    (a : τ → H → k) (b : τ → V → k) (z : τ) (p : Pol H V K) :
    p ∈ (pointSamples ders M c a b).ideal z ↔
      aeval (chartPoint M c (algebraMap k K ∘ a z) (algebraMap k K ∘ b z)) p = 0 := by
  change aeval (TranslationFrame.sample M _ _) (minus c p) = 0 ↔ _
  rw [eval_minus]
theorem mem_ray_iff [Infinite K] (ders : ι → Derivation k K K) (M : V → H → K) (c : H → k)
    (u : τ → V ⊕ H → k) (z : τ) (p : Pol H V K) :
    p ∈ (raySamples ders M c u).ideal z ↔ ∀ t : K,
      aeval (chartPoint M c (fun i => algebraMap k K (u z (.inr i)) * t)
        (fun j => algebraMap k K (u z (.inl j)) * t)) p = 0 := by
  change minus c p ∈ (P21FrameSamples.lineSamples ders M 0 u).ideal z ↔ _
  rw [P21FrameSamples.mem_lineSamples_iff]
  simp only [eval_minus, P21FrameSamples.linePoint, Pi.zero_apply, map_zero, zero_add, Function.comp_def]
end
end Erdos1083.ShiftedSamples
end File_ShiftedSamples

section File_FrameCloud
/-  # Raw visible clouds of shifted frame samples -/
namespace Erdos1083.FrameCloud
noncomputable section
open MvPolynomial ShiftedSamples
open scoped Matrix
variable {k K H V ι τ Z : Type*} [Field k] [Field K] [Algebra k K]
def proj [Fintype H] (M : Matrix V H K) (a : H → k) (b : V → k) : V → K :=
  (algebraMap k K ∘ b) - M *ᵥ (algebraMap k K ∘ a)
def onRay (w : V → K) : MvPolynomial V K →ₐ[K] Polynomial K :=
  aeval fun i => Polynomial.C (w i) * Polynomial.X
def rayProduct (g : Z → V → K) : MvPolynomial V K →ₐ[K] (Z → Polynomial K) :=
  AlgHom.pi fun z => onRay (g z)
theorem rayProduct_zero {g : Z → V → K} {f : MvPolynomial V K}
    (hf : ∀ z, onRay (g z) f = 0) : rayProduct g f = 0 := funext hf
theorem eval_smul_of_onRay {w : V → K} {f : MvPolynomial V K}
    (hf : onRay w f = 0) (r : K) : aeval (r • w) f = 0 := by
  have e : (Polynomial.aeval r).comp (onRay w) = aeval (R := K) (r • w) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, onRay, aeval_X, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      Pi.smul_apply, smul_eq_mul]
    exact mul_comm _ _
  simpa only [AlgHom.comp_apply, hf, map_zero] using (DFunLike.congr_fun e f).symm
variable [Fintype H]
theorem point_visible (M : Matrix V H K) (c : H → k) (a : H → k) (b : V → k) :
    chartPoint M c (algebraMap k K ∘ a) (algebraMap k K ∘ b) ∘ Sum.inl = proj M a b := by
  funext i
  change chartPoint (fun j h => M j h) c _ _ (.inl i) = _
  simp [chartPoint_visible, proj, Matrix.mulVec, dotProduct]
theorem ray_visible (M : Matrix V H K) (c : H → k) (u : V ⊕ H → k) (l : K) :
    chartPoint M c (fun i => algebraMap k K (u (.inr i)) * l) (fun j => algebraMap k K (u (.inl j)) * l) ∘ Sum.inl =
      l • proj M (u ∘ Sum.inr) (u ∘ Sum.inl) := by
  funext i
  change chartPoint (fun j h => M j h) c _ _ (.inl i) = _
  rw [chartPoint_visible]
  simp only [Pi.smul_apply, smul_eq_mul, proj, Pi.sub_apply, Matrix.mulVec, dotProduct, Function.comp_apply]
  simp_rw [← mul_assoc, ← Finset.sum_mul]
  ring
theorem points_hker (ders : ι → Derivation k K K) (M : Matrix V H K) (c : H → k)
    (a : τ → H → k) (b : τ → V → k) (e : Z → τ) (z : Z) :
    RingHom.ker (BaseSupport.cloud fun q : Z => proj M (a (e q)) (b (e q))) ≤
      ((pointSamples ders M c a b).ideal (e z)).comap (rename (Sum.inl : V → V ⊕ H)) := by
  intro p hp
  apply (mem_point_iff ders M c a b (e z) _).mpr
  rw [aeval_rename, point_visible]
  exact congrFun (show BaseSupport.cloud (fun q : Z => proj M (a (e q)) (b (e q))) p = 0 from hp) z
theorem rays_hker [Infinite K] (ders : ι → Derivation k K K) (M : Matrix V H K) (c : H → k)
    (u : τ → V ⊕ H → k) (e : Z → τ) (g : Z → V → K)
    (hg : ∀ z, ∃ r : K, proj M (u (e z) ∘ Sum.inr) (u (e z) ∘ Sum.inl) = r • g z) (z : Z) :
    RingHom.ker (rayProduct g) ≤ ((raySamples ders M c u).ideal (e z)).comap (rename (Sum.inl : V → V ⊕ H)) := by
  intro p hp
  apply (mem_ray_iff ders M c u (e z) _).mpr
  intro l
  rw [aeval_rename, ray_visible]
  obtain ⟨r, hr⟩ := hg z
  rw [hr, smul_smul]
  exact eval_smul_of_onRay (congrFun (show rayProduct g p = 0 from hp) z) _
end
end Erdos1083.FrameCloud
end File_FrameCloud

