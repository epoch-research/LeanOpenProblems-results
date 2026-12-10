import Submission.Proof.BinArms1
import Submission.Proof.Tolerant1

/-! Uniform middle-range masked Selberg price, with the three arithmetic input
populations, all window rounding, and uniform coefficient inflation discharged. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace MidRows1
open Finset Filter Real BinKernel1 BinArms1 KernelCoeff1 MaskedBins1 Frontier1 GridPrice1 SelMass1
open scoped Classical Topology
noncomputable section

private lemma inflation_eventually (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ b : ℕ in atTop, ∀ R W : ℕ, 0 < R → 0 < W → log R ≤ W/(b:ℝ) → inflation R W ≤ 1+ε := by
  have ht := tendsto_const_div_atTop_nhds_zero_nat (1/log 2 : ℝ)
  have hpos : 0 < log (1+ε) := log_pos (by linarith)
  filter_upwards [eventually_ge_atTop 1,ht.eventually_lt_const hpos] with b hb he R W hR hW hRW
  have hr' : 0 < (R:ℝ) := by exact_mod_cast hR
  have hw' : 0 < (W:ℝ) := by exact_mod_cast hW
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hpow : (2:ℝ)^(Nat.log 2 R) ≤ R := by exact_mod_cast Nat.pow_log_le_self 2 hR.ne'
  have hu := (log_le_log (by positivity) hpow).trans hRW
  rw [log_pow,le_div_iff₀ hb'] at hu
  have hr : (Nat.log 2 R:ℝ)/W ≤ (1/log 2)/b := by
    rw [le_div_iff₀ hb',div_mul_eq_mul_div,div_le_div_iff₀ hw' hl]; linarith
  exact (exp_le_exp.mpr (hr.trans (le_of_lt he))).trans_eq (exp_log (by linarith))

/-- Actual gcd family of a selected pair bank; all sizes remain within the
applicability band of the natural-arm estimate. -/
private lemma gcd_data (b R W T : ℕ) (hb : 1 < b) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hW : ∀ p ∈ P, W < p) (S : Finset (ℕ×ℕ))
    (hS : ∀ v ∈ S, v ∈ moduli P R ×ˢ moduli P R ∧ level b R v < T) {g : ℕ} (hm : g ∈ S.image gcdOf) :
    Squarefree g ∧ (0 < g ∧ ∀ p : ℕ,p.Prime → p ∣ g → W < p) ∧ g ≤ b^T := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hm
  have hd := (mem_product.mp (hS v hv).1).1
  obtain ⟨hsf,hr⟩ := moduli_arithmetic P R W hP hW hd
  have hg : gcdOf v ∣ v.1 := Nat.gcd_dvd_left ..
  have hp : 0 < gcdOf v := Nat.gcd_pos_of_pos_left _ (moduli_spec P R hP hd).1
  refine ⟨hsf.squarefree_of_dvd hg,⟨hp,fun p ht h => hr p ht (h.trans hg)⟩,?_⟩
  have hl := (hS v hv).2; unfold level at hl
  exact (Nat.lt_pow_succ_log_self hb _).le.trans (Nat.pow_le_pow_right (by omega) (by omega))

/-- All arithmetic inputs to the sharp middle-range estimate are specialized to
the actual selected triples. Here `b` is the fine (integer) grid base and `W`
is exactly its `(1000*N)`th power. The upper-size assumption `b*log R ≤ W` is
weaker than `log R ≤ w^(3/2)`; the lower one is only `2 b² ≤ log R`. -/
theorem middle (small : Small) (large : Large) (N K : ℕ) (hN : 100 ≤ N) (hK : 499 ≤ K)
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ b : ℕ in atTop, ∀ R : ℕ,
    2*(b:ℝ)^2 ≤ log R → log R ≤ (b:ℝ)^(1000*N)/b →
    ∀ (P : Finset ℕ), (∀ p ∈ P,p.Prime) → (∀ p ∈ P, b^(1000*N) < p) →
    ∀ (Z : Finset ℤ) (S : Finset (ℕ×ℕ)) (M E : ℝ) (D : ℕ → ℝ), 0 ≤ E →
    (∀ v ∈ S, v ∈ moduli P R ×ˢ moduli P R ∧ level b R v < K*N) →
    (∀ k < K, 0 ≤ D k) → (∀ k < 499,D k = 1) →
    (∑ k ∈ range K,(D k * (((k:ℝ)+1)/500))/500) ≤ 758/1000 →
    (∑ k ∈ range K,(D k * exp (2*(k:ℝ)/500))/500) ≤ 15 →
    (∀ v ∈ S, |discrepancy Z M (lcmOf v)| ≤ E*(clipped D (level b R v/N)+Tolerant1.tolerance K)/(lcmOf v:ℝ)) →
    ((Z.filter (fun x => ∀ p ∈ P, ¬ (p:ℤ) ∣ x)).card:ℝ) * (G P R)^2 ≤ M*G P R +
      ∑ v ∈ (moduli P R ×ˢ moduli P R) \ S,err Z P R M v +
      (540/1000)*(1+ε)^5*E*(exp (-eulerMascheroniConstant)/2+ε)^2 := by
  let m := 500*N
  let T := K*N
  let L := 2*m
  have hm : 0 < m := by dsimp [m]; omega
  have hL : 0 < L := by dsimp [L]; positivity
  have idL : L = 1000*N := by dsimp [m,L]; omega
  filter_upwards [eventually_ge_atTop 2,short small L T hL ε hε,long large m T hm ε hε,
      inflation_eventually ε hε] with b hb hSmall hLarge hInfl R hRlo hRhi P hP hΩ Z S M E D hE hS hn hsmall hM hMom he
  let W := b^L
  let Gd := S.image gcdOf
  have hW : ∀ p ∈ P,W < p := by simpa only [W,idL] using hΩ
  have hb0 : 0 < b := by omega
  have hW0 : 0 < W := by dsimp [W]; positivity
  have data g (hg : g ∈ Gd) := gcd_data b R W T hb P hP hW S hS hg
  let A := (exp (-eulerMascheroniConstant)/2+ε)/m
  have har := hLarge R hRlo P hP hW
  have hAr (g) (hg : g ∈ Gd) (i) (hi : i < T) : arm (moduli P R) b R g i ≤ A :=
    har g (data g hg).2.1.1 (data g hg).2.2 i hi.le
  have hSml := hSmall P hP hW
  have hq := hSml.2 Gd (fun g hg => (data g hg).1) (fun g hg => (data g hg).2.1)
  let B := inflation R W
  have hRpos : 0 < R := by by_contra! h; have hr := Nat.eq_zero_of_le_zero h; rw [hr,Nat.cast_zero,log_zero] at hRlo; nlinarith [show 0 < (b:ℝ)^2 by positivity]
  have hB : B ≤ 1+ε := hInfl R W hRpos hW0 (by simpa only [W,Nat.cast_pow,idL] using hRhi)
  have hw : B*(1+ε) ≤ (1+ε)^2 := by rw [sq]; gcongr
  have main := Tolerant1.actual Z P Gd b R W N K S A (1+ε) (1+ε) M E D hb hN hK hW0 hP hW
    (by positivity) (by positivity) (by positivity) hE
    (fun v hv => ⟨(hS v hv).1,(hS v hv).2,mem_image_of_mem gcdOf hv⟩)
    hAr (fun l hl => hq l hl.le) (fun i hi => hSml.1 i hi.le) hn hsmall hM hMom he
  refine main.trans (add_le_add_right ?_ _)
  have eqA : 500*(N:ℝ)*A = exp (-eulerMascheroniConstant)/2+ε := by
    dsimp only [A,m]; push_cast; field_simp
  rw [eqA]
  change _ * (B*(1+ε))^2*_*(1+ε)*_ ≤ _
  calc
    _ ≤ (540/1000)*((1+ε)^2)^2*E*(1+ε)*(exp (-eulerMascheroniConstant)/2+ε)^2 := by
      gcongr; exact mul_nonneg (exp_pos _).le (by positivity)
    _ = _ := by ring

/-- The fully explicit normalization used after choosing the fixed tolerance
parameters. No unproved arithmetic-bin estimates occur in this statement. -/
def Uniform (N K : ℕ) : Prop := ∀ᶠ b : ℕ in atTop, ∀ R : ℕ,
    2*(b:ℝ)^2 ≤ log R → log R ≤ (b:ℝ)^(1000*N)/b →
    ∀ (P : Finset ℕ), (∀ p ∈ P,p.Prime) → (∀ p ∈ P, b^(1000*N) < p) →
    ∀ (Z : Finset ℤ) (S : Finset (ℕ×ℕ)) (M E : ℝ) (D : ℕ → ℝ), 0 ≤ E →
    (∀ v ∈ S, v ∈ moduli P R ×ˢ moduli P R ∧ level b R v < K*N) →
    (∀ k < K, 0 ≤ D k) → (∀ k < 499,D k = 1) →
    (∑ k ∈ range K,(D k * (((k:ℝ)+1)/500))/500) ≤ 758/1000 →
    (∑ k ∈ range K,(D k * exp (2*(k:ℝ)/500))/500) ≤ 15 →
    (∀ v ∈ S, |discrepancy Z M (lcmOf v)| ≤ E*(clipped D (level b R v/N)+Tolerant1.tolerance K)/(lcmOf v:ℝ)) →
    ((Z.filter (fun x => ∀ p ∈ P, ¬ (p:ℤ) ∣ x)).card:ℝ) * (G P R)^2 ≤ M*G P R +
      ∑ v ∈ (moduli P R ×ˢ moduli P R) \ S,err Z P R M v +
      (541/1000)*E*(exp (-eulerMascheroniConstant)/2)^2

private lemma small_loss (E : ℝ) (hE : 0 ≤ E) :
    (540/1000)*(1+1/100000)^5*E*(exp (-eulerMascheroniConstant)/2+1/100000)^2 ≤
      (541/1000)*E*(exp (-eulerMascheroniConstant)/2)^2 := by
  let c := exp (-eulerMascheroniConstant)/2
  have h1 : exp (-1) ≤ exp (-eulerMascheroniConstant) := exp_le_exp.mpr (by linarith [eulerMascheroniConstant_lt_two_thirds])
  have hc : (1:ℝ)/10 ≤ c := by dsimp only [c]; linarith [exp_neg_one_gt_d9]
  have hsq : (c+(1:ℝ)/100000)^2 ≤ ((1+1/10000)*c)^2 := by gcongr; linarith
  change _ * (c+_)^2 ≤ _ * c^2
  calc
    _ ≤ (540/1000)*(1+1/100000)^5*E*(((1+1/10000)*c)^2) := by gcongr
    _ = ((540/1000)*(1+1/100000)^5*(1+1/10000)^2)*(E*c^2) := by ring
    _ ≤ (541/1000)*(E*c^2) := by gcongr; norm_num
    _ = _ := by ring

theorem uniform (small : Small) (large : Large) (N K : ℕ) (hN : 100 ≤ N) (hK : 499 ≤ K) :
    Uniform N K := by
  filter_upwards [middle small large N K hN hK (1/100000) (by norm_num)] with
    b h R hRlo hRhi P hP hOmega Z S M E D hE hS hn hsm hM hMom he
  exact (h R hRlo hRhi P hP hOmega Z S M E D hE hS hn hsm hM hMom he).trans
    (add_le_add_right (small_loss E hE) _)

/-- Even after paying the arithmetic estimates and model-width tolerance, the
coefficient in the expected critical upper exceeds the root threshold strictly. -/
theorem root_margin : 2/(log 2+1/2) + 5/1000 < 2 - exp (-eulerMascheroniConstant)*(541/1000) := by
  have hu := mul_le_mul_of_nonneg_right Erdos970.Shelf15.mertens_le (by norm_num : (0:ℝ) ≤ 541/1000)
  have hl : (0.693:ℝ) ≤ log 2 := by linarith [Real.log_two_gt_d9]
  have hc : 2/(log 2+1/2) < (1.677:ℝ) := by rw [div_lt_iff₀ (by linarith)]; linarith
  linarith

end
end MidRows1
