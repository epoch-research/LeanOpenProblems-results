import Submission.Proof.MaskedBins1
import Submission.Proof.KernelCoeff1

/-! The quartic fine-box price specialized to the unnormalized actual Selberg kernel.
All pairs outside the selected bank remain as an exact signed residual. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace BinKernel1
open Finset Frontier1 BinPrice1 MaskedBins1 SelMass1 KernelCoeff1
open scoped Classical
noncomputable section

/-- The kernel denominator is the sum on the actual integer squarefree support,
with no multiplicities or model error. -/
theorem G_nat (P : Finset ℕ) (R : ℕ) (hP : ∀ p ∈ P, Nat.Prime p) :
    G P R = ∑ d ∈ moduli P R,(d.totient:ℝ)⁻¹ := by
  unfold G moduli
  rw [sum_image]
  · apply sum_congr rfl; intro s hs
    have hsP := mem_powerset.mp (mem_filter.mp hs).1
    have hp := fun p hp => hP p (hsP hp)
    have hd := prodIdx_pos s hp
    have hpf : (prodIdx s).primeFactors = s := Nat.primeFactors_prod hp
    have ht : (prodIdx s).totient = ∏ p ∈ s,(p-1) := by
      rw [Nat.totient_eq_div_primeFactors_mul,hpf,show (∏ p ∈ s,p)=prodIdx s from rfl,
        Nat.div_self hd,one_mul]
    rw [vol_prod P s hsP,ht,Nat.cast_prod,←Finset.prod_inv_distrib]
    apply prod_congr rfl; intro p hp'
    rw [Nat.cast_sub (hp p hp').one_le,Nat.cast_one]
  · intro s hs t ht he
    have hp s (hs:s ∈ support P R) : (prodIdx s).primeFactors = s :=
      Nat.primeFactors_prod (fun p hp => hP p ((mem_powerset.mp (mem_filter.mp hs).1) hp))
    simpa only [hp s hs,hp t ht] using congrArg Nat.primeFactors he

lemma G_mono (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) {r t : ℕ} (h : r ≤ t) : G P r ≤ G P t := by
  rw [G_nat P r hP,G_nat P t hP]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
  apply image_subset_image; intro s hs
  exact mem_filter.mpr ⟨(mem_filter.mp hs).1,(mem_filter.mp hs).2.trans h⟩

lemma moduli_arithmetic (P : Finset ℕ) (r W : ℕ) (hP : ∀ p ∈ P,Nat.Prime p)
    (hW : ∀ p ∈ P, W < p) {d : ℕ} (hd : d ∈ moduli P r) :
    Squarefree d ∧ (∀ p : ℕ,p.Prime → p ∣ d → W < p) := by
  obtain ⟨hd0,_,hs,hprod⟩ := moduli_spec P r hP hd
  have sub := mem_powerset.mp (mem_filter.mp hs).1
  constructor
  · rw [← hprod]; apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro p hp q hq hn; exact Nat.coprime_iff_isRelPrime.mp ((hP p (sub hp)).coprime_iff_not_dvd.mpr
        (fun h => hn ((Nat.prime_dvd_prime_iff_eq (hP p (sub hp)) (hP q (sub hq))).mp h)))
    · intro p hp; exact (hP p (sub hp)).prime.squarefree
  · intro p hp hp'; exact hW p (sub (Nat.mem_primeFactors.mpr ⟨hp,hp',hd0.ne'⟩))

private lemma card_bound (P : Finset ℕ) (R : ℕ) (hP : ∀ p ∈ P,Nat.Prime p)
    {d : ℕ} (hd : d ∈ moduli P R) : d.primeFactors.card ≤ Nat.log 2 R := by
  obtain ⟨_,hR,_,h⟩ := moduli_spec P R hP hd
  have h2 : 2^d.primeFactors.card ≤ prodIdx d.primeFactors := by
    rw [← prod_const]; exact Finset.prod_le_prod' (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  exact Nat.le_log_of_pow_le (by decide) ((h2.trans_eq h).trans hR)

def inflation (R W : ℕ) : ℝ := Real.exp (Nat.log 2 R / (W:ℝ))

/-- True coefficient upper bound in grid cell `i`, using only the integer
small-factor population at its upper endpoint. -/
theorem coef_bound (P : Finset ℕ) (b R W : ℕ) (hb : 1 < b) (hW : 0 < W)
    (hP : ∀ p ∈ P,Nat.Prime p) (hrough : ∀ p ∈ P,W < p) {d : ℕ} (hd : d ∈ moduli P R) :
    |weight P R d.primeFactors| ≤ inflation R W *
      ∑ n ∈ moduli P (b^(bin b R d + 1)),(n.totient:ℝ)⁻¹ := by
  obtain ⟨_,_,hs,h⟩ := moduli_spec P R hP hd
  have hw := residual_weight P d.primeFactors R hs hP
  have hv := factor_bound P _ W (mem_powerset.mp (mem_filter.mp hs).1) hW hrough
  rw [h] at hw hv
  have hG : 0 ≤ G P (R/d) := by rw [G_nat P _ hP]; positivity
  refine hw.trans (mul_le_mul ?_ ?_ hG (Real.exp_pos _).le)
  · refine hv.trans (Real.exp_le_exp.mpr ?_); gcongr; exact_mod_cast card_bound P R hP hd
  · rw [← G_nat P _ hP]; exact G_mono P hP (Nat.lt_pow_succ_log_self hb (R/d)).le

/-- Transfer an additive cumulative `1/φ` error to the multiplicative arm
inflation, uniformly down to the unique unit. -/
theorem coefCell_eq {L : ℕ} (hL : 0 < L) (i : ℕ) :
    coefCell L i = max 1 (((i:ℝ)+1)/L) := by
  have hL' : 0 < (L:ℝ) := by exact_mod_cast hL
  unfold coefCell
  split_ifs with h
  · rw [max_eq_right ((le_div_iff₀ hL').mpr (by norm_num; exact_mod_cast (show L ≤ i+1 by omega))),
      Nat.cast_sub (show L ≤ i+1 by omega),Nat.cast_add,Nat.cast_one]
    field_simp; ring
  · rw [max_eq_left ((div_le_iff₀ hL').mpr (by norm_num; exact_mod_cast (show i+1 ≤ L by omega)))]
    ring

theorem cumulative_price (P : Finset ℕ) (b L i : ℕ) (hL : 0 < L) (δ : ℝ) (hδ : 0 ≤ δ)
    (cap : (∑ n ∈ moduli P (b^(i+1)),(n.totient:ℝ)⁻¹) ≤ max 1 (((i:ℝ)+1)/L)+δ) :
    (∑ n ∈ moduli P (b^(i+1)),(n.totient:ℝ)⁻¹) ≤ (1+δ)*coefCell L i := by
  rw [coefCell_eq hL]
  exact cap.trans (by nlinarith [mul_le_mul_of_nonneg_left (le_max_left (1:ℝ) (((i:ℝ)+1)/L)) hδ])

/-- The `Nat.log` cell is closed on the *left*, whereas the sharp arithmetic
band has the left endpoint excluded. A nonunit rough integer cannot be an exact
grid power, since all prime factors of the grid base are already removed. -/
theorem gcd_cells (D : Finset ℕ) (b L K : ℕ) (hb : 1 < b) (hL : 0 < L)
    (hD : ∀ g ∈ D, 0 < g ∧ ∀ p : ℕ,p.Prime → p ∣ g → b^L < p)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hband : ∀ l, L ≤ l → l ≤ K →
      (∑ g ∈ D with b^l < g ∧ g ≤ b^(l+1), (g.totient:ℝ)⁻¹) ≤ (L:ℝ)⁻¹ + δ)
    (l : ℕ) (hl : l ≤ K) :
    (∑ g ∈ D with Nat.log b g = l,(g:ℝ)⁻¹) ≤ (1+L*δ)*gcdCell L l := by
  let T := D.filter fun g => Nat.log b g = l
  have hL0 : (L:ℝ) ≠ 0 := by positivity
  have hb' : 0 < b := by omega
  have small g (hg : g ∈ D) (hn : g ≠ 1) : b^L < g :=
    ((hD g hg).2 g.minFac (Nat.minFac_prime hn) (Nat.minFac_dvd g)).trans_le
      (Nat.le_of_dvd (hD g hg).1 (Nat.minFac_dvd g))
  change (∑ g ∈ T,(g:ℝ)⁻¹) ≤ _
  by_cases h : L ≤ l
  · have hl0 : l ≠ 0 := by omega
    rw [gcdCell,if_neg hl0,if_pos h,zero_add]
    let U := D.filter fun g => b^l < g ∧ g ≤ b^(l+1)
    have sub : T ⊆ U := by
      intro g h'; obtain ⟨hg,he⟩ := mem_filter.mp h'
      refine mem_filter.mpr ⟨hg,lt_of_le_of_ne (he ▸ Nat.pow_log_le_self b (hD g hg).1.ne') ?_,
        (he ▸ Nat.lt_pow_succ_log_self hb g).le⟩
      intro eq
      have hp := Nat.minFac_prime (ne_of_gt hb)
      have hd := (Nat.minFac_dvd b).trans (dvd_pow_self b hl0)
      have hge : b ≤ b^L := by simpa using (Nat.pow_le_pow_right hb' (show 1 ≤ L from hL))
      have hh := (hD g hg).2 b.minFac hp (eq ▸ hd)
      exact hh.not_ge ((Nat.le_of_dvd hb' (Nat.minFac_dvd b)).trans hge)
    calc
      _ ≤ ∑ g ∈ T,(g.totient:ℝ)⁻¹ := by
        apply sum_le_sum; intro g hg
        have hg' := (hD g (mem_filter.mp hg).1).1
        exact (inv_le_inv₀ (Nat.cast_pos.mpr hg') (Nat.cast_pos.mpr (Nat.totient_pos.mpr hg'))).mpr
          (by exact_mod_cast Nat.totient_le g)
      _ ≤ ∑ g ∈ U,(g.totient:ℝ)⁻¹ := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
      _ ≤ (L:ℝ)⁻¹+δ := hband l h hl
      _ = _ := by field_simp
  · have hum g (hg : g ∈ T) : g = 1 := by
      obtain ⟨hg,he⟩ := mem_filter.mp hg
      by_contra hn
      have hm : g < b^(l+1) := he ▸ Nat.lt_pow_succ_log_self hb g
      exact (small g hg hn).not_ge (hm.le.trans (Nat.pow_le_pow_right hb' (by omega)))
    rw [gcdCell,if_neg h,add_zero]
    by_cases hl0 : l = 0
    · rw [if_pos hl0,mul_one]
      have sub : T ⊆ {1} := fun g hg => mem_singleton.mpr (hum g hg)
      calc
        _ ≤ ∑ g ∈ ({1}:Finset ℕ),(g:ℝ)⁻¹ := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
        _ ≤ _ := by simp; positivity
    · rw [if_neg hl0,mul_zero]
      have ht : T = ∅ := eq_empty_iff_forall_notMem.mpr (fun g hg => by
        have hh := (mem_filter.mp hg).2
        rw [hum g hg,Nat.log_one_right] at hh; exact hl0 hh.symm)
      simp [ht]

/-- The discrepancy that actually occurs in the square, centered at `M`.
`M` may include the core volume; it need not equal the length of `A`. -/
def discrepancy (Z : Finset ℤ) (M : ℝ) (d : ℕ) : ℝ :=
  ((Z.filter (fun x => (d:ℤ) ∣ x)).card:ℝ) - M/d

def err (Z : Finset ℤ) (P : Finset ℕ) (R : ℕ) (M : ℝ) (v : ℕ × ℕ) : ℝ :=
  weight P R v.1.primeFactors * weight P R v.2.primeFactors * discrepancy Z M (lcmOf v)

theorem masked_price (Z : Finset ℤ) (P Gcds : Finset ℕ) (b R W m K : ℕ) (S : Finset (ℕ×ℕ))
    (A Q U M E : ℝ) (f : ℕ → ℝ) (hb : 1 < b) (hm : 0 < m) (hW : 0 < W)
    (hP : ∀ p ∈ P,Nat.Prime p) (hrough : ∀ p ∈ P, W < p)
    (hA0 : 0 ≤ A) (hQ0 : 0 ≤ Q) (hU0 : 0 ≤ U) (hE : 0 ≤ E)
    (hS : ∀ v ∈ S, v ∈ moduli P R ×ˢ moduli P R ∧ level b R v ≤ K ∧ gcdOf v ∈ Gcds)
    (hA : ∀ g ∈ Gcds, ∀ i ≤ K, arm (moduli P R) b R g i ≤ A)
    (hQ : ∀ l ≤ K, (∑ g ∈ Gcds with Nat.log b g = l,(g:ℝ)⁻¹) ≤ Q*gcdCell (2*m) l)
    (hU : ∀ i ≤ K, (∑ n ∈ moduli P (b^(i+1)),(n.totient:ℝ)⁻¹) ≤ U*coefCell (2*m) i)
    (hf : ∀ s ≤ K, 0 ≤ f s)
    (he : ∀ v ∈ S, |discrepancy Z M (lcmOf v)| ≤ E*f (level b R v)/(lcmOf v:ℝ)) :
    ((Z.filter (fun x => ∀ p ∈ P, ¬ (p:ℤ) ∣ x)).card:ℝ) * (G P R)^2 ≤ M*G P R +
      ∑ v ∈ (moduli P R ×ˢ moduli P R) \ S,err Z P R M v +
      (((inflation R W*U)^2*E*A^2*Q) * ∑ s ∈ range (K+1), f s*(m*rho (((s:ℝ)+4)/m))) := by
  have sub : S ⊆ moduli P R ×ˢ moduli P R := fun v hv => (hS v hv).1
  have H d (hd : d ∈ moduli P R) (hi : bin b R d ≤ K) : |weight P R d.primeFactors| ≤
      (inflation R W*U)*coefCell (2*m) (bin b R d) := by
    calc
      _ ≤ _ := coef_bound P b R W hb hW hP hrough hd
      _ ≤ inflation R W*(U*coefCell (2*m) (bin b R d)) :=
        mul_le_mul_of_nonneg_left (hU _ hi) (Real.exp_pos _).le
      _ = _ := by ring
  have hw v (hv : v ∈ S) := (hS v hv).2.1
  have h := MaskedBins1.priced (moduli P R) Gcds b R m K hm S A Q (inflation R W*U) E
    (fun d => weight P R d.primeFactors) (discrepancy Z M) f (fun d hd => (moduli_spec P R hP hd).1)
    hA0 hQ0 (mul_nonneg (Real.exp_pos _).le hU0) hE hS hA hQ
    (fun v hv => ⟨H _ (mem_product.mp (sub hv)).1 (by have := hw v hv; unfold level depth at this; omega),
      H _ (mem_product.mp (sub hv)).2 (by have := hw v hv; unfold level depth at this; omega)⟩) hf he
  refine (KernelCoeff1.masked Z P R M hP).trans ?_
  change M*G P R + (∑ v ∈ moduli P R ×ˢ moduli P R,err Z P R M v) ≤ _
  rw [← sum_sdiff sub,← add_assoc]
  exact add_le_add_right ((le_abs_self _).trans h) _

end
end BinKernel1
