import Submission.Proof.G23

/-! A uniform expansion for the truncated reciprocal-totient mass with a set of primes omitted.
The logarithmic drift is computed exactly, even for the excluded primes. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Masked23
open Finset Real
open Erdos970.Harmonic23 (mass)
noncomputable section

private theorem harmonic_base {δ x : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (hx : 0 < x) :
    |(harmonic ⌊x⌋₊ : ℝ) - (log x + eulerMascheroniConstant)| ≤ (2+1/δ) * x^(-δ) := by
  by_cases hx' : 1 ≤ x
  · let n := ⌊x⌋₊
    have hn : 0 < n := Nat.floor_pos.2 hx'
    have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
    have hfx : (n:ℝ) ≤ x := Nat.floor_le hx.le
    have hxf : x < (n:ℝ)+1 := Nat.lt_floor_add_one _
    have hL := Real.log_le_log hn0 hfx
    have hU := Real.log_le_log hx hxf.le
    have ha := eulerMascheroniSeq_lt_eulerMascheroniConstant n
    change (harmonic n:ℝ) - log ((n:ℝ)+1) < _ at ha
    have hb := eulerMascheroniConstant_lt_eulerMascheroniSeq' n
    simp only [eulerMascheroniSeq',hn.ne',if_false] at hb
    have h1 : log ((n:ℝ)+1) - log n ≤ 1/(n:ℝ) := by
      rw [← log_div (by positivity) hn0.ne']
      apply (log_le_sub_one_of_pos (div_pos (by positivity) hn0)).trans
      field_simp
      linarith
    have herr : |(harmonic n : ℝ) - (log x + eulerMascheroniConstant)| ≤ 1/(n:ℝ) :=
      abs_le.2 ⟨by linarith, by linarith⟩
    have hir : 1/(n:ℝ) ≤ 2 * x^(-1:ℝ) := by
      rw [rpow_neg_one, ← div_eq_mul_inv]
      exact (div_le_div_iff₀ hn0 hx).2 (by linarith)
    have hpow := rpow_le_rpow_of_exponent_le hx' (show -(1:ℝ) ≤ -δ by linarith)
    exact (herr.trans hir).trans (mul_le_mul (le_add_of_nonneg_right (by positivity)) hpow (by positivity) (by positivity))
  · rw [not_le] at hx'
    have hf : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.2 hx'
    simp only [hf, harmonic_zero, Rat.cast_zero, zero_sub, abs_neg]
    have hlog := log_nonpos hx.le hx'.le
    have hpow := one_le_rpow_of_pos_of_le_one_of_nonpos hx hx'.le (neg_nonpos.2 hδ.le)
    have hlg := log_le_sub_one_of_pos (rpow_pos_of_pos hx (-δ))
    rw [log_rpow hx] at hlg
    have hm : -log x ≤ x^(-δ) / δ := (le_div_iff₀ hδ).2 (by nlinarith)
    have hg : (0:ℝ) < eulerMascheroniConstant := by linarith [one_half_lt_eulerMascheroniConstant]
    rw [add_mul, one_div_mul_eq_div]
    exact abs_le.2 ⟨by linarith, by linarith [eulerMascheroniConstant_lt_two_thirds]⟩

private def fac (W : Finset ℕ) (p n : ℕ) : ℝ :=
  if p ∈ W then if p ∣ n then 0 else 1
  else if p^2 ∣ n then 0 else if p ∣ n then (p:ℝ)/(p-1) else 1

private def coeff (W s : Finset ℕ) (n : ℕ) : ℝ :=
  (n:ℝ)⁻¹ * ∏ p ∈ s, fac W p n

private def cum (W s : Finset ℕ) (N : ℕ) : ℝ := ∑ n ∈ Icc 1 N, coeff W s n
private def c (p : ℕ) : ℝ := 1 / ((p:ℝ)*(p-1))

private theorem coeff_scale {W : Finset ℕ} {s : Finset ℕ} (r : ℕ) (hr : ∀ q ∈ s, q.Coprime r) (n : ℕ) :
    coeff W s (n*r) = (r:ℝ)⁻¹ * coeff W s n := by
  unfold coeff
  have h (q) (hq : q ∈ s) : fac W q (n*r) = fac W q n := by
    unfold fac
    simp only [((hr q hq).pow_left 2).dvd_mul_right, (hr q hq).dvd_mul_right]
  rw [prod_congr rfl h, Nat.cast_mul, mul_inv_rev, mul_assoc]

private theorem sum_multiples {W : Finset ℕ} {s : Finset ℕ} (N r : ℕ) (hr : 0 < r)
    (hc : ∀ q ∈ s, q.Coprime r) :
    (∑ n ∈ Icc 1 N, if r ∣ n then coeff W s n else 0) = (r:ℝ)⁻¹ * cum W s (N/r) := by
  rw [← sum_filter]
  have himg : ((Icc 1 N).filter (r ∣ ·)) = (Icc 1 (N/r)).image (·*r) := by
    ext n
    constructor
    · intro h
      obtain ⟨⟨hn, hN⟩, hn'⟩ := (mem_filter.1 h).imp_left mem_Icc.1
      have he := Nat.div_mul_cancel hn'
      exact mem_image.2 ⟨n/r, mem_Icc.2 ⟨Nat.div_pos (Nat.le_of_dvd hn hn') hr,
        Nat.div_le_div_right hN⟩, he⟩
    · rintro h
      obtain ⟨j,hj,rfl⟩ := mem_image.1 h
      exact mem_filter.2 ⟨mem_Icc.2 ⟨by nlinarith [(mem_Icc.1 hj).1],
         (Nat.le_div_iff_mul_le hr).1 (mem_Icc.1 hj).2⟩, dvd_mul_left _ _⟩
  rw [himg, sum_image (mul_left_injective₀ hr.ne').injOn, cum, mul_sum]
  exact sum_congr rfl (fun n _ ↦ coeff_scale r hc n)

private theorem update_allowed (W s : Finset ℕ) (hs : ∀ q ∈ s, q.Prime) (p : ℕ) (hp : p.Prime)
    (hps : p ∉ s) (hpW : p ∉ W) (N : ℕ) :
    cum W (insert p s) N = cum W s N + c p * (cum W s (N/p) - cum W s (N/p^2)) := by
  have hcp (q : ℕ) (hq : q ∈ s) : q.Coprime p :=
    (Nat.coprime_primes (hs _ hq) hp).mpr (by rintro rfl; exact hps hq)
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (p:ℝ) ≠ 0 := by positivity
  have h0 : (p:ℝ)-1 ≠ 0 := by linarith
  have h (n : ℕ) : coeff W (insert p s) n = coeff W s n + c p * p *
      (if p ∣ n then coeff W s n else 0) - c p * (p:ℝ)^2 * (if p^2 ∣ n then coeff W s n else 0) := by
    have hfac : coeff W (insert p s) n = fac W p n * coeff W s n := by simp [coeff,hps]; ring
    rw [hfac]; simp only [fac, hpW, if_false]
    by_cases hd : p^2 ∣ n
    · have hd' : p ∣ n := (dvd_pow_self _ (by decide : 2≠0)).trans hd
      simp [hd, hd', c]; field_simp; ring
    · by_cases hd' : p ∣ n
      · simp [hd, hd', c]; field_simp; ring
      · simp [hd, hd']
  unfold cum at ⊢
  simp_rw [h, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  rw [sum_multiples N p hp.pos hcp, sum_multiples N (p^2) (pow_pos hp.pos _) (fun q hq ↦ (hcp q hq).pow_right 2)]
  dsimp only [cum]
  push_cast
  field_simp
  ring

private theorem update_excluded (W s : Finset ℕ) (hs : ∀ q ∈ s, q.Prime) (p : ℕ) (hp : p.Prime)
    (hps : p ∉ s) (hpW : p ∈ W) (N : ℕ) :
    cum W (insert p s) N = cum W s N - (p:ℝ)⁻¹ * cum W s (N/p) := by
  have hcp (q : ℕ) (hq : q ∈ s) : q.Coprime p :=
    (Nat.coprime_primes (hs _ hq) hp).mpr (by rintro rfl; exact hps hq)
  have h (n : ℕ) : coeff W (insert p s) n = coeff W s n - (if p ∣ n then coeff W s n else 0) := by
    have hfac : coeff W (insert p s) n = fac W p n * coeff W s n := by simp [coeff,hps]; ring
    rw [hfac]; simp only [fac, hpW, if_true]; split_ifs <;> ring
  unfold cum at ⊢
  simp_rw [h, sum_sub_distrib]
  rw [sum_multiples N p hp.pos hcp]
  rfl

private theorem cum_empty (W : Finset ℕ) (N : ℕ) : cum W ∅ N = harmonic N := by
  simp [cum, coeff, harmonic_eq_sum_Icc]

private def slope (W : Finset ℕ) (p : ℕ) : ℝ := if p ∈ W then 1 - (p:ℝ)⁻¹ else 1
private def drift (W : Finset ℕ) (p : ℕ) : ℝ :=
  if p ∈ W then log p / (p-1) else c p * log p
private def fact (W : Finset ℕ) (δ : ℝ) (p : ℕ) : ℝ :=
  if p ∈ W then 1 + (p:ℝ)⁻¹ * (p:ℝ)^δ else 1 + c p * ((p:ℝ)^δ + (p:ℝ)^(2*δ))

private def main (W s : Finset ℕ) (x : ℝ) : ℝ :=
    (∏ p ∈ s, slope W p) * (log x + eulerMascheroniConstant + ∑ p ∈ s, drift W p)
private def err (W s : Finset ℕ) (x : ℝ) : ℝ := cum W s ⌊x⌋₊ - main W s x

private theorem main_allowed {W s : Finset ℕ} {p : ℕ} (hp : p.Prime) (hps : p∉s) (hpW : p∉W)
    {x : ℝ} (hx : 0<x) :
    main W (insert p s) x = main W s x + c p * (main W s (x/p) - main W s (x/(p:ℝ)^2)) := by
  have hp0 : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  simp only [main, prod_insert hps, sum_insert hps, slope, drift, hpW, if_false, one_mul,
    log_div hx.ne' hp0, log_div hx.ne' (pow_ne_zero 2 hp0), log_pow, Nat.cast_ofNat]
  ring

private theorem main_excluded {W s : Finset ℕ} {p : ℕ} (hp : p.Prime) (hps : p∉s) (hpW : p∈W)
    {x : ℝ} (hx : 0<x) :
    main W (insert p s) x = main W s x - (p:ℝ)⁻¹ * main W s (x/p) := by
  have hp0 : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp1 : (p:ℝ)-1 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hp.ne_one)
  simp only [main, prod_insert hps, sum_insert hps, slope, drift, hpW, if_true, log_div hx.ne' hp0]
  field_simp
  ring

private theorem err_allowed {W s : Finset ℕ} (hs : ∀ q∈s, q.Prime) {p : ℕ} (hp : p.Prime)
    (hps : p∉s) (hpW : p∉W) {x : ℝ} (hx : 0<x) :
    err W (insert p s) x = err W s x + c p * (err W s (x/p) - err W s (x/(p:ℝ)^2)) := by
  unfold err
  rw [main_allowed hp hps hpW hx, update_allowed W s hs p hp hps hpW ⌊x⌋₊,
    ← Nat.cast_pow, Nat.floor_div_natCast, Nat.floor_div_natCast]
  ring

private theorem err_excluded {W s : Finset ℕ} (hs : ∀ q∈s, q.Prime) {p : ℕ} (hp : p.Prime)
    (hps : p∉s) (hpW : p∈W) {x : ℝ} (hx : 0<x) :
    err W (insert p s) x = err W s x - (p:ℝ)⁻¹ * err W s (x/p) := by
  unfold err
  rw [main_excluded hp hps hpW hx, update_excluded W s hs p hp hps hpW ⌊x⌋₊, Nat.floor_div_natCast]
  ring

private theorem scaled {x y : ℝ} (hx : 0≤x) (hy : 0≤y) (δ : ℝ) :
    (x/y)^(-δ) = x^(-δ) * y^δ := by
  rw [div_rpow hx hy, rpow_neg hy, div_inv_eq_mul]

private theorem bound (W s : Finset ℕ) (hs : ∀ q∈s, q.Prime) {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1)
    (x : ℝ) (hx : 0<x) :
    |err W s x| ≤ (2+1/δ) * (∏ p ∈ s, fact W δ p) * x^(-δ) := by
  induction s using Finset.induction_on generalizing x with
  | empty => simpa [err, main, cum_empty] using harmonic_base hδ hδ' hx
  | @insert p s hps IH =>
    have hp : p.Prime := hs _ (mem_insert_self _ _)
    have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
    have hp2 : (1:ℝ)<p := by exact_mod_cast hp.one_lt
    have hca : 0 ≤ c p := by unfold c; positivity
    have hs' : ∀ q∈s, q.Prime := fun q hq ↦ hs _ (mem_insert_of_mem hq)
    have h0 := IH hs' x hx
    have h1 := IH hs' (x/p) (div_pos hx hp0)
    have h2 := IH hs' (x/(p:ℝ)^2) (div_pos hx (sq_pos_of_pos hp0))
    rw [scaled hx.le hp0.le] at h1
    have he : ((p:ℝ)^2)^δ = (p:ℝ)^(2*δ) := by
      rw [←rpow_natCast (p:ℝ) 2, ←rpow_mul hp0.le, Nat.cast_ofNat]
    rw [scaled hx.le (sq_nonneg _), he] at h2
    rw [prod_insert hps]
    by_cases hpW : p∈W
    · rw [err_excluded hs' hp hps hpW hx, fact, if_pos hpW]
      have ha := abs_sub (err W s x) ((p:ℝ)⁻¹ * err W s (x/p))
      rw [abs_mul, abs_of_nonneg (inv_nonneg.2 hp0.le)] at ha
      have h1' := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hp0.le)
      linarith
    · rw [err_allowed hs' hp hps hpW hx, fact, if_neg hpW]
      have ha := abs_add_le (err W s x) (c p * (err W s (x/p) - err W s (x/(p:ℝ)^2)))
      have hb := abs_sub (err W s (x/p)) (err W s (x/(p:ℝ)^2))
      rw [abs_mul, abs_of_nonneg hca] at ha
      have hh := mul_le_mul_of_nonneg_left (hb.trans (add_le_add h1 h2)) hca
      linarith

private theorem c_half {p : ℕ} (hp : p.Prime) :
    c p * (2 * (p:ℝ)^(1/2:ℝ)) ≤ 4*(p:ℝ)^(-(3/2:ℝ)) := by
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : 0 < (p:ℝ) := by linarith
  have hpm : 0 < (p:ℝ)-1 := by linarith
  have hc : c p ≤ 2*(p:ℝ)^(-2:ℝ) := by
    rw [rpow_neg hp0.le, rpow_two]
    unfold c
    field_simp
    nlinarith
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_
  rw [show -(3/2:ℝ) = -2 + 1/2 by ring, rpow_add hp0]
  ring

private def b (p : ℕ) : ℝ := 4*(p:ℝ)^(-(3/2:ℝ))
private def B : ℝ := ∑' n : ℕ, b n
private theorem bsum : Summable b := (summable_nat_rpow.2 (by norm_num : -(3/2:ℝ) < -1)).mul_left 4

def inflation (W : Finset ℕ) (δ : ℝ) : ℝ := ∏ p ∈ W, (1 + (p:ℝ)^(δ-1))

private theorem fact_prod {s W : Finset ℕ} (hW : W ⊆ s) (hs : ∀ p∈s, p.Prime)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/4) :
    (∏ p ∈ s, fact W δ p) ≤ exp B * inflation W δ := by
  have hc {p : ℕ} (hp : p.Prime) : 0 ≤ c p := by
    have : (1:ℝ)<p := by exact_mod_cast hp.one_lt
    unfold c; positivity
  have hi (p : ℕ) (hp : p∈s) : fact W δ p ≤ exp (b p) * (if p∈W then 1+(p:ℝ)^(δ-1) else 1) := by
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (hs _ hp).two_le
    have hp0 : 0 < (p:ℝ) := by linarith
    by_cases he : p ∈ W
    · simp only [fact, he, if_true]
      rw [rpow_sub hp0, rpow_one, div_eq_inv_mul]
      have hx : 1 ≤ exp (b p) := one_le_exp_iff.2 (by unfold b; positivity)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hx (show 0≤1+(p:ℝ)⁻¹*(p:ℝ)^δ by positivity)
    · simp only [fact, he, if_false, mul_one]
      apply le_trans _ (add_one_le_exp (b p))
      have h1 := rpow_le_rpow_of_exponent_le (by linarith : 1≤(p:ℝ)) (by linarith : δ ≤ 1/2)
      have h2 := rpow_le_rpow_of_exponent_le (by linarith : 1≤(p:ℝ)) (by linarith : 2*δ ≤ 1/2)
      have h := mul_le_mul_of_nonneg_left (show (p:ℝ)^δ + (p:ℝ)^(2*δ) ≤ 2*(p:ℝ)^(1/2:ℝ) by linarith) (hc (hs _ hp))
      dsimp [b]
      linarith [c_half (hs _ hp)]
  have h0 (p : ℕ) (hp : p∈s) : 0 ≤ fact W δ p := by
    have hpos := hc (hs _ hp)
    dsimp [fact]; split_ifs <;> positivity
  have hprod := prod_le_prod h0 hi
  rw [prod_mul_distrib, ← exp_sum, ← prod_filter] at hprod
  have hfilter : s.filter (· ∈ W) = W := by ext p; simp only [mem_filter]; exact and_iff_right_of_imp (hW ·)
  rw [hfilter] at hprod
  have hsum := bsum.sum_le_tsum s (fun p _ ↦ by unfold b; positivity)
  exact hprod.trans (mul_le_mul_of_nonneg_right (exp_le_exp.2 hsum) (prod_nonneg fun p _ ↦ by positivity))

/-- Squarefree reciprocal-totient weight, restricted to numbers with no prime in `W`. -/
def maskedMass (W : Finset ℕ) (n : ℕ) : ℝ := if ∃ p∈W, p ∣ n then 0 else mass n

def density (W : Finset ℕ) : ℝ := ∏ p ∈ W, (1 - (p:ℝ)⁻¹)

private theorem coeff_eq {s W : Finset ℕ} (hs : ∀ p∈s, p.Prime) (hWs : W⊆s)
    {n : ℕ} (hn0 : n≠0) (hP : n.primeFactors ⊆ s) : coeff W s n = maskedMass W n := by
  by_cases hb : ∃ p∈W, p ∣ n
  · rw [maskedMass, if_pos hb]
    obtain ⟨p,hW,hpn⟩ := hb
    rw [coeff, prod_eq_zero (hWs hW) (by simp [fac,hW,hpn]), mul_zero]
  rw [maskedMass, if_neg hb]
  have hW (p : ℕ) (hd : p ∣ n) : p ∉ W := fun h ↦ hb ⟨p,h,hd⟩
  by_cases h : Squarefree n
  · simp only [mass,h,if_true]
    have he : (n.totient:ℝ) = n * ∏ p ∈ n.primeFactors, (1 - (p:ℝ)⁻¹) := by
      have hq := congrArg (fun r : ℚ ↦ (r:ℝ)) (Nat.totient_eq_mul_prod_factors n)
      push_cast at hq
      exact hq
    rw [he, mul_inv_rev, ← prod_inv_distrib, mul_comm, coeff]
    congr 1
    apply Eq.symm
    apply prod_subset_one_on_sdiff hP
    · intro p hp
      obtain ⟨hps,hpn⟩ := mem_sdiff.1 hp
      have hp' := hs p hps
      have hndvd : ¬ p ∣ n := fun hd ↦ hpn (hp'.mem_primeFactors hd hn0)
      have hnsq : ¬ p^2 ∣ n := fun (hd : p^2 ∣ n) ↦ hndvd ((dvd_pow_self _ (by decide : 2≠0)).trans hd)
      simp [fac,hnsq,hndvd]
    · intro p hp
      have hp' := Nat.prime_of_mem_primeFactors hp
      have hnotsq : ¬ p^2 ∣ n := by simpa [pow_two] using (Nat.squarefree_iff_prime_squarefree.mp h) p hp'
      have h0 : (1:ℝ) < p := by exact_mod_cast hp'.one_lt
      have hpn := Nat.dvd_of_mem_primeFactors hp
      simp [fac,hnotsq,hpn,hW p hpn]
      field_simp
  · simp only [mass,h,if_false,coeff]
    obtain ⟨p,hp,hp2⟩ := by simpa only [Nat.squarefree_iff_prime_squarefree, not_forall, Classical.not_imp, not_not] using h
    have hpd : p ∣ n := (dvd_mul_right p p).trans hp2
    have hfac : fac W p n = 0 := by simp [fac,pow_two,hp2,hW p hpd]
    rw [prod_eq_zero (hP (hp.mem_primeFactors hpd hn0)) hfac, mul_zero]

private def term (p : ℕ) : ℝ := if p.Prime then c p * log p else 0
private theorem term0 (n : ℕ) : 0 ≤ term n := by
  by_cases hn : n.Prime
  · have : (1:ℝ)<n := by exact_mod_cast hn.one_lt
    simp only [term,hn,if_true,c]; positivity
  · simp [term,hn]

private theorem term_le (n : ℕ) : term n ≤ b n := by
  by_cases hp : n.Prime
  · have hp2 : (1:ℝ) < n := by exact_mod_cast hp.one_lt
    have hp0 : 0 < (n:ℝ) := by linarith
    have hlog := log_le_sub_one_of_pos (sqrt_pos.2 hp0)
    rw [log_sqrt hp0.le, sqrt_eq_rpow] at hlog
    simp only [term,hp,if_true]
    have hc : 0≤c n := by unfold c; positivity
    exact (mul_le_mul_of_nonneg_left (by linarith : log n ≤ 2*(n:ℝ)^(1/2:ℝ)) hc).trans (c_half hp)
  · simp only [term,hp,if_false,b]; positivity

private theorem term_sum : Summable term := bsum.of_nonneg_of_le term0 term_le

/-- The universal constant term in the unmasked squarefree reciprocal-totient sum. -/
def constant : ℝ := eulerMascheroniConstant + ∑' p : ℕ, term p

private def beta (p : ℕ) : ℝ := 4*(p:ℝ)^(-(5/4:ℝ))
private def Kt : ℝ := ∑' n : ℕ, beta n
private theorem betasum : Summable beta :=
  (summable_nat_rpow.2 (by norm_num : -(5/4:ℝ) < -1)).mul_left 4

private theorem tail_bound (s : Finset ℕ) {x δ : ℝ} (hx : 0<x) (hδ : 0<δ) (hδ' : δ ≤ 1/4)
    (hxs : ⌊x⌋₊.primesLE ⊆ s) :
    |(∑ p ∈ s, term p) - ∑' p : ℕ, term p| ≤ x^(-δ)*Kt := by
  let T : Set ℕ := (↑s)ᶜ
  have hi (r : T) : term r ≤ x^(-δ)*beta r := by
    by_cases hp : (r:ℕ).Prime
    · have hp1 : 1 ≤ (r:ℝ) := by exact_mod_cast hp.one_lt.le
      have hp0 : 0 < (r:ℝ) := by linarith
      have hpr : ⌊x⌋₊ < (r:ℕ) := lt_of_not_ge (fun h ↦ r.prop (hxs (Nat.mem_primesLE.2 ⟨h,hp⟩)))
      have hy : x ≤ (r:ℝ) := ((Nat.floor_lt hx.le).1 hpr).le
      have hr1 := rpow_le_rpow_of_nonpos hx hy (neg_nonpos.2 hδ.le)
      have hr2 := rpow_le_rpow_of_exponent_le hp1 (by linarith : δ-(3/2:ℝ) ≤ -(5/4:ℝ))
      have hr := mul_le_mul hr1 hr2 (by positivity) (by positivity)
      rw [← rpow_add hp0, show -δ+(δ-3/2) = -(3/2:ℝ) by ring] at hr
      apply (term_le r).trans
      dsimp [b,beta]; linarith
    · simp only [term,hp,if_false,beta]; positivity
  have ht := Summable.tsum_le_tsum_of_inj (fun r : T ↦ (r:ℕ)) Subtype.val_injective
    (fun n _ ↦ by dsimp [beta]; positivity) hi (term_sum.subtype _) (betasum.mul_left (x^(-δ)))
  rw [tsum_mul_left] at ht
  have hpos : 0 ≤ ∑' r : T, term r := tsum_nonneg (fun r ↦ term0 r)
  have hsum := term_sum.sum_add_tsum_compl (s:=s)
  have hse : ∑ p∈s,term p + (∑' r : T, term r) = ∑' p:ℕ, term p := hsum
  rw [← hse, sub_add_cancel_left, abs_neg, abs_of_nonneg hpos]
  exact ht

private theorem density_range (W : Finset ℕ) (hW : ∀p∈W, p.Prime) :
    0 ≤ density W ∧ density W ≤ 1 := by
  have hlocal (p : ℕ) (h : p ∈ W) : 0 ≤ 1-(p:ℝ)⁻¹ :=
    sub_nonneg.2 (inv_le_one_of_one_le₀ (by exact_mod_cast (hW _ h).one_lt.le))
  exact ⟨prod_nonneg hlocal, prod_le_one hlocal (fun p _ ↦ by linarith [show 0 ≤ (p:ℝ)⁻¹ by positivity])⟩

private theorem main_eq {W s : Finset ℕ} (hs : ∀p∈s,p.Prime) (hWs : W ⊆ s) (x : ℝ) :
    main W s x = density W * (log x + eulerMascheroniConstant + ∑ p∈s, term p + ∑ p∈W, log p / p) := by
  have hf : s.filter (· ∈ W) = W := by ext p; simp only [mem_filter]; exact and_iff_right_of_imp (hWs ·)
  have hi (p : ℕ) (hps : p∈s) :
      drift W p = term p + if p∈W then log p / p else 0 := by
    have hp := hs p hps
    have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
    have hp2 : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
    simp only [term,hp,if_true,drift,c]
    split_ifs
    · have hm : (p:ℝ)-1 ≠ 0 := by linarith
      field_simp
      ring
    · ring
  unfold main density
  simp only [slope, ← prod_filter, hf, Finset.sum_congr rfl hi, sum_add_distrib, ← sum_filter]
  ring

/-- Precise main term and power remainder, uniform in cutoff, exponent, and omitted prime set. -/
theorem expansion : ∃ C > (0:ℝ), ∀ W : Finset ℕ, (∀ p ∈ W, p.Prime) →
    ∀ x δ : ℝ, 0<x → 0<δ → δ ≤ 1/4 →
    |(∑ n∈Icc 1 ⌊x⌋₊, maskedMass W n) -
      density W * (log x + constant + ∑ p∈W, log p / p)| ≤ C/δ * x^(-δ) * inflation W δ := by
  have hKt : 0 ≤ Kt := by unfold Kt beta; positivity
  refine ⟨3*exp B+Kt, by positivity, fun W hW x δ hx hδ hδ' ↦ ?_⟩
  let s := W ∪ ⌊x⌋₊.primesLE
  have hWs : W ⊆ s := subset_union_left
  have hxs : ⌊x⌋₊.primesLE ⊆ s := subset_union_right
  have hs (p : ℕ) (h : p∈s) : p.Prime := (mem_union.1 h).elim (hW _) (fun h' ↦ (Nat.mem_primesLE.1 h').2)
  have hE := bound W s hs hδ (by linarith) x hx
  rw [err, main_eq hs hWs, cum] at hE
  have hcoeff (n : ℕ) (hn : n∈Icc 1 ⌊x⌋₊) : coeff W s n = maskedMass W n := by
    obtain ⟨hn1,hnx⟩ := mem_Icc.1 hn
    apply coeff_eq hs hWs (by omega)
    intro p hp
    exact hxs <| Nat.mem_primesLE.2 ⟨(Nat.le_of_dvd hn1 (Nat.dvd_of_mem_primeFactors hp)).trans hnx,
        Nat.prime_of_mem_primeFactors hp⟩
  rw [Finset.sum_congr rfl hcoeff] at hE
  have hT := tail_bound s hx hδ hδ' hxs
  have hI : 1 ≤ inflation W δ := one_le_prod (fun p _ ↦ le_add_of_nonneg_right (by positivity))
  have hF := fact_prod hWs hs hδ hδ'
  have hN := density_range W hW
  have hre := mul_le_mul_of_nonneg_left hT hN.1
  have heq : density W * (log x + eulerMascheroniConstant + ∑ p∈s, term p + ∑ p∈W, log p / p) -
      density W * (log x + constant + ∑ p∈W, log p / p) =
      density W * ((∑p∈s,term p)-∑' p:ℕ, term p) := by unfold constant; ring
  have ht := abs_sub_le (∑ n∈Icc 1 ⌊x⌋₊, maskedMass W n)
    (density W * (log x + eulerMascheroniConstant + ∑ p∈s, term p + ∑ p∈W, log p / p))
    (density W * (log x + constant + ∑ p∈W, log p / p))
  rw [heq,abs_mul,abs_of_nonneg hN.1] at ht
  have htail := mul_le_mul_of_nonneg_right hN.2 (mul_nonneg (rpow_nonneg hx.le (-δ)) hKt)
  rw [one_mul] at htail
  have hu : 2 + 1/δ ≤ 3/δ := by field_simp; linarith
  have hv : 1 ≤ 1/δ := (le_div_iff₀ hδ).2 (by linarith)
  have hxi := mul_nonneg (rpow_nonneg hx.le (-δ)) hKt
  have hi0 := mul_le_mul hv hI (by norm_num : (0:ℝ)≤1) (by positivity)
  rw [one_mul] at hi0
  have herr1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hF (show 0≤2+1/δ by positivity)) (rpow_nonneg hx.le (-δ))
  have herr2 := mul_le_mul_of_nonneg_right hu (mul_nonneg (mul_nonneg (exp_pos B).le (zero_le_one.trans hI)) (rpow_nonneg hx.le (-δ)))
  have herr3 := mul_le_mul_of_nonneg_right hi0 hxi
  refine (ht.trans (add_le_add hE (hre.trans htail))).trans ?_
  simp only [div_eq_mul_inv] at herr1 herr2 herr3 ⊢
  linarith only [herr1,herr2,herr3]

#print axioms expansion
end
end Erdos970.Masked23
