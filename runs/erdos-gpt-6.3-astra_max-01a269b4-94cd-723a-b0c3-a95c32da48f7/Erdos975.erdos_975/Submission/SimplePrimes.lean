import Submission.Lifts
import Submission.Endpoint

/-!
# Selecting simple prime factors in the logarithmic root measure

Moduli with prime factors repeated or shared with an exceptional integer are
rare, provided only primes above a small power of `N` are considered.
Consequently we can select arbitrarily many simple prime factors on separated
scales and still fit their product times the modulus into the sampling range.
-/

noncomputable section
open Finset Filter Polynomial Real

namespace Erdos975

variable {f : ℤ[X]} {d p N D R : ℕ} {α β ε : ℝ}

lemma rho_dilate (hp : p.Prime) (hD : ∀ j, rho f (p^j) ≤ D) (hd : d ≠ 0) (r : ℕ) :
    (rho f (p^r * d) : ℝ) ≤ D * (rho f d : ℝ) := by
  rcases (rho f (p^r * d)).eq_zero_or_pos with h|h
  · rw [h,Nat.cast_zero]; positivity
  let j := d.factorization p
  have h₁ := (rhoFun_isMultiplicative f).2 ((Nat.coprime_ordCompl hp hd).pow_left (r+j))
  have h₂ := (rhoFun_isMultiplicative f).2 ((Nat.coprime_ordCompl hp hd).pow_left j)
  rw [pow_add,mul_assoc,Nat.ordProj_mul_ordCompl_eq_self] at h₁
  rw [Nat.ordProj_mul_ordCompl_eq_self] at h₂
  simp only [rhoFun_apply] at h₁ h₂
  have h₃ := rho_pos_of_dvd (pow_ne_zero j hp.ne_zero)
    ((Nat.ordProj_dvd d p).trans (dvd_mul_left d (p^r))) h
  rw [h₁,h₂]
  gcongr
  · rw [← pow_add]; exact hD _
  · exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast h₃)

lemma prime_power_mass (hp : p.Prime) (hD : ∀ j, rho f (p^j) ≤ D) (r : ℕ) :
    mass f N (fun d => p^r ∣ d) ≤ 1 / (p:ℝ)^r * (D * logRoots f N) := by
  let S := withProp N (fun d => p^r ∣ d)
  let g (d : ℕ) := d / p^r
  have hg (d) (hd : d ∈ S) : p^r * g d = d := Nat.mul_div_cancel' (mem_withProp.mp hd).2
  have hinj : Set.InjOn g ↑S := by
    intro d hd e he hde
    exact (hg d hd).symm.trans (by rw [hde]; exact hg e he)
  have hsub : S.image g ⊆ Icc 1 N := by
    intro i hi
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hi
    obtain ⟨hd',hdv⟩ := mem_withProp.mp hd
    obtain ⟨hd₁,hdN⟩ := mem_Icc.mp hd'
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hd₁ hdv) (pow_pos hp.pos _),
      (Nat.div_le_self _ _).trans hdN⟩
  calc
    _ ≤ 1 / (p:ℝ)^r * (D * ∑ i ∈ S.image g, rootWt f i) := by
      rw [sum_image hinj,mul_sum,mul_sum]
      refine sum_le_sum fun d hd => ?_
      have hi := Nat.one_le_iff_ne_zero.mp (mem_Icc.mp (hsub (mem_image_of_mem g hd))).1
      nth_rw 1 [← hg d hd]
      rw [rootWt,Nat.cast_mul,Nat.cast_pow]
      refine (div_le_div_of_nonneg_right (rho_dilate hp hD hi r) (by positivity)).trans_eq ?_
      unfold rootWt; ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
      exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => rootWt_nonneg ..)

lemma mass_le_sum {P : ℕ → Prop} {Q : ℕ → ℕ → Prop} (T : Finset ℕ)
    (h : ∀ d ∈ Icc 1 N, P d → ∃ p ∈ T, Q p d) :
    mass f N P ≤ ∑ p ∈ T, mass f N (Q p) := by
  unfold mass
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro d hd
  have h₀ (p : ℕ) (_ : p ∈ T) : 0 ≤ (@ite ℝ (Q p d) (Classical.propDecidable _) (rootWt f d) 0) := by
    split_ifs <;> simp [rootWt_nonneg]
  split_ifs with hdP
  · obtain ⟨p,hp,hq⟩ := h d hd hdP
    simpa only [if_pos hq] using single_le_sum h₀ hp
  · exact sum_nonneg h₀

private lemma inv_sum (hα : 0 < α) (hN : 0 < log N) :
    ∑ p ∈ abovePrimes α N, 1 / (p:ℝ) ≤ 2 / α := by
  apply (mul_le_mul_iff_right₀ (mul_pos hα hN)).mp
  rw [mul_sum, show α * log N * (2/α) = 2 * log N by field_simp]
  refine le_trans ?_ (log_prime_sum_bound zero_le_one hN.le (abovePrimes α N) ?_)
  · refine sum_le_sum fun p hp => ?_
    rw [mul_one_div,one_mul]
    exact div_le_div_of_nonneg_right (mem_abovePrimes.mp hp).2.2.le (Nat.cast_nonneg _)
  · intro p hp
    obtain ⟨hpN,hp',-⟩ := mem_abovePrimes.mp hp
    rw [one_mul]
    exact ⟨hp',log_le_log (Nat.cast_pos.mpr hp'.pos) (by exact_mod_cast hpN)⟩

private lemma shared_count (hα : 0 < α) (hN : 0 < log N) {C : ℕ} (hR : 0 < R) (h : R ≤ N^C) :
    (#{p ∈ abovePrimes α N | p ∣ R} : ℝ) ≤ C / α := by
  let S := (abovePrimes α N).filter fun p => p ∣ R
  have hp (p : ℕ) (hp : p ∈ S) := (mem_abovePrimes.mp (mem_filter.mp hp).1).2
  have hd : (∏ p ∈ S, p) ∣ R := prod_primes_dvd _
    (fun p h => Nat.prime_iff.mp (hp p h).1) (fun _ h => (mem_filter.mp h).2)
  apply (mul_le_mul_iff_left₀ (mul_pos hα hN)).mp
  calc
    _ = ∑ _p ∈ S, α * log N := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ p ∈ S, log p := sum_le_sum fun p h => (hp p h).2.le
    _ ≤ log (↑(N^C:ℕ) : ℝ) := by
      rw [← log_prod (fun p h => Nat.cast_ne_zero.mpr (hp p h).1.ne_zero), ← Nat.cast_prod]
      exact log_le_log (Nat.cast_pos.mpr (prod_pos fun p h => (hp p h).1.pos))
        (Nat.cast_le.mpr ((Nat.le_of_dvd hR hd).trans h))
    _ = _ := by rw [Nat.cast_pow,log_pow]; field_simp

private def badSimple (α : ℝ) (N R d : ℕ) : Prop :=
  ∃ p ∈ abovePrimes α N, p ∣ d ∧ (p^2 ∣ d ∨ p ∣ R)

private lemma badSimple_estimate (hD : ∀ p : ℕ, p.Prime → ∀ j, rho f (p^j) ≤ D)
    (hα : 0 < α) (hN : 0 < log N) {C : ℕ} (hR : 0 < R) (h : R ≤ N^C)
    {δ : ℝ} (hδ : 0 < δ) (hi : ∀ p ∈ abovePrimes α N, 1 / (p:ℝ) ≤ δ) :
    mass f N (badSimple α N R) ≤ δ * (2 / α + C / α) * (D * logRoots f N) := by
  let S := abovePrimes α N
  let T := S.filter fun p => p ∣ R
  have h₀ : 0 ≤ logRoots f N := sum_nonneg fun _ _ => rootWt_nonneg ..
  have h₁ : mass f N (fun d => ∃ p ∈ S, p^2 ∣ d) ≤ δ * (2/α) * (D * logRoots f N) := by
    refine (mass_le_sum (Q := fun p d => p^2 ∣ d) S (fun _ _ h => h)).trans ?_
    refine (sum_le_sum fun p hp => prime_power_mass (N := N) (mem_abovePrimes.mp hp).2.1
      (hD p (mem_abovePrimes.mp hp).2.1) 2).trans ?_
    rw [← sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (inv_sum hα hN) hδ.le)
    rw [mul_sum]
    refine sum_le_sum fun p hp => ?_
    simpa only [sq, div_mul_div_comm,one_mul] using
      mul_le_mul_of_nonneg_right (hi p hp) (show 0 ≤ 1/(p:ℝ) by positivity)
  have h₂ : mass f N (fun d => ∃ p ∈ T, p ∣ d) ≤ δ * (C/α) * (D * logRoots f N) := by
    refine (mass_le_sum (Q := fun p d => p ∣ d) T (fun _ _ h => h)).trans ?_
    refine (sum_le_sum (g := fun p : ℕ => 1/(p:ℝ) * (D * logRoots f N)) fun p hp => ?_).trans ?_
    · simpa only [pow_one] using prime_power_mass (N := N) (mem_abovePrimes.mp (mem_filter.mp hp).1).2.1
        (hD p (mem_abovePrimes.mp (mem_filter.mp hp).1).2.1) 1
    · rw [← sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      refine le_trans (sum_le_sum fun p hp => hi p (mem_filter.mp hp).1) ?_
      rw [sum_const,nsmul_eq_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left (shared_count hα hN hR h) hδ.le
  rw [mul_add,add_mul]
  refine le_trans (mass_le_add ?_) (add_le_add h₁ h₂)
  rintro d _ ⟨p,hp,hpd,hh|hh⟩
  · exact .inl ⟨p,hp,hh⟩
  · exact .inr ⟨p,mem_filter.mpr ⟨hp,hh⟩,hpd⟩

private lemma badSimple_rare (hd : f.natDegree ≠ 0) (hir : Irreducible f)
    (hα : 0 < α) (C : ℕ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ R : ℕ, 0 < R → R ≤ N^C → mass f N (badSimple α N R) ≤ ε * log N := by
  obtain ⟨D,hD⟩ := rho_prime_pow_bound f hd hir
  obtain ⟨c,hc,hm⟩ := rho_mean f hd hir
  let δ := ε / ((2 / α + C / α) * ((D+1:ℝ) * (c+1)))
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [log_N_atTop.eventually_gt_atTop 0,
    (log_N_atTop.const_mul_atTop hα).eventually_ge_atTop (log (1/δ)),
    (tendsto_logRoots f hm).eventually_lt_const (lt_add_one c)] with N hN hl ht
  intro R hR h
  have hi (p) (hp : p ∈ abovePrimes α N) : 1 / (p:ℝ) ≤ δ := by
    obtain ⟨-,hp,hp'⟩ := mem_abovePrimes.mp hp
    have hv := Nat.cast_pos (α := ℝ) |>.mpr hp.pos
    rw [div_le_iff₀ hv,mul_comm,← div_le_iff₀ hδ,← log_le_log_iff (by positivity) hv]
    exact hl.trans hp'.le
  calc
    _ ≤ _ := badSimple_estimate hD hα hN hR h hδ hi
    _ ≤ δ * (2 / α + C / α) * ((D+1:ℝ) * ((c+1)*log N)) := by
      have h₀ : 0 ≤ logRoots f N := sum_nonneg fun _ _ => rootWt_nonneg ..
      gcongr
      · linarith
      · exact ((div_lt_iff₀ hN).mp ht).le
    _ = _ := by unfold δ; field_simp

private def SimpleBand (α β : ℝ) (N R d p : ℕ) : Prop :=
  SimpleAt R d p ∧ α * log N < log p ∧ log p ≤ β * log N

private lemma one_prime (hd : f.natDegree ≠ 0) (hi : Irreducible f) (C : ℕ)
    (hβ : 0 < β) (hε : 0 < ε) :
    ∃ α : ℝ, 0 < α ∧ α ≤ β ∧ ∀ᶠ N : ℕ in atTop, ∀ R : ℕ, 0 < R → R ≤ N^C →
      mass f N (fun d => ¬ ∃ p, SimpleBand α β N R d p) ≤ ε * log N := by
  obtain ⟨α,hα,hαβ,h⟩ := prime_band hd hi hβ (half_pos hε)
  refine ⟨α,hα,hαβ,?_⟩
  filter_upwards [h,badSimple_rare hd hi hα C (half_pos hε)] with N h₁ h₂
  intro R hR hR'
  refine le_trans (mass_le_add ?_) ((add_le_add h₁ (h₂ R hR hR')).trans_eq (by ring))
  intro d hd hbad
  by_cases hband : HasBand α β N d
  · right
    obtain ⟨p,hp,hl,hr⟩ := hband
    obtain ⟨hp',hdv,-⟩ := Nat.mem_primeFactors.mp hp
    refine ⟨p,mem_abovePrimes.mpr ⟨(Nat.le_of_mem_primeFactors hp).trans (mem_Icc.mp hd).2,
      hp',hl⟩,hdv,?_⟩
    by_contra! h
    exact hbad ⟨p,⟨hp',hdv,h.1,h.2⟩,hl,hr⟩
  · exact .inl hband

private def ManySimple (α β : ℝ) (N R J d : ℕ) : Prop :=
  ∃ S : Finset ℕ, #S = J ∧ ∀ p ∈ S, SimpleBand α β N R d p

private lemma many_primes (hd : f.natDegree ≠ 0) (hi : Irreducible f) (C J : ℕ)
    (hβ : 0 < β) (hε : 0 < ε) :
    ∃ α : ℝ, 0 < α ∧ α ≤ β ∧ ∀ᶠ N : ℕ in atTop, ∀ R : ℕ, 0 < R → R ≤ N^C →
      mass f N (fun d => ¬ ManySimple α β N R J d) ≤ ε * log N := by
  induction J generalizing ε with
  | zero =>
    refine ⟨β,hβ,le_rfl,Eventually.of_forall fun N R _ _ => ?_⟩
    have h (d : ℕ) : ManySimple β β N R 0 d := ⟨∅,by simp⟩
    simpa [mass,h] using mul_nonneg hε.le (log_natCast_nonneg N)
  | succ J ih =>
    obtain ⟨γ,hγ,hγβ,h⟩ := ih (half_pos hε)
    obtain ⟨α,hα,hαγ,h'⟩ := one_prime hd hi C hγ (half_pos hε)
    refine ⟨α,hα,hαγ.trans hγβ,?_⟩
    filter_upwards [h,h'] with N hN hN'
    intro R hR hR'
    refine le_trans (mass_le_add ?_) ((add_le_add (hN R hR hR') (hN' R hR hR')).trans_eq (by ring))
    intro d _ hbad
    by_contra! h
    obtain ⟨⟨S,hS,hs⟩,p,hp,hl,hr⟩ := h
    have hn : p ∉ S := fun hp' => (hs p hp').2.1.not_ge hr
    refine hbad ⟨insert p S,by rw [card_insert_of_notMem hn,hS],?_⟩
    intro q hq
    rcases mem_insert.mp hq with rfl|hq
    · exact ⟨hp,hl,hr.trans (mul_le_mul_of_nonneg_right hγβ (log_natCast_nonneg N))⟩
    · obtain ⟨h₀,h₁,h₂⟩ := hs q hq
      exact ⟨h₀,lt_of_le_of_lt (mul_le_mul_of_nonneg_right hαγ (log_natCast_nonneg N)) h₁,h₂⟩

lemma large_modulus_rare (hd : f.natDegree ≠ 0) (hi : Irreducible f) (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      mass f N (fun d => shrink (1-δ) N < d) ≤ ε * log N := by
  classical
  obtain ⟨c,hc,hm⟩ := rho_mean f hd hi
  let δ := min 1 (ε/(2*c))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hδ' : δ ≤ 1 := min_le_left ..
  have ht := (tendsto_logRoots f hm).sub (shrink_log_roots hm (sub_nonneg.mpr hδ'))
  have he : c - c * (1-δ) < ε := by
    have h := (le_div_iff₀ (show 0 < 2*c by positivity)).mp (show δ ≤ ε/(2*c) from min_le_right ..)
    linarith
  refine ⟨δ,hδ,?_⟩
  filter_upwards [ht.eventually_lt_const he,log_N_atTop.eventually_gt_atTop 0,
    eventually_gt_atTop (0:ℕ)] with N h hN hN'
  rw [← sub_div,div_lt_iff₀ hN] at h
  let M := shrink (1-δ) N
  have hm : M ≤ N := by
    rw [← Nat.cast_le (α := ℝ)]
    refine (Nat.floor_le (exp_pos _).le).trans ?_
    rw [← log_le_log_iff (exp_pos _) (Nat.cast_pos.mpr hN'),log_exp]
    exact mul_le_of_le_one_left hN.le (by linarith)
  have hM : {d ∈ Icc 1 N | ¬ M < d} = Icc 1 M := by ext; simp; omega
  refine le_trans (le_of_eq ?_) h.le
  apply eq_sub_of_add_eq
  have he' := sum_filter_add_sum_filter_not (Icc 1 N) (fun d => M < d) (rootWt f)
  rw [hM] at he'
  unfold mass
  simp only [sum_filter] at he' ⊢
  refine Eq.trans (congrArg (· + logRoots f M) ?_) he'
  apply sum_congr rfl
  intro d _
  split_ifs <;> rfl

/-- We can select `J` primes, all appearing simply and avoiding the exceptional
integer `R`, and still fit the lifted modulus under `N`. -/
def HasSimpleSet (R J N d : ℕ) : Prop :=
  ∃ S : Finset ℕ, #S = J ∧ (∀ p ∈ S, SimpleAt R d p) ∧ d * (∏ p ∈ S, p) ≤ N

private lemma many_simple_set {δ : ℝ} (hδ : 0 < δ) {J : ℕ}
    (h : ManySimple α (δ/(J+1:ℝ)) N R J d) (hN : 0 < log N) (hN' : 0 < N)
    (hd : 0 < d) (hd' : d ≤ shrink (1-δ) N) : HasSimpleSet R J N d := by
  obtain ⟨S,hS,hs⟩ := h
  refine ⟨S,hS,fun p hp => (hs p hp).1,?_⟩
  have hp (p : ℕ) (hp : p ∈ S) := (hs p hp).1.1
  have hprod : 0 < ∏ p ∈ S, p := prod_pos fun p h => (hp p h).pos
  rw [← Nat.cast_le (α := ℝ),← log_le_log_iff (by positivity) (by positivity), Nat.cast_mul,
    log_mul (by positivity) (by positivity),Nat.cast_prod,
    log_prod (fun p h => Nat.cast_ne_zero.mpr (hp p h).ne_zero)]
  have hd'' := (div_le_iff₀ hN).mp ((le_shrink hN hd).mp hd')
  have hsum : ∑ p ∈ S, log p ≤ δ * log N := by
    refine (sum_le_sum fun p hp => (hs p hp).2.2).trans ?_
    rw [sum_const,nsmul_eq_mul,hS]
    exact le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (by positivity)) (le_of_eq (by field_simp))
  linarith

theorem simple_set_mass (hd : f.natDegree ≠ 0) (hi : Irreducible f) (C J : ℕ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ R : ℕ, 0 < R → R ≤ N^C →
      mass f N (fun d => ¬ HasSimpleSet R J N d) ≤ ε * log N := by
  obtain ⟨δ,hδ,h⟩ := large_modulus_rare hd hi (half_pos hε)
  obtain ⟨α,-,-,h'⟩ := many_primes hd hi C J (show 0 < δ/(J+1:ℝ) by positivity) (half_pos hε)
  filter_upwards [h,h',log_N_atTop.eventually_gt_atTop 0,eventually_gt_atTop (0:ℕ)]
    with N h h' hN hN'
  intro R hR hR'
  refine le_trans (mass_le_add ?_) ((add_le_add h (h' R hR hR')).trans_eq (by ring))
  intro d hd hbad
  exact or_iff_not_imp_left.mpr fun hm hm' => hbad
    (many_simple_set hδ hm' hN hN' (mem_Icc.mp hd).1 (le_of_not_gt hm))

end Erdos975
