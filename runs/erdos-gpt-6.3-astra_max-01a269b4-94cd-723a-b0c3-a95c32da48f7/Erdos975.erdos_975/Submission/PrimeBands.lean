import Submission.DivisorBound

/-!
# Prime factors on separated scales

Under the logarithmic root weight, the mass of moduli up to `N` missing
all primes with logarithm in `(α log N, β log N]` becomes arbitrarily small
as `α` decreases to zero, for any fixed `β > 0`. The proof first deals with
smooth moduli via an exponential tilt. Prime powers beyond the upper endpoint
can then be removed one at a time.
-/

noncomputable section
open Filter Finset Polynomial Real

namespace Erdos975

def rootWt (f : ℤ[X]) (d : ℕ) : ℝ := (rho f d : ℝ) / d

lemma rootWt_nonneg (f : ℤ[X]) (d : ℕ) : 0 ≤ rootWt f d := by unfold rootWt; positivity

open Classical in
def withProp (N : ℕ) (P : ℕ → Prop) := (Icc 1 N).filter P

open Classical in
lemma mem_withProp {N d : ℕ} {P : ℕ → Prop} : d ∈ withProp N P ↔ d ∈ Icc 1 N ∧ P d :=
  mem_filter

open Classical in
def mass (f : ℤ[X]) (N : ℕ) (P : ℕ → Prop) : ℝ :=
  ∑ d ∈ (Icc 1 N).filter P, rootWt f d

variable {f : ℤ[X]} {P Q R : ℕ → Prop} {α β ε : ℝ} {N : ℕ}

lemma mass_nonneg (f : ℤ[X]) (N : ℕ) (P : ℕ → Prop) : 0 ≤ mass f N P :=
  sum_nonneg (fun _ _ => rootWt_nonneg ..)

lemma mass_mono (h : ∀ d ∈ Icc 1 N, P d → Q d) : mass f N P ≤ mass f N Q := by
  classical
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => rootWt_nonneg ..)
  intro d hd
  obtain ⟨hd,hP⟩ := mem_filter.mp hd
  exact mem_filter.mpr ⟨hd,h d hd hP⟩

lemma mass_le_add (h : ∀ d ∈ Icc 1 N, P d → Q d ∨ R d) :
    mass f N P ≤ mass f N Q + mass f N R := by
  unfold mass
  simp only [sum_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro d hd
  have := h d hd
  have := rootWt_nonneg f d
  split_ifs <;> first | linarith | tauto

lemma logRoots_le (hd : f.natDegree ≠ 0) (hi : Irreducible f) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, logRoots f N ≤ C * (1 + log N) := by
  obtain ⟨_, _, hm⟩ := rho_mean f hd hi
  obtain ⟨B,hB⟩ := (tendsto_logRoots f hm).bddAbove_range
  let C := max B (logRoots f 1 + 1)
  have h₀ : 0 ≤ logRoots f 1 := by unfold logRoots; positivity
  have hC : 0 < C := lt_max_of_lt_right (by positivity)
  refine ⟨C,hC, fun M => ?_⟩
  rcases M with _|_|M
  · simp [logRoots, hC.le]
  · simp [C]
  · have h := log_pos (show 1 < ((M.succ.succ : ℕ) : ℝ) by exact_mod_cast (show 1 < M+2 by omega))
    have ht : logRoots f (M+2) / log ((M+2 : ℕ) : ℝ) ≤ C :=
      (hB ⟨M+2, rfl⟩).trans (le_max_left ..)
    exact ((div_le_iff₀ h).mp ht).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left zero_le_one) hC.le)

private def isSmooth (α : ℝ) (N d : ℕ) : Prop :=
  ∀ p ∈ d.primeFactors, log p ≤ α * log N

private lemma small_mass {γ C : ℝ} (hγ : 0 ≤ γ) (hC : 0 < C)
    (h : ∀ M : ℕ, logRoots f M ≤ C * (1 + log M)) (N : ℕ) :
    mass f N (fun d => log d ≤ γ * log N) ≤ C * (1 + γ * log N) := by
  let S := (Icc 1 N).filter (fun d : ℕ => log d ≤ γ * log N)
  change (∑ d ∈ S, rootWt f d) ≤ _
  rcases S.eq_empty_or_nonempty with hS|hS
  · rw [hS, sum_empty]
    have := log_natCast_nonneg N
    positivity
  obtain ⟨m,hm,hmax⟩ := S.exists_max_image id hS
  have hs : S ⊆ Icc 1 m := fun d hd => mem_Icc.mpr
    ⟨(mem_Icc.mp (mem_filter.mp hd).1).1, hmax _ hd⟩
  calc
    _ ≤ logRoots f m := sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => rootWt_nonneg ..)
    _ ≤ _ := (h m).trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (mem_filter.mp hm).2 1) hC.le)

private lemma smooth_tail (hd : f.natDegree ≠ 0) (hi : Irreducible f) (hε : 0 < ε)
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ α > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      mass f N (fun d => isSmooth α N d ∧ γ * log N < log d) ≤ ε * log N := by
  obtain ⟨C,hC,h⟩ := logRoots_le hd hi
  obtain ⟨B,hB,ht⟩ := tilt_bound f hd hi (by norm_num : (0 : ℝ) ≤ 1)
  obtain ⟨K,hK⟩ := exists_gt (2 * B * C / ε / γ)
  have hK' : 0 < K := lt_trans (by positivity) hK
  have he : 2 * B * C ≤ exp (K * γ) * ε := by
    apply (div_le_iff₀ hε).mp
    exact ((div_lt_iff₀ hγ).mp hK).le.trans ((le_add_of_nonneg_right zero_le_one).trans
      (add_one_le_exp _))
  refine ⟨1 / K, by positivity, ?_⟩
  filter_upwards [log_N_atTop.eventually (eventually_ge_atTop 1),
    log_N_atTop.eventually (eventually_ge_atTop (2*K))] with N hN hK₂
  have hN₀ : 0 < log N := lt_of_lt_of_le zero_lt_one hN
  let s := K / log N
  have hs : 0 < s := div_pos hK' hN₀
  have hs' : 2 * s ≤ 1 := by rw [show s = _ from rfl, ← mul_div_assoc, div_le_iff₀ hN₀, one_mul]; exact hK₂
  apply (mul_le_mul_iff_right₀ (exp_pos (K * γ))).mp
  calc
    _ ≤ ∑ d ∈ Icc 1 N, tilt s 1 d * ((rho f d : ℝ) / d) := by
      rw [mass, sum_filter, mul_sum]
      refine sum_le_sum fun d hd => ?_
      split_ifs with hcond
      · have h₁ : ∀ p ∈ d.primeFactors, s * log p ≤ 1 := by
          intro p hp
          refine (mul_le_mul_of_nonneg_left (hcond.1 p hp) hs.le).trans ?_
          dsimp only [s]; apply le_of_eq; field_simp
        rw [tilt, if_pos h₁]
        apply mul_le_mul_of_nonneg_right _ (rootWt_nonneg ..)
        rw [exp_le_exp]
        exact le_trans (show K * γ ≤ s * (γ * log N) by
          dsimp only [s]; apply le_of_eq; field_simp) (mul_le_mul_of_nonneg_left hcond.2.le hs.le)
      · rw [mul_zero]; exact mul_nonneg (tilt_nonneg ..) (rootWt_nonneg ..)
    _ ≤ B * (C * (1 + log N)) := (ht s hs.le hs' N).trans (mul_le_mul_of_nonneg_left (h N) hB.le)
    _ ≤ (2 * B * C) * log N := by nlinarith [mul_le_mul_of_nonneg_left hN (mul_pos hB hC).le]
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right he hN₀.le

private lemma smooth_rare (hd : f.natDegree ≠ 0) (hi : Irreducible f) (hε : 0 < ε) :
    ∃ α > (0 : ℝ), ∀ᶠ N : ℕ in atTop, mass f N (isSmooth α N) ≤ ε * log N := by
  obtain ⟨C,hC,h⟩ := logRoots_le hd hi
  let γ := ε / 4 / C
  have hγ : 0 < γ := by unfold γ; positivity
  obtain ⟨α,hα,hT⟩ := smooth_tail hd hi (half_pos hε) hγ
  refine ⟨α,hα,?_⟩
  filter_upwards [hT, log_N_atTop.eventually (eventually_ge_atTop (C / (ε / 4)))] with N hT hN
  refine le_trans (mass_le_add (fun d _ hd => (le_or_gt (log d) (γ * log N)).imp id
    (fun h' => ⟨hd,h'⟩))) ((add_le_add (small_mass hγ.le hC h N) hT).trans ?_)
  have he : C * γ = ε / 4 := by unfold γ; field_simp
  have hN' := (div_le_iff₀ (by positivity : 0 < ε / 4)).mp hN
  rw [mul_add, ← mul_assoc, he]; linarith

/-- There is at least one prime divisor on the specified logarithmic scale. -/
def HasBand (α β : ℝ) (N d : ℕ) : Prop :=
  ∃ p ∈ d.primeFactors, α * log N < log p ∧ log p ≤ β * log N

private def bad (α β : ℝ) (N j d : ℕ) : Prop :=
  ¬HasBand α β N d ∧ log d ≤ j * (β * log N)

private def highPrimes (β : ℝ) (N : ℕ) : Finset ℕ :=
  N.primesLE.filter (fun p : ℕ => β * log N < log p)

private lemma highPrimes_bound (hN : 1 < N) (hβ : 0 < β) :
    ∑ p ∈ highPrimes β N, 1 / (p : ℝ) ≤ 2 / β := by
  have hN' := log_pos (show (1 : ℝ) < N by exact_mod_cast hN)
  have h := log_prime_sum_bound (by norm_num : (0 : ℝ) ≤ 1) hN'.le (highPrimes β N)
    (fun p hp => by
      obtain ⟨hpN,hp'⟩ := Nat.mem_primesLE.mp (mem_filter.mp hp).1
      exact ⟨hp', by rw [one_mul]; exact log_le_log (Nat.cast_pos.mpr hp'.pos) (by exact_mod_cast hpN)⟩)
  apply (mul_le_mul_iff_right₀ (mul_pos hβ hN')).mp
  rw [mul_sum, show β * log N * (2/β) = 2 * log N by field_simp]
  refine le_trans (sum_le_sum fun p hp => ?_) h
  rw [mul_one_div, one_mul]
  exact div_le_div_of_nonneg_right (mem_filter.mp hp).2.le (Nat.cast_nonneg _)

private lemma band_or_factor (j : ℕ) {d : ℕ}
    (hd : d ∈ Icc 1 N) (h : bad α β N (j+1) d) (hsm : ¬ isSmooth α N d) :
    ∃ p ∈ highPrimes β N, p ∈ d.primeFactors ∧
      d.factorization p ∈ Icc 1 (j+1) ∧ bad α β N j (ordCompl[p] d) := by
  unfold isSmooth at hsm
  push Not at hsm
  obtain ⟨p,hp,hpα⟩ := hsm
  obtain ⟨hd₀,hdN⟩ := mem_Icc.mp hd
  have hd' := Nat.one_le_iff_ne_zero.mp hd₀
  obtain ⟨hp',hpd,_⟩ := Nat.mem_primeFactors.mp hp
  have hβp : β * log N < log p := lt_of_not_ge fun hle => h.1 ⟨p,hp,hpα,hle⟩
  have hk := (hp'.dvd_iff_one_le_factorization hd').mp hpd
  have hlog : log (ordCompl[p] d : ℕ) + (d.factorization p : ℝ) * log p = log d := by
    have he := Nat.ordCompl_pos p hd'
    rw [add_comm, ← log_pow, ← log_mul (by have := hp'.pos; positivity) (by positivity),
      ← Nat.cast_pow, ← Nat.cast_mul, Nat.ordProj_mul_ordCompl_eq_self]
  have hb := h.2
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul] at hb
  refine ⟨p, mem_filter.mpr ⟨Nat.mem_primesLE.mpr
    ⟨(Nat.le_of_mem_primeFactors hp).trans hdN, hp'⟩, hβp⟩, hp, mem_Icc.mpr ⟨hk,?_⟩, ?_, ?_⟩
  · have h₁ : (d.factorization p : ℝ) ≤ (j : ℝ) + 1 := by
      apply (mul_le_mul_iff_left₀ hp'.log_pos).mp
      exact le_trans (b := (j+1 : ℝ) * (β * log N))
        (by linarith [log_natCast_nonneg (ordCompl[p] d)])
        (mul_le_mul_of_nonneg_left hβp.le (by positivity))
    exact_mod_cast h₁
  · rintro ⟨q,hq,hr⟩
    exact h.1 ⟨q, Nat.primeFactors_mono (Nat.ordCompl_dvd d p) hd' hq,hr⟩
  · have hk' : (1 : ℝ) ≤ d.factorization p := by exact_mod_cast hk
    linarith [le_mul_of_one_le_left hp'.log_pos.le hk']

private lemma peel_prime {D p j : ℕ} (hp' : p.Prime) (hD : ∀ k : ℕ, rho f (p ^ k) ≤ D) :
    mass f N (fun d => p ∈ d.primeFactors ∧ d.factorization p ∈ Icc 1 (j+1) ∧
      bad α β N j (ordCompl[p] d)) ≤
      (1 / (p : ℝ)) * (((j : ℝ) + 1) * D * mass f N (bad α β N j)) := by
  classical
  let cond (d : ℕ) := p ∈ d.primeFactors ∧ d.factorization p ∈ Icc 1 (j+1) ∧
      bad α β N j (ordCompl[p] d)
  let S := withProp N cond
  let T := (Icc 1 N).filter (bad α β N j)
  let g (d : ℕ) := (d.factorization p,ordCompl[p] d)
  let F (i : ℕ × ℕ) := (D / (p : ℝ)) * rootWt f i.2
  have hinj : Set.InjOn g ↑S := by
    intro d _ e _ h
    simpa only [g, Nat.ordProj_mul_ordCompl_eq_self] using
      congrArg (fun i : ℕ × ℕ => p ^ i.1 * i.2) h
  have hsub : S.image g ⊆ Icc 1 (j+1) ×ˢ T := by
    intro i hi
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hi
    obtain ⟨hd',-,hk,hb⟩ := mem_withProp.mp hd
    obtain ⟨hd₀,hdN⟩ := mem_Icc.mp hd'
    exact mem_product.mpr ⟨hk,mem_filter.mpr ⟨mem_Icc.mpr
      ⟨Nat.ordCompl_pos p (Nat.one_le_iff_ne_zero.mp hd₀), (Nat.ordCompl_le d p).trans hdN⟩, hb⟩⟩
  change (∑ d ∈ S, rootWt f d) ≤ _
  calc
    _ ≤ ∑ i ∈ S.image g, F i := by
      rw [sum_image hinj]
      refine sum_le_sum fun d hd => ?_
      obtain ⟨-,hp,hk,_⟩ := mem_withProp.mp hd
      have hd' := (Nat.mem_primeFactors.mp hp).2.2
      have hm := (rhoFun_isMultiplicative f).2 ((Nat.coprime_ordCompl hp' hd').pow_left
        (d.factorization p))
      rw [Nat.ordProj_mul_ordCompl_eq_self] at hm
      simp only [rhoFun_apply] at hm
      have hwt : rootWt f d = rootWt f (ordProj[p] d) * rootWt f (ordCompl[p] d) := by
        rw [rootWt, rootWt, rootWt, div_mul_div_comm,
          ← Nat.cast_mul (ordProj[p] d) (ordCompl[p] d), Nat.ordProj_mul_ordCompl_eq_self, hm]
      rw [hwt]
      refine mul_le_mul_of_nonneg_right ?_ (rootWt_nonneg ..)
      exact div_le_div₀ (Nat.cast_nonneg D) (Nat.cast_le.mpr (hD _))
        (Nat.cast_pos.mpr hp'.pos) (Nat.cast_le.mpr (Nat.le_self_pow (by have := (mem_Icc.mp hk).1; omega) _))
    _ ≤ ∑ i ∈ Icc 1 (j+1) ×ˢ T, F i := sum_le_sum_of_subset_of_nonneg hsub
      fun _ _ _ => mul_nonneg (by positivity) (rootWt_nonneg ..)
    _ = _ := by
      rw [sum_product]
      simp only [F, ← mul_sum, sum_const, Nat.card_Icc, Nat.add_sub_cancel,
        nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      unfold mass T; ring

private lemma bad_rec {D : ℕ} (hD : ∀ p : ℕ, p.Prime → ∀ j : ℕ, rho f (p ^ j) ≤ D)
    (hβ : 0 < β) (hN : 1 < N) (j : ℕ) :
    mass f N (bad α β N (j+1)) ≤ mass f N (isSmooth α N) +
      (2 / β * ((j + 1 : ℝ) * D)) * mass f N (bad α β N j) := by
  let cond (p d : ℕ) := p ∈ d.primeFactors ∧ d.factorization p ∈ Icc 1 (j+1) ∧
      bad α β N j (ordCompl[p] d)
  let T := highPrimes β N
  refine le_trans (b := mass f N (isSmooth α N) + ∑ p ∈ T, mass f N (cond p)) ?_ ?_
  · unfold mass
    simp only [sum_filter]
    rw [sum_comm (s := T), ← sum_add_distrib]
    apply sum_le_sum
    intro d hd
    have h₀ (p : ℕ) (_ : p ∈ T) : 0 ≤ (@ite ℝ (cond p d) (Classical.propDecidable _) (rootWt f d) 0) := by
      split_ifs <;> simp [rootWt_nonneg]
    split_ifs with h hb
    · exact le_add_of_nonneg_right (sum_nonneg h₀)
    · obtain ⟨p,hp,hcond⟩ := band_or_factor j hd h hb
      rw [zero_add]
      simpa only [if_pos (show cond p d from hcond)] using single_le_sum h₀ hp
    · exact add_nonneg (rootWt_nonneg ..) (sum_nonneg h₀)
    · exact add_nonneg le_rfl (sum_nonneg h₀)
  · apply add_le_add_right
    refine (sum_le_sum (fun p hp => peel_prime (α := α) (β := β) (N := N) (j := j)
      (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
      (hD p (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2))).trans ?_
    rw [← sum_mul, mul_assoc (2 / β)]
    exact mul_le_mul_of_nonneg_right (highPrimes_bound hN hβ)
      (mul_nonneg (by positivity) (mass_nonneg ..))

private lemma bad_bound {D : ℕ} (hD : ∀ p : ℕ, p.Prime → ∀ j : ℕ, rho f (p ^ j) ≤ D)
    (hβ : 0 < β) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ α : ℝ, 0 < α → ∀ N : ℕ, 1 < N →
      mass f N (bad α β N j) ≤ C * mass f N (isSmooth α N) := by
  induction j with
  | zero =>
    refine ⟨1, one_pos, fun α hα N _ => ?_⟩
    rw [one_mul]
    apply mass_mono
    intro d hd h p hp
    have hle := log_le_log (Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos)
      (Nat.cast_le.mpr (Nat.le_of_mem_primeFactors hp))
    exact (hle.trans (by simpa using h.2 : log (d : ℝ) ≤ 0)).trans
      (mul_nonneg hα.le (log_natCast_nonneg _))
  | succ j ih =>
    obtain ⟨C,hC,h⟩ := ih
    refine ⟨1 + 2 / β * (((j : ℝ) + 1) * D) * C, by positivity, fun α hα N hN => ?_⟩
    rw [add_mul, one_mul, mul_assoc _ C]
    exact (bad_rec hD hβ hN j).trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (h α hα N hN) (by positivity)) _)

theorem prime_band (hd : f.natDegree ≠ 0) (hi : Irreducible f)
    (hβ : 0 < β) (hε : 0 < ε) :
    ∃ α : ℝ, 0 < α ∧ α ≤ β ∧ ∀ᶠ N : ℕ in atTop,
      mass f N (fun d => ¬ HasBand α β N d) ≤ ε * log N := by
  obtain ⟨D,hD⟩ := rho_prime_pow_bound f hd hi
  obtain ⟨j,hj⟩ := exists_nat_gt (1 / β)
  obtain ⟨C,hC,h⟩ := bad_bound hD hβ j
  obtain ⟨δ,hδ,hs⟩ := smooth_rare hd hi (div_pos hε hC)
  let α := min β δ
  have hα : 0 < α := lt_min hβ hδ
  refine ⟨α,hα, min_le_left ..,?_⟩
  filter_upwards [hs,eventually_gt_atTop (1 : ℕ)] with N hN hN'
  have h₁ : mass f N (isSmooth α N) ≤ mass f N (isSmooth δ N) := by
    apply mass_mono
    exact fun d _ h p hp => (h p hp).trans (mul_le_mul_of_nonneg_right (min_le_right ..)
      (log_natCast_nonneg N))
  have h₂ : mass f N (fun d => ¬ HasBand α β N d) ≤ mass f N (bad α β N j) := by
    apply mass_mono
    intro d hd h
    refine ⟨h, ?_⟩
    rw [← mul_assoc]
    exact (log_le_log (Nat.cast_pos.mpr (mem_Icc.mp hd).1) (Nat.cast_le.mpr (mem_Icc.mp hd).2)).trans
      (le_mul_of_one_le_left (log_natCast_nonneg _) ((div_lt_iff₀ hβ).mp hj).le)
  refine (h₂.trans (h α hα N hN')).trans ((mul_le_mul_of_nonneg_left (h₁.trans hN) hC.le).trans ?_)
  rw [← mul_assoc, mul_div_cancel₀ _ hC.ne']

end Erdos975
