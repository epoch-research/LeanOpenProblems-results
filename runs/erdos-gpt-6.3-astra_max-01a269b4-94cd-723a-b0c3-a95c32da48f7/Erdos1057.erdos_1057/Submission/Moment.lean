import Mathlib

/-!
An elementary moment bound for characters with separated conductors. We use the
product of the two levels as the period of an off-diagonal correlation.
-/

namespace Erdos1057

open Finset DirichletCharacter
open scoped ComplexConjugate

/-- Removing complete periods leaves at most one period to estimate trivially. -/
private lemma moment_range_bound {q : ℕ} [NeZero q] (a : ZMod q → ℂ)
    (ha : ∀ x, ‖a x‖ ≤ 1) (hzero : ∑ x, a x = 0) (Y : ℕ) :
    ‖∑ n ∈ range Y, a n‖ ≤ (q : ℝ) := by
  have hq := NeZero.pos q
  have hfull : ∑ n ∈ range q, a n = 0 := by
    rw [← hzero]
    exact sum_bij' (fun n _ ↦ (n : ZMod q)) (fun x _ ↦ x.val)
      (fun _ _ ↦ mem_univ _) (fun x _ ↦ mem_range.mpr (ZMod.val_lt x))
      (fun _ hn ↦ ZMod.val_natCast_of_lt (mem_range.mp hn))
      (fun x _ ↦ ZMod.natCast_zmod_val x) (fun _ _ ↦ rfl)
  induction Y using Nat.strong_induction_on with
  | h Y ih =>
    rcases lt_or_ge Y q with h | h
    · calc
        _ ≤ ∑ _n ∈ range Y, (1 : ℝ) := norm_sum_le_of_le _ fun n _ ↦ ha n
        _ ≤ (q : ℝ) := by simpa using (Nat.cast_le (α := ℝ)).mpr h.le
    · have hi := ih (Y - q) (by omega)
      rw [← Nat.add_sub_of_le h, sum_range_add, hfull, zero_add]
      simpa only [Nat.cast_add, ZMod.natCast_self, zero_add] using hi

lemma moment_char_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (Y : ℕ) :
    ‖∑ n ∈ Ico 1 (Y + 1), χ n‖ ≤ (q : ℝ) := by
  rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  simp only [Nat.cast_add, Nat.cast_one]
  refine moment_range_bound (fun x : ZMod q ↦ χ (1 + x)) (fun _ ↦ χ.norm_le_one _) ?_ Y
  exact (Equiv.sum_comp (Equiv.addLeft (1 : ZMod q)) χ).trans (MulChar.sum_eq_zero_of_ne_one hχ)

private lemma moment_lift {m q : ℕ} (h : m ∣ q) (χ : DirichletCharacter ℂ m)
    {a : ℕ} (ha : IsUnit (a : ZMod q)) : changeLevel h χ a = χ a :=
  (χ.changeLevel_eq_cast_of_dvd h ha.unit).trans (congrArg χ (ZMod.cast_natCast h a))

/-- Two different conductors stay different at the common level. At a nonunit
of the product level at least one of the original characters vanishes. -/
lemma moment_corr_bound {m k : ℕ} [NeZero (m * k)] (χ : DirichletCharacter ℂ m)
    (ψ : DirichletCharacter ℂ k) (hne : χ.conductor ≠ ψ.conductor) (Y : ℕ) :
    ‖∑ n ∈ Ico 1 (Y + 1), χ n * conj (ψ n)‖ ≤ ((m * k : ℕ) : ℝ) := by
  have hm : m ∣ m * k := dvd_mul_right _ _
  have hk : k ∣ m * k := dvd_mul_left _ _
  let φ := changeLevel hm χ * (changeLevel hk ψ)⁻¹
  have hφ : φ ≠ 1 := by
    intro he
    apply hne
    rw [← χ.conductor_changeLevel hm, ← ψ.conductor_changeLevel hk, mul_inv_eq_one.mp he]
  have heq (n : ℕ) : χ n * conj (ψ n) = φ n := by
    dsimp only [φ]
    rw [MulChar.mul_apply, ← MulChar.star_apply', Complex.star_def]
    by_cases hu : IsUnit (n : ZMod (m * k))
    · rw [moment_lift hm χ hu, moment_lift hk ψ hu]
    · rw [(changeLevel hm χ).map_nonunit hu, zero_mul]
      rw [ZMod.isUnit_iff_coprime, Nat.coprime_mul_iff_right] at hu
      by_cases hn : n.Coprime m
      · have hnk : ¬n.Coprime k := fun h ↦ hu ⟨hn, h⟩
        rw [ψ.map_nonunit (mt (ZMod.isUnit_iff_coprime n k).mp hnk), map_zero, mul_zero]
      · rw [χ.map_nonunit (mt (ZMod.isUnit_iff_coprime n m).mp hn), zero_mul]
  simp_rw [heq]
  exact moment_char_bound φ hφ Y

/-- Bound the squared norm of a sum by the absolute row sums of its Gram matrix. -/
private lemma moment_gram {ι : Type} (S : Finset ι) (T : Finset ℕ) (a : ι → ℕ → ℂ)
    (ha : ∀ f ∈ S, ∀ n, ‖a f n‖ ≤ 1) (D : ℕ) (hD : S.card * D ≤ T.card)
    (hoff : ∀ f ∈ S, ∀ g ∈ S, f ≠ g → ‖∑ n ∈ T, a f n * conj (a g n)‖ ≤ (D : ℝ)) :
    ∑ n ∈ T, ‖∑ f ∈ S, a f n‖ ^ 2 ≤ (S.card : ℝ) * (2 * T.card) := by
  classical
  have hbound (f : ι) (hf : f ∈ S) (g : ι) (hg : g ∈ S) :
      (∑ n ∈ T, a f n * conj (a g n)).re ≤
        (if f = g then (T.card : ℝ) else 0) + D := by
    refine (Complex.re_le_norm _).trans ?_
    by_cases h : f = g
    · rw [if_pos h]
      refine le_add_of_le_of_nonneg ?_ (by positivity)
      calc
        _ ≤ ∑ _n ∈ T, (1 : ℝ) := norm_sum_le_of_le _ fun n _ ↦ by
          rw [norm_mul, Complex.norm_conj]
          exact mul_le_one₀ (ha f hf n) (norm_nonneg _) (ha g hg n)
        _ = (T.card : ℝ) := by simp
    · rw [if_neg h, zero_add]
      exact hoff f hf g hg h
  have hsq (z : ℂ) : ‖z‖ ^ 2 = (z * conj z).re := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  calc
    _ = ∑ f ∈ S, ∑ g ∈ S, (∑ n ∈ T, a f n * conj (a g n)).re := by
      simp_rw [hsq, map_sum, sum_mul_sum, Complex.re_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ ↦ sum_comm
    _ ≤ ∑ _f ∈ S, 2 * (T.card : ℝ) := by
      refine sum_le_sum fun f hf ↦ (sum_le_sum (hbound f hf)).trans ?_
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_ite_eq, if_pos hf, two_mul]
      exact add_le_add le_rfl (by exact_mod_cast hD)
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- Each off-diagonal correlation costs at most `(L * U)²`. The size hypothesis
absorbs the sum of these errors in each row into the diagonal bound `Y`. -/
private lemma moment_second {L U Y : ℕ} (hL : 0 < L) (hU : 0 < U)
    (hsize : L ^ 2 * U ^ 3 ≤ Y)
    (S : Finset ℕ) (χ : (f : ℕ) → DirichletCharacter ℂ (L * f))
    (hχ : ∀ f ∈ S, 0 < f ∧ f ≤ U ∧ f.Coprime L ∧ f ∣ (χ f).conductor)
    (z : ℕ → ℂ) (hz : ∀ f, ‖z f‖ ≤ 1) :
    ∑ n ∈ Ico 1 (Y + 1), ‖∑ f ∈ S, z f * χ f n‖ ^ 2 ≤ (S.card : ℝ) * (2 * Y) := by
  have hcard : S.card ≤ U := by
    have hsub : S ⊆ Ico 1 (U + 1) := fun f hf ↦
      mem_Ico.mpr ⟨(hχ f hf).1, Nat.lt_succ_iff.mpr (hχ f hf).2.1⟩
    simpa [Nat.card_Ico] using card_le_card hsub
  have hD : S.card * (L * U * (L * U)) ≤ (Ico 1 (Y + 1)).card := by
    rw [Nat.card_Ico, Nat.add_sub_cancel]
    calc
      _ ≤ U * (L * U * (L * U)) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = L ^ 2 * U ^ 3 := by ring
      _ ≤ _ := hsize
  have ha (f : ℕ) (_ : f ∈ S) (n : ℕ) : ‖z f * χ f n‖ ≤ 1 := by
    rw [norm_mul]
    exact mul_le_one₀ (hz f) (norm_nonneg _) ((χ f).norm_le_one n)
  refine (moment_gram S (Ico 1 (Y + 1)) (fun f n ↦ z f * χ f n) ha _ hD ?_).trans_eq ?_
  · intro f hf g hg hfg
    obtain ⟨hf₀, hfU, hfL, hfχ⟩ := hχ f hf
    obtain ⟨hg₀, hgU, hgL, hgχ⟩ := hχ g hg
    have hne : (χ f).conductor ≠ (χ g).conductor := by
      intro he
      apply hfg
      exact Nat.dvd_antisymm
        (hfL.dvd_of_dvd_mul_left (hfχ.trans (he ▸ (χ g).conductor_dvd_level)))
        (hgL.dvd_of_dvd_mul_left (hgχ.trans (he ▸ (χ f).conductor_dvd_level)))
    have : NeZero (L * f * (L * g)) := ⟨by positivity⟩
    calc
      _ = ‖z f * conj (z g) * ∑ n ∈ Ico 1 (Y + 1), χ f n * conj (χ g n)‖ := by
        rw [mul_sum]
        congr 1
        refine sum_congr rfl fun n _ ↦ ?_
        rw [map_mul]
        ring
      _ ≤ ‖∑ n ∈ Ico 1 (Y + 1), χ f n * conj (χ g n)‖ := by
        rw [norm_mul, norm_mul, Complex.norm_conj]
        exact mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ (hz f) (norm_nonneg _) (hz g))
      _ ≤ ((L * f * (L * g) : ℕ) : ℝ) := moment_corr_bound _ _ hne Y
      _ ≤ _ := Nat.cast_le.mpr <| Nat.mul_le_mul (Nat.mul_le_mul_left _ hfU)
        (Nat.mul_le_mul_left _ hgU)
  · rw [Nat.card_Ico, Nat.add_sub_cancel]

/-- Fix one tuple with product `n`. Each entry of any other such tuple is a
prime dividing this product, so it occurs among the `t` fixed entries. -/
private lemma moment_multiplicity (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (t n : ℕ) :
    #{v ∈ Fintype.piFinset (fun _ : Fin t ↦ P) | ∏ i, v i = n} ≤ t ^ t := by
  let T := Fintype.piFinset (fun _ : Fin t ↦ P)
  rcases (T.filter (fun v ↦ (∏ i, v i) = n)).eq_empty_or_nonempty with h | ⟨w, hw⟩
  · change (T.filter _).card ≤ _
    rw [h, card_empty]
    exact Nat.zero_le _
  obtain ⟨hwT, hwn⟩ := mem_filter.mp hw
  calc
    _ ≤ (Fintype.piFinset (fun _ : Fin t ↦ univ.image w)).card := by
      refine card_le_card ?_
      intro v hv
      obtain ⟨hvT, hvn⟩ := mem_filter.mp hv
      refine Fintype.mem_piFinset.mpr fun i ↦ ?_
      have hvi := hP (v i) (Fintype.mem_piFinset.mp hvT i)
      have hd : v i ∣ ∏ j, w j := by
        rw [hwn, ← hvn]
        exact dvd_prod_of_mem v (mem_univ i)
      obtain ⟨j, hj, hij⟩ := (hvi.prime.dvd_finsetProd_iff w).mp hd
      have hwj := hP (w j) (Fintype.mem_piFinset.mp hwT j)
      exact mem_image.mpr ⟨j, hj, ((Nat.prime_dvd_prime_iff_eq hvi hwj).mp hij).symm⟩
    _ = (univ.image w).card ^ t := Fintype.card_piFinset_const _ _
    _ ≤ t ^ t := Nat.pow_le_pow_left (card_image_le.trans (by simp)) _

/-- Apply Cauchy–Schwarz to the prime tuples, then collect terms by product. -/
private lemma moment_tuples {t X : ℕ} (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≤ X) (a : ℕ → ℂ) :
    ‖∑ v ∈ Fintype.piFinset (fun _ : Fin t ↦ P), a (∏ i, v i)‖ ^ 2 ≤
      (P.card : ℝ) ^ t * ((t : ℝ) ^ t * ∑ n ∈ Ico 1 (X ^ t + 1), ‖a n‖ ^ 2) := by
  let T := Fintype.piFinset (fun _ : Fin t ↦ P)
  have hp : ∀ v ∈ T, (∏ i, v i) ∈ Ico 1 (X ^ t + 1) := by
    intro v hv
    have hv' := Fintype.mem_piFinset.mp hv
    refine mem_Ico.mpr ⟨?_, Nat.lt_succ_iff.mpr ?_⟩
    · exact prod_pos fun i _ ↦ (hP _ (hv' i)).1.pos
    · simpa using prod_le_pow_card univ v X (fun i _ ↦ (hP _ (hv' i)).2)
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  refine sq_sum_le_card_mul_sum_sq.trans ?_
  rw [Fintype.card_piFinset_const, Nat.cast_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← sum_fiberwise_of_maps_to hp, mul_sum]
  refine sum_le_sum fun n _ ↦ ?_
  calc
    _ = ∑ _v ∈ T.filter (fun v ↦ (∏ i, v i) = n), ‖a n‖ ^ 2 := by
      exact sum_congr rfl fun v hv ↦ by rw [(mem_filter.mp hv).2]
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact_mod_cast moment_multiplicity P (fun p h ↦ (hP p h).1) t n

private lemma moment_phase (w : ℂ) : ∃ z : ℂ, ‖z‖ ≤ 1 ∧ (z * w).re = ‖w‖ := by
  by_cases hw : w = 0
  · exact ⟨0, by simp, by simp [hw]⟩
  refine ⟨(‖w‖ : ℂ) / w, ?_, ?_⟩
  · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hw)]
  · rw [div_mul_cancel₀ _ hw, Complex.ofReal_re]

/-- Align the phases of the `t`-th powers before expanding into ordered tuples. -/
private lemma moment_amplify {L : ℕ} (t : ℕ) (P S : Finset ℕ)
    (χ : (f : ℕ) → DirichletCharacter ℂ (L * f))
    (hbig : ∀ f ∈ S, (P.card : ℝ) / 2 ≤ ‖∑ p ∈ P, χ f p‖) :
    ∃ z : ℕ → ℂ, (∀ f, ‖z f‖ ≤ 1) ∧
      (S.card : ℝ) * ((P.card : ℝ) / 2) ^ t ≤
        ‖∑ v ∈ Fintype.piFinset (fun _ : Fin t ↦ P), ∑ f ∈ S, z f * χ f (∏ i, v i : ℕ)‖ := by
  choose z hz hphase using fun f ↦ moment_phase ((∑ p ∈ P, χ f p) ^ t)
  refine ⟨z, hz, ?_⟩
  have ha : (∑ v ∈ Fintype.piFinset (fun _ : Fin t ↦ P), ∑ f ∈ S, z f * χ f (∏ i, v i : ℕ)) =
      ∑ f ∈ S, z f * (∑ p ∈ P, χ f p) ^ t := by
    rw [sum_comm]
    refine sum_congr rfl fun f _ ↦ ?_
    rw [Finset.sum_pow', mul_sum]
    refine sum_congr rfl fun v _ ↦ ?_
    rw [Nat.cast_prod, map_prod]
  rw [ha]
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [Complex.re_sum]
  calc
    _ = ∑ _f ∈ S, ((P.card : ℝ) / 2) ^ t := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := sum_le_sum fun f hf ↦ by
      rw [hphase, norm_pow]
      exact pow_le_pow_left₀ (by positivity) (hbig f hf) t

private lemma moment_cancel (s p x : ℝ) (t : ℕ) (hs : 0 < s) (hp : 0 < p)
    (h : (s * (p / 2) ^ t) ^ 2 ≤ p ^ t * ((t : ℝ) ^ t * (s * (2 * x ^ t)))) :
    s * p ^ t ≤ 2 * (4 * x * t) ^ t := by
  apply (mul_le_mul_iff_left₀ (show 0 < s * p ^ t by positivity)).mp
  calc
    _ = (s * (p / 2) ^ t * 2 ^ t) ^ 2 := by
      rw [mul_assoc s ((p / 2) ^ t), ← mul_pow, div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), sq]
    _ = (s * (p / 2) ^ t) ^ 2 * (4 : ℝ) ^ t := by
      rw [mul_pow, ← pow_mul (2 : ℝ) t 2, Nat.mul_comm t 2, pow_mul (2 : ℝ)]
      norm_num
    _ ≤ (p ^ t * ((t : ℝ) ^ t * (s * (2 * x ^ t)))) * 4 ^ t := by
      exact mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by simp only [mul_pow]; ring

/-- An elementary large-sieve moment estimate. For each `f ∈ S` a character
of level `L * f` and conductor divisible by `f` has a large sum over `P`.
The coprimality conditions separate the characters after lifting levels. -/
theorem conductor_moment {L U X t : ℕ} (hL : 0 < L) (hU : 0 < U)
    (hX : 0 < X) (ht : 0 < t) (hsize : L ^ 2 * U ^ 3 ≤ X ^ t)
    (P S : Finset ℕ) (hP0 : P.Nonempty) (hP : ∀ p ∈ P, p.Prime ∧ p ≤ X)
    (hS : ∀ f ∈ S, 0 < f ∧ f ≤ U ∧ f.Coprime L ∧
      ∃ χ : DirichletCharacter ℂ (L * f), f ∣ χ.conductor ∧
        (P.card : ℝ) / 2 ≤ ‖∑ p ∈ P, χ (p : ZMod (L * f))‖) :
    (S.card : ℝ) * (P.card : ℝ) ^ t ≤ 2 * (4 * (X : ℝ) * t) ^ t := by
  rcases S.eq_empty_or_nonempty with hs | hs
  · rw [hs, card_empty, Nat.cast_zero, zero_mul]
    positivity
  choose! χ hcond hbig using fun f hf ↦ (hS f hf).2.2.2
  obtain ⟨z, hz, hlo⟩ := moment_amplify t P S χ hbig
  have hsecond := moment_second hL hU hsize S χ (fun f hf ↦
    ⟨(hS f hf).1, (hS f hf).2.1, (hS f hf).2.2.1, hcond f hf⟩) z hz
  rw [Nat.cast_pow] at hsecond
  refine moment_cancel _ _ _ t (by exact_mod_cast hs.card_pos) (by exact_mod_cast hP0.card_pos) ?_
  refine (pow_le_pow_left₀ (by positivity) hlo 2).trans ?_
  refine (moment_tuples (t := t) P hP (fun n ↦ ∑ f ∈ S, z f * χ f n)).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsecond (by positivity))
    (by positivity)

end Erdos1057
