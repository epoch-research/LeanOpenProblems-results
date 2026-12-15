import Submission.Passage
import Submission.PrimeTuples
import Submission.PairFactor
import Submission.Mesh

/-!
# Nonconcentration of consecutive gaps

Apply the sieve to bound the multiplicity of a given gap, keeping track of the
exceptional prime factors of the gap. The sum of all gaps in the index range
bounds how many can exceed a fixed constant times the logarithm.
-/

open Filter Finset Real MeasureTheory
open scoped Topology

namespace Erdos5
namespace Sift

private lemma pos_local {p : ℕ} (hp : p.Prime) : 0 < 1 - 1 / (p : ℝ) :=
  sub_pos.mpr ((div_lt_one (Nat.cast_pos.mpr hp.pos)).mpr (by exact_mod_cast hp.one_lt))

private theorem pair_prod {R : ℕ} (hR : 6 ≤ R) (h : ℕ) :
    (∏ p ∈ band 6 R \ h.primeFactors, (1 - 1 / (p : ℝ))) ^ 2 ≤
      scaleFactor 6 R ^ 2 * pairFactor h := by
  let F := band 6 R
  let G := F ∩ h.primeFactors
  let a := fun p : ℕ => (1 - 1 / (p : ℝ))
  have hGF : G ⊆ F := inter_subset_left
  have hGh : G ⊆ h.primeFactors := inter_subset_right
  have ha : ∀ p ∈ F, 0 < a p := fun _ hp => pos_local (mem_filter.mp hp).2
  have ha' : ∀ p ∈ h.primeFactors, 0 < a p := fun _ hp => pos_local (Nat.prime_of_mem_primeFactors hp)
  have hg : 0 < ∏ p ∈ G, a p := prod_pos fun p hp => ha p (hGF hp)
  have hs : ∏ p ∈ F \ h.primeFactors, a p = (∏ p ∈ F, a p) * ∏ p ∈ G, (a p)⁻¹ := by
    rw [prod_inv_distrib, ← div_eq_mul_inv, eq_div_iff hg.ne']
    rw [← sdiff_inter_self_left F h.primeFactors]
    exact prod_sdiff hGF
  have hi : ∏ p ∈ G, (a p)⁻¹ ≤ ∏ p ∈ h.primeFactors, (a p)⁻¹ := by
    refine prod_le_prod_of_subset_of_one_le hGh
      (fun p hp => (inv_pos.mpr (ha' p (hGh hp))).le) ?_
    intro p hp _
    exact (one_le_inv₀ (ha' p hp)).mpr (sub_le_self _ (by positivity))
  rw [hs, mul_pow, pairFactor]
  have hp : 0 ≤ ∏ p ∈ F, a p := (prod_pos ha).le
  refine mul_le_mul (pow_le_pow_left₀ hp (band_prod_le hR (by omega)) _) ?_ (sq_nonneg _) (sq_nonneg _)
  exact pow_le_pow_left₀ (prod_nonneg fun p hp => (inv_pos.mpr (ha p (hGF hp))).le) hi _

/-- Multiplicity bound for any finite set of indices at a fixed gap. -/
theorem gap_multiplicity {t X h : ℕ} {I : Finset ℕ} (ht : 6 ≤ 2^t) (ht' : 0 < t)
    (hx : (2^t)^48 ≤ X) (hh : 0 < h)
    (hi : ∀ n ∈ I, 2^t < n ∧ Nat.nth Nat.Prime n < X ∧ primeGap n = h) :
    I.card * (t : ℝ)^2 ≤ (4 * scaleFactor 6 2 ^ 2) * X * pairFactor h := by
  let R := 2^t
  let T : Finset ℕ := {0, h}
  let F := band 6 R \ h.primeFactors
  have hr : 1 < R := lt_of_lt_of_le (by decide : 1 < 6) ht
  have hf (p : ℕ) (hp : p ∈ F) : p.Prime ∧ 6 < p ∧ p ≤ R :=
    ⟨(mem_filter.mp (mem_sdiff.mp hp).1).2, mem_Ioc.mp (mem_filter.mp (mem_sdiff.mp hp).1).1⟩
  have hd (p : ℕ) (hp : p ∈ F) : ∀ a ∈ T, ∀ b ∈ T, a ≡ b [MOD p] → a = b := by
    have hne : ¬h ≡ 0 [MOD p] := fun he => (mem_sdiff.mp hp).2
      (Nat.mem_primeFactors.mpr ⟨(hf p hp).1, Nat.modEq_zero_iff_dvd.mp he, hh.ne'⟩)
    simp only [T, mem_insert, mem_singleton]
    rintro a (rfl|rfl) b (rfl|rfl) he
    · rfl
    · exact (hne he.symm).elim
    · exact (hne he).elim
    · rfl
  have hc : T.card = 2 := by simp [T, hh.ne]
  have hb := tuple_bound (M := X) (u := R+1) (W := 1) (T := T) hr (Nat.lt_succ_self _)
    hx (by omega) hf (fun p _ => Nat.coprime_one_right p) hd
  rw [hc] at hb
  have hlt := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  let g (n : ℕ) := Nat.nth Nat.Prime n - (R+1)
  have hg (n : ℕ) (hn : n ∈ I) : R+1 + 1*g n = Nat.nth Nat.Prime n := by
    have hl : R+1 ≤ n := (hi n hn).1
    rw [one_mul, Nat.add_sub_of_le (hl.trans (hlt.id_le n))]
  have hcard : I.card ≤ ((range X).filter
      (fun i => ∀ a ∈ T, (R+1 + 1*i + a).Prime)).card := by
    refine card_le_card_of_injOn g ?_ ?_
    · intro n hn
      have hg' := hg n hn
      obtain ⟨_, hu, hv⟩ := hi n hn
      refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
      have hn' : Nat.nth Nat.Prime n ≤ Nat.nth Nat.Prime (n+1) := hlt.monotone (Nat.le_succ n)
      intro a ha
      rw [hg']
      simp only [T, mem_insert, mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact Nat.prime_nth_prime _
      · rw [← hv, primeGap, Nat.add_sub_of_le hn']
        exact Nat.prime_nth_prime _
    · intro n hn m hm he
      apply hlt.injective
      rw [← hg n hn, ← hg m hm, he]
  have hs : scaleFactor 6 R * t = scaleFactor 6 2 := by
    simp only [R, scaleFactor, Nat.cast_pow, Nat.cast_ofNat, log_pow]
    have ht'' : (t : ℝ) ≠ 0 := by positivity
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm (1 : ℝ) t, mul_div_mul_left _ _ ht'']
  have hh' := (Nat.cast_le (α := ℝ) |>.mpr hcard).trans hb
  refine (mul_le_mul_of_nonneg_right (hh'.trans
    (mul_le_mul_of_nonneg_left (pair_prod ht h) (by positivity))) (sq_nonneg (t : ℝ))).trans_eq ?_
  rw [← hs]
  ring

end Sift

/-- Indices in the upper half of an enumeration have many bounded gaps. -/
theorem bounded_gaps {t X : ℕ} (hp : 8 ≤ X.primeCounting')
    (hl : X ≤ 96*t*X.primeCounting') :
    ∃ G : Finset ℕ, X ≤ 768*t*G.card ∧ ∀ n ∈ G, X ≤ 384*t*n ∧
      Nat.nth Nat.Prime n < X ∧ primeGap n ≤ 768*t := by
  let m := X.primeCounting' / 2
  let k := X.primeCounting' - 1
  let I := Ico m k
  let G := I.filter (fun n => primeGap n ≤ 768*t)
  let B := I.filter (fun n => ¬primeGap n ≤ 768*t)
  have hmk : m ≤ k := by unfold m k; omega
  have hk : k < X.primeCounting' := by unfold k; omega
  have hlt := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hgap (i : ℕ) : (primeGap i : ℝ) =
      (Nat.nth Nat.Prime (i+1) : ℝ) - Nat.nth Nat.Prime i := by
    rw [primeGap, Nat.cast_sub (hlt.monotone (Nat.le_succ _))]
  have hsum : (∑ n ∈ I, (primeGap n : ℝ)) ≤ X := by
    simp_rw [hgap]
    rw [sum_Ico_sub (fun i => (Nat.nth Nat.Prime i : ℝ)) hmk]
    exact (sub_le_self _ (Nat.cast_nonneg _)).trans
      (Nat.cast_le.mpr (Nat.nth_lt_of_lt_count (p := Nat.Prime) hk).le)
  have hb : 768*t*B.card ≤ X := by
    have h' : ∑ _n ∈ B, ((768*t : ℕ) : ℝ) ≤ X := by
      refine le_trans (sum_le_sum (s := B) (g := fun i => (primeGap i : ℝ)) ?_) ?_
      · intro n hn
        exact Nat.cast_le.mpr (lt_of_not_ge (mem_filter.mp hn).2).le
      exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans hsum
    rw [sum_const, nsmul_eq_mul, mul_comm] at h'
    exact_mod_cast h'
  have hc : G.card + B.card = I.card := card_filter_add_card_filter_not _
  have hi : X.primeCounting' ≤ 4 * I.card := by
    unfold I m k
    rw [Nat.card_Ico]
    omega
  refine ⟨G, ?_, ?_⟩
  · have ht := hl.trans (Nat.mul_le_mul_left _ hi)
    rw [← hc] at ht
    nlinarith
  intro n hn
  obtain ⟨hi', hg⟩ := mem_filter.mp hn
  obtain ⟨hmn, hnk⟩ := mem_Ico.mp hi'
  refine ⟨?_, Nat.nth_lt_of_lt_count (p := Nat.Prime) (hnk.trans hk), hg⟩
  have hpi : X.primeCounting' ≤ 4 * n := by unfold m at hmn; omega
  exact hl.trans ((Nat.mul_le_mul_left _ hpi).trans_eq (by ring))

open Sift

/-- A linear number of distinct small gap sizes occur, at indices large enough
for a uniform change of normalization. -/
theorem many_gap_sizes : ∃ d : ℝ, 0 < d ∧ ∀ t : ℕ, 6 ≤ t → ∀ X : ℕ,
    (2^t)^48 ≤ X → 8 ≤ X.primeCounting' → X ≤ 96*t*X.primeCounting' →
    ∃ S : Finset ℕ, d * t ≤ (S.card : ℝ) ∧ ∀ h ∈ S, h ≤ 768*t ∧
      ∃ n : ℕ, t ≤ n ∧ X ≤ 384*t*n ∧ n ≤ X ∧ primeGap n = h := by
  obtain ⟨A, hA, hA'⟩ := pairFactor_mean
  let C := 4 * scaleFactor 6 2 ^ 2
  have hs := scaleFactor_pos (w := 6) (R := 2) (by decide)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨1 / ((768*C)^2 * A * 768), by positivity, fun t ht X hl hp hpi => ?_⟩
  have ht' : 0 < t := by omega
  have ht2 := Nat.lt_two_pow_self (n := t)
  have hr : 6 ≤ 2^t := le_trans ht ht2.le
  have hX : 0 < X := lt_of_lt_of_le (by positivity) hl
  have hXL : 384*t*2^t < X := by
    have h₂ : 384 ≤ (2^t)^46 := calc
      _ ≤ 6^46 := by decide
      _ ≤ (2^t)^46 := by gcongr
    calc
      _ < 384*(2^t)*2^t := by gcongr
      _ ≤ (2^t)^46*(2^t)*2^t := by gcongr
      _ = (2^t)^48 := by ring
      _ ≤ _ := hl
  obtain ⟨G, hg, hg'⟩ := bounded_gaps hp hpi
  have hG (n : ℕ) (hn : n ∈ G) : 2^t < n := by
    by_contra! hn'
    exact hXL.not_ge ((hg' n hn).1.trans (Nat.mul_le_mul_left _ hn'))
  let S := G.image primeGap
  have hlt := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hS : S ⊆ Icc 1 (768*t) := by
    intro h hh
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hh
    exact mem_Icc.mpr ⟨Nat.sub_pos_of_lt (hlt (Nat.lt_succ_self n)), (hg' n hn).2.2⟩
  refine ⟨S, ?_, fun h hh => ⟨(mem_Icc.mp (hS hh)).2, ?_⟩⟩
  case refine_2 =>
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hh
    exact ⟨n, (ht2.trans (hG n hn)).le, (hg' n hn).1,
      (hlt.id_le n).trans (hg' n hn).2.1.le, rfl⟩
  have hmul : G.card * (t : ℝ)^2 ≤ (C * X) * ∑ h ∈ S, pairFactor h := by
    have hm : Set.MapsTo primeGap G S := fun _ hn => mem_image_of_mem _ hn
    rw [card_eq_sum_card_fiberwise hm, Nat.cast_sum, sum_mul, mul_sum]
    refine sum_le_sum fun h hh => gap_multiplicity hr ht' hl (mem_Icc.mp (hS hh)).1 ?_
    intro n hn
    obtain ⟨hn, he⟩ := mem_filter.mp hn
    exact ⟨hG n hn, (hg' n hn).2.1, he⟩
  have hlower : (t : ℝ) ≤ 768*C*∑ h ∈ S, pairFactor h := by
    have hg'' : (X : ℝ) ≤ 768 * t * (G.card : ℝ) := by exact_mod_cast hg
    apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr hX)
    nlinarith only [mul_le_mul_of_nonneg_right hg'' (Nat.cast_nonneg (α := ℝ) t), hmul]
  have hsq : (∑ h ∈ S, pairFactor h)^2 ≤ S.card * (A * (768*t : ℕ)) := by
    have hu := sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) pairFactor
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hu
    exact hu.trans (mul_le_mul_of_nonneg_left
      ((sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => sq_nonneg (pairFactor _))).trans
        (hA' _)) (by positivity))
  have h : (t : ℝ)^2 ≤ (768*C)^2 * (S.card * (A * (768*t : ℕ))) := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg t) hlower 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr ht')
  push_cast at h
  nlinarith only [h]

private lemma uniform_mesh {a : ℝ} {t n X h : ℕ} (ht : 0 < t)
    (hb : 0 < a - log (384 * t) / t) (hX : 0 < X) (he : log X = a*t)
    (hn : t ≤ n) (hl : X ≤ 384*t*n) (hu : n ≤ X) (hh : h ≤ 768*t) :
    |(h : ℝ) / log n - h / (a * t)| ≤ 768 / (a - log (384 * t) / t) - 768/a := by
  have ht' : 0 < (t : ℝ) := by positivity
  have hn' : 0 < (n : ℝ) := by exact_mod_cast ht.trans_le hn
  have hl' : (X : ℝ) ≤ 384*t*n := by exact_mod_cast hl
  have hlog := log_le_log (show 0 < (X : ℝ) by positivity) hl'
  rw [he, log_mul (by positivity) hn'.ne'] at hlog
  have hlo : a - log (384 * t) / t ≤ log n / t := by
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ ht']
    linarith
  have hhi : log n / t ≤ a := by
    rw [div_le_iff₀ ht', ← he]
    exact log_le_log hn' (Nat.cast_le.mpr hu)
  have hc : (h : ℝ) / t ≤ 768 := (div_le_iff₀ ht').mpr (by exact_mod_cast hh)
  have ha := (hb.trans_le hlo).trans_le hhi
  have hd := sub_nonneg.mpr (div_le_div_of_nonneg_left zero_le_one (hb.trans_le hlo) hhi)
  rw [show (h : ℝ) / log n - h / (a*t) =
      h / (t : ℝ) * (1 / (log n / t) - 1 / a) by
        rw [mul_sub, mul_one_div, mul_one_div, div_div_div_cancel_right₀ ht'.ne', div_div, mul_comm a],
    abs_of_nonneg (mul_nonneg (by positivity) hd)]
  refine (mul_le_mul_of_nonneg_right hc hd).trans ?_
  rw [mul_sub, mul_one_div, mul_one_div]
  linarith only [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 768) hb hlo]

/-- The set of subsequential limits of actual consecutive normalized prime gaps
has strictly positive Lebesgue measure. -/
theorem positive_volume_gap_limits :
    0 < volume {C : ℝ | ∃ n : ℕ → ℕ, StrictMono n ∧
      Tendsto (fun i => (primeGap (n i) : ℝ) / log (n i)) atTop (𝓝 C)} := by
  obtain ⟨d, hd, hmesh⟩ := many_gap_sizes
  let a := 48 * log 2
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have ha : 0 < a := by unfold a; positivity
  let X (t : ℕ) := (2^t)^48
  have hX : Tendsto X atTop atTop :=
    (tendsto_pow_atTop (by decide : 48 ≠ 0)).comp (tendsto_pow_atTop_atTop_of_one_lt (by decide))
  have he (t : ℕ) : log (X t) = a*t := by
    simp only [a, X, Nat.cast_pow, Nat.cast_ofNat, log_pow]
    ring
  let b (t : ℕ) := a - log (384*t) / t
  have hb : Tendsto b atTop (𝓝 a) := by
    have h₁ : Tendsto (fun t : ℕ => log 384 / t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h₂' : Tendsto (fun t : ℕ => log t / t) atTop (𝓝 0) :=
      isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    have hh := (tendsto_const_nhds (x := a)).sub (h₁.add h₂')
    rw [zero_add, sub_zero] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    simp only [b, log_mul (by norm_num : (384 : ℝ) ≠ 0) (by positivity : (t : ℝ) ≠ 0), add_div]
  have herror : Tendsto (fun t => 768 / b t - 768/a) atTop (𝓝 0) := by
    simpa only [Pi.div_apply, sub_self] using ((tendsto_const_nhds (x := (768 : ℝ))).div hb ha.ne').sub
      (tendsto_const_nhds (x := 768 / a))
  refine (ENNReal.ofReal_pos.mpr (div_pos hd ha)).trans_le (mesh_limits (f := fun n => (primeGap n : ℝ) / log n) (K := 768) ha hd herror ?_)
  filter_upwards [eventually_ge_atTop 6, hX.eventually lower_pi, hb.eventually_const_lt ha,
    (Nat.tendsto_primeCounting'.comp hX).eventually (eventually_ge_atTop 8)] with t ht hp hb' hk
  have ht' : 0 < t := by omega
  have hx : X t ≤ 96*t*(X t).primeCounting' := by
    rw [he] at hp
    have h' := (div_le_iff₀ (show 0 < a*t by positivity)).mp hp
    unfold a at h'
    have : (X t : ℝ) ≤ 96*t*((X t).primeCounting' : ℝ) := by
      apply le_of_mul_le_mul_left _ h₂
      linarith only [h']
    exact_mod_cast this
  obtain ⟨S, hS, hS'⟩ := hmesh t ht (X t) le_rfl hk hx
  refine ⟨S, hS, fun h hh => ?_⟩
  obtain ⟨hu, n, hn, hl, hn', rfl⟩ := hS' h hh
  exact ⟨hu, n, hn, uniform_mesh ht' hb' (by unfold X; positivity) (he t) hn hl hn' hu⟩

end Erdos5
