import Submission.Sparse
import Submission.Passage

/-!
# Large normalized gaps

Using all the remaining shifts of a sparse progression as targets for a
final layer of primes gives intervals devoid of primes. This establishes
unboundedness for the precise normalization used in the question.
-/

open Real Filter Finset

namespace Erdos5
namespace Sift

lemma live_congr {v u w : ℕ} (h : u ≡ v [MOD primorial w]) (S : Finset ℕ) :
    live S u w = live S v w := by
  ext a
  simp only [live, mem_filter]
  exact and_congr_right fun _ => forall_congr' fun p => forall_congr' fun hp =>
    not_congr ((h.add_right a).dvd_iff
      ((mem_small.mp hp).1.dvd_primorial_iff.mpr (mem_small.mp hp).2))

lemma prime_live {u w h : ℕ} {S : Finset ℕ} (hw : w < u) (hh : h ∈ S)
    (hp : (u+h).Prime) : h ∈ live S u w := by
  refine mem_filter.mpr ⟨hh,fun p hpm hd => ?_⟩
  obtain ⟨hprime,hle⟩ := mem_small.mp hpm
  exact (hp.eq_one_or_self_of_dvd _ hd).elim hprime.ne_one
    (hle.trans_lt (hw.trans_le (Nat.le_add_right u h))).ne

private lemma extend_cover {w z v : ℕ} {S : Finset ℕ}
    (hw : w ≤ z) (hc : (live S v w).card ≤ (small z \ small w).card) :
    ∃ u : ℕ, ∀ h ∈ S, h ∉ live S u z := by
  let V := live S v w
  let P := small z \ small w
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := ↥V) (β := ↥P) (by
    simpa only [Fintype.card_coe] using hc)
  let g (h : V) : ℕ := f h
  have hg : Function.Injective g := fun _ _ he => f.injective (Subtype.ext he)
  let a := Function.extend g (fun h => g h - h.val % g h) (fun _ => v)
  obtain ⟨u,hu⟩ := Nat.chineseRemainderOfFinset a id (small z)
    (fun i hi => (mem_small.mp hi).1.ne_zero)
    (fun p hp q hq hn => (Nat.coprime_primes (mem_small.mp hp).1 (mem_small.mp hq).1).mpr hn)
  refine ⟨u, fun h hh hm => ?_⟩
  have hv : h ∈ V := by
    refine mem_filter.mpr ⟨hh, fun p hp hd => ?_⟩
    have hp' := mem_small.mp hp
    have he : a p = v := by
      have hx : ¬∃ i, g i = p := by
        rintro ⟨i,rfl⟩
        exact (mem_sdiff.mp (f i).property).2 hp
      simp [a, hx]
    have hmod : u ≡ v [MOD p] := by
      rw [← he]
      exact hu p (mem_small.mpr ⟨hp'.1, hp'.2.trans hw⟩)
    exact (mem_filter.mp hm).2 p (mem_small.mpr ⟨hp'.1, hp'.2.trans hw⟩)
      (((hmod.add_right h).dvd_iff (dvd_refl p)).mpr hd)
  let i : V := ⟨h,hv⟩
  have hp : g i ∈ small z := (mem_sdiff.mp (f i).property).1
  have he : a (g i) = g i - h % g i := hg.extend_apply _ _ i
  have hmod : u ≡ a (g i) [MOD g i] := hu _ hp
  have hpos := (mem_small.mp hp).1.pos
  apply (mem_filter.mp hm).2 _ hp
  rw [he] at hmod
  have h' := hmod.add (Nat.mod_modEq h (g i)).symm
  rw [Nat.sub_add_cancel (Nat.mod_lt h hpos).le] at h'
  exact (h'.dvd_iff (dvd_refl _)).mpr (dvd_refl _)

private lemma many_extra : ∀ᶠ x : ℕ in atTop,
    x / log x ≤ ((small (128*x) \ small x).card : ℝ) := by
  have ht : Tendsto (fun x : ℕ => 128*x) atTop atTop :=
    tendsto_atTop_mono (fun x => Nat.le_mul_of_pos_left _ (by norm_num : 0 < 128)) tendsto_id
  filter_upwards [eventually_ge_atTop 128, small_bound, ht.eventually lower_pi] with x hx hu hl
  have hx₁ : 1 < x := by omega
  have hx0 : 0 < (x : ℝ) := by positivity
  have hx' : x ≤ 128*x := Nat.le_mul_of_pos_left _ (by norm_num)
  have hlog : 0 < log x := log_pos (by exact_mod_cast hx₁)
  have hz : log (↑(128*x) : ℝ) ≤ 2 * log x := by
    rw [Nat.cast_mul, Nat.cast_ofNat, log_mul (by norm_num) hx0.ne']
    linarith only [log_le_log (by norm_num : (0 : ℝ) < 128) (by exact_mod_cast hx : (128 : ℝ) ≤ x)]
  have hpi : (5 : ℝ) * x / log x ≤ (↑(small (128*x)).card : ℝ) := by
    rw [small_eq]
    refine le_trans ?_ (hl.trans (Nat.cast_le.mpr (Nat.monotone_primeCounting' (Nat.le_succ _))))
    apply le_trans _ (div_le_div_of_nonneg_left
      (show 0 ≤ log 2 / 2 * (↑(128*x) : ℝ) by have := log_two_gt_d9; positivity)
      (log_pos (by exact_mod_cast hx₁.trans_le hx')) hz)
    rw [div_le_div_iff₀ hlog (by positivity), Nat.cast_mul, Nat.cast_ofNat]
    linarith only [mul_le_mul_of_nonneg_right (le_of_lt log_two_gt_d9) (mul_pos hx0 hlog).le,
      mul_pos hx0 hlog]
  have hs : small x ⊆ small (128*x) := fun p hp => mem_small.mpr
    ⟨(mem_small.mp hp).1,(mem_small.mp hp).2.trans hx'⟩
  have he := congrArg (Nat.cast (R := ℝ)) (card_sdiff_add_card_eq_card hs)
  rw [Nat.cast_add] at he
  rw [mul_div_assoc] at hu hpi
  linarith only [he,hu,hpi]

private theorem isolated {K : ℕ} (hk : 2 ≤ K) (Y : ℕ) :
    ∃ x u : ℕ, Y ≤ x ∧ 1 < x ∧ x ≤ u ∧ u ≤ 2^(512*x) ∧
      ∀ h ≤ K*x, ¬ (u+h).Prime := by
  obtain ⟨_,_,hc⟩ := sparse (K := K) (r := 0) (a := fun _ => 1) (b := fun _ => 2)
    (fun _ _ => ⟨by norm_num, by norm_num, by exact_mod_cast hk⟩)
    (by omega) (by norm_num : (0 : ℝ) < 1)
  obtain ⟨N,hN⟩ := eventually_atTop.1 many_extra
  obtain ⟨x,hx,hx',v,hv,_⟩ := hc 1 (by norm_num) (max Y N)
  rw [Nat.div_one, one_mul] at hv
  have he := hv.trans (hN x (le_of_max_le_right hx))
  have hz : x ≤ 128*x := Nat.le_mul_of_pos_left _ (by norm_num)
  obtain ⟨a,ha⟩ := extend_cover hz (Nat.cast_le.mp he)
  let z := 128*x
  let W := primorial z
  let u := W*(z+1)+a%W
  have hW : 0 < W := primorial_pos _
  have hzu : z < u := Nat.lt_of_succ_le ((Nat.le_mul_of_pos_left _ hW).trans
    (Nat.le_add_right _ _))
  have hua : u ≡ a [MOD W] := by
    simp only [Nat.ModEq,u,Nat.mul_add_mod_self_left,Nat.mod_mod]
  refine ⟨x,u,le_of_max_le_left hx,hx',hz.trans hzu.le,?_,?_⟩
  · have hz' : 1 ≤ z := hx'.le.trans hz
    calc
      u ≤ W*(z+2) := by unfold u; rw [Nat.mul_succ]; exact Nat.add_le_add_left (Nat.mod_lt _ hW).le _
      _ ≤ 4^z * 2^(z+1) := Nat.mul_le_mul (primorial_le_four_pow z) Nat.lt_two_pow_self
      _ ≤ 2^(512*x) := by
        rw [show 4 = (2:ℕ)^2 from rfl, ← pow_mul, ← pow_add]
        exact Nat.pow_le_pow_right (by norm_num) (by unfold z; omega)
  · intro h hh hp
    have hh' := mem_Icc.mpr ⟨Nat.zero_le h,hh⟩
    have hm := prime_live hzu hh' hp
    rw [live_congr hua] at hm
    exact ha h hh' hm

end Sift

/-- Arbitrarily large normalized prime gaps, above any given index. -/
theorem large_normalized_gaps (A : ℝ) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ A < (primeGap n : ℝ) / log n := by
  obtain ⟨K,hK⟩ := exists_nat_gt (512 * max A 1)
  have hk : 2 ≤ K := by
    have : (2:ℝ) ≤ K := by linarith [le_max_right A (1:ℝ)]
    exact_mod_cast this
  obtain ⟨Y,hY⟩ := eventually_atTop.1 (Nat.tendsto_primeCounting'.eventually
    (eventually_ge_atTop (N+3)))
  obtain ⟨x,u,hx,hx',hu,hu',hnone⟩ := Sift.isolated hk Y
  have ht : N+3 ≤ u.primeCounting' := hY u (hx.trans hu)
  let n := u.primeCounting' - 1
  have hn : n+1 = u.primeCounting' := by unfold n; omega
  have hn' : 1 < n := by omega
  have hn'' : n ≤ u := (Nat.le_succ n).trans
    (hn.le.trans (Nat.count_le Nat.Prime))
  have hlow := Nat.nth_lt_of_lt_count (p := Nat.Prime)
    (show n < u.primeCounting' by omega)
  have hhigh := (Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime).mp
    (show u.primeCounting' ≤ n+1 from hn.ge)
  have hg : K*x ≤ primeGap n := by
    have h : K*x < Nat.nth Nat.Prime (n+1) - u := by
      by_contra! hle
      apply hnone _ hle
      rw [Nat.add_sub_of_le hhigh]
      exact Nat.prime_nth_prime _
    unfold primeGap
    omega
  have hlog : 0 < log n := log_pos (by exact_mod_cast hn')
  have hlog' : log n ≤ 512 * (x : ℝ) := by
    have h := log_le_log (show 0 < (n : ℝ) by positivity) (Nat.cast_le.mpr (hn''.trans hu'))
    rw [Nat.cast_pow, log_pow, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat] at h
    linarith [mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg x)]
  refine ⟨n, by omega, (lt_div_iff₀ hlog).mpr ?_⟩
  calc
    _ ≤ max A 1 * (512*x) := mul_le_mul (le_max_left ..) hlog' hlog.le (by positivity)
    _ = 512 * max A 1 * x := by ring
    _ < (K:ℝ)*x := mul_lt_mul_of_pos_right hK (by positivity)
    _ ≤ _ := by exact_mod_cast hg

/-- Westzynthius' large-gap result, normalized by the logarithm of the index. -/
theorem westzynthius : ∃ n : ℕ → ℕ, StrictMono n ∧
    Tendsto (fun i => (primeGap (n i) : ℝ) / log (n i)) atTop atTop := by
  choose n hn hg using fun i : ℕ => large_normalized_gaps i i
  have h := tendsto_atTop_mono hn tendsto_id
  have hl : Tendsto (fun i => (primeGap (n i) : ℝ) / log (n i)) atTop atTop :=
    tendsto_atTop_mono (fun i => (hg i).le) tendsto_natCast_atTop_atTop
  obtain ⟨φ,hφ,hm⟩ := strictMono_subseq_of_tendsto_atTop h
  exact ⟨n ∘ φ, hm, hl.comp hφ.tendsto_atTop⟩

end Erdos5
