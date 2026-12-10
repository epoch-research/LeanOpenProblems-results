import Submission.Tag
import Submission.Blocks
import Submission.Localize
import Submission.Collar

/-!
# Affine lifts of unbalanced progressions

At every admissible index step, failure of balance forces a collision on a short
block. The index gap of that collision approximates all the probe slopes at once.
After localization the remaining drift is slow, and any crossing would separate
all the joint tags by a single collar coordinate.
-/

namespace E138

/-- Two phases in the same uniform cell differ from an integer by less than one
cell width. The integer is the difference of their floors. -/
private theorem grid_approx {H : ℕ} (hH : 0 < H) {x' x : ℝ}
    (heq : cutTag (uniformGrid H) x' = cutTag (uniformGrid H) x) :
    ∃ n : ℤ, |x' - x - (n : ℝ)| < 1 / (H : ℝ) := by
  have hf : ⌊(H : ℝ) * Int.fract x'⌋ = ⌊(H : ℝ) * Int.fract x⌋ := by
    simp only [uniformGrid_floor hH]
    exact congrArg (fun t : Finset ℝ => (t.card : ℤ) - 1) heq
  have hc := Int.abs_sub_lt_one_of_floor_eq_floor hf
  rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg H), mul_comm (H : ℝ)] at hc
  refine ⟨⌊x'⌋ - ⌊x⌋, ?_⟩
  rw [Int.cast_sub, sub_sub_sub_comm]
  exact (lt_div_iff₀ (Nat.cast_pos.mpr hH)).mpr hc

/-- The same ordered collision supplies a single short denominator for every probe. -/
private theorem block_approx {M D G H s a d e h : ℕ} {P : Fin G → ℕ} {C : Finset ℝ}
    (hH : 0 < H) (hn : ¬ Function.Injective (fun i : Fin s =>
      jointTag M D G H P C (a + (h + i.val * e) * d))) :
    ∃ j : ℕ, 1 ≤ j ∧ j < s ∧ ∀ p : Fin G × Fin D, ∃ n : ℤ,
      |(j : ℝ) * e * (phase M p.2 d / (P p.1 : ℝ)) - (n : ℝ)| ≤ 1 / (H : ℝ) := by
  let N (i : Fin s) := a + (h + i.val * e) * d
  let T (i : Fin s) := jointTag M D G H P C (N i)
  obtain ⟨i, i', hlt, heq⟩ : ∃ i i' : Fin s, i < i' ∧ T i = T i' := by
    obtain ⟨r, t, he, hne⟩ := Function.not_injective_iff.mp hn
    rcases lt_or_gt_of_ne hne with hrt | htr
    · exact ⟨r, t, hrt, he⟩
    · exact ⟨t, r, htr, he.symm⟩
  refine ⟨i'.val - i.val, Nat.sub_pos_of_lt hlt, (Nat.sub_le _ _).trans_lt i'.isLt, ?_⟩
  intro p
  let X (r : Fin s) := phase M p.2 (N r) / (P p.1 : ℝ)
  have hcell : cutTag (uniformGrid H) (X i') = cutTag (uniformGrid H) (X i) :=
    congrFun (congrArg Prod.fst heq.symm) p
  have hdiff : X i' - X i = ((i'.val - i.val : ℕ) : ℝ) * e * (phase M p.2 d / (P p.1 : ℝ)) := by
    simp only [X, N, phase_ap, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (Fin.le_def.mp hlt.le)]
    ring
  obtain ⟨n, hn⟩ := grid_approx hH hcell
  exact ⟨n, hdiff ▸ hn.le⟩

/-- The common dyadic scale clears the denominator of every coordinate. -/
private theorem phase_grid (m : ℕ) {D : ℕ} (q : Fin D) (n : ℕ) :
    ∃ p : ℤ, (2 : ℝ) ^ (m * D) * phase (2 ^ m) q n = p := by
  let r := D - (q.val + 1)
  have hr : r + (q.val + 1) = D := Nat.sub_add_cancel q.isLt
  have hpow : (2 : ℝ) ^ (m * D) = ((2 : ℝ) ^ m) ^ r * ((2 : ℝ) ^ m) ^ (q.val + 1) := by
    rw [pow_mul, ← pow_add, hr]
  refine ⟨((2 : ℤ) ^ m) ^ r * n, ?_⟩
  simp only [hpow, phase, Nat.cast_pow, Nat.cast_ofNat, Int.cast_mul, Int.cast_pow,
    Int.cast_ofNat, Int.cast_natCast, mul_assoc]
  rw [mul_div_cancel₀ _ (by positivity)]

/-- If the short-block balance test fails to give global balance, every final
coordinate has an affine lift on the whole progression. -/
theorem affine_of_unbalanced {m D G H k s a d : ℕ} (P : Fin G → ℕ) (b : JointTag G D → Bool)
    (hs : 128 ≤ s) (hk : 4 * s ≤ k) (hH : 16 * s ^ 3 ≤ H)
    (hHU : 8 * k ≤ H * (k / (2 * s))) (hP0 : ∃ g, P g = 1)
    (hP : ∀ j : ℕ, 1 ≤ j → j < s → ∃ g, j ∣ P g ∧ 0 < P g ∧ P g ≤ k / (2 * s))
    (hshort : ∀ x v : ℕ, Function.Injective (fun i : Fin s =>
      jointTag (2 ^ m) D G H P (collarCuts k (m * D)) (x + i.val * v)) →
      ∀ c : Bool, s ≤ 16 * ((Finset.univ : Finset (Fin s)).filter fun i =>
        b (jointTag (2 ^ m) D G H P (collarCuts k (m * D)) (x + i.val * v)) = c).card)
    (hunbal : ¬ Balanced (b ∘ jointTag (2 ^ m) D G H P (collarCuts k (m * D))) k a d) :
    ∃ u v : Fin D → ℝ, (∀ j, 0 ≤ u j ∧ u j < 1) ∧ (∀ j, |v j| ≤ 1) ∧
      ∀ (j : Fin D) (i : Fin k), y (2 ^ m) j (a + i.val * d) = u j + (i.val : ℝ) * v j := by
  classical
  let M : ℕ := 2 ^ m
  let U := k / (2 * s)
  let tag := jointTag M D G H P (collarCuts k (m * D))
  let probe (p : Fin G × Fin D) := phase M p.2 d / (P p.1 : ℝ)
  have hs₀ : 0 < s := by omega
  have hH₀ : 0 < H := (by positivity : 0 < 16 * s ^ 3).trans_le hH
  have hU : 1 ≤ U := Nat.div_pos (by omega) (by omega)
  have happrox (e : ℕ) (he : 1 ≤ e) (heU : e ≤ U) : ∃ j : ℕ, 1 ≤ j ∧ j < s ∧
      ∀ p, ∃ n : ℤ, |(j : ℝ) * e * probe p - (n : ℝ)| ≤ 1 / (H : ℝ) := by
    have hsize : 2 * s * e ≤ k := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le (by omega)).mp heU
    obtain ⟨h, hbad⟩ := not_forall.mp (mt
      (balanced_of_spaced (tag := tag) hs hk hshort he hsize) hunbal)
    exact block_approx hH₀ (Classical.not_imp.mp hbad).2
  have near (q : Fin D) : ∃ z : ℤ, |phase M q d - (z : ℝ)| ≤ 1 / ((H : ℝ) * U) := by
    apply localize_step probe (phase M q d) (by omega : 2 ≤ s) hU hH happrox
    · intro j hj hjs
      obtain ⟨g, hjg, hg, hgU⟩ := hP j hj hjs
      refine ⟨(g, q), P g, hjg, hgU, ?_⟩
      exact (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hg.ne' : (P g : ℝ) ≠ 0)).symm
    · obtain ⟨g, hg⟩ := hP0
      exact ⟨(g, q), by simp [probe, hg]⟩
  choose z hz using near
  let v (q : Fin D) := phase M q d - (z q : ℝ)
  have hHUpos : 0 < (H : ℝ) * U := mul_pos (Nat.cast_pos.mpr hH₀) (Nat.cast_pos.mpr hU)
  have hscale : 8 * (k : ℝ) ≤ (H : ℝ) * U := by exact_mod_cast hHU
  have slow (q : Fin D) : (k : ℝ) * |v q| ≤ 1 / 8 := calc
    _ ≤ (k : ℝ) * (1 / ((H : ℝ) * U)) := mul_le_mul_of_nonneg_left (hz q) (Nat.cast_nonneg k)
    _ = (k : ℝ) / ((H : ℝ) * U) := mul_one_div _ _
    _ ≤ _ := (div_le_div_iff₀ hHUpos (by norm_num)).mpr (by linarith only [hscale])
  refine ⟨fun q => y M q a, v, fun q => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_, ?_⟩
  · intro q
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    exact ((le_mul_of_one_le_left (abs_nonneg (v q)) hkR).trans (slow q)).trans (by norm_num)
  · intro q
    have grid (i : Fin k) : ∃ p : ℤ, (2 : ℝ) ^ (m * D) *
        (phase M q a + (i.val : ℝ) * phase M q d) = p := by
      rw [← phase_ap]
      exact phase_grid m q _
    have hv : phase M q d = v q + (z q : ℝ) := (sub_add_cancel ..).symm
    rcases collarCuts_dichotomy (by omega : 2 ≤ k) hv (slow q) grid with hlift | hinj
    · intro i
      simpa only [y, phase_ap] using hlift i
    · exfalso
      apply hunbal
      apply balanced_of_segment hs hk hshort (start := 0) (len := k) (by omega) (by omega)
      intro i i' htags
      apply hinj
      simpa only [jointTag, Nat.zero_add, phase_ap] using congrFun (congrArg Prod.snd htags) q

end E138
