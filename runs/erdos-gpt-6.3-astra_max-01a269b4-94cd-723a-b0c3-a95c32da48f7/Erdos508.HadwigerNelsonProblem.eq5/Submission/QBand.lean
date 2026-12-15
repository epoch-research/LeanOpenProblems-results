import Submission.QSystem

/-!
# Bands of candidate angles

Use the positive half-period of the first wave as a fundamental interval for
`Cand`. On it each other sign requirement cuts out a single open interval.
-/

open Set
noncomputable section
namespace HN.Four

theorem cand_period (a c d f : ℝ) (b : Bool) : Function.Periodic (Cand a c d f b) 3 := by
  intro t
  apply propext
  simp only [Cand, wave_flip, neg_ne_zero]
  refine and_congr_right fun ha => and_congr_right fun hc => and_congr_right fun hd =>
    and_congr_right fun hf => ?_
  simp [facing_flip ha, facing_flip hc, facing_flip hd, facing_flip hf]

/-- A window containing just one positive lobe of the wave. -/
private lemma wave_window {c t : ℝ} (hl : c - 3 < t) (hu : t < c + 6) :
    0 < wave c t ↔ t ∈ Ioo c (c + 3) := by
  have hz : wave c c = 0 := by simp [wave]
  refine ⟨fun ht => ⟨?_, ?_⟩, fun h => wave_pos h.1 h.2⟩
  · by_contra! h
    rcases h.eq_or_lt with he | he
    · exact ht.ne' (he.symm ▸ hz)
    · exact ht.not_ge (wave_neg hl he).le
  · by_contra! h
    rcases h.eq_or_lt with he | he
    · rw [← he, wave_flip, hz, neg_zero] at ht
      exact lt_irrefl _ ht
    · have hp : 0 < wave c (t - 3) := wave_pos (by linarith) (by linarith)
      rw [← sub_add_cancel t 3, wave_flip] at ht
      exact ht.not_ge (neg_nonpos.mpr hp.le)

/-- Encode either prescribed nonzero sign as positivity of a shifted wave. -/
private lemma sign_phase (c : ℝ) (b : Bool) :
    ∃ r : ℝ, ∀ t, (wave c t ≠ 0 ∧ facing c t = b) ↔ 0 < wave r t := by
  cases b
  · refine ⟨c - 3, fun t => ?_⟩
    have he : wave (c - 3) t = wave c (t + 3) := by
      unfold wave
      rw [show t - (c - 3) = t + 3 - c by ring]
    simp [he, wave_flip, facing]
    grind
  · refine ⟨c, fun t => ?_⟩
    simp [facing]
    exact fun h => h.ne'

/-- A phase in `[a-3,a+3)` puts the entire fundamental interval in `wave_window`. -/
private lemma sign_interval (a c : ℝ) (b : Bool) :
    ∃ s : ℝ, ∀ t ∈ Ioo a (a + 3),
      (wave c t ≠ 0 ∧ facing c t = b) ↔ t ∈ Ioo s (s + 3) := by
  obtain ⟨r, hr⟩ := sign_phase c b
  obtain ⟨n, hn, _⟩ := existsUnique_add_zsmul_mem_Ico (show (0 : ℝ) < 6 by norm_num) r (a - 3)
  rw [zsmul_eq_mul, mem_Ico] at hn
  refine ⟨r + n * 6, fun t ht => ?_⟩
  have he : wave (r + n * 6) t = wave r (t - n * 6) := by
    unfold wave
    rw [show t - (r + n * 6) = t - n * 6 - r by ring]
  rw [hr, ← (wave_period r).sub_int_mul_eq n, ← he]
  exact wave_window (by linarith [ht.1, hn.2]) (by linarith [ht.2, hn.1])

private lemma cand_signs {a t : ℝ} (c d f : ℝ) (b : Bool) (ht : t ∈ Ioo a (a + 3)) :
    Cand a c d f b t ↔ (wave c t ≠ 0 ∧ facing c t = b) ∧
      (wave d t ≠ 0 ∧ facing d t = false) ∧ (wave f t ≠ 0 ∧ facing f t = (!b)) := by
  have ha := wave_pos ht.1 ht.2
  have hfa : facing a t = true := by simp [facing, ha]
  rw [Cand, and_iff_right ha.ne', hfa]
  cases b <;> cases facing c t <;> simp [and_assoc, and_left_comm, and_comm]

/-- Periodize an open subinterval of `(a,a+3)`. If its endpoints are reversed,
its length is taken to be zero, giving the empty band. -/
private lemma band_of_slice {P : ℝ → Prop} {a l u : ℝ} (hp : Function.Periodic P 3)
    (ha : ¬ P a) (hl : a ≤ l) (hu : u ≤ a + 3)
    (hs : ∀ t ∈ Ioo a (a + 3), P t ↔ t ∈ Ioo l u) : Band P := by
  let p := max 0 (u - l)
  have hp3 : p ≤ 3 := max_le (by norm_num) (by linarith)
  refine ⟨l, p, le_max_left _ _, hp3, fun t => ?_⟩
  constructor
  · intro ht
    obtain ⟨n, hn, _⟩ := existsUnique_add_zsmul_mem_Ico (show (0 : ℝ) < 3 by norm_num) t a
    rw [zsmul_eq_mul, mem_Ico] at hn
    have ht' : P (t + n * 3) := by rwa [hp.int_mul n t]
    have hne : a ≠ t + n * 3 := fun he => ha (he.symm ▸ ht')
    obtain ⟨hl', hu'⟩ := (hs _ ⟨hn.1.lt_of_ne hne, hn.2⟩).mp ht'
    have hlen : u - l ≤ p := le_max_right _ _
    refine ⟨-n, ?_⟩
    rw [mem_Ioo, Int.cast_neg]
    constructor <;> linarith
  · rintro ⟨n, ht, ht'⟩
    have hl' : l < t - n * 3 := by linarith
    have hu' : t - n * 3 < u := by
      have hlen : t - n * 3 - l < p := by linarith
      rcases lt_max_iff.mp hlen with h | h <;> linarith
    rw [← hp.sub_int_mul_eq n]
    exact (hs _ ⟨hl.trans_lt hl', hu'.trans_le hu⟩).mpr ⟨hl', hu'⟩

theorem cand_band (a c d f : ℝ) (b : Bool) : Band (Cand a c d f b) := by
  obtain ⟨x, hx⟩ := sign_interval a c b
  obtain ⟨y, hy⟩ := sign_interval a d false
  obtain ⟨z, hz⟩ := sign_interval a f (!b)
  let l := max a (max x (max y z))
  let u := min (a + 3) (min (x + 3) (min (y + 3) (z + 3)))
  refine band_of_slice (a := a) (l := l) (u := u) (cand_period a c d f b) ?_
    (le_max_left _ _) (min_le_left _ _) ?_
  · exact fun h => h.1 (by simp [wave])
  · intro t ht
    rw [cand_signs c d f b ht, hx t ht, hy t ht, hz t ht]
    simp [l, u, ht.1, ht.2, and_assoc, and_left_comm]

end HN.Four
