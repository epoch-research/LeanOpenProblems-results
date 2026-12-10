import Submission.E773.WigStable

/-! Undo the parity restriction and the optional conjugation/reflection of a wave
at a *specified* chirp witness. No factor of two is lost. -/

noncomputable section
namespace E773.RayParity
open Finset

/-- Uses the signed integer remainder, also for negative roots. -/
abbrev part (p : Fin 2) (v : Wave) : Wave := Wig.parPart v (p.val : ℤ)

def orient (reflect conjugate : Bool) (v : Wave) : Wave := fun z ↦
  let t := v (if reflect then -z else z)
  if conjugate then star t else t

/-- Exact choice of two candidate frequencies after undoing a parity projection. -/
theorem corr_part_le (Y : ℕ) (p : Fin 2) (v : Wave) (a b : ℝ) :
    ‖corr Y (part p v) a b‖ ≤ max ‖corr Y v a b‖ ‖corr Y v a (b+1/2)‖ := by
  have hk : (p.val : ℤ) = 0 ∨ (p.val : ℤ) = 1 := by omega
  rw [part, Wig.corr_parPart Y v _ a b hk, norm_div, Complex.norm_two,
    div_le_iff₀ (by norm_num : (0:ℝ)<2)]
  apply (norm_add_le _ _).trans
  rw [norm_mul, Wig.phase_norm, one_mul]
  exact (add_le_add (le_max_left ..) (le_max_right ..)).trans_eq (by ring)

private lemma mem_root_neg (Y : ℕ) (z : ℤ) : -z ∈ rootBox Y ↔ z ∈ rootBox Y := by
  simp only [rootBox, mem_erase, intBox, mem_Icc, neg_ne_zero]
  omega

private lemma sum_neg (Y : ℕ) {A : Type*} [AddCommMonoid A] (g : ℤ → A) :
    ∑ z ∈ rootBox Y, g (-z) = ∑ z ∈ rootBox Y, g z := by
  apply sum_nbij' (fun z ↦ -z) (fun z ↦ -z) <;> simp [mem_root_neg]

lemma corr_reflect (Y : ℕ) (v : Wave) (a b : ℝ) :
    corr Y (fun z ↦ v (-z)) a b = corr Y v a (-b) := by
  unfold corr mean
  congr 1
  convert sum_neg Y (fun z ↦ v z * chirp a (-b) z) using 1
  refine sum_congr rfl fun z _ ↦ ?_
  simp [chirp]

private lemma chirp_star (a b : ℝ) (z : ℤ) : star (chirp a b z) = chirp (-a) (-b) z := by
  unfold chirp
  rw [← Wig.phase_neg]
  congr 1
  ring

lemma corr_conjugate (Y : ℕ) (v : Wave) (a b : ℝ) :
    corr Y (fun z ↦ star (v z)) a b = star (corr Y v (-a) (-b)) := by
  conv_rhs => rw [Complex.star_def]
  simp only [corr, mean, map_div₀, map_natCast, map_sum, map_mul]
  congr 1
  refine sum_congr rfl fun z _ ↦ ?_
  change _ = star (v z) * star (chirp (-a) (-b) z)
  rw [chirp_star, neg_neg, neg_neg]

/-- Undo both optional operations without a symmetry or reality assumption on the input. -/
lemma norm_corr_orient (Y : ℕ) (r c : Bool) (v : Wave) (a b : ℝ) :
    ‖corr Y (orient r c v) a b‖ = ‖corr Y v (if c then -a else a)
      (if r then -(if c then -b else b) else (if c then -b else b))‖ := by
  cases r <;> cases c
  · rfl
  · change ‖corr Y (fun z ↦ star (v z)) a b‖ = _
    rw [corr_conjugate, norm_star]
    simp
  · exact congrArg norm (corr_reflect Y v a b)
  · change ‖corr Y (fun z ↦ star ((fun n : ℤ ↦ v (-n)) z)) a b‖ = _
    rw [corr_conjugate, norm_star, corr_reflect]
    simp

lemma supported_part_orient {Y : ℕ} {v : Wave} (p : Fin 2) (r c : Bool) (hv : Supported Y v) :
    Supported Y (part p (orient r c v)) := by
  apply Wig.supported_parPart
  intro z hz
  have hn : -z ∉ rootBox Y := fun h ↦ hz ((mem_root_neg Y z).mp h)
  cases c <;> cases r <;> simp [orient, hv _ hz, hv _ hn]

lemma mass_part_orient_le (Y : ℕ) (p : Fin 2) (r c : Bool) (v : Wave) :
    massSq Y (part p (orient r c v)) ≤ massSq Y v := by
  refine (Wig.massSq_parPart_le Y (orient r c v) _).trans_eq ?_
  have hn := sum_neg Y (fun z ↦ ‖v z‖^2)
  cases c <;> cases r <;> simp [massSq, orient, hn]

theorem original_witness {Y : ℕ} (p : Fin 2) (r c : Bool) {v : Wave} {a b s : ℝ}
    (hs : s ≤ ‖corr Y (part p (orient r c v)) a b‖) : ∃ a' b', s ≤ ‖corr Y v a' b'‖ := by
  have ht := hs.trans (corr_part_le Y p (orient r c v) a b)
  rw [le_max_iff] at ht
  rcases ht with h | h <;> rw [norm_corr_orient] at h <;> exact ⟨_, _, h⟩

end E773.RayParity
