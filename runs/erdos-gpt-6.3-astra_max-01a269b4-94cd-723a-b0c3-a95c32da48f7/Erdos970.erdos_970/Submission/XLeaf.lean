import Submission.ShellDef

/-!
# Geometry of a terminal prime triple

Factor the common modulus `d` out of the column and compare the residual
lengths before and after pulling back the progression.
-/

set_option autoImplicit false
noncomputable section
namespace E970.Tree
open Real

variable {X R S W P : ℝ} {d z r s p : ℕ}

private lemma leaf_product (r s d p : ℕ) : r*s*(d*p) = d*(r*s*p) := by ac_rfl

private lemma leaf_arith (h : Box X R S W P d z) (a : ℤ)
    (hr : r ∈ block R) (hs : s ∈ block S) (hp : p ∈ block P) :
    Rough (r*s*(d*p)) p ∧
    col X a (r*s*(d*p)) p = col (pulled X a d) (shift a d) (r*s*p) p := by
  obtain ⟨hr', hr₁, _⟩ := mem_pr.mp hr
  obtain ⟨hs', hs₁, hs₂⟩ := mem_pr.mp hs
  obtain ⟨hp', _, hp₂⟩ := mem_pr.mp hp
  have hpz : p < z := Nat.cast_lt.mp (hp₂.trans_lt h.psmall)
  have hzs : z < s := Nat.cast_lt.mp (h.zle.trans_lt hs₁)
  have hsr : s < r := Nat.cast_lt.mp (hs₂.trans_lt (h.layout.hr.trans hr₁))
  have hd : Rough d p := fun q hq ↦ h.rough q (Nat.primesBelow_mono hpz.le hq)
  have hrr : Rough r r := by
    simpa only [one_mul] using (rough_one (r+1)).mul (Nat.lt_succ_self r) hr'
  have ht : Rough (r*s*p) p := (hrr.mul hsr hs').mul (hpz.trans hzs) hp'
  rw [leaf_product]
  refine ⟨?_, col_factor X a d (r*s*p) p h.hd hd⟩
  intro q hq
  rw [(Nat.prime_of_mem_primesBelow hq).dvd_mul]
  exact not_or.mpr ⟨hd q hq, ht q hq⟩

-- The first two primes change the common length by a factor between 1 and 4.
private lemma leaf_length (h : Box X R S W P d z)
    (hr : r ∈ block R) (hs : s ∈ block S) (hp : p ∈ block P) :
    W / p ≤ X / ((r*s*(d*p):ℕ):ℝ) ∧ X / ((r*s*(d*p):ℕ):ℝ) ≤ 4*W / p := by
  obtain ⟨_, hr₁, hr₂⟩ := mem_pr.mp hr
  obtain ⟨_, hs₁, hs₂⟩ := mem_pr.mp hs
  have hS : 0 < S := zero_lt_one.trans h.layout.hs
  have hR : 0 < R := by linarith only [hS, h.layout.hr]
  have hp0 : (0:ℝ) < p := Nat.cast_pos.mpr (mem_pr.mp hp).1.pos
  have hlo : R*S ≤ (r:ℝ)*s := mul_le_mul hr₁.le hs₁.le hS.le (Nat.cast_nonneg _)
  have hhi : (r:ℝ)*s ≤ 4*R*S := calc
    _ ≤ 2*R*(2*S) := mul_le_mul hr₂ hs₂ (Nat.cast_nonneg s) (by positivity)
    _ = _ := by ring
  have hrs := (mul_pos hR hS).trans_le hlo
  rw [leaf_product, Nat.cast_mul, ← div_div, h.identity, Nat.cast_mul, Nat.cast_mul, ← div_div]
  constructor
  · rw [div_le_div_iff_of_pos_right hp0, le_div_iff₀' hrs]
    exact mul_le_mul_of_nonneg_right hhi h.hw.le
  · rw [div_le_div_iff_of_pos_right hp0, div_le_iff₀ hrs, show 4*R*S*W = 4*W*(R*S) by ring]
    exact mul_le_mul_of_nonneg_left hlo (mul_nonneg (by norm_num) h.hw.le)

private lemma leaf_pulled (X : ℝ) (a : ℤ) (hd : 0 < d) (ht : 0 < r*s*p) :
    X / ((r*s*(d*p):ℕ):ℝ) ≤ pulled X a d / ((r*s*p:ℕ):ℝ) ∧
    pulled X a d / ((r*s*p:ℕ):ℝ) ≤ X / ((r*s*(d*p):ℕ):ℝ) + 1 := by
  have ht' : 1 ≤ ((r*s*p:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ r*s*p from ht)
  have ht0 : 0 ≤ ((r*s*p:ℕ):ℝ) := Nat.cast_nonneg _
  obtain ⟨h₁,h₂⟩ := pulled_bounds X a hd
  rw [leaf_product, Nat.cast_mul, ← div_div]
  refine ⟨div_le_div_of_nonneg_right h₁ ht0, (div_le_div_of_nonneg_right h₂ ht0).trans ?_⟩
  rw [add_div]
  exact add_le_add le_rfl (div_le_self zero_le_one ht')

private lemma leaf_logs (h : Box X R S W P d z) (hp : p ∈ block P)
    {y : ℝ} (hlo : W / p ≤ y) (hhi : y ≤ 4*W / p) :
    log W / 2 ≤ log y ∧ log y ≤ log W ∧
    0.7 * log y ≤ log p ∧ log p ≤ 0.95 * log y := by
  obtain ⟨hp', hp₁, hp₂⟩ := mem_pr.mp hp
  have hp0 : (0:ℝ) < p := Nat.cast_pos.mpr hp'.pos
  have hpL := h.hlo.trans (log_le_log h.hp hp₁.le)
  have hpU := log_le_log hp0 hp₂
  rw [log_mul (by norm_num) h.hp.ne'] at hpU
  have hyL := log_le_log (div_pos h.hw hp0) hlo
  rw [log_div h.hw.ne' hp0.ne'] at hyL
  have hyU := log_le_log ((div_pos h.hw hp0).trans_le hlo) hhi
  rw [log_div (mul_pos (by norm_num) h.hw).ne' hp0.ne', log_mul (by norm_num) h.hw.ne',
    show (4:ℝ) = 2*2 by norm_num, log_mul (by norm_num) (by norm_num)] at hyU
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    linarith only [h.ht, h.hhi, hpL, hpU, log_two_lt_d9, hyL, hyU]

theorem leaf_geometry : LeafGeometry := by
  intro X R S W P a d z h r hr s hs p hp
  obtain ⟨hrough, hfactor⟩ := leaf_arith h a hr hs hp
  obtain ⟨hlo, hhi⟩ := leaf_length h hr hs hp
  obtain ⟨hl, hu, hp1, hp2⟩ := leaf_logs h hp hlo hhi
  have hp' := (mem_pr.mp hp).1
  have hp0 : (0:ℝ) < p := Nat.cast_pos.mpr hp'.pos
  have hy := (div_pos h.hw hp0).trans_le hlo
  have hylo := (div_le_div_of_nonneg_left h.hw.le hp0 (mem_pr.mp hp).2.2).trans hlo
  have hrs := Nat.mul_pos (mem_pr.mp hr).1.pos (mem_pr.mp hs).1.pos
  obtain ⟨hyy, hyy'⟩ := leaf_pulled X a h.hd (Nat.mul_pos hrs hp'.pos)
  refine ⟨⟨Nat.mul_pos hrs (Nat.mul_pos h.hd hp'.pos), hrough, ⟨hp'.two_le, ?_, by simp⟩⟩,
    hfactor, hy, hylo, hl, hu, hp1, hp2, hyy, hyy'⟩
  linarith only [h.ht, hl, hp2]

end E970.Tree
