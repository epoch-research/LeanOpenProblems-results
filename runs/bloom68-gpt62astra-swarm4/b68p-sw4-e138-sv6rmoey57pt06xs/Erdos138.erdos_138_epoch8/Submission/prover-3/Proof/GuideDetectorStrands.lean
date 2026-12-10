import Mathlib

/-! # From mesoscopic subrows to macroscopic balance

Sliding all subrows of the chosen stride across an initial segment counts every
original slot at most once per subrow position. No rounding loss per residue.
-/

namespace Erdos138.GuideDetector

open Finset

/-- Dilate a small signed step into the sampling band. The last bound holds
also for the largest simultaneous denominator `q`. -/
theorem choose_stride {B l q k : ℕ} {v : ℝ} (hl : 0<l) (hB : B=4*l)
    (hv : 0<v) (hmesh : (B:ℝ)*v ≤ 1) (hkv : (q:ℝ) < (k:ℝ)*v) :
    ∃ e : ℕ, 1 ≤ (B:ℝ)*((e:ℝ)*v) ∧ (l:ℝ)*((e:ℝ)*v) ≤ 1/2 ∧ 2*((q*e)*l) ≤ k := by
  have hb : (0:ℝ)<B := Nat.cast_pos.mpr (by omega)
  have hl' : (B:ℝ) = 4*(l:ℝ) := by exact_mod_cast hB
  have hpos := mul_pos hb hv
  let e := ⌈1/((B:ℝ)*v)⌉₊
  have h1 := (div_le_iff₀ hpos).mp (Nat.le_ceil (1/((B:ℝ)*v)))
  have h2 : (e:ℝ)*((B:ℝ)*v) ≤ 2 := calc
    _ ≤ (1/((B:ℝ)*v)+1)*((B:ℝ)*v) := mul_le_mul_of_nonneg_right
      (Nat.ceil_lt_add_one (show (0:ℝ)≤1/((B:ℝ)*v) by positivity)).le hpos.le
    _ = 1+(B:ℝ)*v := by field_simp
    _ ≤ _ := by linarith
  have h3 : (l:ℝ)*((e:ℝ)*v) ≤ 1/2 := by rw [hl'] at h2; linarith only [h2]
  refine ⟨e, ?_, h3, ?_⟩
  · change 1 ≤ (B:ℝ)*((⌈1/((B:ℝ)*v)⌉₊:ℝ)*v); linarith only [h1]
  · have h4 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α:=ℝ) q)
    have h5 : (((2*((q*e)*l):ℕ):ℝ))*v ≤ (k:ℝ)*v := by push_cast; linarith only [h4, hkv]
    exact_mod_cast (le_of_mul_le_mul_right h5 hv)

/-- Occurrence count on natural slots `[0,k)`. -/
def count (k : ℕ) (w : ℕ → Fin 2) (c : Fin 2) := ((range k).filter (w · = c)).card

/-- A uniform quarter-margin on every `4*t`-subrow at stride `d`, spanning at
most half the ambient row, gives an eighth-margin on the ambient row. -/
theorem sliding_balance {t k d : ℕ} (ht : 0<t) (hspan : 2*(d*(4*t)) ≤ k) (w : ℕ → Fin 2)
    (c : Fin 2) (hw : ∀ u : ℕ, t ≤ (univ.filter (fun j : Fin (4*t) ↦ w (u+j.val*d)=c)).card) :
    k ≤ 8*count k w c := by
  classical
  let m := k-d*(4*t)
  have hmk : k ≤ 2*m := by dsimp [m]; omega
  have hj (j : Fin (4*t)) : ((range m).filter (fun u ↦ w (u+j.val*d)=c)).card ≤ count k w c := by
    apply card_le_card_of_injOn (fun u : ℕ ↦ u+j.val*d)
    · intro u hu
      obtain ⟨hu,hc⟩ := mem_filter.mp hu
      have hu' := mem_range.mp hu
      have hh := Nat.mul_le_mul_right d j.isLt.le
      rw [Nat.mul_comm (4*t) d] at hh
      exact mem_filter.mpr ⟨mem_range.mpr (by change u+j.val*d < k; dsimp [m] at hu'; omega),hc⟩
    · intro a _ b _ he; exact Nat.add_right_cancel he
  have hcnt : m*t ≤ (4*t)*count k w c := calc
    _ = ∑ _u ∈ range m, t := by simp
    _ ≤ ∑ u ∈ range m, (univ.filter (fun j : Fin (4*t) ↦ w (u+j.val*d)=c)).card :=
      sum_le_sum fun u _ ↦ hw u
    _ = ∑ j : Fin (4*t), ((range m).filter (fun u ↦ w (u+j.val*d)=c)).card := by
      simp only [card_eq_sum_ones, sum_filter]; rw [sum_comm]
    _ ≤ ∑ _j : Fin (4*t), count k w c := sum_le_sum fun j _ ↦ hj j
    _ = _ := by simp
  by_contra! hbad
  have hbad' := Nat.mul_lt_mul_of_pos_right hbad ht
  have hlow := Nat.mul_le_mul_right t hmk
  nlinarith only [hcnt, hbad', hlow]

end Erdos138.GuideDetector
