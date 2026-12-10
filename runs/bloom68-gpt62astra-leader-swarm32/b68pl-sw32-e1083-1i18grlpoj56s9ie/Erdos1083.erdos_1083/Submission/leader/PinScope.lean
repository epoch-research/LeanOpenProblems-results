import Submission.PinDimension

/-! # Pin scale under a putative power-saving distance palette

All constants in the dimensional induction are chosen before the cloud size. The final
angular degree fits *below* the uninflated power `n^(2/d)`. -/

namespace Erdos1083.PinScope
open Filter Finset HyperplaneInterp PinDimension Classical
open scoped Finset EuclideanGeometry

private theorem absorb (c : ℝ) {p q : ℝ} (hpq : p < q) :
    ∀ᶠ n : ℕ in atTop, c*(n:ℝ)^p < (n:ℝ)^q := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(q-p)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hpq)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_gt_atTop c,eventually_ge_atTop (1:ℕ)] with n hs hn
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hn
  calc
    _ < (n:ℝ)^(q-p) * n^p := mul_lt_mul_of_pos_right hs (Real.rpow_pos_of_pos hn0 _)
    _ = _ := by rw [← Real.rpow_add hn0,sub_add_cancel]

/-- Choose a single loss for the lower-dimensional inputs. For *all later constants*, a
large cloud with a power-saving palette supplies the desired shell gap, small discarded
row fraction, and unit-direction interpolants of degree at most `floor(n^(2/d))`. -/
theorem eventual_bounds {d : ℕ} (hd : 4 ≤ d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (K C : ℝ), 1 ≤ K → 1 ≤ C →
      ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, (s:ℝ) < (n:ℝ)^((2:ℝ)/d-δ) →
      K*((s:ℝ)+1)^((d:ℝ)/2+ε) < n ∧ C*((s:ℝ)+1)^((3:ℝ)/2+ε) ≤ (n:ℝ)/100 ∧
      ⌈C*((s:ℝ)+1)^(1+ε)⌉₊+(d+1)*budget (2*(s+1)) n ≤ ⌊(n:ℝ)^((2:ℝ)/d)⌋₊ := by
  let a := (2:ℝ)/d
  let b₀ := max (a-δ) 0
  let b := (a+b₀)/2
  let ε := (a-b)/(2*(b+1))
  let t := b*ε
  have hd' : (4:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : 0 < (d:ℝ) := by linarith
  have ha : 0 < a := by dsimp only [a]; positivity
  have hba : b₀ < a := max_lt (by linarith) ha
  have hb₀ : 0 ≤ b₀ := le_max_right ..
  have hb : 0 < b := by dsimp only [b]; linarith
  have hbl : b₀ < b := by dsimp only [b]; linarith
  have hbu : b < a := by dsimp only [b]; linarith
  have he : 0 < ε := div_pos (sub_pos.mpr hbu) (by positivity)
  have hbe : 2*(b+1)*ε = a-b := by dsimp only [ε]; field_simp
  have ht : 0 < t := mul_pos hb he
  have hg : b*(1+ε) < a := by nlinarith
  have had : a*((d:ℝ)/2)=1 := by dsimp only [a]; field_simp
  have hgd : b*((d:ℝ)/2+ε) < 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hbu.le) (by linarith : 0 ≤ (d:ℝ)/2-1)]
  refine ⟨ε,he,?_⟩
  intro K C hK hC
  let H := C+1+((d:ℝ)+1)*(2/t+1)
  filter_upwards [absorb 2 hbl,absorb (K+100*C) hgd,absorb H hg,eventually_ge_atTop (1:ℕ)] with n hbdy hnBig hdeg hn
  intro s hs
  let q : ℝ := (s:ℝ)+1
  let V := (n:ℝ)^(b*(1+ε))
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hnp : 0 < (n:ℝ) := by linarith
  have hq : 1 ≤ q := by dsimp [q]; linarith [Nat.cast_nonneg (α:=ℝ) s]
  have hqa : q ≤ (n:ℝ)^b := by
    have hs' := hs.trans_le (Real.rpow_le_rpow_of_exponent_le hn1 (le_max_left (a-δ) 0))
    have := Real.one_le_rpow hn1 hb₀
    change (s:ℝ)<(n:ℝ)^b₀ at hs'
    dsimp only [q]
    linarith
  have pow_le (p : ℝ) (hp : 0≤p) : q^p ≤ (n:ℝ)^(b*p) :=
    (Real.rpow_le_rpow (by linarith) hqa hp).trans_eq (Real.rpow_mul hnp.le b p).symm
  rw [Real.rpow_one] at hnBig
  have hpB : 0 ≤ (n:ℝ)^(b*((d:ℝ)/2+ε)) := by positivity
  have hqD := pow_le ((d:ℝ)/2+ε) (by linarith)
  refine ⟨?_,?_,?_⟩
  · change K*q^_ < (n:ℝ)
    apply lt_of_le_of_lt ?_ hnBig
    exact (mul_le_mul_of_nonneg_left hqD (by linarith)).trans
      (mul_le_mul_of_nonneg_right (by linarith) hpB)
  · change C*q^_ ≤ (n:ℝ)/100
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<100)).mpr
    have hh := (Real.rpow_le_rpow_of_exponent_le hq (by linarith : (3:ℝ)/2+ε ≤ (d:ℝ)/2+ε)).trans hqD
    have := mul_le_mul_of_nonneg_left hh (by linarith : 0 ≤ 100*C)
    nlinarith [mul_nonneg (by linarith : 0 ≤ K) hpB]
  · apply Nat.le_floor
    have hprod : 2*q*Real.log (n:ℝ) ≤ 2/t*V := calc
      _ ≤ 2*(n:ℝ)^b*((n:ℝ)^t/t) := by gcongr; exact Real.log_natCast_le_rpow_div n ht
      _ = (2/t)*((n:ℝ)^b*(n:ℝ)^t) := by ring
      _ = _ := by rw [← Real.rpow_add hnp]; dsimp only [V,t]; congr 1; ring
    have hV : 1 ≤ V := Real.one_le_rpow hn1 (by positivity)
    have hBu : (budget (2*(s+1)) n : ℝ) ≤ 2/t*V+1 := by
      rw [budget,if_neg (Nat.ne_of_gt (Nat.zero_lt_of_lt hn))]
      push_cast
      apply add_le_add_left
      apply (Nat.floor_le (by positivity : 0 ≤ (((2:ℝ)*(s+1))) * Real.log (n:ℝ))).trans
      exact hprod
    have hQ := Nat.ceil_lt_add_one (by positivity : 0 ≤ C*q^(1+ε))
    have hU : (⌈C*q^(1+ε)⌉₊:ℝ) ≤ (C+1)*V := by
      have := mul_le_mul_of_nonneg_left (pow_le (1+ε) (by linarith)) (show 0≤C by linarith)
      change C*q^(1+ε) ≤ C*V at this
      nlinarith
    push_cast
    change (⌈C*q^(1+ε)⌉₊:ℝ)+((d:ℝ)+1)*_ ≤ _
    have hB' : (budget (2*(s+1)) n:ℝ) ≤ (2/t+1)*V := by linarith
    exact (add_le_add hU (mul_le_mul_of_nonneg_left hB' (by positivity))).trans
      (by dsimp only [H,V] at hdeg ⊢; linarith)


end Erdos1083.PinScope
