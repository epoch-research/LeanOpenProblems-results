import Submission.Proof.ClassSmooth126Grid

/-! # Finite owner advice for a dyad

`J` grid cells, right endpoints. The label uses only `p/P`, *not* any CRT
symbol, inverse, cofactor or mode. Rounding up ensures that a true centered
mode remains in the nonaliased half circle after rounding.
-/
namespace Erdos970.Research.ClassSmooth126
noncomputable section

/-- Public ratio attached to a grid label. -/
def ratio (J : ℕ) (g : Fin J) : ℝ := 1 + ((g.val:ℝ)+1)/J
/-- Only this label, out of `J` choices, need be retained. -/
def label {J : ℕ} [NeZero J] (x : ℝ) (hx : 1 ≤ x) (hx' : x < 2) : Fin J :=
  ⟨⌊(x-1)*J⌋₊, (Nat.floor_lt (mul_nonneg (sub_nonneg.mpr hx) (Nat.cast_nonneg _))).mpr
    (by have := mul_lt_mul_of_pos_right (show x-1 < 1 by linarith) (Nat.cast_pos.mpr (NeZero.pos J) : (0:ℝ)<J); simpa only [one_mul] using this)⟩

theorem label_spec {J : ℕ} [NeZero J] {x : ℝ} (hx : 1 ≤ x) (hx' : x < 2) :
    x ≤ ratio J (label x hx hx') ∧ ratio J (label x hx hx') ≤ x + 1/J := by
  have hj : (0:ℝ)<J := Nat.cast_pos.mpr (NeZero.pos J)
  have hn : 0 ≤ (x-1)*J := mul_nonneg (sub_nonneg.mpr hx) hj.le
  have a := Nat.floor_le hn; have b := Nat.lt_floor_add_one ((x-1)*J)
  dsimp [ratio,label]; constructor <;> field_simp <;> linarith

/-- A single `Fin J`-indexed rule on public `P` and `M=m*q*n`. -/
def gridded (N b k : ℕ) (h : ℤ) {J : ℕ} (P M : ℝ) (g : Fin J) : ℂ :=
  numerical N b k h (P*ratio J g*M)⁻¹

/-- Dyadic owner rounding: the error is `O((N/(b+1)+k)/J)`, uniformly in
all retained frequencies, cofactor sizes, and positions in the dyad. -/
theorem owner_grid (N b k : ℕ) {J : ℕ} [NeZero J] {p P M : ℝ} (hP : 0 < P)
    (hM : 0 < M) (lo : P ≤ p) (hi : p < 2*P) {h : ℤ} (hn : h ≠ 0)
    (half : 2*|(h:ℝ)*(p*M)⁻¹| ≤ 1) :
    let x := p/P
    let g := label (J := J) x ((one_le_div hP).mpr lo) ((div_lt_iff₀ hP).mpr hi)
    ‖numerical N b (k+1) h (p*M)⁻¹ - gridded N b (k+1) h P M g‖ ≤
      (16*((width N b (k+1):ℝ)/((b:ℝ)+1)) + 8*(k+1) + 9)/J ∧
    ‖gridded N b (k+1) h P M g‖ ≤ 1/(2*|(h:ℝ)|) := by
  let x := p/P
  have hx : 1 ≤ x := (one_le_div hP).mpr lo
  have hx' : x < 2 := (div_lt_iff₀ hP).mpr hi
  let y := ratio J (label x hx hx')
  have hy : x ≤ y ∧ y ≤ x + 1/J := label_spec hx hx'
  have hyy : 1 ≤ y := hx.trans hy.1
  have hp : 0 < p := hP.trans_le lo
  have hj : 0 < (J:ℝ) := Nat.cast_pos.mpr (NeZero.pos J)
  have py : 0 < y := zero_lt_one.trans_le hyy
  have pe : P*x=p := by dsimp [x]; field_simp
  let u := (p*M)⁻¹
  let v := (P*y*M)⁻¹
  have up : 0 < u := inv_pos.mpr (mul_pos hp hM)
  have vp : 0 < v := inv_pos.mpr (mul_pos (mul_pos hP py) hM)
  have hvu : v ≤ u := by
    apply inv_anti₀ (mul_pos hp hM); rw [← pe]; gcongr; exact hy.1
  have eqn : u-v = u*((y-x)/y) := by dsimp only [u,v]; rw [← pe]; field_simp
  have dist : |u-v| ≤ (1/(J:ℝ))*u := calc
    _ = u*((y-x)/y) := by rw [abs_of_nonneg (sub_nonneg.mpr hvu),eqn]
    _ ≤ u * (1/J) := mul_le_mul_of_nonneg_left ((div_le_iff₀ py).2 (by
      calc y-x ≤ 1/J := by linarith [hy.2]
           _ ≤ 1/J*y := le_mul_of_one_le_right (by positivity) hyy)) up.le
    _ = _ := mul_comm ..
  have half' : 2*|(h:ℝ)*v| ≤ 1 := by
    change 2*|(h:ℝ)*u| ≤ 1 at half; rw [abs_mul,abs_of_pos up] at half
    rw [abs_mul,abs_of_pos vp]; exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvu (abs_nonneg _)) (by norm_num)).trans half
  exact ⟨(numerical_relative N b k hn up vp (by linarith) dist half half').trans_eq (by ring),
    numerical_bv _ _ _ vp hn half'⟩

/-- `J=ceil(L^(2b+20))` gives the Common mesh, with only polynomially many
possible labels. This bound includes the endpoint rounding. -/
theorem mesh_size {X : ℝ} (hX : 1 ≤ X) :
    0 < ⌈X⌉₊ ∧ (⌈X⌉₊:ℝ) ≤ 2*X ∧ 1/(⌈X⌉₊:ℝ) ≤ 1/X := by
  have h : 0 < X := zero_lt_one.trans_le hX
  exact ⟨Nat.ceil_pos.mpr h,by linarith [Nat.ceil_lt_add_one h.le],one_div_le_one_div_of_le h (Nat.le_ceil X)⟩

end
end Erdos970.Research.ClassSmooth126
