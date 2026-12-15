import Submission.Packing

/-!
# Exceptional cells at the scale of the Beatty inequality

For a fixed logarithmic slope interval `[0,C]` there are constants `A,L,B`
with `A,L ≥ 2` such that, at `X = A^(L m)`, all but at most `X/A^m` of the
cells of length `1/X` have the following property: **every** slope in the
cell (and in the specified interval) gives a hit with a prime in `[X,BX]`.
This holds for all sufficiently large `m`.
-/

noncomputable section
namespace Erdos972.Spectral.Circle
open Finset Real Filter

variable {a A b B X Y d : ℕ} {C : ℝ}

private def piece (B X : ℕ) (C : ℝ) (r : ℕ) : Finset ℕ := by
  classical
  exact (range (⌊X*C⌋₊+1)).filter fun i =>
    ∃ x ∈ Set.Icc 0 C, miss B X x ∧ ⌊X*x⌋₊ = 2*i+r

def cells (B X : ℕ) (C : ℝ) :=
  ((piece B X C 0).image fun i => 2*i+0) ∪ ((piece B X C 1).image fun i => 2*i+1)

lemma mem_cells {x : ℝ} (hx : x ∈ Set.Icc 0 C) (h : miss B X x) :
    ⌊X*x⌋₊ ∈ cells B X C := by
  classical
  let n := ⌊X*x⌋₊
  have hr : n ≤ ⌊X*C⌋₊ := Nat.floor_mono (mul_le_mul_of_nonneg_left hx.2 (Nat.cast_nonneg X))
  have h₀ : n % 2 = 0 ∨ n % 2 = 1 := by omega
  have h₁ : n ∈ (piece B X C (n%2)).image (fun i => 2*i+n%2) := by
    refine mem_image.mpr ⟨n/2,?_,Nat.div_add_mod n 2⟩
    unfold piece
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),x,hx,h,(Nat.div_add_mod n 2).symm⟩
  unfold cells
  rcases h₀ with h₀|h₀ <;> rw [h₀] at h₁
  · exact mem_union_left _ h₁
  · exact mem_union_right _ h₁

private def loss (B d X : ℕ) (ω : ℝ) :=
  1152 * (allowance B d X ω)^2 * constant (spread B ω) * mulCount d

private lemma card_cells (h : Geometry b B X (d*X) C (spacing b) (width b (d*X)))
    (hc : 0 ≤ C) (hd : 0 < d) (hx : 2 ≤ X) (hy : 0 < Y) (ht : deficit b B d X Y C) :
    Y * (#(cells B X C):ℝ) ≤ loss B d X (spacing b) * X := by
  classical
  have h₀ (r : ℕ) : Y * (#(piece B X C r):ℝ) ≤
      576 * (allowance B d X (spacing b))^2 * constant (spread B (spacing b)) *
        ↑(mulCount d * X : ℕ) := by
    have he (i) (hi : i ∈ piece B X C r) :
        ∃ x ∈ Set.Icc 0 C, miss B X x ∧ ⌊X*x⌋₊ = 2*i+r := (mem_filter.mp hi).2
    choose! x h₁ h₂ h₃ using he
    refine packing h hc hd hx hy ht (fun i hi => ⟨h₁ i hi,h₂ i hi⟩) ?_
    intro i hi j hj hij
    have hu := Nat.lt_floor_add_one (X*x i)
    have hl := Nat.floor_le (mul_nonneg (Nat.cast_nonneg X) (h₁ j hj).1)
    rw [h₃ i hi] at hu
    rw [h₃ j hj] at hl
    push_cast at hu hl
    have h₄ : (i:ℝ)+1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hij
    linarith only [h₄,hu,hl]
  have h₁ : #(cells B X C) ≤ #(piece B X C 0) + #(piece B X C 1) :=
    (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  have h₂ := h₀ 0
  have h₃ := h₀ 1
  rw [Nat.cast_mul] at h₂ h₃
  have h₄ : (#(cells B X C):ℝ) ≤ #(piece B X C 0) + (#(piece B X C 1):ℝ) := by exact_mod_cast h₁
  unfold loss
  linarith only [h₂,h₃,mul_le_mul_of_nonneg_left h₄ (Nat.cast_nonneg (α:=ℝ) Y)]

private lemma absorb (ha : 2 ≤ A) (hb : 1 ≤ B) (d L : ℕ) (ω : ℝ) :
    ∀ᶠ m : ℕ in atTop, loss B d (A^(L*m)) ω ≤ (A:ℝ)^m := by
  have ha' : 1 < (A:ℝ) := by exact_mod_cast ha
  have hb' : 0 < (B:ℝ) := by exact_mod_cast hb
  let t := constant (spread B ω)
  have ht : 0 < t := constant_pos _
  let g := (t * mulCount d * (4*(B:ℝ)))
  let D := log B + L * log A
  let K := 1152 * (g*D)^2 * t * mulCount d
  have hK : 0 < K+1 := by unfold K; positivity
  have h₀ := (isLittleO_pow_const_const_pow_of_one_lt (R:=ℝ) 2 ha').def (one_div_pos.mpr hK)
  filter_upwards [h₀,eventually_ge_atTop 1] with m hm hm'
  rw [norm_of_nonneg (by positivity),norm_of_nonneg (by positivity)] at hm
  have h₁ : K * (m:ℝ)^2 ≤ (A:ℝ)^m := by
    rw [one_div,inv_mul_eq_div,le_div_iff₀ hK] at hm
    linarith only [hm,sq_nonneg (m:ℝ)]
  refine le_trans ?_ h₁
  have h₂ : 0 < (A:ℝ) := by positivity
  have h₃ : log ((B:ℝ)*↑(A^(L*m):ℕ)) ≤ D*m := by
    rw [log_mul hb'.ne' (by positivity),Nat.cast_pow,log_pow,Nat.cast_mul]
    unfold D
    have hv : (1:ℝ) ≤ m := by exact_mod_cast hm'
    linarith only [le_mul_of_one_le_right (log_natCast_nonneg B) hv]
  have h₄ : 0 ≤ log ((B:ℝ)*↑(A^(L*m):ℕ)) := log_nonneg (by
    exact_mod_cast show 1 ≤ B * A^(L*m) from Nat.mul_pos hb (pow_pos (by omega) _))
  have hg : 0 ≤ g := by unfold g; positivity
  have h₅ := pow_le_pow_left₀ (mul_nonneg hg h₄) (mul_le_mul_of_nonneg_left h₃ hg) 2
  change 1152 * (g * log ((B:ℝ)*↑(A^(L*m):ℕ)))^2 * t * (mulCount d:ℝ) ≤ _
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₅ (by norm_num : (0:ℝ) ≤ 1152)) ht.le) (Nat.cast_nonneg _)) ?_
  unfold K
  exact le_of_eq (by ring)

/-- Power saving for the number of length-`1/X` cells where a slope in `[0,C]`
can lack a prime pair with input between `X` and `B*X`. -/
theorem cells_uniform : ∃ L : ℕ, 2 ≤ L ∧ ∀ C : ℝ, 0 ≤ C →
    ∃ A B : ℕ, 2 ≤ A ∧ 1 ≤ B ∧
      ∀ᶠ m : ℕ in atTop, #(cells B (A^(L*m)) C) * A^m ≤ A^(L*m) := by
  obtain ⟨a,he,hc'⟩ := diffuse_law_uniform
  refine ⟨12*a,by omega,?_⟩
  intro C hc
  obtain ⟨A,B,d,h⟩ := hc' C hc
  have ha := h.base
  refine ⟨A,B,ha,h.inputs,?_⟩
  filter_upwards [h.tail,absorb ha h.inputs d (12*a) (spacing (A^101)),eventually_ge_atTop 1]
    with m ht hm hm'
  rw [← mul_assoc 12 a m] at ht
  let X := A^(12*a*m)
  have hx : 2 ≤ X := by
    have hl : 1 ≤ 12*a*m := Nat.mul_pos (by omega) hm'
    exact ha.trans (by simpa using Nat.pow_le_pow_right (by omega : 0 < A) hl)
  have hx' : 0 < X := by omega
  have h₀ := card_cells (h.params X hx') hc h.scale hx (by positivity) ht
  have h₁ := h₀.trans (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg X))
  rw [Nat.cast_pow,show 2*m=m*2 by omega,pow_mul] at h₁
  have h₂ : (#(cells B X C):ℝ) * (A:ℝ)^m ≤ X := by
    apply le_of_mul_le_mul_left _ (show 0 < (A:ℝ)^m by positivity)
    linarith only [h₁]
  exact_mod_cast h₂

theorem cells_bound (hc : 0 ≤ C) :
    ∃ A L B : ℕ, 2 ≤ A ∧ 2 ≤ L ∧ 1 ≤ B ∧
      ∀ᶠ m : ℕ in atTop, #(cells B (A^(L*m)) C) * A^m ≤ A^(L*m) := by
  obtain ⟨L,hl,h⟩ := cells_uniform
  obtain ⟨A,B,ha,hb,hc'⟩ := h C hc
  exact ⟨A,L,B,ha,hl,hb,hc'⟩

/-- Each of these covers works for all real slopes in `[1, exp C]` at once. -/
theorem uniform_cover (hc : 0 ≤ C) :
    ∃ A L B : ℕ, 2 ≤ A ∧ 2 ≤ L ∧ 1 ≤ B ∧
      ∀ᶠ m : ℕ in atTop, let X := A^(L*m)
        ∃ S : Finset ℕ, #S * A^m ≤ X ∧ ∀ α ∈ Set.Icc (1:ℝ) (exp C),
          ⌊X * log α⌋₊ ∉ S → ∃ p ∈ Icc X (B*X), p.Prime ∧ Nat.Prime ⌊α*p⌋₊ := by
  obtain ⟨A,L,B,ha,hl,hb,h⟩ := cells_bound hc
  refine ⟨A,L,B,ha,hl,hb,?_⟩
  filter_upwards [h] with m hm
  let X := A^(L*m)
  refine ⟨cells B X C,hm,?_⟩
  intro α hα hs
  have h₀ := zero_lt_one.trans_le hα.1
  have hx : log α ∈ Set.Icc 0 C :=
    ⟨log_nonneg hα.1,by simpa using log_le_log h₀ hα.2⟩
  by_contra he
  apply hs
  refine mem_cells hx ?_
  intro p hp hq
  rw [exp_log h₀] at hq
  exact he ⟨p,(mem_filter.mp hp).1,(mem_filter.mp hp).2,hq⟩

end Erdos972.Spectral.Circle
