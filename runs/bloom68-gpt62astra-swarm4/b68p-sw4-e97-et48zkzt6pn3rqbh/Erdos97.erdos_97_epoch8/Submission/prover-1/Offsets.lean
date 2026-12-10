import Submission.Core

/-! Binary label offsets and the smaller offsets solving the energy equation. -/

namespace E97

open Finset

/-- Distinct supports give distinct natural binary sums, hence their real casts
are separated by at least one. -/
private theorem binary_separation {ι : Type} (e : ι ↪ ℕ) (V W : Finset ι) (hne : V ≠ W) :
    1 ≤ |(∑ i ∈ V, ((2 ^ e i : ℕ) : ℝ)) - ∑ i ∈ W, ((2 ^ e i : ℕ) : ℝ)| := by
  let b (T : Finset ι) : ℕ := ∑ i ∈ T, 2 ^ e i
  have h : b V ≠ b W := by
    intro heq
    apply hne
    apply map_injective e
    apply geomSum_injective (n := 2) le_rfl
    simpa only [sum_map, b] using heq
  suffices 1 ≤ |(b V : ℝ) - (b W : ℝ)| by simpa only [b, Nat.cast_sum] using this
  have gap {a c : ℕ} (hac : a < c) : (a : ℝ) + 1 ≤ c := by
    exact_mod_cast Nat.succ_le_of_lt hac
  rw [le_abs]
  rcases lt_or_gt_of_ne h with hlt | hgt
  · right; linarith only [gap hlt]
  · left; linarith only [gap hgt]

/-- The energy at zero is below the target; at `smallS` the extra `kG` term
makes it strictly larger. Thus the root lies in the open interval. -/
private theorem exists_offset_root {kG kH x : ℝ} (hg : 0 < kG) (hx : 0 < x)
    (hlo : 2 * (kG * x ^ 2) < kH * smallS ^ 2) :
    ∃ z ∈ Set.Ioo (0 : ℝ) smallS,
      kG * (x ^ 2 + (x + z) ^ 2) + kH * z ^ 2 = kH * smallS ^ 2 := by
  let f (z : ℝ) := kG * (x ^ 2 + (x + z) ^ 2) + kH * z ^ 2
  have hf : Continuous f := by dsimp only [f]; fun_prop
  refine intermediate_value_Ioo (show 0 ≤ smallS by norm_num [smallS]) hf.continuousOn ⟨?_, ?_⟩
  · simpa [f, mul_add, two_mul] using hlo
  · exact lt_add_of_pos_left _ (mul_pos hg (add_pos_of_pos_of_nonneg (sq_pos_of_pos hx) (sq_nonneg _)))

theorem exists_params {ι : Type} [Fintype ι] [DecidableEq ι]
    (hb : ∀ d : ℝ, 0 < d → Nonempty (Base d)) : ∃ P : Params ι, Bounds P := by
  classical
  let e : ι ↪ ℕ := (Fintype.equivFin ι).toEmbedding.trans Fin.valEmbedding
  let x (i : ι) : ℝ := ((2 ^ e i : ℕ) : ℝ)
  let X : ℝ := ((2 ^ Fintype.card ι : ℕ) : ℝ)
  have hx (i : ι) : 0 < x i := by dsimp only [x]; positivity
  have hX : 0 < X := by dsimp only [X]; positivity
  have hxX (i : ι) : x i ≤ X := by
    dsimp only [x, X]
    exact_mod_cast pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) ((Fintype.equivFin ι i).isLt.le)
  have hxinj : Function.Injective x := by
    intro i j hij
    apply e.injective
    apply (pow_right_strictMono₀ (by decide : 1 < (2 : ℕ))).injective
    exact Nat.cast_injective (R := ℝ) hij

  -- Make kG small enough for every label, using the uniform lower bound on kH.
  let d := (smallS ^ 2 / 16) / X ^ 2
  have hS : 0 < smallS := by norm_num [smallS]
  have hd : 0 < d := by dsimp only [d]; positivity
  obtain ⟨B⟩ := hb d hd
  let kG := kap B.u B.g
  let kH := kap B.u ((B.g⁻¹)^2)
  have hsmall (i : ι) : kG * x i ^ 2 ≤ smallS ^ 2 / 16 := calc
    _ ≤ d * X ^ 2 := mul_le_mul B.kGle (pow_le_pow_left₀ (hx i).le (hxX i) 2) (sq_nonneg _) hd.le
    _ = _ := div_mul_cancel₀ _ (pow_ne_zero _ hX.ne')
  have hbelow (i : ι) : 2 * (kG * x i ^ 2) < kH * smallS ^ 2 := calc
    _ ≤ 2 * (smallS ^ 2 / 16) := mul_le_mul_of_nonneg_left (hsmall i) (by norm_num)
    _ < (1/4 : ℝ) * smallS ^ 2 := by norm_num [smallS]
    _ ≤ _ := mul_le_mul_of_nonneg_right B.kHpos (sq_nonneg _)

  choose z hz he using fun i => exists_offset_root B.kGpos (hx i) (hbelow i)
  have hzinj : Function.Injective z := by
    intro i j hij
    apply hxinj
    have heq := (he i).trans (he j).symm
    rw [hij] at heq
    have hquad := mul_left_cancel₀ B.kGpos.ne' (add_right_cancel heq)
    -- With equal z the difference factors, and the second factor is positive.
    have hprod : (x i - x j) * (x i + x j + z j) = 0 := by nlinarith only [hquad]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right
      (add_pos (add_pos (hx i) (hx j)) (hz j).1).ne')

  let P : Params ι := {
    g := B.g, u := B.u, gnz := B.gnz, gone := B.gone, hne := B.hne, unit := B.unit
    alignG := B.alignG, alignH := B.alignH, kGpos := B.kGpos
    kHpos := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/4) B.kHpos
    x := x, z := z, xpos := hx, zpos := fun i => (hz i).1, energy := he, outer := B.outer }
  exact ⟨P, {
    sep := binary_separation e, zle := fun i => (hz i).2.le, zinj := hzinj
    kx := fun i => (hsmall i).trans (by norm_num [smallS])
    kHle := B.kHle, gap := B.gap, cosine := B.cosine }⟩

end E97
