import Submission.Upper

/-!
# Odd cycles of real intervals

Two paths, one of length `k+1` with steps `C` and the other of length `k`
with steps `C + C/k`, have the same endpoints. Small intervals around their
vertices therefore give an odd cycle whose edges lie in the desired band.
-/

open Finset Real

namespace Erdos5

/-- Real locations are measured in units of `log X`. -/
structure Locations (C ε : ℝ) where
  r : ℕ
  odd : Odd r
  left : ℕ → ℝ
  width : ℝ
  size : ℝ
  pos : 0 < width
  cyclic : left r = left 0
  inside : ∀ i ≤ r, 0 < left i ∧ left i + width ≤ size
  edges : ∀ i < r, ∀ x ∈ Set.Icc (left i) (left i + width),
    ∀ y ∈ Set.Icc (left (i+1)) (left (i+1) + width), x ≠ y ∧ abs (|x-y| - C) < ε

theorem locations_exist {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    Nonempty (Locations C ε) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (2*C / ε)
  have hk' : (0 : ℝ) < k := lt_trans (by positivity) hk
  have hf : 0 < C / k := by positivity
  have hf' : C / k < ε/2 := (div_lt_iff₀ hk').mpr (by linarith [(div_lt_iff₀ hε).mp hk])
  let r := 2*k+1
  let a := fun i : ℕ => if i ≤ k+1 then 1 + i*C else 1 + ((r : ℝ)-i)*(C+C/k)
  have ha (i : ℕ) (hi : i ≤ k+1) : a i = 1 + i*C := if_pos hi
  have hb (i : ℕ) (hi : k+1 ≤ i) : a i = 1 + ((r : ℝ)-i)*(C+C/k) := by
    rcases hi.eq_or_lt with he|hlt
    · subst i
      rw [ha _ le_rfl]
      unfold r
      push_cast
      field_simp
      ring
    · exact if_neg (by omega)
  have hd (i : ℕ) (_hi : i < r) : C ≤ |a i - a (i+1)| ∧ |a i - a (i+1)| < C + ε/2 := by
    by_cases hi' : i ≤ k
    · rw [ha _ (by omega), ha _ (by omega), Nat.cast_add (R := ℝ) i 1, Nat.cast_one,
        show 1 + (i : ℝ)*C - (1 + (i + 1 : ℝ)*C) = -C by ring, abs_neg, abs_of_pos hC]
      constructor <;> linarith
    · rw [hb _ (by omega), hb _ (by omega), Nat.cast_add (R := ℝ) i 1, Nat.cast_one,
        show 1 + ((r : ℝ)-i)*(C+C/k) - (1 + (r-(i+1 : ℝ))*(C+C/k)) = C+C/k by ring,
        abs_of_pos (by positivity)]
      constructor <;> linarith
  let w := min C ε / 4
  have hw : 0 < w := by unfold w; positivity
  refine ⟨⟨r, odd_two_mul_add_one k, a, w, 1 + (k+1 : ℝ)*C + w, hw, ?_, ?_, ?_⟩⟩
  · rw [hb _ (by unfold r; omega), ha _ (by omega)]
    simp
  · intro i hi
    by_cases hi' : i ≤ k+1
    · rw [ha i hi']
      have hie : (i : ℝ) ≤ k+1 := by exact_mod_cast hi'
      exact ⟨by positivity, by gcongr⟩
    · have hr : (i : ℝ) ≤ r := by exact_mod_cast hi
      have hm : (k : ℝ)+1 ≤ i := by exact_mod_cast (show k+1 ≤ i by omega)
      have hu := mul_le_mul_of_nonneg_right (sub_le_sub_left hm (r : ℝ)) (show 0 ≤ C+C/k by positivity)
      rw [hb i (by omega)]
      refine ⟨by positivity, ?_⟩
      rw [show ((r : ℝ)-(k+1))*(C+C/k) = (k+1 : ℝ)*C by
        unfold r; push_cast; field_simp; ring] at hu
      linarith
  · intro i hi x hx y hy
    have he : abs (|x-y| - |a i - a (i+1)|) ≤ w := by
      refine (abs_abs_sub_abs_le_abs_sub _ _).trans (abs_le.mpr ?_)
      constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    have hw₁ : w ≤ C/4 := by unfold w; gcongr; exact min_le_left _ _
    have hw₂ : w ≤ ε/4 := by unfold w; gcongr; exact min_le_right _ _
    obtain ⟨h₁, h₂⟩ := abs_le.mp he
    obtain ⟨hl, hu⟩ := hd i hi
    refine ⟨sub_ne_zero.mp (abs_pos.mp (by linarith)), abs_lt.mpr ?_⟩
    constructor <;> linarith

namespace Locations

variable {C ε : ℝ} (G : Locations C ε)

/-- Select all available integer shifts in the given scaled interval. -/
noncomputable def block (V : Finset ℕ) (X : ℝ) (i : ℕ) :=
  V.filter fun h : ℕ => (h : ℝ) / log X ∈ Set.Icc (G.left i) (G.left i + G.width)

lemma block_cycle (V : Finset ℕ) (X : ℝ) : G.block V X G.r = G.block V X 0 := by
  unfold block
  rw [G.cyclic]

lemma block_band {V : Finset ℕ} {X : ℝ} (hX : 1 < X) :
    ∀ i < G.r, ∀ a ∈ G.block V X i, ∀ b ∈ G.block V X (i+1),
      a ≠ b ∧ |(Nat.dist a b : ℝ) / log X - C| < ε := by
  intro i hi a ha b hb
  have he := G.edges i hi _ (mem_filter.mp ha).2 _ (mem_filter.mp hb).2
  refine ⟨fun h => he.1 (by rw [h]), ?_⟩
  have hdist : (Nat.dist a b : ℝ) = |(a : ℝ) - b| := by
    rcases le_total a b with h|h
    · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
    · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le h, Nat.cast_sub h,
        abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  rw [hdist, ← abs_of_pos (log_pos hX), ← abs_div, sub_div]
  exact he.2

open Sift

/-- Apply the progression sieve using statistics taken in fixed real intervals. -/
theorem atScale {X : ℝ} {w R L u M W T : ℕ} {V : Finset ℕ}
    {d η D δ : ℝ} {B : ℕ → ℕ → ℕ → ℝ}
    (hw : 6 ≤ w) (hr : w ≤ R) (hu : R < u) (hM : R^48 ≤ M) (hw' : 0 < W)
    (hW : ∀ p ∈ band w R, Nat.Coprime p W) (hl : L ≤ w^2)
    (hX₀ : 1 < X) (hX : X ≤ u) (hY : ((u + W*M + L : ℕ) : ℝ) ≤ 3 * X)
    (hv : V ⊆ Icc 0 L) (hlive : ∀ m < M, ∀ c ≤ L, (u + W*m + c).Prime → c ∈ V)
    (hthin : V.card * (2048 * scaleFactor w R ^ 3) ≤ d ^ 2 * δ)
    (hn : ∀ i ≤ G.r, (G.block V X i).Nonempty) (hd : 0 < d)
    (hsmall : (2 * (G.r : ℝ)^2 + 3) * δ < 1) (herr : 4 * η + D / T ≤ δ)
    (hstats : (progression u W M).TierBounds G.r T
      (fun i n => blockCount (G.block V X i) n / ((G.block V X i).card * d)) B η D) :
    AtScale C ε X :=
  atScale_on_progression hw hr hu hM hw' hW hl hX hY hv hlive hthin G.odd
    (fun _ _ => filter_subset _ _) hn (G.block_band hX₀) hd hsmall herr hstats

end Locations
end Erdos5
