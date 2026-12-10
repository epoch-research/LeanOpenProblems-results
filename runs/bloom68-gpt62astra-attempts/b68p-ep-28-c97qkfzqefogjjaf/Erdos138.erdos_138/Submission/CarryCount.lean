import Submission.Core

/-!
# Counting quotient-hash words

A single carry word `E i = ⌊x + i*y⌋₊` is determined by the two integer moments
`∑ i, E i` and `∑ i, i * E i`. Indeed, compare two such words. At every index
the entry difference times the difference of the two underlying affine functions
is nonnegative; equal moments imply that the sum of these products vanishes.
This counts the words without having to perturb a slope on a floor boundary.
-/

namespace E138

open Finset

private noncomputable def floorWord (k : ℕ) (x y : ℝ) (i : Fin k) : ℕ :=
  ⌊x + (i.val : ℝ) * y⌋₊

private theorem floor_prod_nonneg (u v : ℝ) :
    0 ≤ ((⌊u⌋₊ : ℝ) - ⌊v⌋₊) * (u - v) := by
  rcases le_total u v with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr (Nat.cast_le.mpr (Nat.floor_mono h))) (sub_nonpos.mpr h)
  · exact mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (Nat.floor_mono h))) (sub_nonneg.mpr h)

private theorem floorWord_ext {k : ℕ} {x y x' y' : ℝ}
    (hs : ∑ i, floorWord k x y i = ∑ i, floorWord k x' y' i)
    (hm : ∑ i : Fin k, i.val * floorWord k x y i = ∑ i : Fin k, i.val * floorWord k x' y' i) :
    floorWord k x y = floorWord k x' y' := by
  let δ (i : Fin k) : ℝ := (floorWord k x y i : ℝ) - floorWord k x' y' i
  let u (i : Fin k) : ℝ := x + (i.val : ℝ) * y
  let v (i : Fin k) : ℝ := x' + (i.val : ℝ) * y'
  have h₀ : ∑ i, δ i = 0 := by
    simp only [δ, sum_sub_distrib, sub_eq_zero]
    exact_mod_cast hs
  have h₁ : ∑ i : Fin k, (i.val : ℝ) * δ i = 0 := by
    simp only [δ, mul_sub, sum_sub_distrib, sub_eq_zero]
    exact_mod_cast hm
  have hn (i : Fin k) : 0 ≤ δ i * (u i - v i) := floor_prod_nonneg _ _
  have hz : ∑ i, δ i * (u i - v i) = 0 := calc
    _ = (x - x') * (∑ i, δ i) + (y - y') * ∑ i : Fin k, (i.val : ℝ) * δ i := by
      simp only [mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      dsimp only [u, v]
      ring
    _ = 0 := by simp [h₀, h₁]
  funext i
  rcases mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun j _ => hn j)).mp hz i (mem_univ i)) with
    h | h
  · exact_mod_cast (sub_eq_zero.mp h : (floorWord k x y i : ℝ) = floorWord k x' y' i)
  · exact congrArg Nat.floor (sub_eq_zero.mp h)

private abbrev CarryCode (k : ℕ) := Fin ((k + 2) ^ 2) × Fin ((k + 2) ^ 3)

private theorem floorWord_le {k : ℕ} {x y : ℝ} (hx : x ≤ 1) (hy : y ≤ 1) (i : Fin k) :
    floorWord k x y i ≤ k := calc
  _ ≤ ⌊(k : ℝ)⌋₊ := by
    apply Nat.floor_mono
    have hm : (i.val : ℝ) * y ≤ i.val := by
      simpa using mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg (α := ℝ) i.val)
    have hi : (i.val : ℝ) + 1 ≤ k := by exact_mod_cast i.isLt
    linarith
  _ = k := Nat.floor_natCast k

private noncomputable def floorCode (k : ℕ) (x y : ℝ) (hx : x ≤ 1) (hy : y ≤ 1) :
    CarryCode k :=
  (⟨∑ i, floorWord k x y i, by
      calc
        _ ≤ ∑ _i : Fin k, k := sum_le_sum fun i _ => floorWord_le hx hy i
        _ < _ := by simp; nlinarith⟩,
   ⟨∑ i : Fin k, i.val * floorWord k x y i, by
      calc
        _ ≤ ∑ _i : Fin k, k * k := sum_le_sum fun i _ =>
          Nat.mul_le_mul i.isLt.le (floorWord_le hx hy i)
        _ < _ := by simp; nlinarith⟩)

private theorem eq_of_floorCode_eq {k : ℕ} {x y x' y' : ℝ}
    {hx : x ≤ 1} {hy : y ≤ 1} {hx' : x' ≤ 1} {hy' : y' ≤ 1}
    (h : floorCode k x y hx hy = floorCode k x' y' hx' hy') :
    floorWord k x y = floorWord k x' y' :=
  floorWord_ext (congrArg (fun c : CarryCode k => c.1.val) h)
    (congrArg (fun c : CarryCode k => c.2.val) h)

private theorem card_image_le_of_code {σ κ ω : Type*} [Fintype σ] [Fintype κ]
    [DecidableEq ω] [Nonempty ω] (w : σ → ω) (c : σ → κ) (h : w.FactorsThrough c) :
    (univ.image w).card ≤ Fintype.card κ := by
  classical
  obtain ⟨e, rfl⟩ := (Function.factorsThrough_iff w).mp h
  rw [← image_image]
  exact card_image_le.trans (card_le_univ _)

private theorem card_carryCode (k : ℕ) : Fintype.card (CarryCode k) = (k + 2) ^ 5 := by
  simp only [CarryCode, Fintype.card_prod, Fintype.card_fin, ← pow_add]

/-- Uniform single-scale bound, including slopes at discontinuities of the floor. -/
theorem card_floor_words {σ : Type*} [Fintype σ] (k : ℕ) (x y : σ → ℝ)
    (hx : ∀ s, x s ∈ Set.Ico 0 1) (hy : ∀ s, y s ∈ Set.Ico 0 1) :
    (univ.image (fun s (i : Fin k) => ⌊x s + (i.val : ℝ) * y s⌋₊)).card ≤ (k + 2) ^ 5 := by
  rw [← card_carryCode]
  apply card_image_le_of_code (fun s => floorWord k (x s) (y s))
    (fun s => floorCode k (x s) (y s) (hx s).2.le (hy s).2.le)
  intro s t h
  exact eq_of_floorCode_eq h

private noncomputable def remRatio (m q : ℕ) : ℝ := ((m % q : ℕ) : ℝ) / q

private theorem remRatio_lt (m : ℕ) {q : ℕ} (hq : 0 < q) : remRatio m q < 1 := by
  apply (div_lt_one (Nat.cast_pos.mpr hq : (0 : ℝ) < q)).mpr
  exact_mod_cast Nat.mod_lt m hq

/-- Division at one scale: the unreduced affine part plus one bounded carry word. -/
private theorem quotient_split {k q : ℕ} (hq : 0 < q) (a d : ℕ) (i : Fin k) :
    (a + i.val * d) / q = a / q + i.val * (d / q) +
      floorWord k (remRatio a q) (remRatio d q) i := by
  have hE : floorWord k (remRatio a q) (remRatio d q) i =
      (a % q + i.val * (d % q)) / q := by
    rw [← Nat.floor_div_eq_div (K := ℝ)]
    unfold floorWord remRatio
    congr 1
    push_cast
    ring
  have h : a + i.val * d = (a % q + i.val * (d % q)) + q * (a / q + i.val * (d / q)) := calc
    _ = (a % q + q * (a / q)) + i.val * (d % q + q * (d / q)) := by rw [Nat.mod_add_div, Nat.mod_add_div]
    _ = _ := by ring
  rw [hE, h, Nat.add_mul_div_left _ _ hq]
  exact add_comm _ _

private theorem label_split {k r T b : ℕ} (hT : 0 < T) (a d : ℕ) (i : Fin k) :
    label r T b (a + i.val * d) = (label r T b a + i.val * label r T b d +
      ∑ j : Fin r, b ^ j.val * floorWord k (remRatio a (T ^ j.val)) (remRatio d (T ^ j.val)) i) %
        b ^ r := by
  let L (n : ℕ) := ∑ j : Fin r, b ^ j.val * (n / T ^ j.val)
  have hL (n : ℕ) : label r T b n = L n % b ^ r := by
    unfold label L
    rw [Fin.sum_univ_eq_sum_range (fun j => b ^ j * (n / T ^ j)) r]
  let E := ∑ j : Fin r, b ^ j.val * floorWord k (remRatio a (T ^ j.val)) (remRatio d (T ^ j.val)) i
  have hs : L (a + i.val * d) = L a + i.val * L d + E := by
    dsimp only [L, E]
    simp only [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rw [quotient_split (pow_pos hT _) a d i]
    ring
  simp only [hL, hs]
  exact (((Nat.mod_modEq (L a) (b ^ r)).symm.add
    ((Nat.mod_modEq (L d) (b ^ r)).symm.mul_left i.val)).add (Nat.ModEq.refl E))

/-- The number of label words is uniform in the scales and progression data.
No bound on the endpoints of the progressions is needed. -/
theorem card_label_words {σ : Type*} [Fintype σ] (a d : σ → ℕ) (k r T b : ℕ)
    (hT : 0 < T) (hb : 0 < b) :
    (univ.image (fun s (i : Fin k) => label r T b (a s + i.val * d s))).card ≤
      (b ^ r) ^ 2 * ((k + 2) ^ 20) ^ r := by
  let A (m : ℕ) : Fin (b ^ r) := ⟨label r T b m, Nat.mod_lt _ (pow_pos hb r)⟩
  let C (s : σ) (j : Fin r) := floorCode k (remRatio (a s) (T ^ j.val)) (remRatio (d s) (T ^ j.val))
    (remRatio_lt _ (pow_pos hT _)).le (remRatio_lt _ (pow_pos hT _)).le
  let K := (Fin (b ^ r) × Fin (b ^ r)) × (Fin r → CarryCode k)
  let code (s : σ) : K := ((A (a s), A (d s)), C s)
  let Y (s : σ) (i : Fin k) := label r T b (a s + i.val * d s)
  have hf : Y.FactorsThrough code := by
    intro s t h
    have ha : label r T b (a s) = label r T b (a t) := congrArg (fun c : K => c.1.1.val) h
    have hd : label r T b (d s) = label r T b (d t) := congrArg (fun c : K => c.1.2.val) h
    have hE (j : Fin r) : floorWord k (remRatio (a s) (T ^ j.val)) (remRatio (d s) (T ^ j.val)) =
        floorWord k (remRatio (a t) (T ^ j.val)) (remRatio (d t) (T ^ j.val)) := by
      have hc : C s j = C t j := congrArg (fun c : K => c.2 j) h
      dsimp only [C] at hc
      exact eq_of_floorCode_eq hc
    funext i
    dsimp only [Y]
    rw [label_split hT (a s) (d s) i, label_split hT (a t) (d t) i, ha, hd]
    simp only [hE]
  calc
    _ ≤ Fintype.card K := card_image_le_of_code Y code hf
    _ = (b ^ r) ^ 2 * ((k + 2) ^ 5) ^ r := by
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, card_carryCode]
      simp [pow_two]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.pow_le_pow_right (by omega : 0 < k + 2) (by decide : 5 ≤ 20)) r)

end E138
