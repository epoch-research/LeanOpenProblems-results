import Mathlib
import Submission.HarmonicBounds

/-! Explicit gcd-parametrization and energy bound for a multiplication table. -/
namespace Erdos773Energy

open Finset

/-- A positive product equality can be encoded by four positive parameters. -/
theorem factor_product_eq {u x v y : ℕ} (hu : 0 < u) (hx : 0 < x)
    (hv : 0 < v) (_hy : 0 < y) (heq : u * v = x * y) :
    ∃ r s g h : ℕ, 0 < r ∧ 0 < s ∧ 0 < g ∧ 0 < h ∧
      u = r * g ∧ x = s * g ∧ v = s * h ∧ y = r * h := by
  obtain ⟨g, r, s, hg, hrs, hur, hxs⟩ :=
    Nat.exists_coprime' (Nat.gcd_pos_of_pos_left x hu)
  have hr : 0 < r := by
    rw [hur] at hu
    exact Nat.pos_of_mul_pos_right hu
  have hs : 0 < s := by
    rw [hxs] at hx
    exact Nat.pos_of_mul_pos_right hx
  have hrvsy : r * v = s * y := by
    apply Nat.eq_of_mul_eq_mul_right hg
    calc
      (r * v) * g = (r * g) * v := by ac_rfl
      _ = (s * g) * y := by simpa [hur, hxs] using heq
      _ = (s * y) * g := by ac_rfl
  have hsv : s ∣ v := hrs.symm.dvd_of_dvd_mul_left (by
    rw [hrvsy]
    exact dvd_mul_right s y)
  obtain ⟨h, hvh⟩ := hsv
  have hh : 0 < h := by
    rw [hvh] at hv
    exact Nat.pos_of_mul_pos_left hv
  have hyh : y = r * h := by
    apply Nat.eq_of_mul_eq_mul_left hs
    calc
      s * y = r * v := hrvsy.symm
      _ = r * (s * h) := by rw [hvh]
      _ = s * (r * h) := by ac_rfl
  exact ⟨r, s, g, h, hr, hs, hg, hh, hur, hxs, hvh, hyh⟩

/-- Table of all positive product equalities, with factors in `[1,A]` and `[1,B]`. -/
def table (A B : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (((Icc 1 A).product (Icc 1 A)).product
    ((Icc 1 B).product (Icc 1 B))).filter
      fun z => z.1.1 * z.2.1 = z.1.2 * z.2.2

/-- Ordered parameter pairs `(r,s)` on the boundary of `[1,j]²`. -/
def border (j : ℕ) : Finset (ℕ × ℕ) :=
  (({j} : Finset ℕ).product (Icc 1 j)) ∪ ((Icc 1 j).product ({j} : Finset ℕ))

/-- All parameters for a given value of `j = max r s`. -/
def box (A B j : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (border j).product ((Icc 1 (A / j)).product (Icc 1 (B / j)))

def boxes (A B : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (Icc 1 A).biUnion (box A B)

def decode (p : (ℕ × ℕ) × (ℕ × ℕ)) : (ℕ × ℕ) × (ℕ × ℕ) :=
  ((p.1.1 * p.2.1, p.1.2 * p.2.1), (p.1.2 * p.2.2, p.1.1 * p.2.2))

/-- Every table solution is decoded from the union of parameter boxes. -/
theorem table_subset_image_boxes (A B : ℕ) : table A B ⊆ (boxes A B).image decode := by
  intro z hz
  rcases z with ⟨⟨u,x⟩,⟨v,y⟩⟩
  unfold table at hz
  obtain ⟨hmem, heq⟩ := mem_filter.mp hz
  obtain ⟨hUX, hVY⟩ := mem_product.mp hmem
  obtain ⟨hu', hx'⟩ := mem_product.mp hUX
  obtain ⟨hv', hy'⟩ := mem_product.mp hVY
  obtain ⟨hu, huA⟩ := mem_Icc.mp hu'
  obtain ⟨hx, hxA⟩ := mem_Icc.mp hx'
  obtain ⟨hv, hvB⟩ := mem_Icc.mp hv'
  obtain ⟨hy, hyB⟩ := mem_Icc.mp hy'
  dsimp only [Prod.fst, Prod.snd] at hu huA hx hxA hv hvB hy hyB heq
  obtain ⟨r, s, g, h, hr, hs, hg, hh, hur, hxs, hvh, hyh⟩ :=
    factor_product_eq (by omega : 0 < u) (by omega : 0 < x)
      (by omega : 0 < v) (by omega : 0 < y) heq
  let j := max r s
  have hj : 0 < j := lt_of_lt_of_le hr (le_max_left _ _)
  have hgj : g * j ≤ A := by
    dsimp [j]
    rw [mul_max]
    apply max_le
    · simpa [Nat.mul_comm, hur] using huA
    · simpa [Nat.mul_comm, hxs] using hxA
  have hhj : h * j ≤ B := by
    dsimp [j]
    rw [mul_max]
    apply max_le
    · simpa [Nat.mul_comm, hyh] using hyB
    · simpa [Nat.mul_comm, hvh] using hvB
  have hjA : j ≤ A := (Nat.le_mul_of_pos_left j hg).trans hgj
  have hgA : g ≤ A / j := (Nat.le_div_iff_mul_le hj).2 hgj
  have hhB : h ≤ B / j := (Nat.le_div_iff_mul_le hj).2 hhj
  have hrsborder : (r,s) ∈ border j := by
    unfold border
    apply mem_union.mpr
    rcases le_total s r with hsr | hrs
    · left
      apply mem_product.mpr
      exact ⟨by simp [j, max_eq_left hsr], mem_Icc.mpr ⟨by omega, by dsimp [j]; exact le_max_right _ _⟩⟩
    · right
      apply mem_product.mpr
      exact ⟨mem_Icc.mpr ⟨by omega, by dsimp [j]; exact le_max_left _ _⟩, by simp [j, max_eq_right hrs]⟩
  have hbox : ((r,s),(g,h)) ∈ boxes A B := by
    unfold boxes
    apply mem_biUnion.mpr
    refine ⟨j, mem_Icc.mpr ⟨by omega, hjA⟩, ?_⟩
    unfold box
    apply mem_product.mpr
    refine ⟨hrsborder, ?_⟩
    apply mem_product.mpr
    exact ⟨mem_Icc.mpr ⟨Nat.succ_le_of_lt hg, hgA⟩,
      mem_Icc.mpr ⟨Nat.succ_le_of_lt hh, hhB⟩⟩
  apply mem_image.mpr
  refine ⟨((r,s),(g,h)), hbox, ?_⟩
  simp only [decode]
  rw [hur, hxs, hvh, hyh]

/-- There are at most `2j` choices of a positive ordered pair with maximum `j`. -/
theorem border_card_le (j : ℕ) : (border j).card ≤ 2 * j := by
  unfold border
  calc
    _ ≤ (({j} : Finset ℕ).product (Icc 1 j)).card +
          ((Icc 1 j).product ({j} : Finset ℕ)).card := card_union_le _ _
    _ = 2 * j := by simp [Nat.card_Icc, Nat.two_mul]

/-- Bounding the parameter box by independent choices. -/
theorem box_card_le (A B j : ℕ) :
    (box A B j).card ≤ 2 * j * (A / j) * (B / j) := by
  have hbox : (box A B j).card = (border j).card *
      ((Icc 1 (A / j)).product (Icc 1 (B / j))).card :=
    card_product (border j) ((Icc 1 (A / j)).product (Icc 1 (B / j)))
  have hpr : ((Icc 1 (A / j)).product (Icc 1 (B / j))).card =
      (A / j) * (B / j) := by
    rw [Finset.product_eq_sprod, card_product]
    simp only [Nat.card_Icc, Nat.add_sub_cancel]
  calc
    (box A B j).card = (border j).card * ((A / j) * (B / j)) := by rw [hbox, hpr]
    _ ≤ (2 * j) * ((A / j) * (B / j)) := Nat.mul_le_mul_right _ (border_card_le j)
    _ = 2 * j * (A / j) * (B / j) := by ring

/-- Exact finite combinatorial reduction to a sum of parameter boxes. -/
theorem table_card_le_boxes (A B : ℕ) :
    (table A B).card ≤ ∑ j ∈ Icc 1 A, (box A B j).card := by
  calc
    (table A B).card ≤ ((boxes A B).image decode).card :=
      card_le_card (table_subset_image_boxes A B)
    _ ≤ (boxes A B).card := card_image_le
    _ ≤ ∑ j ∈ Icc 1 A, (box A B j).card := card_biUnion_le

/-- A single box costs at most `2AB/j`, with no asymptotic constants hidden. -/
theorem box_card_le_real (A B j : ℕ) (hj : 0 < j) :
    ((box A B j).card : ℝ) ≤ 2 * (A : ℝ) * B * (j : ℝ)⁻¹ := by
  have hcast : ((box A B j).card : ℝ) ≤
      ((2 * j * (A / j) * (B / j) : ℕ) : ℝ) := by
    exact_mod_cast box_card_le A B j
  have hA : ((A / j : ℕ) : ℝ) ≤ (A : ℝ) / j := Nat.cast_div_le
  have hB : ((B / j : ℕ) : ℝ) ≤ (B : ℝ) / j := Nat.cast_div_le
  have hj' : (j : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hj)
  calc
    ((box A B j).card : ℝ) ≤
        (2 * (j : ℝ)) * ((A / j : ℕ) : ℝ) * ((B / j : ℕ) : ℝ) := by
          simpa only [Nat.cast_mul, Nat.cast_ofNat] using hcast
    _ ≤ (2 * (j : ℝ)) * ((A : ℝ) / j) * ((B : ℝ) / j) := by gcongr
    _ = 2 * (A : ℝ) * B * (j : ℝ)⁻¹ := by field_simp

/-- Multiplication energy of two initial intervals is at most `2AB H_A`. -/
theorem table_card_le_harmonic (A B : ℕ) :
    ((table A B).card : ℝ) ≤ 2 * (A : ℝ) * B * (harmonic A : ℝ) := by
  have hcast : ((table A B).card : ℝ) ≤
      ((∑ j ∈ Icc 1 A, (box A B j).card : ℕ) : ℝ) := by
    exact_mod_cast table_card_le_boxes A B
  calc
    ((table A B).card : ℝ) ≤ ∑ j ∈ Icc 1 A, ((box A B j).card : ℝ) := by
      simpa only [Nat.cast_sum] using hcast
    _ ≤ ∑ j ∈ Icc 1 A, 2 * (A : ℝ) * B * (j : ℝ)⁻¹ := by
      apply sum_le_sum
      intro j hj
      have hj' : 0 < j := by have := (mem_Icc.mp hj).1; omega
      exact box_card_le_real A B j hj'
    _ = 2 * (A : ℝ) * B * (harmonic A : ℝ) := by
      rw [harmonic_eq_sum_Icc]
      simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, mul_sum]

/-- The same estimate in Mathlib's standard multiplicative-energy notation. -/
theorem mulEnergy_interval_le_harmonic (A B : ℕ) :
    (Finset.mulEnergy (Icc 1 A) (Icc 1 B) : ℝ) ≤
      2 * (A : ℝ) * B * (harmonic A : ℝ) := by
  exact table_card_le_harmonic A B

/-- Concrete exact upper bound using bit length rather than harmonic numbers. -/
theorem table_square_card_bound (N : ℕ) (hN : 0 < N) :
    (table N (2 * N)).card ≤ 4 * N ^ 2 * (1 + Nat.log 2 N) := by
  have ht := table_card_le_harmonic N (2 * N)
  have hH := Erdos773Harmonic.harmonic_le_bitlength N hN
  have hr : ((table N (2 * N)).card : ℝ) ≤
      (4 : ℝ) * (N : ℝ) ^ 2 * ((1 + Nat.log 2 N : ℕ) : ℝ) := by
    calc
      _ ≤ 2 * (N : ℝ) * ((2 * N : ℕ) : ℝ) * (harmonic N : ℝ) := ht
      _ ≤ 2 * (N : ℝ) * ((2 * N : ℕ) : ℝ) * ((1 + Nat.log 2 N : ℕ) : ℝ) := by gcongr
      _ = (4 : ℝ) * (N : ℝ) ^ 2 * ((1 + Nat.log 2 N : ℕ) : ℝ) := by push_cast; ring
  exact_mod_cast hr

end Erdos773Energy
