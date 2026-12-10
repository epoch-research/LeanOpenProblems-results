import Submission.WireRectDefs

/-! # Three-edge paths in a finite rectangle

Count unrestricted walks through each oriented central edge. Their rectangular
Sidorenko bound has constant one. We prove it by AM–GM on one edge and summing
inverse endpoint degrees (isolated vertices never appear). The backtrack
correction is exact, before applying any maximum degree bound. All budgets use
only the two shore sizes, without a finiteness assumption on the host type.
-/

namespace Erdos713.WireRect

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Sum an arbitrary left-endpoint weight over the oriented flags. -/
theorem sum_flags_left (P Q : Finset V) (w : V → ℝ) :
    ∑ b ∈ e G P Q, w b.1 = ∑ x ∈ P, ((nb G Q x).card : ℝ) * w x := by
  rw [e, SimpleGraph.interedges_def, sum_filter, sum_product]
  refine sum_congr rfl fun x _ ↦ ?_
  change (∑ y ∈ Q, if G.Adj x y then w x else 0) = _
  rw [← sum_filter]
  simp [nb]

/-- Sum an arbitrary right-endpoint weight over the oriented flags. -/
theorem sum_flags_right (P Q : Finset V) (w : V → ℝ) :
    ∑ b ∈ e G P Q, w b.2 = ∑ y ∈ Q, ((nb G P y).card : ℝ) * w y := by
  rw [e, SimpleGraph.interedges_def, sum_filter, sum_product_right]
  refine sum_congr rfl fun y _ ↦ ?_
  calc
    (∑ x ∈ P, if G.Adj x y then w y else 0) = ∑ _ ∈ nb G P y, w y := by
      rw [nb, sum_filter]
      exact sum_congr rfl fun x _ ↦ by simp only [G.adj_comm x y]
    _ = _ := by simp

private theorem flag_nbs {P Q : Finset V} {b : V × V} (hb : b ∈ e G P Q) :
    b.2 ∈ nb G Q b.1 ∧ b.1 ∈ nb G P b.2 := by
  obtain ⟨hx,hy,hxy⟩ := G.mem_interedges_iff.mp hb
  exact ⟨mem_filter.mpr ⟨hy,hxy⟩,mem_filter.mpr ⟨hx,hxy.symm⟩⟩

/-- Unrestricted alternating three-edge walks, enumerated through the central flag. -/
def walkMass (P Q : Finset V) : ℕ :=
  ∑ b ∈ e G P Q, (nb G Q b.1).card * (nb G P b.2).card

private theorem three_le_sum_of_prod_one {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a*b*c = 1) : 3 ≤ a+b+c := by
  have hh := Real.geom_mean_le_arith_mean3_weighted (w₁ := 1/3) (w₂ := 1/3) (w₃ := 1/3)
    (by norm_num) (by norm_num) (by norm_num) ha hb hc (by norm_num)
  rw [← Real.mul_rpow ha hb, ← Real.mul_rpow (mul_nonneg ha hb) hc, h, Real.one_rpow] at hh
  linarith

/-- Rectangular path Sidorenko, including empty rectangles. If `m` is the edge
count, at least `m³/(|P||Q|)` walks survive before the two backtrack exclusions. -/
theorem walkMass_cubic (P Q : Finset V) :
    ((e G P Q).card : ℝ)^3 ≤ (P.card : ℝ) * Q.card * (walkMass G P Q : ℝ) := by
  let E := e G P Q
  let p : ℝ := P.card
  let q : ℝ := Q.card
  let m : ℝ := E.card
  let d (x : V) : ℝ := (nb G Q x).card
  let f (y : V) : ℝ := (nb G P y).card
  rcases E.eq_empty_or_nonempty with h0 | hE
  · change (E.card : ℝ)^3 ≤ _
    simp only [h0, card_empty, Nat.cast_zero, zero_pow (by decide : 3 ≠ 0)]
    positivity
  obtain ⟨b,hb⟩ := hE
  obtain ⟨hx,hy,_⟩ := G.mem_interedges_iff.mp hb
  have hp : 0 < p := Nat.cast_pos.mpr (card_pos.mpr ⟨b.1,hx⟩)
  have hq : 0 < q := Nat.cast_pos.mpr (card_pos.mpr ⟨b.2,hy⟩)
  have hm : 0 < m := Nat.cast_pos.mpr (card_pos.mpr ⟨b,hb⟩)
  -- This is where isolated vertices are allowed: they cost at most `a`, not exactly `a`.
  have inv_budget (x a : ℝ) (hx : 0 ≤ x) (ha : 0 ≤ a) : x * (a/x) ≤ a := by
    rcases hx.eq_or_lt with rfl | hx
    · simpa using ha
    · exact le_of_eq (by field_simp)
  have hL : ∑ b ∈ E, m/p / d b.1 ≤ m := by
    rw [show (∑ b ∈ E, m/p / d b.1) = ∑ x ∈ P, d x * (m/p / d x) from
      sum_flags_left G P Q (fun x ↦ m/p / d x)]
    calc
      _ ≤ ∑ _ ∈ P, m/p := sum_le_sum fun x _ ↦ inv_budget _ _ (Nat.cast_nonneg _) (by positivity)
      _ = p*(m/p) := by simp [p]
      _ = m := by field_simp
  have hR : ∑ b ∈ E, m/q / f b.2 ≤ m := by
    rw [show (∑ b ∈ E, m/q / f b.2) = ∑ y ∈ Q, f y * (m/q / f y) from
      sum_flags_right G P Q (fun y ↦ m/q / f y)]
    calc
      _ ≤ ∑ _ ∈ Q, m/q := sum_le_sum fun y _ ↦ inv_budget _ _ (Nat.cast_nonneg _) (by positivity)
      _ = q*(m/q) := by simp [q]
      _ = m := by field_simp
  have hw : (walkMass G P Q : ℝ) = ∑ b ∈ E, d b.1 * f b.2 := by simp [walkMass,E,d,f]
  have hthree : 3*m ≤ p*q/m^2 * (walkMass G P Q : ℝ) + m + m := calc
    3*m = ∑ _ ∈ E, (3 : ℝ) := by simp [m,mul_comm]
    _ ≤ ∑ b ∈ E, (p*q/m^2 * (d b.1 * f b.2) + m/p / d b.1 + m/q / f b.2) := by
      refine sum_le_sum fun b hb ↦ ?_
      obtain ⟨hdy,hfx⟩ := flag_nbs G hb
      have hd : 0 < d b.1 := Nat.cast_pos.mpr (card_pos.mpr ⟨_,hdy⟩)
      have hf : 0 < f b.2 := Nat.cast_pos.mpr (card_pos.mpr ⟨_,hfx⟩)
      exact three_le_sum_of_prod_one (by positivity) (by positivity) (by positivity)
        (by field_simp)
    _ ≤ _ := by rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← hw]; linarith only [hL,hR]
  change m^3 ≤ p*q*(walkMass G P Q : ℝ)
  calc
    _ = m^2 * m := by ring
    _ ≤ m^2 * (p*q/m^2 * (walkMass G P Q : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hthree]) (sq_nonneg _)
    _ = _ := by field_simp

variable [DecidableEq V]

/-- Exact nonbacktracking count. For central flag `x--y`, the first endpoint
is any neighbor of `y` except `x`, the last any neighbor of `x` except `y`. -/
theorem card_arms_central (P Q : Finset V) :
    (arms G P Q).card = ∑ b ∈ e G P Q, ((nb G Q b.1).card - 1) * ((nb G P b.2).card - 1) := by
  classical
  have hmap : Set.MapsTo (fun a : (V × V) × (V × V) ↦ a.2) (arms G P Q) (e G P Q) :=
    fun a ha ↦ (mem_product.mp (mem_filter.mp ha).1).2
  rw [card_eq_sum_card_fiberwise hmap]
  refine sum_congr rfl ?_
  rintro ⟨x,y⟩ hxy
  obtain ⟨hyx,hxy'⟩ := flag_nbs G hxy
  have heq : ((arms G P Q).filter fun a ↦ a.2 = (x,y)) =
      (((nb G P y).erase x ×ˢ (nb G Q x).erase y) ×ˢ {(x,y)}) := by
    ext ⟨⟨u,v⟩,z,w⟩
    by_cases h : (z,w) = (x,y)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      obtain ⟨hz,hw,hzw⟩ := G.mk_mem_interedges_iff.mp hxy
      simp [mem_arms, nb, hz, hw, hzw, G.adj_comm w u, and_assoc, and_left_comm, and_comm]
    · simp only [mem_filter, mem_product, mem_singleton, h, and_false]
  rw [heq, card_product, card_product, card_singleton, mul_one, card_erase_of_mem hxy',
    card_erase_of_mem hyx, mul_comm]

/-- Same central-edge formula over the reals, with **ordinary** subtraction. -/
theorem real_card_arms_central (P Q : Finset V) :
    ((arms G P Q).card : ℝ) = ∑ b ∈ e G P Q,
      (((nb G Q b.1).card : ℝ) - 1) * (((nb G P b.2).card : ℝ) - 1) := by
  rw [card_arms_central, Nat.cast_sum]
  refine sum_congr rfl fun b hb ↦ ?_
  obtain ⟨hdy,hfx⟩ := flag_nbs G hb
  rw [Nat.cast_mul, Nat.cast_sub (card_pos.mpr ⟨_,hdy⟩), Nat.cast_sub (card_pos.mpr ⟨_,hfx⟩),
    Nat.cast_one]

/-- Backtracks cost exactly the sum of `d(x)+d(y)-1` over the central edges.
The minus one avoids double-counting walks backtracking at both ends. -/
theorem walkMass_eq_arms_add_backtracks (P Q : Finset V) :
    (walkMass G P Q : ℝ) = (arms G P Q).card + ∑ b ∈ e G P Q,
      (((nb G Q b.1).card : ℝ) + (nb G P b.2).card - 1) := by
  rw [real_card_arms_central, ← sum_add_distrib, walkMass, Nat.cast_sum]
  exact sum_congr rfl fun b _ ↦ by rw [Nat.cast_mul]; ring

/-- Global arm lower bound with backtracking subtraction, in division-free
form valid even if a shore is empty. In particular the correction costs at
most `m*(dp+dq-1)`. -/
theorem arms_cubic_with_backtracks {P Q : Finset V} {dp dq : ℝ}
    (hP : ∀ x ∈ P, ((nb G Q x).card : ℝ) ≤ dp) (hQ : ∀ y ∈ Q, ((nb G P y).card : ℝ) ≤ dq) :
    ((e G P Q).card : ℝ)^3 ≤ (P.card : ℝ)*Q.card *
      ((arms G P Q).card + (e G P Q).card * (dp+dq-1)) := by
  refine (walkMass_cubic G P Q).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [walkMass_eq_arms_add_backtracks]
  refine add_le_add_right ?_ _
  calc
    _ ≤ ∑ _ ∈ e G P Q, (dp+dq-1) := by
      refine sum_le_sum fun b hb ↦ ?_
      obtain ⟨hx,hy,_⟩ := G.mem_interedges_iff.mp hb
      linarith only [hP b.1 hx,hQ b.2 hy]
    _ = _ := by simp; ring

/-- Quotient/subtraction form of the same bound; no nonemptiness side conditions. -/
theorem arms_lower_sub {P Q : Finset V} {dp dq : ℝ}
    (hP : ∀ x ∈ P, ((nb G Q x).card : ℝ) ≤ dp) (hQ : ∀ y ∈ Q, ((nb G P y).card : ℝ) ≤ dq) :
    ((e G P Q).card : ℝ)^3 / ((P.card : ℝ)*Q.card) - (e G P Q).card * (dp+dq-1) ≤
      (arms G P Q).card := by
  rcases (e G P Q).eq_empty_or_nonempty with h0 | ⟨b,hb⟩
  · simp [h0]
  obtain ⟨hx,hy,_⟩ := G.mem_interedges_iff.mp hb
  have hp : 0 < (P.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨_,hx⟩)
  have hq : 0 < (Q.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨_,hy⟩)
  rw [sub_le_iff_le_add, div_le_iff₀ (mul_pos hp hq), mul_comm]
  exact arms_cubic_with_backtracks G hP hQ

/-- A directly positive constant when the mean-square scale dominates the
backtracking cost: `#arms ≥ (1/2) m³/(|P||Q|)` (cross-multiplied). -/
theorem arms_cubic_of_dense {P Q : Finset V} {dp dq : ℝ}
    (hP : ∀ x ∈ P, ((nb G Q x).card : ℝ) ≤ dp) (hQ : ∀ y ∈ Q, ((nb G P y).card : ℝ) ≤ dq)
    (hdense : 2*(P.card : ℝ)*Q.card*(dp+dq-1) ≤ ((e G P Q).card : ℝ)^2) :
    ((e G P Q).card : ℝ)^3 ≤ 2*(P.card : ℝ)*Q.card*(arms G P Q).card := by
  have h := mul_le_mul_of_nonneg_right hdense (Nat.cast_nonneg (α := ℝ) (e G P Q).card)
  linarith only [h, arms_cubic_with_backtracks G hP hQ]

/-- No maximum-degree or density hypothesis at all if each *incident*
vertex has degree at least two. Isolated vertices on either shore are allowed. -/
theorem arms_cubic_of_min_degree {P Q : Finset V}
    (hdeg : ∀ b ∈ e G P Q, 2 ≤ (nb G Q b.1).card ∧ 2 ≤ (nb G P b.2).card) :
    ((e G P Q).card : ℝ)^3 ≤ 4*(P.card : ℝ)*Q.card*(arms G P Q).card := by
  have hw : (walkMass G P Q : ℝ) ≤ 4*(arms G P Q).card := by
    rw [walkMass, Nat.cast_sum, real_card_arms_central, mul_sum]
    refine sum_le_sum fun b hb ↦ ?_
    obtain ⟨hd,hf⟩ := hdeg b hb
    have hx : (2 : ℝ) ≤ (nb G Q b.1).card := by exact_mod_cast hd
    have hy : (2 : ℝ) ≤ (nb G P b.2).card := by exact_mod_cast hf
    rw [Nat.cast_mul]
    calc
      _ ≤ (2*(((nb G Q b.1).card : ℝ)-1)) * (2*(((nb G P b.2).card : ℝ)-1)) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
      _ = _ := by ring
  have h := (walkMass_cubic G P Q).trans (mul_le_mul_of_nonneg_left hw (by positivity))
  linarith only [h]

end Erdos713.WireRect
