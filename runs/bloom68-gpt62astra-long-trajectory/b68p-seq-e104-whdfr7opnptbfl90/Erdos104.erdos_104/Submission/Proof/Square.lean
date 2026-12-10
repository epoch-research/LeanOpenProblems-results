import Submission.Proof.Basic
import Submission.Proof.Arcs

/-! # Localization and sweep coincidences for rich unit-circle centers

The marks are an arbitrary finite set `H`: each mark has at least three distinct
pins in `P` at distance one. We do not need *all* rich centers or an extremizer.

The floor grid gives a partition into half-open unit squares. Each pin's circle
hits at most nine cells; within each cell the center-to-circle map lets us apply
the pair bound to just the pins whose circles hit that cell.

For the sweep, we count coincidences of *labels* with each mark, including flat
extensions of the caps and even repeated dummy heights. See `sum_sweep_ties_le`.
-/

open scoped EuclideanGeometry
open EuclideanGeometry Finset

namespace Audit104.Square
noncomputable section
open scoped Classical

/-- The unit circle with the given center. -/
def unitSphere (h : ℝ²) : Sphere ℝ² := ⟨h, 1⟩

/-- The distinct input pins incident to the mark `h`. -/
abbrev pins (P : Finset ℝ²) (h : ℝ²) := pts P (unitSphere h)

@[simp] theorem mem_pins {P : Finset ℝ²} {h p : ℝ²} :
    p ∈ pins P h ↔ p ∈ P ∧ dist h p = 1 := by
  rw [mem_pts, mem_sphere']
  rfl

theorem pins_eq_filter (P : Finset ℝ²) (h : ℝ²) :
    pins P h = P.filter (fun p ↦ dist h p = 1) := by ext p; simp

/-- Every mark in `H` has at least three distinct incident input pins. -/
def RichCenters (P H : Finset ℝ²) : Prop := ∀ h ∈ H, 3 ≤ (pins P h).card

/-- Count any subset of rich centers by the corresponding distinct rich unit circles. -/
theorem RichCenters.card_le_unitCircleCount {P H : Finset ℝ²} (hr : RichCenters P H) :
    H.card ≤ Audit104.Counting.unitCircleCount P := by
  have inj : Function.Injective unitSphere := fun _ _ e ↦ congrArg Sphere.center e
  have h := Set.ncard_le_ncard_of_injOn (s := (H : Set ℝ²)) (t := rich P 3) unitSphere
    (fun z hz ↦ ⟨rfl, (hr z hz).trans_eq (pts_card P (unitSphere z))⟩) inj.injOn
    (rich_finite P 3 le_rfl)
  change H.card ≤ (rich P 3).ncard
  simpa only [Set.ncard_coe_finset] using h

/-- Integer lower-left corner of the half-open unit square assigned to `h`. -/
def cellOf (h : ℝ²) : ℤ × ℤ := (⌊h 0⌋, ⌊h 1⌋)

theorem cellOf_eq_iff {h : ℝ²} {B : ℤ × ℤ} : cellOf h = B ↔
    h 0 ∈ Set.Ico (B.1 : ℝ) ((B.1 : ℝ) + 1) ∧
    h 1 ∈ Set.Ico (B.2 : ℝ) ((B.2 : ℝ) + 1) := by
  simp only [cellOf, Prod.ext_iff, Int.floor_eq_iff, Set.mem_Ico]

/-- Exactly the marks assigned to the cell `B`. -/
def marksIn (H : Finset ℝ²) (B : ℤ × ℤ) : Finset ℝ² := H.filter (cellOf · = B)

@[simp] theorem mem_marksIn {H : Finset ℝ²} {B : ℤ × ℤ} {h : ℝ²} :
    h ∈ marksIn H B ↔ h ∈ H ∧ cellOf h = B := mem_filter

theorem sum_card_marksIn (H : Finset ℝ²) :
    ∑ B ∈ H.image cellOf, (marksIn H B).card = H.card := (card_eq_sum_card_image cellOf H).symm

/-- The circle of `p` meets the half-open cell, not necessarily at a mark of `H`. -/
def Hits (p : ℝ²) (B : ℤ × ℤ) : Prop := ∃ z : ℝ², cellOf z = B ∧ dist z p = 1

/-- Pins counted by the local budget `k_B`. -/
def cellPins (P : Finset ℝ²) (B : ℤ × ℤ) : Finset ℝ² := P.filter (fun p ↦ Hits p B)

@[simp] theorem mem_cellPins {P : Finset ℝ²} {B : ℤ × ℤ} {p : ℝ²} :
    p ∈ cellPins P B ↔ p ∈ P ∧ Hits p B := mem_filter

private def window (z : ℤ) := Finset.Icc (z - 1) (z + 1)

private theorem card_window (z : ℤ) : (window z).card = 3 := by
  rw [window, Int.card_Icc]; omega

private theorem floor_mem_window {x y : ℝ} (h : |x - y| ≤ 1) : ⌊x⌋ ∈ window ⌊y⌋ := by
  obtain ⟨hl, hu⟩ := abs_le.mp h
  apply Finset.mem_Icc.mpr
  exact ⟨by simpa only [Int.floor_sub_one] using Int.floor_le_floor (by linarith : y - 1 ≤ x),
    by simpa only [Int.floor_add_one] using Int.floor_le_floor (by linarith : x ≤ y + 1)⟩

/-- A unit displacement can change each floor by at most one. Thus even among an
arbitrary finite family of cells the supporting circle hits at most `3 * 3` cells. -/
theorem card_hitCells_le (S : Finset (ℤ × ℤ)) (p : ℝ²) : (S.filter (Hits p)).card ≤ 9 := by
  let T := window ⌊p 0⌋ ×ˢ window ⌊p 1⌋
  have sub : S.filter (Hits p) ⊆ T := by
    intro B hB
    obtain ⟨z, rfl, he⟩ := (mem_filter.mp hB).2
    have hw (i : Fin 2) : ⌊z i⌋ ∈ window ⌊p i⌋ := by
      apply floor_mem_window
      simpa only [Real.dist_eq, he] using PiLp.dist_apply_le z p i
    exact mem_product.mpr ⟨hw 0, hw 1⟩
  calc
    _ ≤ T.card := card_le_card sub
    _ = 9 := by simp only [T, card_product, card_window]

private theorem sum_card_filter_le {α β : Type*} (S : Finset α) (T : Finset β)
    (r : α → β → Prop) (d : ℕ) (hd : ∀ b ∈ T, (S.filter (r · b)).card ≤ d) :
    ∑ a ∈ S, (T.filter (r a)).card ≤ T.card * d := by
  calc
    _ = ∑ b ∈ T, (S.filter (r · b)).card := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r
    _ ≤ _ := T.sum_le_card_nsmul _ _ hd

/-- Global pin budget: `∑ k_B ≤ 9n`, for any finite family of cells. -/
theorem sum_card_cellPins_le (P : Finset ℝ²) (S : Finset (ℤ × ℤ)) :
    ∑ B ∈ S, (cellPins P B).card ≤ 9 * P.card := by
  rw [Nat.mul_comm 9]
  exact sum_card_filter_le S P (fun B p ↦ Hits p B) 9 (fun p _ ↦ card_hitCells_le S p)

/-- Restricting the pins to `cellPins P B` loses no incident pin of a mark in `B`. -/
theorem RichCenters.in_cell {P H : Finset ℝ²} (hr : RichCenters P H) (B : ℤ × ℤ) :
    RichCenters (cellPins P B) (marksIn H B) := by
  intro h hh
  obtain ⟨hH, he⟩ := mem_marksIn.mp hh
  refine (hr h hH).trans (card_le_card ?_)
  intro p hp
  obtain ⟨hP, hd⟩ := mem_pins.mp hp
  exact mem_pins.mpr ⟨mem_cellPins.mpr ⟨hP, h, he, hd⟩, hd⟩

/-- The pair bound on the local pin set gives `m_B ≤ k_B²`. -/
theorem card_marksIn_le {P H : Finset ℝ²} (hr : RichCenters P H) (B : ℤ × ℤ) :
    (marksIn H B).card ≤ (cellPins P B).card ^ 2 :=
  (hr.in_cell B).card_le_unitCircleCount.trans (count_le_sq _)

/-- If there are marks, one *occupied* square contains at least `m² / (81 n²)`
of them (stated without division). Cauchy–Schwarz is applied in `ℕ` with
`m_B² ≤ k_B * (k_B * M)`, where `M` is the largest occupancy. -/
theorem exists_dense_occupied_cell {P H : Finset ℝ²} (hr : RichCenters P H) (hne : H.Nonempty) :
    ∃ B ∈ H.image cellOf, H.card ^ 2 ≤ 81 * P.card ^ 2 * (marksIn H B).card := by
  let S := H.image cellOf
  let m := fun B ↦ (marksIn H B).card
  let k := fun B ↦ (cellPins P B).card
  obtain ⟨B, hB, hmax⟩ := S.exists_max_image m (hne.image cellOf)
  refine ⟨B, hB, ?_⟩
  have hs : ∑ A ∈ S, m A = H.card := sum_card_marksIn H
  have hk : ∑ A ∈ S, k A ≤ 9 * P.card := sum_card_cellPins_le P S
  have hprod (A) (hA : A ∈ S) : m A ^ 2 ≤ k A * (k A * m B) := by
    simpa only [sq, Nat.mul_assoc] using Nat.mul_le_mul (card_marksIn_le hr A) (hmax A hA)
  calc
    H.card ^ 2 = (∑ A ∈ S, m A) ^ 2 := by rw [hs]
    _ ≤ (∑ A ∈ S, k A) * ∑ A ∈ S, k A * m B :=
      sum_sq_le_sum_mul_sum_of_sq_le_mul S (fun _ _ ↦ Nat.zero_le _) (fun _ _ ↦ Nat.zero_le _) hprod
    _ = (∑ A ∈ S, k A) ^ 2 * m B := by rw [← sum_mul]; ring
    _ ≤ (9 * P.card) ^ 2 * m B := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hk 2)
    _ = 81 * P.card ^ 2 * (marksIn H B).card := by dsimp [m]; ring

/-- Square extraction including the empty case. `marksIn H B` consists precisely of
`H` in the unit coordinate ranges given by `cellOf_eq_iff`. -/
theorem exists_dense_unit_square {P H : Finset ℝ²} (hr : RichCenters P H) :
    ∃ B : ℤ × ℤ, H.card ^ 2 ≤ 81 * P.card ^ 2 * (marksIn H B).card := by
  rcases H.eq_empty_or_nonempty with rfl | hn
  · exact ⟨(0, 0), by simp⟩
  · obtain ⟨B, _, hB⟩ := exists_dense_occupied_cell hr hn
    exact ⟨B, hB⟩

/- Circle and horizontal-level incidences. -/

/-- The coordinate equation in the same orientation as `dist h p = 1`. -/
theorem dist_eq_one_iff (h p : ℝ²) : dist h p = 1 ↔
    (h 0 - p 0) ^ 2 + (h 1 - p 1) ^ 2 = 1 := by
  have he : dist h p ^ 2 = (h 0 - p 0) ^ 2 + (h 1 - p 1) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]; simp only [Real.dist_eq, sq_abs]
  constructor
  · intro hd; simpa only [hd, one_pow] using he.symm
  · intro hxy; exact (sq_eq_sq₀ dist_nonneg zero_le_one).mp ((he.trans hxy).trans (one_pow 2).symm)

/-- Two distinct pins have at most two common unit-distance centers, rich or not. -/
theorem card_common_centers_le_two (H : Finset ℝ²) {p q : ℝ²} (hpq : p ≠ q) :
    (H.filter fun h ↦ dist h p = 1 ∧ dist h q = 1).card ≤ 2 := by
  by_contra! hlt
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := two_lt_card_iff.mp hlt
  obtain ⟨hap, haq⟩ := (mem_filter.mp ha).2
  obtain ⟨hbp, hbq⟩ := (mem_filter.mp hb).2
  obtain ⟨hcp, hcq⟩ := (mem_filter.mp hc).2
  rcases eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (Fact.out : Module.finrank ℝ ℝ² = 2)
      hpq hab hap hbp hcp haq hbq hcq with he | he
  · exact hac he.symm
  · exact hbc he.symm

/-- For a unit circle of a fixed input `p`, charge its marked centers to a
*different* incident pin `q`. Each `q` can receive at most two charges.
The estimate in fact works even for `p ∉ P`. -/
theorem card_centers_on_circle_le {P H : Finset ℝ²} (hr : RichCenters P H) (p : ℝ²) :
    (H.filter fun h ↦ dist h p = 1).card ≤ 2 * P.card := by
  let common (q : ℝ²) := H.filter fun h ↦ dist h p = 1 ∧ dist h q = 1
  have sub : (H.filter fun h ↦ dist h p = 1) ⊆ (P.erase p).biUnion common := by
    intro h hh
    obtain ⟨hH, hd⟩ := mem_filter.mp hh
    obtain ⟨q, hq, hne⟩ := exists_mem_ne ((by decide : 1 < 3).trans_le (hr h hH)) p
    obtain ⟨hP, hdq⟩ := mem_pins.mp hq
    exact mem_biUnion.mpr ⟨q, mem_erase.mpr ⟨hne, hP⟩, mem_filter.mpr ⟨hH, hd, hdq⟩⟩
  calc
    _ ≤ _ := card_le_card sub
    _ ≤ (P.erase p).card * 2 := card_biUnion_le_card_mul _ _ _ fun q hq ↦
      card_common_centers_le_two H (mem_erase.mp hq).1.symm
    _ ≤ P.card * 2 := Nat.mul_le_mul_right _ card_erase_le
    _ = _ := Nat.mul_comm ..

/-- The total number of genuine unit-distance incidences at the marks. -/
theorem sum_card_pins_le {P H : Finset ℝ²} (hr : RichCenters P H) :
    ∑ h ∈ H, (pins P h).card ≤ 2 * P.card ^ 2 := by
  simp_rw [pins_eq_filter]
  calc
    _ ≤ P.card * (2 * P.card) := sum_card_filter_le H P (fun h p ↦ dist h p = 1) _
      (fun p _ ↦ card_centers_on_circle_le hr p)
    _ = _ := by ring

/-- A circle meets a given horizontal line in at most two points. On that line the
abscissa is injective and has just two candidate values (one at tangency). -/
theorem card_circle_at_height_le_two (H : Finset ℝ²) (p : ℝ²) (y : ℝ) :
    (H.filter fun h ↦ dist h p = 1 ∧ h 1 = y).card ≤ 2 := by
  let dx := Real.sqrt (1 - (y - p 1) ^ 2)
  let X : Finset ℝ := {p 0 - dx, p 0 + dx}
  refine le_trans (b := X.card) (card_le_card_of_injOn (fun h : ℝ² ↦ h 0) ?_ ?_) card_le_two
  · intro h hh
    obtain ⟨hd, hy⟩ := (mem_filter.mp hh).2
    have he := (dist_eq_one_iff h p).mp hd
    rw [hy] at he
    have he' : 1 - (y - p 1) ^ 2 = (h 0 - p 0) ^ 2 := by linarith only [he]
    have hx : dx = |h 0 - p 0| := by simp only [dx, he', Real.sqrt_sq_eq_abs]
    change h 0 ∈ X
    simp only [X, mem_insert, mem_singleton, hx]
    rcases le_total (h 0) (p 0) with hl | hr
    · left; rw [abs_of_nonpos (sub_nonpos.mpr hl)]; ring
    · right; rw [abs_of_nonneg (sub_nonneg.mpr hr)]; ring
  · intro u hu v hv huv
    apply PiLp.ext
    intro i
    fin_cases i
    · exact huv
    · exact (mem_filter.mp hu).2.2.trans (mem_filter.mp hv).2.2.symm

/-- All marked centers at a specified height are covered by the `n` circles of
input pins, each meeting that height at most twice. -/
theorem card_centers_at_height_le {P H : Finset ℝ²} (hr : RichCenters P H) (y : ℝ) :
    (H.filter fun h ↦ h 1 = y).card ≤ 2 * P.card := by
  let slice (p : ℝ²) := H.filter fun h ↦ dist h p = 1 ∧ h 1 = y
  have sub : (H.filter fun h ↦ h 1 = y) ⊆ P.biUnion slice := by
    intro h hh
    obtain ⟨hH, hy⟩ := mem_filter.mp hh
    obtain ⟨p, hp⟩ := card_pos.mp ((by decide : 0 < 3).trans_le (hr h hH))
    obtain ⟨hpP, hd⟩ := mem_pins.mp hp
    exact mem_biUnion.mpr ⟨p, hpP, mem_filter.mpr ⟨hH, hd, hy⟩⟩
  calc
    _ ≤ _ := card_le_card sub
    _ ≤ P.card * 2 := card_biUnion_le_card_mul _ _ _ fun p _ ↦ card_circle_at_height_le_two H p y
    _ = _ := Nat.mul_comm ..

/- Actual sweep wires, including flat tails and horizontal dummies. -/

open Arcs

/-- A coincident flat-extended cap need not give a genuine circle incidence: on
a flat tail it gives a coincidence with the baseline `p 1` instead. -/
theorem cap_tie_cases {p h : ℝ²} {up : Bool} (he : (Wire.cap p up).val (h 0) = h 1) :
    dist h p = 1 ∨ h 1 = p 1 := by
  change arcY p up (h 0) = h 1 at he
  by_cases hd : 0 ≤ 1 - (h 0 - p 0) ^ 2
  · left; apply (dist_eq_one_iff h p).mpr
    simpa only [he] using arcY_circle_eq p up hd
  · right; simpa only [arcY, Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hd), mul_zero, add_zero]
      using he.symm

/-- A single cap label (including its flat tails) is coincident at at most `4n` marks. -/
theorem card_cap_ties_le {P H : Finset ℝ²} (hr : RichCenters P H) (p : ℝ²) (up : Bool) :
    (H.filter fun h ↦ (Wire.cap p up).val (h 0) = h 1).card ≤ 4 * P.card := by
  let C := H.filter fun h ↦ dist h p = 1
  let L := H.filter fun h ↦ h 1 = p 1
  have sub : (H.filter fun h ↦ (Wire.cap p up).val (h 0) = h 1) ⊆ C ∪ L := by
    intro h hh
    obtain ⟨hm, he⟩ := mem_filter.mp hh
    rcases cap_tie_cases he with hd | hy
    · exact mem_union_left _ (mem_filter.mpr ⟨hm, hd⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hm, hy⟩)
  calc
    _ ≤ _ := card_le_card sub
    _ ≤ C.card + L.card := card_union_le ..
    _ ≤ 2 * P.card + 2 * P.card := Nat.add_le_add (card_centers_on_circle_le hr p)
      (card_centers_at_height_le hr (p 1))
    _ = _ := by ring

/-- Labels coincident with the mark at its abscissa. Counting labels, rather than
height values, counts ties and repeated dummy wires with their full multiplicity. -/
def ties {α : Type*} (A : Finset α) (w : α → Wire) (h : ℝ²) : Finset α :=
  A.filter fun a ↦ (w a).val (h 0) = h 1

/-- Wire belonging to an input pin and choice of branch. -/
def capWire (a : ℝ² × Bool) : Wire := .cap a.1 a.2

/-- All `2n` cap labels of the input, including both branches at cap endpoints. -/
theorem sum_cap_ties_le {P H : Finset ℝ²} (hr : RichCenters P H) :
    ∑ h ∈ H, (ties (P ×ˢ univ) capWire h).card ≤ 8 * P.card ^ 2 := by
  calc
    _ ≤ (P ×ˢ (univ : Finset Bool)).card * (4 * P.card) :=
      sum_card_filter_le H _ (fun h a ↦ (capWire a).val (h 0) = h 1) _
        (fun a _ ↦ card_cap_ties_le hr a.1 a.2)
    _ = _ := by rw [card_product, card_univ, Fintype.card_bool]; ring

/-- Arbitrary labeled horizontal dummies, even with coincident levels. -/
theorem sum_dummy_ties_le {δ : Type*} {P H : Finset ℝ²} (hr : RichCenters P H)
    (D : Finset δ) (y : δ → ℝ) :
    ∑ h ∈ H, (ties D (fun d ↦ .hor (y d)) h).card ≤ 2 * P.card * D.card := by
  rw [Nat.mul_comm (2 * P.card)]
  apply sum_card_filter_le H D (fun h d ↦ y d = h 1)
  intro d _
  simpa only [eq_comm] using card_centers_at_height_le hr (y d)

private theorem ties_disjSum {α β : Type*} (A : Finset α) (B : Finset β) (v : α → Wire)
    (w : β → Wire) (h : ℝ²) :
    ties (A.disjSum B) (Sum.elim v w) h = (ties A v h).disjSum (ties B w h) := by
  ext (a | b) <;> simp [ties]

/-- The sum over all marks of the number of coincident wires is bounded by
`8n² + 2n |D|`. There are two labeled caps for every pin, and one horizontal wire
for every dummy label. No condition on ties, on the sweep order, or on the dummy
heights is needed. -/
theorem sum_sweep_ties_le {δ : Type*} {P H : Finset ℝ²} (hr : RichCenters P H)
    (D : Finset δ) (y : δ → ℝ) :
    ∑ h ∈ H, (ties ((P ×ˢ univ).disjSum D) (Sum.elim capWire (fun d ↦ .hor (y d))) h).card ≤
      8 * P.card ^ 2 + 2 * P.card * D.card := by
  simp only [ties_disjSum, card_disjSum, sum_add_distrib]
  exact Nat.add_le_add (sum_cap_ties_le hr) (sum_dummy_ties_le hr D y)

/-- With distinct dummy levels, even arbitrarily many dummies can contribute no
more than one coincidence per mark. -/
theorem sum_dummy_ties_le_card_of_injOn {δ : Type*} (H : Finset ℝ²) (D : Finset δ)
    (y : δ → ℝ) (hy : Set.InjOn y D) :
    ∑ h ∈ H, (ties D (fun d ↦ .hor (y d)) h).card ≤ H.card := by
  have h1 (h : ℝ²) : (ties D (fun d ↦ .hor (y d)) h).card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro a b ha hb
    obtain ⟨haD, he⟩ := mem_filter.mp ha
    obtain ⟨hbD, he'⟩ := mem_filter.mp hb
    exact hy haD hbD (he.trans he'.symm)
  simpa using H.sum_le_card_nsmul _ 1 (fun h _ ↦ h1 h)

/-- Purely quadratic bound if the dummy levels are distinct. -/
theorem sum_sweep_ties_le_of_injOn {δ : Type*} {P H : Finset ℝ²} (hr : RichCenters P H)
    (D : Finset δ) (y : δ → ℝ) (hy : Set.InjOn y D) :
    ∑ h ∈ H, (ties ((P ×ˢ univ).disjSum D) (Sum.elim capWire (fun d ↦ .hor (y d))) h).card ≤
      9 * P.card ^ 2 := by
  simp only [ties_disjSum, card_disjSum, sum_add_distrib]
  have hd := (sum_dummy_ties_le_card_of_injOn H D y hy).trans
    (hr.card_le_unitCircleCount.trans (count_le_sq P))
  simpa only [show 9 = 8 + 1 from rfl, Nat.add_mul, Nat.one_mul] using
    Nat.add_le_add (sum_cap_ties_le hr) hd

end
end Audit104.Square
