import FormalConjecturesUtil

/-!
# The Erdős–Szekeres lower bound

We use the recursive cups-and-caps construction (see arXiv:1602.03075, §2.1).
Reading points from left to right, every triple of a cup turns positively and every
triple of a cap turns negatively. At each join the right block lies above every line
through two left points, and the left block below every line through two right points.

A convex-independent set meeting both blocks has to be a cup on the left and a cap
on the right. This gives a bound on its size at each join, both in the construction
of the Pascal blocks and in the final sum along a row of Pascal's triangle.
-/

open EuclideanGeometry Finset Filter

namespace Erdos107.Lower

noncomputable section

/-- Twice the signed area of the triangle `pqr`. -/
def turn (p q r : ℝ²) : ℝ :=
  (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0)

lemma turn_cycle (p q r : ℝ²) : turn p q r = turn q r p := by
  unfold turn
  ring

lemma turn_swap (p q r : ℝ²) : turn q p r = -turn p q r := by
  unfold turn
  ring

lemma turn_translate (v p q r : ℝ²) : turn (v + p) (v + q) (v + r) = turn p q r := by
  simp only [turn, PiLp.add_apply, add_sub_add_left_eq_sub]

lemma turn_zero_of_collinear {p q r : ℝ²} (h : Collinear ℝ {p, q, r}) : turn p q r = 0 := by
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (show p ∈ ({p, q, r} : Set ℝ²) by simp)).mp h
  obtain ⟨a, ha⟩ := hv q (by simp)
  obtain ⟨b, hb⟩ := hv r (by simp)
  rw [ha, hb]
  simp only [turn, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Predicate on the turns of all triples in order of increasing abscissa. -/
def Turns (S : Finset ℝ²) (P : ℝ → Prop) : Prop :=
  ∀ ⦃p⦄, p ∈ S → ∀ ⦃q⦄, q ∈ S → ∀ ⦃r⦄, r ∈ S →
    p 0 < q 0 → q 0 < r 0 → P (turn p q r)

variable {S T L R : Finset ℝ²} {P : ℝ → Prop}

lemma Turns.mono (h : Turns S P) (hT : T ⊆ S) : Turns T P := by
  intro p hp q hq r hr
  exact h (hT hp) (hT hq) (hT hr)

/-- All abscissas in `S` are distinct. -/
def DistinctX (S : Finset ℝ²) : Prop := Set.InjOn (fun p : ℝ² ↦ p 0) (S : Set ℝ²)

lemma nonTrilinear (hx : DistinctX S) (ht : Turns S (· ≠ 0)) : NonTrilinear (S : Set ℝ²) := by
  intro p hp q hq r hr hpq hqr hpr hcol
  have h := turn_zero_of_collinear hcol
  have hc : turn q r p = 0 := (turn_cycle _ _ _).symm.trans h
  have hd : turn r p q = 0 := (turn_cycle _ _ _).symm.trans hc
  have xy : p 0 ≠ q 0 := fun e ↦ hpq (hx hp hq e)
  have yz : q 0 ≠ r 0 := fun e ↦ hqr (hx hq hr e)
  have xz : p 0 ≠ r 0 := fun e ↦ hpr (hx hp hr e)
  rcases lt_or_gt_of_ne xy with h₁ | h₁
  · rcases lt_or_gt_of_ne yz with h₂ | h₂
    · exact ht hp hq hr h₁ h₂ h
    rcases lt_or_gt_of_ne xz with h₃ | h₃
    · exact ht hp hr hq h₃ h₂ (by rw [turn_swap r p q, hd, neg_zero])
    · exact ht hr hp hq h₃ h₁ hd
  · rcases lt_or_gt_of_ne xz with h₂ | h₂
    · exact ht hq hp hr h₁ h₂ (by rw [turn_swap p q r, h, neg_zero])
    rcases lt_or_gt_of_ne yz with h₃ | h₃
    · exact ht hq hr hp h₃ h₂ hc
    · exact ht hr hq hp h₃ h₁ (by rw [turn_swap q r p, hc, neg_zero])

/-- The three signed subareas, divided by the total area, are barycentric coordinates. -/
lemma mem_triangle {C : Set ℝ²} (hC : Convex ℝ C) {p q r s : ℝ²}
    (hp : p ∈ C) (hr : r ∈ C) (hs : s ∈ C)
    (hD : 0 < turn p r s) (ha : 0 < turn q r s) (hb : 0 < turn p q s)
    (hc : turn p q r ≤ 0) : q ∈ C := by
  let w : Fin 3 → ℝ := ![turn q r s / turn p r s, turn p q s / turn p r s,
    -turn p q r / turn p r s]
  let v : Fin 3 → ℝ² := ![p, r, s]
  have hw : ∀ i ∈ univ, 0 ≤ w i := by
    intro i _
    fin_cases i
    · exact div_nonneg ha.le hD.le
    · exact div_nonneg hb.le hD.le
    · exact div_nonneg (neg_nonneg.mpr hc) hD.le
  have hw' : ∑ i, w i = 1 := by
    simp [Fin.sum_univ_three, w]
    field_simp
    unfold turn
    ring
  have hv : ∀ i ∈ univ, v i ∈ C := by
    intro i _
    fin_cases i
    · exact hp
    · exact hr
    · exact hs
  have he : ∑ i, w i • v i = q := by
    simp [Fin.sum_univ_three, w, v]
    ext i
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
      field_simp <;> unfold turn <;> ring
  exact he ▸ hC.sum_mem hw hw' hv

/-- A point of a convex-independent set cannot lie inside the triangle formed
by the other three. The signs are chosen so the conclusion is a cup condition. -/
lemma forced_turn (h : ConvexIndep (S : Set ℝ²)) {p q r s : ℝ²}
    (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S) (hs : s ∈ S)
    (hpq : p ≠ q) (hrq : r ≠ q) (hsq : s ≠ q)
    (hD : 0 < turn p r s) (ha : 0 < turn q r s) (hb : 0 < turn p q s) :
    0 < turn p q r := by
  by_contra! hc
  apply h q hq
  apply mem_triangle (convex_convexHull ℝ _) _ _ _ hD ha hb hc
  · exact subset_convexHull ℝ _ ⟨hp, hpq⟩
  · exact subset_convexHull ℝ _ ⟨hr, hrq⟩
  · exact subset_convexHull ℝ _ ⟨hs, hsq⟩

/- Separated blocks. -/

/-- `R` lies to the right of `L` and high above it. -/
structure Split (L R : Finset ℝ²) : Prop where
  sep : ∀ ⦃p⦄, p ∈ L → ∀ ⦃q⦄, q ∈ R → p 0 < q 0
  llr : ∀ ⦃p⦄, p ∈ L → ∀ ⦃q⦄, q ∈ L → ∀ ⦃r⦄, r ∈ R → p 0 < q 0 → 0 < turn p q r
  lrr : ∀ ⦃p⦄, p ∈ L → ∀ ⦃q⦄, q ∈ R → ∀ ⦃r⦄, r ∈ R → q 0 < r 0 → turn p q r < 0

lemma Split.mono (h : Split L R) (hS : S ⊆ L) (hT : T ⊆ R) : Split S T where
  sep _ hp _ hq := h.sep (hS hp) (hT hq)
  llr _ hp _ hq _ hr := h.llr (hS hp) (hS hq) (hT hr)
  lrr _ hp _ hq _ hr := h.lrr (hS hp) (hT hq) (hT hr)

lemma Split.disjoint (h : Split L R) : Disjoint L R :=
  disjoint_left.mpr fun _ hl hr ↦ (h.sep hl hr).false

lemma ne_of_x_lt {p q : ℝ²} (h : p 0 < q 0) : p ≠ q :=
  fun e ↦ h.ne (congrArg (fun t : ℝ² ↦ t 0) e)

lemma Split.distinctX (h : Split L R) (hl : DistinctX L) (hr : DistinctX R) :
    DistinctX (L ∪ R) := by
  intro p hp q hq e
  rcases mem_union.mp hp with hp | hp <;> rcases mem_union.mp hq with hq | hq
  · exact hl hp hq e
  · exact ((h.sep hp hq).ne e).elim
  · exact ((h.sep hq hp).ne e.symm).elim
  · exact hr hp hq e

lemma Split.regular (h : Split L R) (hl : Turns L (· ≠ 0)) (hr : Turns R (· ≠ 0)) :
    Turns (L ∪ R) (· ≠ 0) := by
  intro p hp q hq r hr' hpq hqr
  rcases mem_union.mp hq with hq | hq
  · have hp' := (mem_union.mp hp).resolve_right (fun hpR ↦ (h.sep hq hpR).not_ge hpq.le)
    rcases mem_union.mp hr' with hr' | hr'
    · exact hl hp' hq hr' hpq hqr
    · exact (h.llr hp' hq hr' hpq).ne'
  · have hrR := (mem_union.mp hr').resolve_left (fun hrL ↦ (h.sep hrL hq).not_ge hqr.le)
    rcases mem_union.mp hp with hp | hp
    · exact (h.lrr hp hq hrR hqr).ne
    · exact hr hp hq hrR hpq hqr

lemma DistinctX.mono (hx : DistinctX S) (hT : T ⊆ S) : DistinctX T :=
  Set.InjOn.mono hT hx

lemma DistinctX.card_le_one (hx : DistinctX S)
    (h : ∀ ⦃p⦄, p ∈ S → ∀ ⦃q⦄, q ∈ S → p 0 < q 0 → False) : S.card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro p hp q hq
  exact hx hp hq (le_antisymm (le_of_not_gt (h hq hp)) (le_of_not_gt (h hp hq)))

lemma Split.cup_right (h : Split L R) (hx : DistinctX R) (hl : L.Nonempty)
    (hc : Turns (L ∪ R) (0 < ·)) : R.card ≤ 1 := by
  obtain ⟨p, hp⟩ := hl
  apply hx.card_le_one
  intro q hq r hr hqr
  exact (h.lrr hp hq hr hqr).not_ge (hc (mem_union_left _ hp) (mem_union_right _ hq)
    (mem_union_right _ hr) (h.sep hp hq) hqr).le

lemma Split.cap_left (h : Split L R) (hx : DistinctX L) (hr : R.Nonempty)
    (hc : Turns (L ∪ R) (· < 0)) : L.card ≤ 1 := by
  obtain ⟨r, hr⟩ := hr
  apply hx.card_le_one
  intro p hp q hq hpq
  exact (h.llr hp hq hr hpq).not_ge (hc (mem_union_left _ hp) (mem_union_left _ hq)
    (mem_union_right _ hr) hpq (h.sep hq hr)).le

lemma Split.convex_left (h : Split L R) (hr : R.Nonempty)
    (hc : ConvexIndep ((L ∪ R : Finset ℝ²) : Set ℝ²)) : Turns L (0 < ·) := by
  obtain ⟨s, hs⟩ := hr
  intro p hp q hq r hr hpq hqr
  exact forced_turn hc (mem_union_left _ hp) (mem_union_left _ hq) (mem_union_left _ hr)
    (mem_union_right _ hs) (ne_of_x_lt hpq) (ne_of_x_lt hqr).symm
    (ne_of_x_lt (h.sep hq hs)).symm (h.llr hp hr hs (hpq.trans hqr))
    (h.llr hq hr hs hqr) (h.llr hp hq hs hpq)

/-- Reverse the triple on the right to use the same barycentric argument as on the left. -/
lemma Split.convex_right (h : Split L R) (hl : L.Nonempty)
    (hc : ConvexIndep ((L ∪ R : Finset ℝ²) : Set ℝ²)) : Turns R (· < 0) := by
  obtain ⟨s, hs⟩ := hl
  intro p hp q hq r hr hpq hqr
  have pos : ∀ {x y : ℝ²}, x ∈ R → y ∈ R → x 0 < y 0 → 0 < turn y x s := by
    intro x y hx hy hxy
    rw [turn_swap x y s, ← turn_cycle s x y]
    exact neg_pos.mpr (h.lrr hs hx hy hxy)
  have e := forced_turn hc (mem_union_right _ hr) (mem_union_right _ hq)
    (mem_union_right _ hp) (mem_union_left _ hs) (ne_of_x_lt hqr).symm
    (ne_of_x_lt hpq) (ne_of_x_lt (h.sep hs hq)) (pos hp hr (hpq.trans hqr))
    (pos hp hq hpq) (pos hq hr hqr)
  rw [turn_swap q r p, ← turn_cycle p q r] at e
  exact neg_pos.mp e

/-- `u` and `d` count edges in cups and caps, while `c` counts vertices of polygons. -/
structure Bounds (S : Finset ℝ²) (u d c : ℕ) : Prop where
  cup : Turns S (0 < ·) → S.card ≤ u + 1
  cap : Turns S (· < 0) → S.card ≤ d + 1
  polygon : ConvexIndep (S : Set ℝ²) → S.card ≤ c

/-- The inductive invariant for a block. -/
structure Block (S : Finset ℝ²) (u d c : ℕ) : Prop where
  xs : DistinctX S
  regular : Turns S (· ≠ 0)
  bound : ∀ ⦃T⦄, T ⊆ S → Bounds T u d c

variable {u d c u₁ d₁ c₁ u₂ d₂ c₂ : ℕ}

lemma Bounds.weaken (h : Bounds S u₁ d₁ c₁) (hu : u₁ ≤ u) (hd : d₁ ≤ d) (hc : c₁ ≤ c) :
    Bounds S u d c where
  cup h' := (h.cup h').trans (Nat.succ_le_succ hu)
  cap h' := (h.cap h').trans (Nat.succ_le_succ hd)
  polygon h' := (h.polygon h').trans hc

/-- A mixed cup gains at most one point on the right, and a mixed cap at most one
on the left. A mixed polygon has at most `u₁ + 1` left and `d₂ + 1` right vertices. -/
lemma Bounds.union (hl : Bounds L u₁ d₁ c₁) (hr : Bounds R u₂ d₂ c₂)
    (xl : DistinctX L) (xr : DistinctX R) (h : Split L R) :
    Bounds (L ∪ R) (max (u₁ + 1) u₂) (max d₁ (d₂ + 1)) (max (max c₁ c₂) (u₁ + d₂ + 2)) := by
  rcases eq_empty_or_nonempty L with rfl | hL
  · rw [empty_union]
    exact hr.weaken (by omega) (by omega) (by omega)
  rcases eq_empty_or_nonempty R with rfl | hR
  · rw [union_empty]
    exact hl.weaken (by omega) (by omega) (by omega)
  have hcard := card_union_le L R
  constructor
  · intro cup
    have := hl.cup (cup.mono subset_union_left)
    have := h.cup_right xr hL cup
    omega
  · intro cap
    have := hr.cap (cap.mono subset_union_right)
    have := h.cap_left xl hR cap
    omega
  · intro poly
    have := hl.cup (h.convex_left hR poly)
    have := hr.cap (h.convex_right hL poly)
    omega

lemma Block.union (hl : Block L u₁ d₁ c₁) (hr : Block R u₂ d₂ c₂) (h : Split L R)
    (hu : max (u₁ + 1) u₂ ≤ u) (hd : max d₁ (d₂ + 1) ≤ d)
    (hc : max (max c₁ c₂) (u₁ + d₂ + 2) ≤ c) : Block (L ∪ R) u d c := by
  refine ⟨h.distinctX hl.xs hr.xs, h.regular hl.regular hr.regular, ?_⟩
  intro T ht
  have sl : T ∩ L ⊆ L := inter_subset_right
  have sr : T ∩ R ⊆ R := inter_subset_right
  have hb := (hl.bound sl).union (hr.bound sr) (hl.xs.mono sl) (hr.xs.mono sr) (h.mono sl sr)
  rw [← inter_union_distrib_left, inter_eq_left.mpr ht] at hb
  exact hb.weaken hu hd hc

/- Translation and the existence of separated joins. -/

lemma turns_translate (v : ℝ²) : Turns (S.image (v + ·)) P ↔ Turns S P := by
  constructor
  · intro h p hp q hq r hr hpq hqr
    rw [← turn_translate v]
    exact h (mem_image_of_mem _ hp) (mem_image_of_mem _ hq) (mem_image_of_mem _ hr)
      ((add_lt_add_iff_left (v 0)).mpr hpq) ((add_lt_add_iff_left (v 0)).mpr hqr)
  · intro h p hp q hq r hr hpq hqr
    obtain ⟨p, hp', rfl⟩ := mem_image.mp hp
    obtain ⟨q, hq', rfl⟩ := mem_image.mp hq
    obtain ⟨r, hr', rfl⟩ := mem_image.mp hr
    rw [turn_translate]
    exact h hp' hq' hr' ((add_lt_add_iff_left (v 0)).mp hpq) ((add_lt_add_iff_left (v 0)).mp hqr)

lemma convexIndep_of_image {A : Set ℝ²} {f : ℝ² →ᵃ[ℝ] ℝ²}
    (hf : Function.Injective f) (h : ConvexIndep (f '' A)) : ConvexIndep A := by
  intro p hp hm
  have he : f p ∈ f '' convexHull ℝ (A \ {p}) := ⟨p, hm, rfl⟩
  rw [f.image_convexHull, Set.image_sdiff hf, Set.image_singleton] at he
  exact h (f p) ⟨p, hp, rfl⟩ he

lemma Block.translate (h : Block S u d c) (v : ℝ²) : Block (S.image (v + ·)) u d c := by
  refine ⟨?_, (turns_translate v).mpr h.regular, ?_⟩
  · intro p hp q hq e
    obtain ⟨p, hp', rfl⟩ := mem_image.mp hp
    obtain ⟨q, hq', rfl⟩ := mem_image.mp hq
    exact congrArg (v + ·) (h.xs hp' hq' (add_left_cancel (a := v 0) e))
  · intro T ht
    obtain ⟨U, hu, rfl⟩ := subset_image_iff.mp ht
    have hb := h.bound hu
    constructor
    · exact fun ht ↦ card_image_le.trans (hb.cup ((turns_translate v).mp ht))
    · exact fun ht ↦ card_image_le.trans (hb.cap ((turns_translate v).mp ht))
    · intro hc
      rw [coe_image] at hc
      exact card_image_le.trans (hb.polygon (convexIndep_of_image
        (f := (AffineEquiv.constVAdd ℝ ℝ² v).toAffineMap) (add_right_injective v) hc))

/-- The coefficient of the vertical offset in an L-L-R turn is positive. -/
lemma eventually_llr (p q r : ℝ²) (x : ℝ) :
    ∀ᶠ y : ℝ in atTop, p 0 < q 0 → 0 < turn p q (!₂[x, y] + r) := by
  by_cases h : p 0 < q 0
  · filter_upwards [eventually_gt_atTop ((x * (q 1 - p 1) - turn p q r) / (q 0 - p 0))]
      with y hy _
    have e := (div_lt_iff₀ (sub_pos.mpr h)).mp hy
    simp [turn] at e ⊢
    linarith only [e]
  · exact Eventually.of_forall fun _ hpq ↦ (h hpq).elim

/-- The coefficient of the vertical offset in an L-R-R turn is negative. -/
lemma eventually_lrr (p q r : ℝ²) (x : ℝ) :
    ∀ᶠ y : ℝ in atTop, q 0 < r 0 → turn p (!₂[x, y] + q) (!₂[x, y] + r) < 0 := by
  by_cases h : q 0 < r 0
  · filter_upwards [eventually_gt_atTop ((x * (r 1 - q 1) + turn p q r) / (r 0 - q 0))]
      with y hy _
    have e := (div_lt_iff₀ (sub_pos.mpr h)).mp hy
    simp [turn] at e ⊢
    linarith only [e]
  · exact Eventually.of_forall fun _ hqr ↦ (h hqr).elim

/-- First choose the horizontal shift, then a single vertical shift large enough
for the finitely many mixed triples. -/
lemma exists_split (L R : Finset ℝ²) : ∃ v : ℝ², Split L (R.image (v + ·)) := by
  have hx : ∀ᶠ x : ℝ in atTop, ∀ p ∈ L, ∀ q ∈ R, p 0 < x + q 0 := by
    simp only [eventually_all_finset]
    intro p _ q _
    filter_upwards [eventually_gt_atTop (p 0 - q 0)] with x h
    exact sub_lt_iff_lt_add.mp h
  obtain ⟨x, hx⟩ := hx.exists
  have h₁ : ∀ᶠ y : ℝ in atTop, ∀ p ∈ L, ∀ q ∈ L, ∀ r ∈ R,
      p 0 < q 0 → 0 < turn p q (!₂[x, y] + r) := by
    simp only [eventually_all_finset]
    exact fun p _ q _ r _ ↦ eventually_llr p q r x
  have h₂ : ∀ᶠ y : ℝ in atTop, ∀ p ∈ L, ∀ q ∈ R, ∀ r ∈ R,
      q 0 < r 0 → turn p (!₂[x, y] + q) (!₂[x, y] + r) < 0 := by
    simp only [eventually_all_finset]
    exact fun p _ q _ r _ ↦ eventually_lrr p q r x
  obtain ⟨y, ha, hb⟩ := (h₁.and h₂).exists
  refine ⟨!₂[x, y], ?_, ?_, ?_⟩
  · intro p hp q hq
    obtain ⟨q, hq', rfl⟩ := mem_image.mp hq
    exact hx p hp q hq'
  · intro p hp q hq r hr hpq
    obtain ⟨r, hr', rfl⟩ := mem_image.mp hr
    exact ha p hp q hq r hr' hpq
  · intro p hp q hq r hr hqr
    obtain ⟨q, hq', rfl⟩ := mem_image.mp hq
    obtain ⟨r, hr', rfl⟩ := mem_image.mp hr
    exact hb p hp q hq' r hr' ((add_lt_add_iff_left x).mp hqr)

/-- Existence of a block with prescribed size and bounds. -/
def Built (n u d c : ℕ) : Prop := ∃ S : Finset ℝ², S.card = n ∧ Block S u d c

lemma Built.join {n₁ n₂ : ℕ} (hl : Built n₁ u₁ d₁ c₁) (hr : Built n₂ u₂ d₂ c₂)
    (hu : max (u₁ + 1) u₂ ≤ u) (hd : max d₁ (d₂ + 1) ≤ d)
    (hc : max (max c₁ c₂) (u₁ + d₂ + 2) ≤ c) : Built (n₁ + n₂) u d c := by
  obtain ⟨L, hL, bl⟩ := hl
  obtain ⟨R, hR, br⟩ := hr
  obtain ⟨v, hs⟩ := exists_split L R
  refine ⟨L ∪ R.image (v + ·), ?_, bl.union (br.translate v) hs hu hd hc⟩
  rw [card_union_of_disjoint hs.disjoint, card_image_of_injective _ (add_right_injective v), hL, hR]

/- Pascal blocks and the last induction. -/

lemma Built.singleton (u d c : ℕ) : Built 1 u d (c + 1) := by
  refine ⟨{0}, card_singleton _, ?_, ?_, ?_⟩
  · intro p hp q hq _
    exact (mem_singleton.mp hp).trans (mem_singleton.mp hq).symm
  · intro p hp q hq r _ hpq _
    exact (ne_of_x_lt hpq ((mem_singleton.mp hp).trans (mem_singleton.mp hq).symm)).elim
  · intro T ht
    have hcard := card_le_card ht
    rw [card_singleton] at hcard
    exact ⟨fun _ ↦ by omega, fun _ ↦ by omega, fun _ ↦ by omega⟩

/-- The Pascal block with at most `a` cup edges and at most `b` cap edges. -/
lemma pascal (a b : ℕ) : Built ((a + b).choose a) a b (a + b + 1) := by
  induction a generalizing b with
  | zero => simpa using Built.singleton 0 b b
  | succ a ih =>
    induction b with
    | zero => simpa using Built.singleton (a + 1) 0 (a + 1)
    | succ b ih' =>
      have he : (a.succ + b.succ).choose a.succ =
          (a + b.succ).choose a + (a.succ + b).choose a.succ := by
        rw [Nat.add_succ, Nat.choose_succ_succ, Nat.succ_add, Nat.add_succ]
      rw [he]
      exact (ih b.succ).join ih' (by omega) (by omega) (by omega)

/-- Join the first `t+1` blocks from row `m` of Pascal's triangle, always appending
on the right. The cup bound grows by one per join but the polygon bound stays fixed. -/
lemma partial_row (m t : ℕ) (ht : t ≤ m) :
    Built (∑ i ∈ range (t + 1), m.choose i) t m (m + 1) := by
  induction t with
  | zero => simpa using Built.singleton 0 m m
  | succ t ih =>
    have right := pascal t.succ (m - t.succ)
    rw [Nat.add_sub_of_le ht] at right
    rw [sum_range_succ]
    exact (ih (by omega)).join right (by omega) (by omega) (by omega)

/-- The Erdős–Szekeres lower bound, with `m = n - 2`. -/
theorem example_set (m : ℕ) : ∃ S : Finset ℝ², S.card = 2^m ∧
    NonTrilinear (S : Set ℝ²) ∧ ¬ HasConvexNGon (m + 2) (S : Set ℝ²) := by
  obtain ⟨S, hcard, hs⟩ := partial_row m m le_rfl
  rw [Nat.sum_range_choose] at hcard
  refine ⟨S, hcard, nonTrilinear hs.xs hs.regular, ?_⟩
  rintro ⟨T, hT, ht, hc⟩
  have := (hs.bound (coe_subset.mp ht)).polygon hc
  omega

end

end Erdos107.Lower
