import Submission.EightRayAngle5

/-!
# Propagation on the eight signed rays of a fourfold

The root is the origin. Its four anchor slopes are `anchor i` in increasing
separated slope slots. `Root.marks i` is the finite set of true marked
abscissas on the anchor of slot `i`.
-/

noncomputable section
open scoped BigOperators
namespace EightRayPropagation5
open EightRayAngle5

abbrev Slot := Fin 4
abbrev Ray := Slot × Bool

/-- Orient positive for `true` and negative for `false`. -/
def ori (s : Bool) (t : ℝ) : ℝ := if s then t else -t

def side (i j : Slot) (s : Bool) : Bool := if j < i then s else !s

/-- A connection obtained by taking the partner in the indicated third slot. -/
def Step (a b : Ray) : Prop := ∃ j : Slot,
  j ≠ a.1 ∧ j ≠ b.1 ∧ side a.1 j a.2 = side b.1 j b.2

instance (a b : Ray) : Decidable (Step a b) := by unfold Step; infer_instance

def Reach : ℕ → Ray → Ray → Prop
  | 0, a, b => a = b
  | t+1, a, b => ∃ c : Ray, Step a c ∧ Reach t c b

instance decReach : ∀ (n : ℕ) (a b : Ray), Decidable (Reach n a b)
  | 0, a, b => inferInstanceAs (Decidable (a = b))
  | n+1, a, b => by
    letI (c d : Ray) : Decidable (Reach n c d) := decReach n c d
    unfold Reach
    infer_instance

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- The signed four-slot graph has uniform diameter; loops give padding. -/
theorem reaches : ∀ a b : Ray, Reach 3 a b := by decide

open scoped Classical

structure Root (ι : Type*) (M Δ : ℝ) where
  A : Finset ι
  slot : ι → Slot
  m : ι → ℝ
  b : ι → ℝ
  anchor : Slot → ℝ
  bound_m : ∀ l ∈ A, |m l| ≤ M
  bound_anchor : ∀ i, |anchor i| ≤ M
  gap_lt : ∀ i l, l ∈ A → slot l < i → Δ ≤ anchor i - m l
  lt_gap : ∀ i l, l ∈ A → i < slot l → Δ ≤ m l - anchor i
  marks : Slot → Finset ℝ
  partner : ∀ i x, x ∈ marks i → ∀ j : Slot, j ≠ i →
    ∃ l ∈ A, slot l = j ∧ b l = (anchor i - m l) * x

variable {ι : Type*} {M Δ : ℝ} (g : Root ι M Δ)

/-- Closed signed-interval crossing roster, transverse slots only. -/
def flags (a : Ray) (R : ℝ) : Finset ι :=
  g.A.filter fun l => g.slot l ≠ a.1 ∧
    g.b l / (g.anchor a.1 - g.m l) ∈ Set.uIcc 0 (ori a.2 R)

/-- Closed signed-interval mark roster. -/
def closedMarks (a : Ray) (R : ℝ) : Finset ℝ :=
  (g.marks a.1).filter fun t => t ∈ Set.uIcc 0 (ori a.2 R)

/-- All rays and radii at this root pass the mark/crossing frequency test. -/
def Good (B : ℝ) : Prop := ∀ a : Ray, ∀ R ≥ (0 : ℝ),
  ((flags g a R).card : ℝ) ≤ B * (closedMarks g a R).card

/-- Nonzero signed-intercept roster. Here `r` bounds an intercept, not an abscissa. -/
def hits (a : Ray) (r : ℝ) : Finset ι := g.A.filter fun l =>
  g.slot l ≠ a.1 ∧ 0 < ori (side a.1 (g.slot l) a.2) (g.b l) ∧ |g.b l| ≤ r

/-- Nonzero marked abscissas on the ray. -/
def rayMarks (a : Ray) (R : ℝ) : Finset ℝ := (g.marks a.1).filter fun t =>
  0 < ori a.2 t ∧ |t| ≤ R

include g in
theorem M_nonneg : 0 ≤ M := (abs_nonneg _).trans (g.bound_anchor 0)

theorem gap_abs {l : ι} (hl : l ∈ g.A) {i : Slot} (hi : g.slot l ≠ i) :
    Δ ≤ |g.anchor i - g.m l| := by
  rcases lt_or_gt_of_ne hi with h | h
  · exact (g.gap_lt i l hl h).trans (le_abs_self _)
  · rw [abs_sub_comm]; exact (g.lt_gap i l hl h).trans (le_abs_self _)

theorem gap_upper {l : ι} (hl : l ∈ g.A) (i : Slot) :
    |g.anchor i - g.m l| ≤ 2*M :=
  (abs_sub ..).trans (by linarith [g.bound_m l hl, g.bound_anchor i])

@[simp] theorem ori_abs (s : Bool) (x : ℝ) : |ori s x| = |x| := by cases s <;> simp [ori]

theorem ori_le_abs (s : Bool) (x : ℝ) : ori s x ≤ |x| := by
  simpa only [ori_abs] using le_abs_self (ori s x)

private theorem ori_mem {s : Bool} {x R : ℝ} (hp : 0 < ori s x) (h : |x| ≤ R) :
    x ∈ Set.uIcc 0 (ori s R) := by
  have hR : 0 ≤ R := (abs_nonneg _).trans h
  cases s
  · simp only [ori, Bool.false_eq_true, ↓reduceIte] at *
    rw [Set.uIcc_of_ge (by linarith)]
    exact ⟨by linarith [neg_le_abs x], by linarith⟩
  · simp only [ori, ↓reduceIte] at *
    rw [Set.uIcc_of_le hR]; exact ⟨hp.le, (le_abs_self _).trans h⟩

private theorem mem_closed_erase {a : Ray} {R : ℝ} (hR : 0 ≤ R) {x : ℝ}
    (hx : x ∈ closedMarks g a R) (hx0 : x ≠ 0) : x ∈ rayMarks g a R := by
  obtain ⟨hx,h⟩ := Finset.mem_filter.mp hx
  refine Finset.mem_filter.mpr ⟨hx, ?_⟩
  cases hs : a.2
  · simp only [hs, ori, Bool.false_eq_true, ↓reduceIte] at h ⊢
    rw [Set.uIcc_of_ge (by linarith)] at h
    have hn := lt_of_le_of_ne h.2 hx0
    exact ⟨neg_pos.mpr hn, by rw [abs_of_neg hn]; linarith [h.1]⟩
  · simp only [hs, ori, ↓reduceIte] at h ⊢
    rw [Set.uIcc_of_le hR] at h
    exact ⟨lt_of_le_of_ne h.1 (Ne.symm hx0), by simpa only [abs_of_nonneg h.1] using h.2⟩

theorem closedMarks_le {a : Ray} {R : ℝ} (hR : 0 ≤ R) :
    (closedMarks g a R).card ≤ (rayMarks g a R).card + 1 := by
  classical
  have hsub : closedMarks g a R ⊆ insert 0 (rayMarks g a R) := by
    intro x hx; by_cases h : x = 0
    · simp [h]
    · exact Finset.mem_insert_of_mem (mem_closed_erase g hR hx h)
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le ..)

/-- Sign of a marked partner's intercept depends only on the three slots and signed ray. -/
theorem ori_slope_mul {i j : Slot} {l : ι} (hl : l ∈ g.A) (hj : g.slot l = j)
    (hn : j ≠ i) (hΔ : 0 < Δ) (s : Bool) (x : ℝ) :
    ori (side i j s) ((g.anchor i - g.m l)*x) = |g.anchor i - g.m l| * ori s x := by
  rcases lt_or_gt_of_ne hn with h | h
  · have ha : 0 < g.anchor i - g.m l := hΔ.trans_le (g.gap_lt i l hl (hj ▸ h))
    cases s <;> simp [side,h,ori,abs_of_pos ha]
  · have ha : g.anchor i - g.m l < 0 := by linarith [g.lt_gap i l hl (hj ▸ h)]
    cases s <;> simp [side, not_lt.mpr h.le,ori,abs_of_neg ha] <;> ring

theorem hits_le_flags {a : Ray} {r : ℝ} (hΔ : 0 < Δ) :
    hits g a r ⊆ flags g a (r/Δ) := by
  intro l hl
  obtain ⟨hl,hn,hs,hr⟩ := Finset.mem_filter.mp hl
  have hd : 0 < |g.anchor a.1 - g.m l| := hΔ.trans_le (gap_abs g hl hn)
  have hz := abs_pos.mp hd
  have hs' := ori_slope_mul g hl rfl hn hΔ a.2 (g.b l / (g.anchor a.1 - g.m l))
  rw [mul_div_cancel₀ _ hz] at hs'
  rw [hs'] at hs
  apply Finset.mem_filter.mpr; refine ⟨hl,hn, ori_mem (pos_of_mul_pos_right hs hd.le) ?_⟩
  rw [abs_div]
  exact div_le_div₀ ((abs_nonneg _).trans hr) hr hΔ (gap_abs g hl hn)

theorem hit_to_mark {B r : ℝ} (hB : 0 ≤ B) (hg : Good g B) (hΔ : 0 < Δ) (hr : 0 ≤ r)
    (a : Ray) : ((hits g a r).card : ℝ) ≤ B * ((rayMarks g a (r/Δ)).card + 1) := by
  have h₁ : ((hits g a r).card : ℝ) ≤ (flags g a (r/Δ)).card := by
    exact_mod_cast Finset.card_le_card (hits_le_flags g hΔ)
  have h₂ : ((closedMarks g a (r/Δ)).card : ℝ) ≤ (rayMarks g a (r/Δ)).card + 1 := by
    exact_mod_cast closedMarks_le g (div_nonneg hr hΔ.le)
  exact (h₁.trans (hg a _ (div_nonneg hr hΔ.le))).trans (mul_le_mul_of_nonneg_left h₂ hB)

/-- The explicit ratio lost in changing from one anchor line to another. -/
def stretch (M Δ : ℝ) := 1 + 2*M/Δ

theorem stretch_ge_one (hM : 0 ≤ M) (hΔ : 0 ≤ Δ) : 1 ≤ stretch M Δ := by
  dsimp [stretch]; linarith [div_nonneg (by linarith : 0 ≤ 2*M) hΔ]

private theorem bound_partner {a : Ray} {r : ℝ} (hr : 0 ≤ r)
    {t : ℝ} (ht : t ∈ rayMarks g a (r/Δ)) {l : ι} (hl : l ∈ g.A)
    (hb : g.b l = (g.anchor a.1 - g.m l)*t) : |g.b l| ≤ stretch M Δ*r := by
  have ht' := (Finset.mem_filter.mp ht).2.2
  calc
    |g.b l| = |g.anchor a.1 - g.m l| * |t| := by rw [hb,abs_mul]
    _ ≤ (2*M) * (r/Δ) :=
      mul_le_mul (gap_upper g hl _) ht' (abs_nonneg _) (by linarith [M_nonneg g])
    _ = (stretch M Δ - 1)*r := by unfold stretch; ring
    _ ≤ _ := by nlinarith

/-- Distinct marks on one anchor use distinct lines in each transverse slot. -/
theorem partner_injection {j i : Slot} (hji : j ≠ i) (hΔ : 0 < Δ)
    (Q : Finset ℝ) (T : Finset ι)
    (hc : ∀ t ∈ Q, ∃ l ∈ T, l ∈ g.A ∧ g.slot l = j ∧ g.b l = (g.anchor i-g.m l)*t) :
    Q.card ≤ T.card := by
  let f (x : Q) : ι := (hc x x.prop).choose
  have h (x : Q) : f x ∈ T ∧ f x ∈ g.A ∧ g.slot (f x) = j ∧
      g.b (f x) = (g.anchor i - g.m (f x)) * x.val := (hc x x.prop).choose_spec
  let F (x : Q) : T := ⟨f x,(h x).1⟩
  apply Finset.card_le_card_of_injective (f := F)
  intro x y hxy
  have eq : f x = f y := congrArg Subtype.val hxy
  have H := (h y).2.2.2; rw [← eq] at H
  have hd := gap_abs g (h x).2.1 (show g.slot (f x) ≠ i by rw [(h x).2.2.1]; exact hji)
  apply Subtype.ext; exact mul_left_cancel₀ (abs_pos.mp (hΔ.trans_le hd)) ((h x).2.2.2.symm.trans H)

theorem pass_partners {a b : Ray} (hs : Step a b) {r : ℝ} (hr : 0 ≤ r) (hΔ : 0 < Δ) :
    (rayMarks g a (r/Δ)).card ≤ (hits g b (stretch M Δ*r)).card := by
  obtain ⟨j,hj,hj',hs⟩ := hs
  apply partner_injection g hj hΔ
  intro t ht
  obtain ⟨l,hl,hlj,hb⟩ := g.partner a.1 t (Finset.mem_filter.mp ht).1 j hj
  refine ⟨l, ?_, hl, hlj, hb⟩
  refine Finset.mem_filter.mpr ⟨hl, hlj ▸ hj', ?_, bound_partner g hr ht hl hb⟩
  simp only [hlj, ← hs, hb, ori_slope_mul g hl hlj hj hΔ a.2 t]
  exact mul_pos (hΔ.trans_le (gap_abs g hl (hlj ▸ hj))) (Finset.mem_filter.mp ht).2.1

/-- One graph edge transfers a whole marked ray, with explicit losses. -/
theorem step_bound {B r : ℝ} (hB : 0 ≤ B) (hg : Good g B) (hΔ : 0 < Δ) (hr : 0 ≤ r)
    {a b : Ray} (hs : Step a b) :
    ((hits g a r).card : ℝ) + 1 ≤ (B+1)*((hits g b (stretch M Δ*r)).card + 1) := by
  have hc : ((rayMarks g a (r/Δ)).card : ℝ) ≤ (hits g b (stretch M Δ*r)).card := by
    exact_mod_cast pass_partners g hs hr hΔ
  have h := hit_to_mark g hB hg hΔ hr a
  have h' := mul_le_mul_of_nonneg_left hc hB
  nlinarith only [h,h',Nat.cast_nonneg (α:=ℝ) (hits g b (stretch M Δ*r)).card]

private theorem path_bound {B : ℝ} (hB : 0 ≤ B) (hg : Good g B) (hΔ : 0 < Δ)
    (n : ℕ) (a b : Ray) (h : Reach n a b) (r : ℝ) (hr : 0 ≤ r) :
    ((hits g a r).card : ℝ) + 1 ≤ (B+1)^n*((hits g b ((stretch M Δ)^n*r)).card + 1) := by
  induction n generalizing a r with
  | zero => obtain rfl := h; simp
  | succ n ih =>
    obtain ⟨c,hs,ht⟩ := h
    have hD := stretch_ge_one (M_nonneg g) hΔ.le
    have H := ih c ht (stretch M Δ*r) (mul_nonneg (by linarith) hr)
    have h' := mul_le_mul_of_nonneg_left H (by linarith : 0 ≤ B+1)
    calc
      _ ≤ _ := (step_bound g hB hg hΔ hr hs).trans h'
      _ = _ := by rw [pow_succ,pow_succ,mul_assoc ((stretch M Δ)^n)]; ring

/-- All signed rays are related after at most three such transfers. -/
theorem all_rays {B : ℝ} (hB : 0 ≤ B) (hg : Good g B) (hΔ : 0 < Δ)
    (a b : Ray) (r : ℝ) (hr : 0 ≤ r) :
    ((hits g a r).card : ℝ) + 1 ≤ (B+1)^3*((hits g b ((stretch M Δ)^3*r)).card + 1) :=
  path_bound g hB hg hΔ 3 a b (reaches a b) r hr

@[simp] theorem side_twice (i j : Slot) (s : Bool) : side i j (side i j s) = s := by
  by_cases h : j < i <;> simp [side,h]

theorem other_slot (j : Slot) : ∃ i : Slot, j ≠ i := by revert j; decide

/-- All non-root lines with small intercept appear on at least one of the eight rays. -/
def near (r : ℝ) : Finset ι := g.A.filter fun l => g.b l ≠ 0 ∧ |g.b l| ≤ r

theorem near_le (r : ℝ) : (near g r).card ≤ ∑ a : Ray, (hits g a r).card := by
  apply le_trans _ Finset.card_biUnion_le
  apply Finset.card_le_card
  intro l hl
  obtain ⟨hl,h0,hr⟩ := Finset.mem_filter.mp hl
  obtain ⟨i,hi⟩ := other_slot (g.slot l)
  have hp : ∃ s : Bool, 0 < ori s (g.b l) := by
    rcases lt_or_gt_of_ne h0 with h | h
    · exact ⟨false, by simpa [ori] using h⟩
    · exact ⟨true, by simpa [ori] using h⟩
  obtain ⟨s,hs⟩ := hp
  refine Finset.mem_biUnion.mpr ⟨(i,side i (g.slot l) s),Finset.mem_univ _,?_⟩
  simpa only [hits,Finset.mem_filter,side_twice] using And.intro hl ⟨hi,hs,hr⟩

/-- Uniformly transverse slope slot for a unit direction. -/
def speed (M Δ : ℝ) := min (1/4 : ℝ) (Δ*(1/(4*(M+1))))

theorem speed_pos (hM : 0 ≤ M) (hΔ : 0 < Δ) : 0 < speed M Δ := by unfold speed; positivity

private theorem choose_bin {x y : ℝ} (hnorm : x^2+y^2=1) (hΔ : 0 < Δ) :
    ∃ j : Slot, ∃ s : Bool, ∀ l ∈ g.A, g.slot l = j →
      speed M Δ ≤ ori s (y - g.m l * x) := by
  have hM := M_nonneg g
  let e : ℝ := 1/(4*(M+1))
  have he : 0 < e := by dsimp [e]; positivity
  have hMe : (M+1)*e=1/4 := by dsimp [e]; field_simp
  have he' : e ≤ 1/4 := by nlinarith [mul_nonneg hM he.le]
  have hsp : speed M Δ ≤ 1/4 := min_le_left ..
  have hsp' : speed M Δ ≤ Δ*e := min_le_right ..
  by_cases hs : |x| < e
  · have hx : x^2 ≤ 1/4 := by
      nlinarith [sq_abs x, abs_nonneg x, mul_self_le_mul_self (abs_nonneg x) (hs.le.trans he')]
    have hy : 1/2 ≤ |y| := by
      by_contra! h; nlinarith [sq_abs y, abs_nonneg y, mul_self_lt_mul_self (abs_nonneg y) h]
    have hb (l) (hl : l ∈ g.A) : |g.m l * x| ≤ 1/4 := by
      rw [abs_mul]
      have hh := mul_le_mul (g.bound_m l hl) hs.le (abs_nonneg x) hM
      nlinarith [he]
    by_cases hsign : 0 ≤ y
    · refine ⟨0,true,fun l hl _ => ?_⟩
      rw [abs_of_nonneg hsign] at hy; simp [ori]; linarith [hb l hl,le_abs_self (g.m l*x)]
    · refine ⟨0,false,fun l hl _ => ?_⟩
      rw [abs_of_neg (lt_of_not_ge hsign)] at hy
      simp [ori]; linarith [hb l hl,neg_le_abs (g.m l*x)]
  · have hlarge : e ≤ |x| := le_of_not_gt hs
    by_cases hx : 0 ≤ x
    · rw [abs_of_nonneg hx] at hlarge
      by_cases hz : 0 ≤ y - g.anchor 1*x
      · refine ⟨0,true,fun l hl hj => ?_⟩
        have gap := g.gap_lt 1 l hl (show g.slot l < 1 by rw [hj]; decide)
        have hb := mul_le_mul gap hlarge he.le (hΔ.le.trans gap)
        simp [ori]; nlinarith
      · refine ⟨2,false,fun l hl hj => ?_⟩
        have gap := g.lt_gap 1 l hl (show 1 < g.slot l by rw [hj]; decide)
        have hb := mul_le_mul gap hlarge he.le (hΔ.le.trans gap)
        simp [ori]; nlinarith
    · rw [abs_of_neg (lt_of_not_ge hx)] at hlarge
      by_cases hz : 0 ≤ y - g.anchor 1*x
      · refine ⟨2,true,fun l hl hj => ?_⟩
        have gap := g.lt_gap 1 l hl (show 1 < g.slot l by rw [hj]; decide)
        have hb := mul_le_mul gap hlarge he.le (hΔ.le.trans gap)
        simp [ori]; nlinarith
      · refine ⟨0,false,fun l hl hj => ?_⟩
        have gap := g.gap_lt 1 l hl (show g.slot l < 1 by rw [hj]; decide)
        have hb := mul_le_mul gap hlarge he.le (hΔ.le.trans gap)
        simp [ori]; nlinarith

theorem transverse_slot (w : E) (hw : w ≠ 0) (hΔ : 0 < Δ) :
    ∃ j : Slot, ∃ s : Bool, ∀ l ∈ g.A, g.slot l = j →
      speed M Δ ≤ ori s (d (g.m l) w) := by
  let u := NormedSpace.normalize w
  have hu : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    rw [← Fin.sum_univ_two (fun i => u.ofLp i ^ 2), ← EuclideanSpace.real_norm_sq_eq]
    simp [u,NormedSpace.norm_normalize hw]
  exact choose_bin g hu hΔ

/-- Small-angle aperture for using three transfers and one terminal jump. -/
def aperture (M Δ : ℝ) : ℝ := speed M Δ / (2*(stretch M Δ)^4)

theorem aperture_pos (hM : 0 ≤ M) (hΔ : 0 < Δ) : 0 < aperture M Δ := by
  have h := speed_pos hM hΔ
  have h' := stretch_ge_one hM hΔ.le
  unfold aperture; positivity

theorem aperture_le_speed (hM : 0 ≤ M) (hΔ : 0 < Δ) : aperture M Δ ≤ speed M Δ := by
  have h := stretch_ge_one hM hΔ.le
  have h4 : 1 ≤ (stretch M Δ)^4 := one_le_pow₀ h
  have hden : 1 ≤ 2*(stretch M Δ)^4 := by linarith
  exact div_le_self (speed_pos hM hΔ).le hden

@[simp] theorem ori_mul_left (s : Bool) (a x : ℝ) : ori s (a*x) = a * ori s x := by
  cases s <;> simp [ori]

private theorem signed_change (A : Finset ι) (m b : ι → ℝ) {l : ι} (hl : l ∈ A)
    (w : E) (s : Bool) (hb : 0 < ori s (b l)) (hx : ori s (b l) < ori s (height (m l) w)) :
    l ∈ changes A m b w := by
  apply (mem_changes_iff ..).mpr
  cases s <;> simp only [ori,Bool.false_eq_true,↓reduceIte] at hb hx
  · exact ⟨hl, Or.inr ⟨by linarith, by linarith⟩⟩
  · exact ⟨hl, Or.inl ⟨hb.le, hx⟩⟩

/-- Pick a terminal ray whose true marked partners are distinct transverse changes. -/
theorem terminal_ray (hΔ : 0 < Δ) (w : E) (hw : w ≠ 0) :
    ∃ a : Ray,
      (rayMarks g a ((stretch M Δ)^3*(aperture M Δ*‖w‖)/Δ)).card ≤
        (transverse g.A g.m g.b w (aperture M Δ)).card := by
  have hM := M_nonneg g
  have hD : 1 ≤ stretch M Δ := stretch_ge_one hM hΔ.le
  have hs := speed_pos hM hΔ
  have hη := aperture_pos hM hΔ
  have hη' := aperture_le_speed hM hΔ
  have hn := norm_pos_iff.mpr hw
  have hh : (2*(stretch M Δ)^4)*(aperture M Δ) = speed M Δ :=
    mul_div_cancel₀ _ (by positivity)
  have heq : stretch M Δ*((stretch M Δ)^3*(aperture M Δ*‖w‖)) = (speed M Δ/2)*‖w‖ := by
    calc
      _ = ((2*(stretch M Δ)^4)*aperture M Δ)/2 * ‖w‖ := by ring
      _ = _ := by rw [hh]
  obtain ⟨j,s,hj⟩ := transverse_slot g w hw hΔ
  obtain ⟨i,hi⟩ := other_slot j
  let p := side i j s
  let a : Ray := (i,p)
  refine ⟨a, partner_injection g hi hΔ _ _ ?_⟩
  intro t ht
  obtain ⟨l,hl,hlj,hb⟩ := g.partner i t (Finset.mem_filter.mp ht).1 j hi
  refine ⟨l, ?_, hl, hlj, hb⟩
  have hpos : 0 < ori s (g.b l) := by
    rw [hb, ← side_twice i j s, ori_slope_mul g hl hlj hi hΔ]
    exact mul_pos (hΔ.trans_le (gap_abs g hl (hlj ▸ hi))) (Finset.mem_filter.mp ht).2.1
  have hsmall := bound_partner g (a := a) (by positivity : 0 ≤ (stretch M Δ)^3*(aperture M Δ*‖w‖)) ht hl hb
  rw [heq] at hsmall
  have hsp := hj l hl hlj
  apply (mem_transverse_iff ..).mpr
  refine ⟨signed_change g.A g.m g.b hl w s hpos ?_, hη'.trans (hsp.trans (ori_le_abs ..))⟩
  rw [height_eq_norm_mul_d,ori_mul_left]
  have := ori_le_abs s (g.b l)
  linarith [mul_le_mul_of_nonneg_left hsp hn.le,mul_pos hs hn]

private theorem hits_to_trans (hΔ : 0 < Δ) {B : ℝ} (hB : 0 ≤ B) (hg : Good g B)
    (w : E) (hw : w ≠ 0) (a : Ray) :
    ((hits g a (aperture M Δ*‖w‖)).card : ℝ) ≤
      (B+1)^4*((transverse g.A g.m g.b w (aperture M Δ)).card + 1) := by
  let r := aperture M Δ*‖w‖
  let D := stretch M Δ
  have hη := aperture_pos (M_nonneg g) hΔ
  have hr : 0 ≤ r := mul_nonneg hη.le (norm_nonneg _)
  have hD : 1 ≤ D := stretch_ge_one (M_nonneg g) hΔ.le
  let T := (transverse g.A g.m g.b w (aperture M Δ)).card
  obtain ⟨b,hb⟩ := terminal_ray g hΔ w hw
  have hcast : ((rayMarks g b (D^3*r/Δ)).card : ℝ) ≤ T := by exact_mod_cast hb
  have hconv := hit_to_mark g hB hg hΔ (by positivity : 0 ≤ D^3*r) b
  have hc : ((hits g b (D^3*r)).card : ℝ) + 1 ≤ (B+1)*((T:ℝ)+1) := by
    have := mul_le_mul_of_nonneg_left hcast hB
    nlinarith only [hconv,this,Nat.cast_nonneg (α:=ℝ) T]
  have hpath := all_rays g hB hg hΔ a b r hr
  calc
    ((hits g a r).card : ℝ) ≤ (hits g a r).card + 1 := by linarith
    _ ≤ _ := hpath
    _ ≤ (B+1)^3*((B+1)*((T:ℝ)+1)) := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by dsimp [T]; ring

/-- Total number of non-root near-intercept lines is bounded by the transverse changes. -/
theorem near_to_trans (hΔ : 0 < Δ) {B : ℝ} (hB : 0 ≤ B) (hg : Good g B)
    (w : E) (hw : w ≠ 0) :
    ((near g (aperture M Δ*‖w‖)).card : ℝ) ≤
      8*(B+1)^4*((transverse g.A g.m g.b w (aperture M Δ)).card + 1) := by
  calc
    _ ≤ ∑ a : Ray, ((hits g a (aperture M Δ*‖w‖)).card : ℝ) := by exact_mod_cast near_le g _
    _ ≤ ∑ _a : Ray, (B+1)^4*((transverse g.A g.m g.b w (aperture M Δ)).card+1) :=
      Finset.sum_le_sum fun a _ => hits_to_trans g hΔ hB hg w hw a
    _ = _ := by simp [Ray,Slot]; ring

/-- Count of all endpoint changes from the eight-ray frequency hypothesis.
`J` bounds the number of lines through the root (`4` in the capped input). -/
theorem count_bound (hΔ : 0 < Δ) {B J : ℝ} (hB : 0 ≤ B) (hg : Good g B)
    (hJ : ((g.A.filter fun l => g.b l = 0).card : ℝ) ≤ J) (w : E) :
    CountBound g.A g.m g.b w (aperture M Δ) (8*(B+1)^4+1) (J+8*(B+1)^4) := by
  by_cases hw : w = 0
  · subst w
    simp [CountBound,changes,transverse]
    linarith [Nat.cast_nonneg (α:=ℝ) (g.A.filter fun l => g.b l=0).card,
      pow_nonneg (by linarith : 0 ≤ B+1) 4]
  let η := aperture M Δ
  let T := transverse g.A g.m g.b w η
  let Z := g.A.filter fun l => g.b l = 0
  let N := near g (η*‖w‖)
  have hsub : changes g.A g.m g.b w ⊆ (Z ∪ N) ∪ T := by
    intro l hl
    obtain ⟨hlA,hcases⟩ := (mem_changes_iff ..).mp hl
    by_cases h0 : g.b l = 0
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hlA,h0⟩))
    by_cases hD : η ≤ |d (g.m l) w|
    · exact Finset.mem_union_right _ ((mem_transverse_iff ..).mpr ⟨hl,hD⟩)
    apply Finset.mem_union_left; apply Finset.mem_union_right
    refine Finset.mem_filter.mpr ⟨hlA,h0,?_⟩
    have hk : |g.b l| ≤ |height (g.m l) w| := by
      rcases hcases with ⟨h,h'⟩ | ⟨h,h'⟩
      · rw [abs_of_nonneg h,abs_of_pos (h.trans_lt h')]; exact h'.le
      · rw [abs_of_neg h, abs_of_neg (h'.trans_lt h)]; linarith
    rw [height_eq_norm_mul_d,abs_mul,abs_of_nonneg (norm_nonneg w)] at hk
    exact hk.trans (by rw [mul_comm η]; exact mul_le_mul_of_nonneg_left (le_of_not_ge hD) (norm_nonneg w))
  have hc : (changes g.A g.m g.b w).card ≤ Z.card+N.card+T.card :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le ..).trans
      (Nat.add_le_add_right (Finset.card_union_le ..) _))
  have hcast : ((changes g.A g.m g.b w).card : ℝ) ≤ Z.card+N.card+T.card := by exact_mod_cast hc
  have hnear : (N.card : ℝ) ≤ 8*(B+1)^4*((T.card:ℝ)+1) := near_to_trans g hΔ hB hg w hw
  change _ ≤ (8*(B+1)^4+1)*T.card+(J+8*(B+1)^4)
  change (Z.card : ℝ) ≤ J at hJ
  linarith only [hcast,hJ,hnear]

end EightRayPropagation5
