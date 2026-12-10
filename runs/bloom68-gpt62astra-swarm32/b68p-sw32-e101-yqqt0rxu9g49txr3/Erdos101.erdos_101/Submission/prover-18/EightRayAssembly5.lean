import Submission.EightRayPropagation5
import Submission.IntervalControl32

/-!
# Finite four-slot incidence data to strict-rank angles

`Config` describes the original, untranslated plane. `events` may be a selected
roster of true fourfolds; every mark used by propagation is drawn from this
original roster, not from its frequency-selected subset. Crossing flags count
*line labels*, even when their intersection abscissas are tied.
-/

noncomputable section
open scoped BigOperators InnerProductSpace Classical
open EightRayAngle5 EightRayPropagation5
open Erdos101.IntervalControl (Regular crossing)

namespace EightRayAssembly5

variable {ι α : Type*} {M Δ : ℝ}

/-- Incidence in physical coordinates. -/
abbrev OnLine (m b : ι → ℝ) (l : ι) (z : E) : Prop := z 1 = m l * z 0 + b l

/-- The physical no-five condition (in its five-label subset formulation) gives
exactly the needed cardinal cap. This works on any line subfamily of the input. -/
theorem cap_of_no_five (A : Finset ι) (m b : ι → ℝ) (z : E)
    (h : ∀ S ⊆ A, S.card = 5 → ¬ ∀ l ∈ S, OnLine m b l z) :
    (A.filter fun l => OnLine m b l z).card ≤ 4 := by
  by_contra! hc
  obtain ⟨S, hs, hS⟩ := Finset.exists_subset_card_eq (show 5 ≤ _ from hc)
  exact h S (hs.trans (Finset.filter_subset ..)) hS fun l hl => (Finset.mem_filter.mp (hs hl)).2

/-- A named finite event roster and a separated, ordered four-slot family of
actual graphical lines. Only the names of *events* must be distinct in physical
coordinates. No globally injective projection or distinct crossing positions
are assumed. The cap is on all actual labels through the event. -/
structure Config (ι α : Type*) (M Δ : ℝ) where
  A : Finset ι
  events : Finset α
  m : ι → ℝ
  b : ι → ℝ
  slot : ι → Slot
  pos : α → E
  pos_inj : Set.InjOn pos (events : Set α)
  bound_m : ∀ l ∈ A, |m l| ≤ M
  gap : ∀ l ∈ A, ∀ k ∈ A, slot l < slot k → Δ ≤ m k - m l
  four : ∀ p ∈ events, ∀ i : Slot, ∃ l ∈ A, slot l = i ∧ OnLine m b l (pos p)
  cap4 : ∀ p ∈ events, (A.filter fun l => OnLine m b l (pos p)).card ≤ 4

/-- Recenter the *intercepts*, keeping every normal and its strict orientation. -/
def translatedB (m b : ι → ℝ) (z : E) (l : ι) : ℝ := b l - height (m l) z

theorem translatedB_eq_zero_iff (m b : ι → ℝ) (z : E) (l : ι) :
    translatedB m b z l = 0 ↔ OnLine m b l z := by
  unfold translatedB height OnLine; constructor <;> intro h <;> linarith

/-- The ratio in `flags` is the old intersection abscissa minus the root abscissa.
The equality is only used when the two slopes really are distinct. -/
theorem translated_crossing {m b : ι → ℝ} {k l : ι} {z : E}
    (hk : OnLine m b k z) (hkl : m k ≠ m l) :
    translatedB m b z l / (m k - m l) = crossing m b k l - z 0 := by
  unfold translatedB height crossing
  rw [hk]
  field_simp [sub_ne_zero.mpr hkl]
  ring

namespace Config
variable (D : Config ι α M Δ)

/-- All true events incident with `l` before frequency selection. -/
def roster (l : ι) : Finset α := D.events.filter fun p => OnLine D.m D.b l (D.pos p)

theorem roster_x_inj (l : ι) : Set.InjOn (fun p => (D.pos p) 0) (D.roster l : Set α) := by
  intro e he f hf hx
  obtain ⟨he0, he1⟩ := Finset.mem_filter.mp he
  obtain ⟨hf0, hf1⟩ := Finset.mem_filter.mp hf
  apply D.pos_inj he0 hf0
  apply PiLp.ext
  intro i; fin_cases i
  · exact hx
  · change (D.pos e) 0 = (D.pos f) 0 at hx
    exact he1.trans ((congrArg (fun t => D.m l * t + D.b l) hx).trans hf1.symm)

/-- One of the actual incident labels in each slot; no inhabitant is required
to choose a label outside the finite event roster. -/
def anchorLabel (p : α) (hp : p ∈ D.events) (i : Slot) : ι := (D.four p hp i).choose

theorem anchor_spec (p : α) (hp : p ∈ D.events) (i : Slot) :
    D.anchorLabel p hp i ∈ D.A ∧ D.slot (D.anchorLabel p hp i) = i ∧
      OnLine D.m D.b (D.anchorLabel p hp i) (D.pos p) := (D.four p hp i).choose_spec

/-- Root in its own translated chart: image the ORIGINAL event roster on each
anchor by `x_e-x_p`; all transverse partners come from the actual slot incidences. -/
def root (p : α) (hp : p ∈ D.events) : Root ι M Δ where
  A := D.A
  slot := D.slot
  m := D.m
  b := translatedB D.m D.b (D.pos p)
  anchor i := D.m (D.anchorLabel p hp i)
  bound_m := D.bound_m
  bound_anchor i := D.bound_m _ (D.anchor_spec p hp i).1
  gap_lt i l hl hs := D.gap l hl _ (D.anchor_spec p hp i).1 (by rwa [(D.anchor_spec p hp i).2.1])
  lt_gap i l hl hs := D.gap _ (D.anchor_spec p hp i).1 l hl (by rwa [(D.anchor_spec p hp i).2.1])
  marks i := (D.roster (D.anchorLabel p hp i)).image (fun e => (D.pos e) 0 - (D.pos p) 0)
  partner := by
    intro i x hx j _
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨he0, hei⟩ := Finset.mem_filter.mp he
    obtain ⟨l, hl, hj, hel⟩ := D.four e he0 j
    refine ⟨l, hl, hj, ?_⟩
    have hpi := (D.anchor_spec p hp i).2.2
    unfold translatedB height
    unfold OnLine at hpi hei hel
    linear_combination -hpi + hei - hel

/-- Exactly the physical incident labels, not just the four chosen witnesses. -/
theorem root_zero_labels (p : α) (hp : p ∈ D.events) :
    ((D.root p hp).A.filter fun l => (D.root p hp).b l = 0) =
      (D.A.filter fun l => OnLine D.m D.b l (D.pos p)) := by
  change (D.A.filter fun l => translatedB D.m D.b (D.pos p) l = 0) = _
  simp only [translatedB_eq_zero_iff]

theorem root_cap (p : α) (hp : p ∈ D.events) :
    ((((D.root p hp).A.filter fun l => (D.root p hp).b l = 0).card : ℝ)) ≤ 4 := by
  rw [D.root_zero_labels p hp]; exact_mod_cast D.cap4 p hp

end Config

/-- A recentered signed closed segment is exactly its physical interval,
including both endpoints and the degenerate segment. -/
theorem sub_mem_segment (x c t : ℝ) :
    x - c ∈ Set.uIcc 0 t ↔ x ∈ Set.uIcc c (c+t) := by
  simp only [Set.mem_uIcc, sub_le_iff_le_add, le_sub_iff_add_le, zero_add, add_comm t c]

/-- Use *both* halves of the original weak-type conclusion, for any endpoint. -/
theorem regular_segment {β : Type*} {S : Finset α} {V : Finset β}
    {x : α → ℝ} {y : β → ℝ} {C : ℕ} {p : α} (h : Regular S V x y C p) (u : ℝ) :
    (V.filter fun l => y l ∈ Set.uIcc (x p) u).card ≤
      C * (S.filter fun e => x e ∈ Set.uIcc (x p) u).card := by
  rcases le_total (x p) u with hl | hr
  · simpa only [Set.uIcc_of_le hl, Set.mem_Icc, Erdos101.IntervalControl.count] using h.1 u hl
  · simpa only [Set.uIcc_of_ge hr, Set.mem_Icc, Erdos101.IntervalControl.count] using h.2 u hr

namespace Config
variable (D : Config ι α M Δ)

/-- No true-event multiplicity is lost when passing to the set of abscissa differences. -/
theorem closedMarks_card (p : α) (hp : p ∈ D.events) (a : Ray) (R : ℝ) :
    (closedMarks (D.root p hp) a R).card =
      ((D.roster (D.anchorLabel p hp a.1)).filter fun e =>
        (D.pos e) 0 ∈ Set.uIcc ((D.pos p) 0) ((D.pos p) 0 + ori a.2 R)).card := by
  change (((D.roster _).image (fun e => (D.pos e) 0 - (D.pos p) 0)).filter
    (fun t => t ∈ Set.uIcc 0 (ori a.2 R))).card = _
  rw [Finset.filter_image, Finset.card_image_of_injOn]
  · simp only [sub_mem_segment]
  · intro e he f hf hx
    exact D.roster_x_inj _ (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp hf).1 (sub_left_inj.mp hx)

/-- `flags` counts only transverse slots. These labels are nonparallel to the
anchor and are a subset of precisely the physical interval labels controlled by f325. -/
theorem flags_subset (hΔ : 0 < Δ) (p : α) (hp : p ∈ D.events) (a : Ray) (R : ℝ) :
    let k := D.anchorLabel p hp a.1
    flags (D.root p hp) a R ⊆
      (D.A.filter fun l => D.m l ≠ D.m k).filter fun l =>
        crossing D.m D.b k l ∈ Set.uIcc ((D.pos p) 0) ((D.pos p) 0 + ori a.2 R) := by
  dsimp only
  let k := D.anchorLabel p hp a.1
  intro l hl
  obtain ⟨hlA, hslot, hx⟩ := Finset.mem_filter.mp hl
  have hgap := gap_abs (D.root p hp) hlA hslot
  change Δ ≤ |D.m k - D.m l| at hgap
  have hn : D.m k ≠ D.m l := fun h => by simpa [h] using hΔ.trans_le hgap
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hlA, hn.symm⟩, ?_⟩
  change translatedB D.m D.b (D.pos p) l / (D.m k - D.m l) ∈ _ at hx
  rw [translated_crossing (D.anchor_spec p hp a.1).2.2 hn] at hx
  exact (sub_mem_segment ..).mp hx

/-- The simultaneous f325 conclusion implies `Good` with no hypothesis on
any individual ray, radius or crossing multiplicity. -/
theorem good_of_regular (hΔ : 0 < Δ) (p : α) (hp : p ∈ D.events) (C : ℕ)
    (h : ∀ k ∈ D.A, p ∈ D.roster k → Regular (D.roster k) (D.A.filter fun l => D.m l ≠ D.m k)
      (fun e => (D.pos e) 0) (crossing D.m D.b k) C p) : Good (D.root p hp) (C : ℝ) := by
  intro a R _
  let k := D.anchorLabel p hp a.1
  obtain ⟨hk, _, hki⟩ := D.anchor_spec p hp a.1
  have hr := h k hk (Finset.mem_filter.mpr ⟨hp, hki⟩)
  have hc := regular_segment hr ((D.pos p) 0 + ori a.2 R)
  rw [D.closedMarks_card p hp a R]
  exact_mod_cast (Finset.card_le_card (D.flags_subset hΔ p hp a R)).trans hc

end Config

/-- Uniform constants of the frozen count theorem, with the physical cap four. -/
def countK (C : ℕ) : ℝ := 8*((C : ℝ)+1)^4+1

def countL (C : ℕ) : ℝ := 4+8*((C : ℝ)+1)^4

/-- Frequency selection is made once for the entire family and all endpoints. -/
theorem dense_good (D : Config ι α M Δ) (hΔ : 0 < Δ) (C : ℕ) :
    ∃ (G : Finset α) (hG : G ⊆ D.events), C * (D.events.card - G.card) ≤ 2 * D.A.card^2 ∧
      ∀ p (hp : p ∈ G), Good (D.root p (hG hp)) (C : ℝ) := by
  obtain ⟨G, hG, hcost, hreg⟩ := Erdos101.IntervalControl.line_regular_roots
    D.A D.events D.m D.b (fun e => (D.pos e) 0) D.roster C
  exact ⟨G, hG, hcost, fun p hp => D.good_of_regular hΔ p (hG hp) C (hreg p hp)⟩

/-- Plain, nondependent output: one large `G`, and the actual `CountBound` for
all displacement vectors in each translated chart. -/
theorem dense_count (D : Config ι α M Δ) (hΔ : 0 < Δ) (C : ℕ) :
    ∃ G ⊆ D.events, C * (D.events.card - G.card) ≤ 2 * D.A.card^2 ∧
      ∀ p ∈ G, ∀ v : E, CountBound D.A D.m (translatedB D.m D.b (D.pos p)) v
        (aperture M Δ) (countK C) (countL C) := by
  obtain ⟨G,hG,hcost,hgood⟩ := dense_good D hΔ C
  refine ⟨G, hG, hcost, fun p hp v => ?_⟩
  exact count_bound (D.root p (hG hp)) hΔ (Nat.cast_nonneg C) (hgood p hp) (D.root_cap p (hG hp)) v

/-- Exact even at a tie: translating the origin changes neither strict test. -/
theorem flag_translate (m b : ι → ℝ) (p z : E) (l : ι) :
    flag (m l) (translatedB m b p l) (z-p) = flag (m l) (b l) z := by
  have hh : height (m l) (z-p) = height (m l) z - height (m l) p := by
    simp only [height, PiLp.sub_apply]; ring
  simp only [flag, translatedB, hh, sub_lt_sub_iff_right]

/-- In fact the two rank values are equal, not merely their increments. -/
theorem rank_translate (A : Finset ι) (m b q : ι → ℝ) (p z : E) :
    rank A m (translatedB m b p) q (z-p) = rank A m b q z := by
  simp only [rank, flag_translate]

theorem rank_translate_zero (A : Finset ι) (m b q : ι → ℝ) (p : E) :
    rank A m (translatedB m b p) q 0 = rank A m b q p := by
  simpa only [sub_self] using rank_translate A m b q p p

/-- Positive physical angle and offset constants, independent of the intercepts,
roster sizes and root. `Q` is the upper bound of the normal weights. -/
def angleDelta (c Q M Δ : ℝ) (C : ℕ) : ℝ := delta c Q M (aperture M Δ) (countK C)

def angleOffset (Q M : ℝ) (C : ℕ) : ℝ := offset Q M (countL C)

theorem countK_nonneg (C : ℕ) : 0 ≤ countK C := by unfold countK; positivity

theorem countL_nonneg (C : ℕ) : 0 ≤ countL C := by unfold countL; positivity

theorem angleDelta_pos {c Q : ℝ} (hc : 0 < c) (hM : 0 ≤ M) (hΔ : 0 < Δ) (C : ℕ) :
    0 < angleDelta c Q M Δ C := delta_pos hc (aperture_pos hM hΔ) (countK_nonneg C)

theorem angleOffset_pos (Q M : ℝ) (C : ℕ) : 0 < angleOffset Q M C := offset_pos (countL_nonneg C)

/-- Notation only: this expands to the physical, strict-rank secant inequality
for *every* physical endpoint. -/
abbrev AngleAt (F : E → E) (p : E) (δ k : ℝ) : Prop := ∀ w : E,
  δ * ‖w-p‖ * (‖F w - F p‖ - k) ≤ ⟪F w - F p, w-p⟫_ℝ

/-- Per-root weighted angle from the assembled count. -/
theorem physical_rank_angle (A : Finset ι) (m b q : ι → ℝ) (p : E) {c Q : ℝ} (C : ℕ)
    (hc : 0 < c) (hM : 0 ≤ M) (hΔ : 0 < Δ) (hm : ∀ l ∈ A, |m l| ≤ M)
    (hq : ∀ l ∈ A, c ≤ q l ∧ q l ≤ Q)
    (hcount : ∀ v : E, CountBound A m (translatedB m b p) v (aperture M Δ) (countK C) (countL C)) :
    AngleAt (rank A m b q) p (angleDelta c Q M Δ C) (angleOffset Q M C) := by
  intro w
  simpa only [angleDelta, angleOffset, rank_translate, rank_translate_zero] using
    rank_angle A m (translatedB m b p) q (w-p) hc (aperture_pos hM hΔ) (countK_nonneg C) hq hm (hcount _)

/-- Unit normals, in precisely the same physical chart and for the same count. -/
theorem physical_rank_angle_unit (A : Finset ι) (m b : ι → ℝ) (p : E) (C : ℕ)
    (hM : 0 ≤ M) (hΔ : 0 < Δ) (hm : ∀ l ∈ A, |m l| ≤ M)
    (hcount : ∀ v : E, CountBound A m (translatedB m b p) v (aperture M Δ) (countK C) (countL C)) :
    AngleAt (rank A m b (fun l => unitWeight (m l))) p (angleDelta (unitWeight M) 1 M Δ C)
      (angleOffset 1 M C) := by
  intro w
  simpa only [angleDelta, angleOffset, rank_translate, rank_translate_zero] using
    rank_angle_unit A m (translatedB m b p) (w-p) (aperture_pos hM hΔ) (countK_nonneg C) hm (hcount _)

/-- Large rank distances, allowing both rank values to be perturbed. The
threshold uses the *actual* rank-space points `a,z`, not the strict ranks. -/
theorem physical_rank_angle_large (A : Finset ι) (m b q : ι → ℝ) (p w a z : E)
    {c Q E0 E1 : ℝ} (C : ℕ) (hc : 0 < c) (hM : 0 ≤ M) (hΔ : 0 < Δ)
    (hm : ∀ l ∈ A, |m l| ≤ M) (hq : ∀ l ∈ A, c ≤ q l ∧ q l ≤ Q)
    (hcount : CountBound A m (translatedB m b p) (w-p) (aperture M Δ) (countK C) (countL C))
    (ha : ‖a - rank A m b q p‖ ≤ E0) (hz : ‖z - rank A m b q w‖ ≤ E1)
    (hfar : 2 * errorOffset (angleDelta c Q M Δ C) (angleOffset Q M C) E0 E1 ≤ ‖z-a‖) :
    (angleDelta c Q M Δ C / 2) * ‖w-p‖ * ‖z-a‖ ≤ ⟪z-a, w-p⟫_ℝ := by
  apply rank_angle_large A m (translatedB m b p) q (w-p) a z hc (aperture_pos hM hΔ)
    (countK_nonneg C) hq hm hcount _ _ hfar
  · rwa [rank_translate_zero]
  · rwa [rank_translate]

/-- One may choose the event subset BEFORE the positive weights, which need not
be identical within a slot. -/
theorem dense_weighted_angle (D : Config ι α M Δ) (hΔ : 0 < Δ) (C : ℕ) :
    ∃ G ⊆ D.events, C * (D.events.card - G.card) ≤ 2 * D.A.card^2 ∧
      ∀ p ∈ G, ∀ (q : ι → ℝ) (c Q : ℝ), 0 < c → (∀ l ∈ D.A, c ≤ q l ∧ q l ≤ Q) →
        AngleAt (rank D.A D.m D.b q) (D.pos p) (angleDelta c Q M Δ C) (angleOffset Q M C) := by
  obtain ⟨G, hG, hcost, hcount⟩ := dense_count D hΔ C
  exact ⟨G, hG, hcost, fun p hp q c Q hc hq => physical_rank_angle D.A D.m D.b q (D.pos p) C
    hc (M_nonneg (D.root p (hG hp))) hΔ D.bound_m hq (hcount p hp)⟩

/-- Dedicated Euclidean unit-normal form. -/
theorem dense_unit_angle (D : Config ι α M Δ) (hΔ : 0 < Δ) (C : ℕ) :
    ∃ G ⊆ D.events, C * (D.events.card - G.card) ≤ 2 * D.A.card^2 ∧
      ∀ p ∈ G, AngleAt (rank D.A D.m D.b (fun l => unitWeight (D.m l))) (D.pos p)
        (angleDelta (unitWeight M) 1 M Δ C) (angleOffset 1 M C) := by
  obtain ⟨G, hG, hcost, hcount⟩ := dense_count D hΔ C
  exact ⟨G, hG, hcost, fun p hp => physical_rank_angle_unit D.A D.m D.b (D.pos p) C
    (M_nonneg (D.root p (hG hp))) hΔ D.bound_m (hcount p hp)⟩

/-- Raw graphical normals `(-m_l,1)`, with the strict test `b_l < y-m_l*x`. -/
abbrev rawRank (A : Finset ι) (m b : ι → ℝ) : E → E := rank A m b (fun _ => 1)

abbrev rawDelta (M Δ : ℝ) (C : ℕ) : ℝ := angleDelta 1 1 M Δ C

abbrev rawOffset (M : ℝ) (C : ℕ) : ℝ := angleOffset 1 M C

theorem rawDelta_pos (hM : 0 ≤ M) (hΔ : 0 < Δ) (C : ℕ) : 0 < rawDelta M Δ C :=
  angleDelta_pos one_pos hM hΔ C

theorem rawOffset_pos (M : ℝ) (C : ℕ) : 0 < rawOffset M C := angleOffset_pos 1 M C

/-- The strict filter form used by physical rank potentials: no tie/symmetrization term. -/
theorem rawRank_eq_filter (A : Finset ι) (m b : ι → ℝ) (z : E) :
    rawRank A m b z = ∑ l ∈ A.filter (fun l => b l < ⟪(!₂[-m l, 1] : E), z⟫_ℝ),
      (!₂[-m l, 1] : E) := by
  have h (l : ι) : ⟪(!₂[-m l, 1] : E), z⟫_ℝ = height (m l) z := by
    simpa only [normal, one_smul, one_mul] using inner_normal (m l) 1 z
  rw [rawRank, rank, Finset.sum_filter]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hlt : b l < height (m l) z <;> simp [h, hlt, flag, normal]

/-- **Physical raw strict-rank angle on a dense set of roots.** The same `G`
works for every physical endpoint including ties and the root itself. -/
theorem dense_raw_angle (D : Config ι α M Δ) (hΔ : 0 < Δ) (C : ℕ) :
    ∃ G ⊆ D.events, C * (D.events.card - G.card) ≤ 2 * D.A.card^2 ∧
      ∀ p ∈ G, ∀ w : E,
        rawDelta M Δ C * ‖w-D.pos p‖ * (‖rawRank D.A D.m D.b w - rawRank D.A D.m D.b (D.pos p)‖ - rawOffset M C) ≤
          ⟪rawRank D.A D.m D.b w - rawRank D.A D.m D.b (D.pos p), w-D.pos p⟫_ℝ := by
  obtain ⟨G, hG, hcost, hh⟩ := dense_weighted_angle D hΔ C
  exact ⟨G, hG, hcost, fun p hp => hh p hp (fun _ => 1) 1 1 one_pos (fun _ _ => ⟨le_rfl, le_rfl⟩)⟩

/-- Cardinal arithmetic separating the geometric count from the choice of
frequency threshold. -/
theorem half_of_loss {C n e g : ℕ} (hC : 0 < C) (hg : g ≤ e) (hloss : C*(e-g) ≤ 2*n^2)
    (hbudget : 4*n^2 ≤ C*e) : e ≤ 2*g := by
  have hadd : C*(e-g) + C*g = C*e := by rw [← Nat.mul_add, Nat.sub_add_cancel hg]
  apply Nat.le_of_mul_le_mul_left (c := C) _ hC
  rw [show C*(2*g) = 2*(C*g) by ring]
  omega

/-- **Uniform dense form.** For a fixed positive input density `ρ`, the two
positive constants are chosen *before* the entire incidence family. At least
half the original true events remain. -/
theorem uniform_dense_raw_angle (M Δ ρ : ℝ) (hM : 0 ≤ M) (hΔ : 0 < Δ) (hρ : 0 < ρ) :
    ∃ δ > (0 : ℝ), ∃ k > (0 : ℝ), ∀ D : Config ι α M Δ,
      ρ * (D.A.card : ℝ)^2 ≤ D.events.card →
      ∃ G ⊆ D.events, D.events.card ≤ 2 * G.card ∧ ∀ p ∈ G,
        AngleAt (rawRank D.A D.m D.b) (D.pos p) δ k := by
  obtain ⟨C, hC⟩ := exists_nat_gt (4/ρ)
  have hCpos : 0 < C := by exact_mod_cast (lt_trans (div_pos (by norm_num) hρ) hC)
  have hmul : (4 : ℝ) ≤ (C : ℝ) * ρ := (div_le_iff₀ hρ).mp hC.le
  refine ⟨rawDelta M Δ C, rawDelta_pos hM hΔ C, rawOffset M C, rawOffset_pos M C, ?_⟩
  intro D hd
  obtain ⟨G, hG, hcost, hangle⟩ := dense_raw_angle D hΔ C
  refine ⟨G, hG, half_of_loss hCpos (Finset.card_le_card hG) hcost ?_, hangle⟩
  exact_mod_cast (calc
    (4 : ℝ) * (D.A.card : ℝ)^2 ≤ ((C : ℝ)*ρ) * (D.A.card : ℝ)^2 := by gcongr
    _ = (C : ℝ)*(ρ*(D.A.card : ℝ)^2) := mul_assoc ..
    _ ≤ (C : ℝ)*D.events.card := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg C))

/-- Embed pair coordinates with the Euclidean (rather than product/sup) norm. -/
def plane (z : ℝ × ℝ) : E := !₂[z.1, z.2]

theorem plane_injective : Function.Injective plane := by
  intro z w h
  exact Prod.ext (by simpa [plane] using congrArg (fun v : E => v 0) h)
    (by simpa [plane] using congrArg (fun v : E => v 1) h)

/-- Constructor with no named-event bookkeeping: abscissas are automatically
injective on each physical line, not necessarily across the whole roster. -/
def Config.ofPairs (A : Finset ι) (T : Finset (ℝ × ℝ)) (m b : ι → ℝ) (slot : ι → Slot)
    (hm : ∀ l ∈ A, |m l| ≤ M) (hgap : ∀ l ∈ A, ∀ k ∈ A, slot l < slot k → Δ ≤ m k - m l)
    (hfour : ∀ p ∈ T, ∀ i : Slot, ∃ l ∈ A, slot l = i ∧ p.2 = m l*p.1 + b l)
    (hcap : ∀ p ∈ T, (A.filter fun l => p.2 = m l*p.1 + b l).card ≤ 4) : Config ι (ℝ × ℝ) M Δ where
  A := A
  events := T
  m := m
  b := b
  slot := slot
  pos := plane
  pos_inj := plane_injective.injOn
  bound_m := hm
  gap := hgap
  four := hfour
  cap4 := hcap

/-- Direct pair-coordinate API, with no `Root`, `Good`, `Regular`, `CountBound`,
rank-potential, or endpoint-discrepancy hypotheses. -/
theorem dense_raw_angle_pairs (A : Finset ι) (T : Finset (ℝ × ℝ)) (m b : ι → ℝ) (slot : ι → Slot)
    (hΔ : 0 < Δ) (hm : ∀ l ∈ A, |m l| ≤ M)
    (hgap : ∀ l ∈ A, ∀ k ∈ A, slot l < slot k → Δ ≤ m k - m l)
    (hfour : ∀ p ∈ T, ∀ i : Slot, ∃ l ∈ A, slot l = i ∧ p.2 = m l*p.1 + b l)
    (hcap : ∀ p ∈ T, (A.filter fun l => p.2 = m l*p.1 + b l).card ≤ 4) (C : ℕ) :
    ∃ G ⊆ T, C * (T.card-G.card) ≤ 2*A.card^2 ∧ ∀ p ∈ G, ∀ w : E,
      rawDelta M Δ C * ‖w-plane p‖ * (‖rawRank A m b w - rawRank A m b (plane p)‖ - rawOffset M C) ≤
        ⟪rawRank A m b w - rawRank A m b (plane p), w-plane p⟫_ℝ :=
  dense_raw_angle (Config.ofPairs A T m b slot hm hgap hfour hcap) hΔ C

end EightRayAssembly5
