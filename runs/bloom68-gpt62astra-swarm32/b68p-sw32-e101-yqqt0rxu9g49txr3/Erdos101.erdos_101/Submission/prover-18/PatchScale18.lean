import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-!
# Physical normalization of a finite graph-line patch

`Physical` has the Euclidean metric; `Plane` has the **max** product metric. Index `0` is
horizontal, `1` vertical; graph parameters are `(slope, vertical intercept)`. A `Frame`
acts on the entire point plane and the entire parameter plane by two different bijections.
The optional motion after scaling is an **active** translation, not a change of origin.

Use `normalize_sites` with `t = 0` for the centered patch. For an unlabelled finset of
physical sites use `pos = id`; otherwise only injectivity *on* the selected IDs is needed.
The roster of line IDs is unchanged, even for repeated parameters; `Frame.card_graphs`
separately counts distinct actual graphs. `Frame.fourAt_iff` uses distinct *parameters*,
not merely distinct IDs. For the finite-window interface, take its line type to be the
roster subtype and its event type to be the selected site subtype if necessary.
-/

namespace Erdos101.PatchScale18
noncomputable section

abbrev Physical := EuclideanSpace ℝ (Fin 2)
abbrev Plane := ℝ × ℝ
abbrev GraphLine := ℝ × ℝ

/-- Coordinates, **not** an isometry for the two metrics used here. -/
def coords : Physical ≃ Plane where
  toFun p := (p 0, p 1)
  invFun z := !₂[z.1, z.2]
  left_inv p := by ext j; fin_cases j <;> rfl
  right_inv _ := rfl

lemma dist_coords_le (p q : Physical) : dist (coords p) (coords q) ≤ dist p q :=
  max_le (PiLp.dist_apply_le p q 0) (PiLp.dist_apply_le p q 1)

lemma dist_le_two_mul_dist_coords (p q : Physical) :
    dist p q ≤ 2 * dist (coords p) (coords q) := by
  let a := dist (p 0) (q 0)
  let b := dist (p 1) (q 1)
  have ha : 0 ≤ a := dist_nonneg
  have hb : 0 ≤ b := dist_nonneg
  calc
    dist p q ≤ a + b := by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sqrt_le_iff]
      exact ⟨add_nonneg ha hb, show a^2 + b^2 ≤ (a+b)^2 by nlinarith [mul_nonneg ha hb]⟩
    _ ≤ 2 * max a b := by linarith only [le_max_left a b, le_max_right a b]
    _ = _ := rfl

/-- Actual incidence. Physical incidence is `OnLine ℓ (coords p)`, i.e.
`p 1 = ℓ.1 * p 0 + ℓ.2` definitionally. -/
def OnLine (ℓ : GraphLine) (z : Plane) : Prop := z.2 = ℓ.1 * z.1 + ℓ.2

structure Frame where
  center : Physical
  scale : ℝ
  scale_pos : 0 < scale
  tick : Plane

/-- The physical center goes to `t`. Centering without a final translation uses `t = 0`. -/
def normalize (center : Physical) {H L : ℝ} (hH : 0 < H) (hL : 0 < L) (t : Plane) : Frame :=
  ⟨center, L / H, div_pos hL hH, t⟩

/-- Send `z` to `z + v`. Rooting at `c` instead takes `v = -c`. -/
def translateLine (v : Plane) (ℓ : GraphLine) : GraphLine :=
  (ℓ.1, ℓ.2 + v.2 - ℓ.1 * v.1)

@[simp] lemma onLine_translate_iff (v : Plane) (ℓ : GraphLine) (z : Plane) :
    OnLine (translateLine v ℓ) (z + v) ↔ OnLine ℓ z := by
  change z.2 + v.2 = ℓ.1 * (z.1 + v.1) + (ℓ.2 + v.2 - ℓ.1 * v.1) ↔ z.2 = ℓ.1 * z.1 + ℓ.2
  constructor <;> intro h <;> linear_combination h

lemma translateLine_neg (c : Plane) (ℓ : GraphLine) :
    translateLine (-c) ℓ = (ℓ.1, ℓ.2 + ℓ.1 * c.1 - c.2) := by
  refine Prod.ext rfl ?_
  change ℓ.2 + -c.2 - ℓ.1 * -c.1 = _
  ring

namespace Frame
variable (F : Frame)

/-- Homothety in the given physical axes, followed by one common translation. -/
def site : Physical ≃ Plane where
  toFun p := F.scale • (coords p - coords F.center) + F.tick
  invFun z := coords.symm (F.scale⁻¹ • (z - F.tick) + coords F.center)
  left_inv p := by simp [smul_smul, F.scale_pos.ne']
  right_inv z := by simp [smul_smul, F.scale_pos.ne']

/-- The image of `y = m*x + b` has parameter
`(m, scale*(b + m*center₀ - center₁) + tick_y - m*tick_x)`. -/
def graph : GraphLine ≃ GraphLine where
  toFun ℓ := (ℓ.1, F.scale * (ℓ.2 + ℓ.1 * F.center 0 - F.center 1) + F.tick.2 - ℓ.1 * F.tick.1)
  invFun ℓ := (ℓ.1, (ℓ.2 - F.tick.2 + ℓ.1 * F.tick.1) / F.scale - ℓ.1 * F.center 0 + F.center 1)
  left_inv ℓ := by refine Prod.ext rfl ?_; dsimp; field_simp [F.scale_pos.ne']; ring
  right_inv ℓ := by refine Prod.ext rfl ?_; dsimp; field_simp [F.scale_pos.ne']; ring

@[simp] lemma graph_slope (ℓ : GraphLine) : (F.graph ℓ).1 = ℓ.1 := rfl

@[simp] lemma site_center : F.site F.center = F.tick := by simp [site]

/-- No gain or loss of incidences, including away from the selected marks. -/
@[simp] theorem onLine_iff (ℓ : GraphLine) (p : Physical) :
    OnLine (F.graph ℓ) (F.site p) ↔ OnLine ℓ (coords p) := by
  change F.scale * (p 1 - F.center 1) + F.tick.2 =
    ℓ.1 * (F.scale * (p 0 - F.center 0) + F.tick.1) +
      (F.scale * (ℓ.2 + ℓ.1 * F.center 0 - F.center 1) + F.tick.2 - ℓ.1 * F.tick.1) ↔
    p 1 = ℓ.1 * p 0 + ℓ.2
  constructor <;> intro h
  · apply mul_left_cancel₀ F.scale_pos.ne'
    linear_combination h
  · linear_combination F.scale * h

/-- Parameterizing a second global tick by the same kind of frame makes every
faithfulness lemma below apply again, with no restriction on the tick. -/
def shifted (v : Plane) : Frame := { F with tick := F.tick + v }

lemma shifted_site (v : Plane) (p : Physical) : (F.shifted v).site p = F.site p + v := by
  simp only [shifted, site, Equiv.coe_fn_mk, add_assoc]

lemma shifted_graph (v : Plane) (ℓ : GraphLine) :
    (F.shifted v).graph ℓ = translateLine v (F.graph ℓ) := by
  refine Prod.ext rfl ?_
  dsimp [shifted, graph, translateLine]
  ring

lemma dist_site (p q : Physical) : dist (F.site p) (F.site q) = F.scale * dist (coords p) (coords q) := by
  change dist (_ + F.tick) (_ + F.tick) = _
  rw [dist_add_right, dist_smul₀, dist_sub_right, Real.norm_eq_abs, abs_of_pos F.scale_pos]

variable {ι α : Type*}

/-- The line labels are never reindexed. Even after deduplicating equal `(m,b)` data,
the number of actual lines is unchanged. No injectivity of `line` is assumed. -/
theorem card_graphs (I : Finset ι) (line : ι → GraphLine) :
    (I.image (F.graph ∘ line)).card = (I.image line).card := by
  rw [← Finset.image_image, Finset.card_image_of_injective _ F.graph.injective]

lemma supports_iff (E : Finset α) (pos : α → Physical) (ℓ : GraphLine) :
    (∃ e ∈ E, OnLine (F.graph ℓ) (F.site (pos e))) ↔ ∃ e ∈ E, OnLine ℓ (coords (pos e)) := by
  simp only [F.onLine_iff]

end Frame

/-- Explicit coordinates of the unshifted normalized site and of the actual graph through
its images. No slope or intercept is rounded to a representative of a slot. -/
theorem normalize_formulas (center : Physical) {H L : ℝ} (hH : 0 < H) (hL : 0 < L)
    (p : Physical) (ℓ : GraphLine) :
    let F := normalize center hH hL 0
    F.site p = ((p 0 - center 0) * (L / H), (p 1 - center 1) * (L / H)) ∧
      F.graph ℓ = (ℓ.1, (L / H) * (ℓ.2 + ℓ.1 * center 0 - center 1)) := by
  constructor
  · refine Prod.ext ?_ ?_
    · change L / H * (p 0 - center 0) + 0 = _
      ring
    · change L / H * (p 1 - center 1) + 0 = _
      ring
  · simp [Frame.graph, normalize]

variable {ι α : Type*}

/-- A pencil of labels in the roster, formed by testing the *equation*, not by
consulting a list of four chosen labels. -/
def through (I : Finset ι) (line : ι → GraphLine) (z : Plane) : Finset ι := by
  classical exact I.filter fun i => OnLine (line i) z

def Capped (I : Finset ι) (line : ι → GraphLine) (k : ℕ) : Prop :=
  ∀ z : Plane, (through I line z).card ≤ k

lemma Frame.through_site (F : Frame) (I : Finset ι) (line : ι → GraphLine) (p : Physical) :
    through I (F.graph ∘ line) (F.site p) = through I line (coords p) := by
  classical exact Finset.filter_congr fun i _ => F.onLine_iff (line i) p

/-- Equality of the corresponding pencil sizes if the cap is on actual graphs
rather than on line IDs. -/
lemma Frame.card_actual_through (F : Frame) (I : Finset ι) (line : ι → GraphLine) (p : Physical) :
    ((through I (F.graph ∘ line) (F.site p)).image (F.graph ∘ line)).card =
      ((through I line (coords p)).image line).card := by
  rw [F.through_site, F.card_graphs]

/-- Global in the output plane, not just a cap on the designated events. In particular
one may set `k = 4`. For a parameter-deduplicated roster take the actual lines as IDs. -/
theorem Frame.capped_iff (F : Frame) (I : Finset ι) (line : ι → GraphLine) (k : ℕ) :
    Capped I (F.graph ∘ line) k ↔ Capped I line k := by
  constructor
  · intro h z
    obtain ⟨p, rfl⟩ := coords.surjective z
    rw [← F.through_site]
    exact h _
  · intro h z
    obtain ⟨p, rfl⟩ := F.site.surjective z
    rw [F.through_site]
    exact h _

/-- The chosen four actual graphs at a site. Slot membership in a roster can be made
definitional by taking `ι = ↥I`. This structure does not assert a no-fifth cap. -/
structure FourAt (line : ι → GraphLine) (slot : Fin 4 → ι) (z : Plane) : Prop where
  distinct : Function.Injective (line ∘ slot)
  incident : ∀ j, OnLine (line (slot j)) z

/-- Disjoint slope bands suffice for actual distinctness, regardless of the type of IDs. -/
lemma FourAt.of_bands {line : ι → GraphLine} {slot : Fin 4 → ι} {z : Plane}
    (B : Fin 4 → Set ℝ) (hd : Pairwise fun j k => Disjoint (B j) (B k))
    (hs : ∀ j, (line (slot j)).1 ∈ B j) (hi : ∀ j, OnLine (line (slot j)) z) :
    FourAt line slot z := by
  refine ⟨?_, hi⟩
  intro j k he
  by_contra hjk
  have hm : (line (slot j)).1 = (line (slot k)).1 := congrArg Prod.fst he
  exact Set.disjoint_left.mp (hd hjk) (hs j) (hm ▸ hs k)

/-- Same four *labels*. The arbitrary slope bounds, gaps, or band memberships on
these slots are literally unchanged by `Frame.graph_slope`. -/
theorem Frame.fourAt_iff (F : Frame) (line : ι → GraphLine) (slot : Fin 4 → ι) (p : Physical) :
    FourAt (F.graph ∘ line) slot (F.site p) ↔ FourAt line slot (coords p) := by
  constructor
  · intro h
    exact ⟨fun _ _ he => h.distinct (congrArg F.graph he), fun j => (F.onLine_iff ..).mp (h.incident j)⟩
  · intro h
    exact ⟨F.graph.injective.comp h.distinct, fun j => (F.onLine_iff ..).mpr (h.incident j)⟩

/-- Bounds in the product metric, retaining the event IDs as well as the number
of distinct actual locations. `mass` counts the latter. -/
structure SiteWindow (E : Finset α) (q : α → Plane) (t : Plane) (R s mass : ℝ) : Prop where
  inside : ∀ e ∈ E, q e ∈ Metric.closedBall t R
  separated : (E : Set α).Pairwise fun i j => s ≤ dist (q i) (q j)
  card_eq : (E.image q).card = E.card
  count : mass ≤ ((E.image q).card : ℝ)

lemma SiteWindow.image_geometry {E : Finset α} {q : α → Plane} {t : Plane} {R s mass : ℝ}
    (w : SiteWindow E q t R s mass) :
    (E.image q : Set Plane) ⊆ Metric.closedBall t R ∧
      (E.image q : Set Plane).Pairwise (fun p p' => s ≤ dist p p') := by
  rw [Finset.coe_image]
  exact ⟨Set.image_subset_iff.mpr w.inside, Set.Pairwise.image w.separated⟩

/-- The finite scale bridge. On a finset of physical points, `pos = id` discharges
`hinj` immediately. No global injectivity on arbitrary event IDs is required.
A weak Euclidean bound suffices, so open as well as closed input balls are allowed. -/
theorem normalize_sites (E : Finset α) (pos : α → Physical) (center : Physical) (t : Plane)
    {H L C σ κ : ℝ} (hH : 0 < H) (hL : 0 < L) (hinj : Set.InjOn pos (E : Set α))
    (hball : ∀ e ∈ E, dist (pos e) center ≤ C * H)
    (hsep : (E : Set α).Pairwise fun i j => σ * H / L ≤ dist (pos i) (pos j))
    (hcount : κ * L^2 ≤ (E.card : ℝ)) :
    SiteWindow E ((normalize center hH hL t).site ∘ pos) t (C * L) (σ / 2) (κ * L^2) := by
  let F := normalize center hH hL t
  have ha : F.scale = L / H := rfl
  have hcard : (E.image (F.site ∘ pos)).card = E.card :=
    Finset.card_image_of_injOn fun _ hi _ hj he => hinj hi hj (F.site.injective he)
  refine ⟨?_, ?_, hcard, hcard ▸ hcount⟩
  · intro e he
    change dist (F.site (pos e)) F.tick ≤ C * L
    rw [← F.site_center, F.dist_site]
    calc
      _ ≤ F.scale * (C * H) := mul_le_mul_of_nonneg_left ((dist_coords_le ..).trans (hball e he)) F.scale_pos.le
      _ = C * L := by rw [ha]; field_simp
  · intro i hi j hj hne
    change σ / 2 ≤ dist (F.site (pos i)) (F.site (pos j))
    rw [F.dist_site]
    have hs := (hsep hi hj hne).trans (dist_le_two_mul_dist_coords (pos i) (pos j))
    have heq : F.scale * (σ * H / L) = σ := by rw [ha]; field_simp
    linarith only [mul_le_mul_of_nonneg_left hs F.scale_pos.le, heq]

/-- Positive separation of IDs already implies the injectivity used by `normalize_sites`. -/
lemma injOn_of_separation {P : Type*} [PseudoMetricSpace P] {E : Finset α} {pos : α → P} {s : ℝ}
    (hs : 0 < s) (h : (E : Set α).Pairwise fun i j => s ≤ dist (pos i) (pos j)) :
    Set.InjOn pos (E : Set α) := by
  intro i hi j hj he
  by_contra hn
  have hh : s ≤ dist (pos i) (pos j) := h hi hj hn
  rw [he, dist_self] at hh
  exact hs.not_ge hh

/-- Optional inner margin for the finite-window API. Use `r = (σ/2)/3` and `R = A*L`.
This is just geometry and a change of constants, not a window probability estimate. -/
lemma window_constants {L r : ℝ} (C D κ : ℝ) (hL : 1 ≤ L) (hr : 0 ≤ r) :
    let A := max 1 (C + r)
    0 < A * L ∧ C * L ≤ A * L - r ∧ D * L = (D / A) * (A * L) ∧
      κ * L^2 = (κ / A^2) * (A * L)^2 := by
  let A := max 1 (C + r)
  have hA : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  have hLp := zero_lt_one.trans_le hL
  refine ⟨mul_pos hA hLp, ?_, ?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_right (le_max_right 1 (C + r)) hLp.le
    nlinarith only [h, mul_le_mul_of_nonneg_left hL hr]
  · change D * L = D / A * (A * L)
    field_simp
  · change κ * L^2 = κ / A^2 * (A * L)^2
    field_simp

end
end Erdos101.PatchScale18
