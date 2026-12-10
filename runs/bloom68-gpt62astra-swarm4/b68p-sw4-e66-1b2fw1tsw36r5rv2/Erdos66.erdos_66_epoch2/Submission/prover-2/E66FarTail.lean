import Submission.E66FarRows
import Submission.E66FarPrefix
import Submission.E66TableSelect

/-! # Far raw tails on the actual `SitePlan` shift table

`Batch` holds deterministic pieces of the middle, many-promotion regime. They may overlap.
For fixed hub rows, every piece of one old address is combined in **one** leaf score: the
corresponding summands need not be independent. The geometric input is a bound on the
*frozen count*, before testing the deleted shifts. Counts and probabilities are unpriced.
-/
noncomputable section
open E66Layout E66Layout.SitePlan MeasureTheory ProbabilityTheory Finset Real
open scoped Classical
namespace E66Far

abbrev Subtable (P : SitePlan) (I : Finset Address) := (d : I) → P.Row d.val

/-- A conditional one-stage upper bound. The old and hub *sets* are disjoint; each score
can depend on every hub row. The probability in the conclusion is on the original table. -/
theorem measure_upper_frozen_hubs (P : SitePlan) (I H : Finset Address) (hIH : Disjoint I H)
    (X : (d : I) → Subtable P H → P.Row d.val → ℝ) {B m s z : ℝ} (hB : 0 < B) (hz : 0 ≤ z)
    (hb : ∀ d y r, X d y r ∈ Set.Icc 0 B)
    (hm : ∀ y, (∑ d : I, ∫ r, X d y r ∂P.rowLaw d.val) ≤ m) :
    P.tableLaw.real {x | s ≤ ∑ d : I, X d (H.restrict x) (x d.val)} ≤
      exp ((exp (z * B) - 1) * m / B - z * s) := by
  let μ := E66Hub.uniformTable (fun d : I ↦ P.Row d.val)
  let ν := E66Hub.uniformTable (fun d : H ↦ P.Row d.val)
  let E : Set (Subtable P I × Subtable P H) := {p | s ≤ ∑ d : I, X d p.2 (p.1 d)}
  have hf := E66Hub.measurePreserving_uniformSplit (α := P.Row) (disjoint_coe.mpr hIH)
  have he := hf.measureReal_preimage (s := E) (Set.toFinite E).measurableSet.nullMeasurableSet
  change P.tableLaw.real _ = (μ.prod ν).real E at he
  change P.tableLaw.real ((E66Hub.splitTable (α := P.Row) (I : Set Address) (H : Set Address)) ⁻¹' E) ≤ _
  rw [he]
  apply (ENNReal.ofReal_le_ofReal_iff (exp_pos _).le).mp
  rw [ofReal_measureReal (measure_ne_top _ _), Measure.prod_apply_symm (Set.toFinite E).measurableSet]
  let c := ENNReal.ofReal (exp ((exp (z * B) - 1) * m / B - z * s))
  have hconst : (∫⁻ _ : Subtable P H, c ∂ν) = c := by simp [ν]
  refine (lintegral_mono (g := fun _ ↦ c) fun y ↦ ?_).trans_eq hconst
  have hMean : E66Chernoff.meanSum μ univ (fun (d : I) (l : Subtable P I) ↦ X d y (l d)) ≤ m := by
    apply le_trans _ (hm y)
    apply le_of_eq (sum_congr rfl fun d _ ↦ ?_)
    exact (measurePreserving_eval_infinitePi (fun i : I ↦ P.rowLaw i.val) d).hasLaw.integral_comp
      (measurable_of_finite (X d y)).aestronglyMeasurable
  have hc := E66Chernoff.measure_upper_le_of_mean_le (I := univ) (μ := μ)
    (iIndepFun_infinitePi (X := fun (d : I) ↦ X d y) (fun _ ↦ measurable_of_finite _))
    (fun _ ↦ (measurable_of_finite _).aemeasurable)
    (fun d _ ↦ ae_of_all _ fun l ↦ hb d y (l d)) hB hMean s hz
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal hc

/-- One finite description for one target. `piece g` is a set of original smaller sites;
`del d g` and `limit d g` are the deleted physical links and the frozen candidate cap.
For example `g` may be the right era or a boundary pose. -/
structure Batch where
  kinds : Finset ℕ
  piece : ℕ → Finset ℕ
  del : Address → ℕ → Finset Link
  limit : Address → ℕ → ℕ

namespace Batch

def sites (F : Batch) := F.kinds.biUnion F.piece
def old (F : Batch) (P : SitePlan) := F.sites.image P.addr
def hubs (F : Batch) (P : SitePlan) (n : ℕ) := F.sites.image (fun a ↦ P.addr (n-a))

/-- Potential old sites once the **right** gates have been read. -/
def right (F : Batch) (P : SitePlan) (n : ℕ) (d : Address) (g : ℕ) (y : P.Master) :=
  (F.piece g).filter (fun a ↦ P.addr a = d ∧ n-a ∈ P.carrier (P.shift y))

/-- This is the geometry handoff; no probability/average estimate is assumed. -/
def Geometry (F : Batch) (P : SitePlan) (n : ℕ) : Prop :=
  ∀ d ∈ F.old P, ∀ g ∈ F.kinds, ∀ y r,
    frozenCount P d.1 (F.del d g) (F.right P n d g y) r ≤ F.limit d g

/-- Unit slopes needed only at relevant sites, on the deleted active physical links. -/
def Units (F : Batch) (P : SitePlan) : Prop :=
  ∀ g ∈ F.kinds, ∀ a ∈ F.piece g, P.DenomsNonzero (P.era a) a
    (F.del (P.addr a) g ∩ P.activeLinks (P.era a))

def rowCap (F : Batch) (d : Address) := ∑ g ∈ F.kinds, F.limit d g

def rowMeanBound (F : Batch) (P : SitePlan) (d : Address) :=
  ∑ g ∈ F.kinds, (F.limit d g : ℝ) / testedProduct P d.1 (F.del d g)

def exposure (F : Batch) (P : SitePlan) := ∑ d ∈ F.old P, F.rowMeanBound P d

def leaf (F : Batch) (P : SitePlan) (n : ℕ) (d : Address) (y : P.Master) (r : P.Row d) : ℝ :=
  ∑ g ∈ F.kinds, rowCount P d.1 (F.right P n d g y) r

theorem leaf_mem_Icc (F : Batch) (P : SitePlan) (n : ℕ) (hg : F.Geometry P n) {d : Address}
    (hd : d ∈ F.old P) (y : P.Master) (r : P.Row d) : F.leaf P n d y r ∈ Set.Icc 0 (F.rowCap d : ℝ) := by
  constructor
  · exact sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  · unfold rowCap leaf
    push_cast
    apply sum_le_sum
    intro g h
    exact Nat.cast_le.mpr ((rowCount_le_frozenCount P d.1 (F.del d g) _ r).trans (hg d hd g h y r))

theorem integral_leaf_le (F : Batch) (P : SitePlan) (n : ℕ) (hg : F.Geometry P n) (hu : F.Units P)
    {d : Address} (hd : d ∈ F.old P) (y : P.Master) :
    (∫ r, F.leaf P n d y r ∂P.rowLaw d) ≤ F.rowMeanBound P d := by
  unfold leaf rowMeanBound
  rw [integral_finsetSum F.kinds (fun _ _ ↦ Integrable.of_finite)]
  apply sum_le_sum
  intro g h
  apply integral_rowCount_le P d.1 (F.del d g) _ _ (hg d hd g h y)
  intro a ha
  obtain ⟨hpart, he, _⟩ := mem_filter.mp ha
  subst d
  exact hu g h a hpart

private def fill (P : SitePlan) (H : Finset Address) (y : Subtable P H) : P.Master :=
  fun d ↦ if hd : d ∈ H then y ⟨d,hd⟩ else Classical.choice (P.row_nonempty d)

private theorem right_fill (F : Batch) (P : SitePlan) (n : ℕ) (d : Address) {g : ℕ} (hg : g ∈ F.kinds)
    (x : P.Master) :
    F.right P n d g (fill P (F.hubs P n) ((F.hubs P n).restrict x)) = F.right P n d g x := by
  ext a
  simp only [right, mem_filter, P.mem_carrier_shift]
  by_cases ha : a ∈ F.piece g
  · have h : P.addr (n-a) ∈ F.hubs P n := mem_image.mpr ⟨a, mem_biUnion.mpr ⟨g,hg,ha⟩, rfl⟩
    rw [fill, dif_pos h]
    rfl
  · simp [ha]

private theorem leaf_fill (F : Batch) (P : SitePlan) (n : ℕ) (d : Address) (x : P.Master) (r : P.Row d) :
    F.leaf P n d (fill P (F.hubs P n) ((F.hubs P n).restrict x)) r = F.leaf P n d x r :=
  sum_congr rfl fun _ hg ↦ by rw [F.right_fill P n d hg x]

/-- Covers are enough: overlapping deterministic pieces are harmless. Both endpoint checks
refer to the actual table; the pool also has its usual order and range checks. -/
theorem card_pool_inter_le (F : Batch) (P : SitePlan) (n : ℕ) (x : P.Master) :
    ((((P.host (P.shift x)).pool n ∩ F.sites).card : ℕ) : ℝ) ≤
      ∑ d : F.old P, F.leaf P n d.val x (x d.val) := by
  let S := (P.host (P.shift x)).pool n ∩ F.sites
  have hmap : Set.MapsTo P.addr (S : Set ℕ) (F.old P) := fun _ ha ↦ mem_image_of_mem _ (mem_inter.mp ha).2
  change (S.card : ℝ) ≤ _
  rw [card_eq_sum_card_fiberwise hmap, Nat.cast_sum, sum_coe_sort (F.old P) (fun d ↦ F.leaf P n d x (x d))]
  apply sum_le_sum
  intro d _
  let V (g : ℕ) := (F.right P n d g x).filter (fun a ↦ P.PassAt d.1 a (x d))
  have hsub : (S.filter (fun a ↦ P.addr a = d)) ⊆ F.kinds.biUnion V := by
    intro a ha
    obtain ⟨ha, haddr⟩ := mem_filter.mp ha
    obtain ⟨hp, hs⟩ := mem_inter.mp ha
    obtain ⟨g,hg,hpart⟩ := mem_biUnion.mp hs
    obtain ⟨_,_, hleft,hright⟩ := mem_filter.mp hp
    subst d
    exact mem_biUnion.mpr ⟨g,hg,mem_filter.mpr ⟨mem_filter.mpr ⟨hpart,rfl,hright⟩, (P.mem_carrier_shift ..).mp hleft⟩⟩
  change _ ≤ ∑ g ∈ F.kinds, ((V g).card : ℝ)
  rw [← Nat.cast_sum]
  exact Nat.cast_le.mpr ((card_le_card hsub).trans card_biUnion_le)

/-- Disjointness of the whole bipartition follows from an era cut on the **physical sites**.
Checking only that each single pair reads two different addresses would not suffice. -/
theorem separate_of_era_cut (F : Batch) (P : SitePlan) (n c : ℕ)
    (h₁ : ∀ a ∈ F.sites, P.era a < c) (h₂ : ∀ a ∈ F.sites, c ≤ P.era (n-a)) :
    Disjoint (F.old P) (F.hubs P n) := by
  apply disjoint_left.mpr
  intro d hd he
  obtain ⟨a,ha,ea⟩ := mem_image.mp hd
  obtain ⟨b,hb,eb⟩ := mem_image.mp he
  have h : P.era a = P.era (n-b) := congrArg Prod.fst (ea.trans eb.symm)
  exact (h₁ a ha).not_ge (h ▸ h₂ b hb)

/-- In particular a stop/cut inside `[n/2,n]` can give two consecutive right eras.
Two events of strict separation suffice; no assertion that all right eras equal `era n`. -/
theorem separate_of_two_right_eras (F : Batch) (P : SitePlan) (n c : ℕ)
    (hmenu : ∀ a ∈ F.sites, P.era (n-a) ∈ ({c,c+1} : Finset ℕ))
    (hgap : ∀ a ∈ F.sites, P.era a + 2 ≤ P.era (n-a)) : Disjoint (F.old P) (F.hubs P n) := by
  apply F.separate_of_era_cut P n c
  · intro a ha
    have hh := hgap a ha
    rcases (by simpa only [mem_insert, mem_singleton] using hmenu a ha : P.era (n-a) = c ∨ P.era (n-a) = c+1)
      with h | h <;> omega
  · intro a ha
    rcases (by simpa only [mem_insert, mem_singleton] using hmenu a ha : P.era (n-a) = c ∨ P.era (n-a) = c+1)
      with h | h <;> omega

/-- Count distinct actual row addresses from the calendar's finite macro menu and the tag count. -/
theorem card_old_era_le_macros (F : Batch) (P : SitePlan) (t : ℕ) (J : Finset ℕ) (hm : 0 < P.tagMod t)
    (hj : ∀ a ∈ F.sites, P.era a = t → P.idx t a ∈ J) :
    ((F.old P).filter (fun d ↦ d.1 = t)).card ≤ J.card * P.tagMod t := by
  let T := J ×ˢ range (P.tagMod t)
  have h : ((F.old P).filter (fun d ↦ d.1 = t)).card ≤ T.card := by
    apply card_le_card_of_injOn Prod.snd
    · intro d hd
      obtain ⟨hd, ht⟩ := mem_filter.mp hd
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hd
      change P.era a = t at ht
      exact mem_product.mpr ⟨by change P.idx (P.era a) a ∈ _; rw [ht]; exact hj a ha ht, mem_range.mpr (by
        change P.tag (P.era a) a < P.tagMod t
        rw [ht]; exact Nat.mod_lt _ hm)⟩
    · intro d hd e he hde
      exact Prod.ext ((mem_filter.mp hd).2.trans (mem_filter.mp he).2.symm) hde
  simpa [T] using h

/-- Half-open macro range of length `J`; equality at `j₀` is allowed. -/
theorem card_old_era_le (F : Batch) (P : SitePlan) (t j₀ J : ℕ) (hm : 0 < P.tagMod t)
    (hj : ∀ a ∈ F.sites, P.era a = t → P.idx t a ∈ Ico j₀ (j₀+J)) :
    ((F.old P).filter (fun d ↦ d.1 = t)).card ≤ J * P.tagMod t := by
  simpa using F.card_old_era_le_macros P t (Ico j₀ (j₀+J)) hm hj

/-- Any positive lower bound for the tested prime products in this row suffices. A piece's
bound can be zero; no product bound is needed for such pieces. -/
theorem rowMeanBound_le_div (F : Batch) (P : SitePlan) (d : Address) {B D : ℝ} (hD : 0 < D)
    (hcap : (F.rowCap d : ℝ) ≤ B)
    (hp : ∀ g ∈ F.kinds, F.limit d g ≠ 0 → D ≤ testedProduct P d.1 (F.del d g)) :
    F.rowMeanBound P d ≤ B / D := by
  calc
    _ ≤ ∑ g ∈ F.kinds, (F.limit d g : ℝ) / D := by
      apply sum_le_sum
      intro g hg
      by_cases he : F.limit d g = 0
      · simp [he]
      · exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hD (hp g hg he)
    _ = (F.rowCap d : ℝ) / D := by simp [rowCap, sum_div]
    _ ≤ _ := div_le_div_of_nonneg_right hcap hD.le

/-- Literal budget contribution of old era `t`; this can be `μ t` in a calendar's
`∑ μ ≤ B*exp(-u)` estimate. -/
def eraExposure (F : Batch) (P : SitePlan) (t : ℕ) :=
  ∑ d ∈ (F.old P).filter (fun d ↦ d.1 = t), F.rowMeanBound P d

theorem exposure_eq_sum_era (F : Batch) (P : SitePlan) (E : Finset ℕ) (hE : ∀ d ∈ F.old P, d.1 ∈ E) :
    F.exposure P = ∑ t ∈ E, F.eraExposure P t := (sum_fiberwise_of_maps_to hE _).symm

/-- Exact per-era `μ(e) ≤ B*keys(e)/D(e)` form, with no cross-era max/min operation. -/
theorem eraExposure_le_ratio (F : Batch) (P : SitePlan) (t keys D : ℕ) {B : ℝ} (hB : 0 ≤ B) (hD : 0 < D)
    (hn : ((F.old P).filter (fun d ↦ d.1 = t)).card ≤ keys)
    (hc : ∀ d ∈ F.old P, d.1 = t → (F.rowCap d : ℝ) ≤ B)
    (hp : ∀ d ∈ F.old P, d.1 = t → ∀ g ∈ F.kinds, F.limit d g ≠ 0 →
      (D : ℝ) ≤ testedProduct P t (F.del d g)) :
    F.eraExposure P t ≤ B * keys / D := by
  have hd : 0 < (D : ℝ) := Nat.cast_pos.mpr hD
  calc
    _ ≤ ∑ _d ∈ (F.old P).filter (fun d ↦ d.1 = t), B/(D:ℝ) := by
      apply sum_le_sum
      intro d h
      obtain ⟨h₁,h₂⟩ := mem_filter.mp h
      apply F.rowMeanBound_le_div P d hd (hc d h₁ h₂)
      simpa only [h₂] using hp d h₁ h₂
    _ = (((F.old P).filter (fun d ↦ d.1 = t)).card : ℝ) * (B/D) := by simp
    _ ≤ (keys:ℝ) * (B/D) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (div_nonneg hB hd.le)
    _ = _ := by ring

/-- An entropy-surplus estimate **era by era**, not the largest key count multiplied by
the inverse of the smallest prime product. Natural logs; `ent` and `gain` need not be positive. -/
theorem exposure_le_by_era (F : Batch) (P : SitePlan) (E : Finset ℕ) (ent gain : ℕ → ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hE : ∀ d ∈ F.old P, d.1 ∈ E)
    (hn : ∀ t ∈ E, (((F.old P).filter (fun d ↦ d.1 = t)).card : ℝ) ≤ exp (ent t))
    (hc : ∀ d ∈ F.old P, (F.rowCap d : ℝ) ≤ B)
    (hp : ∀ d ∈ F.old P, ∀ g ∈ F.kinds, F.limit d g ≠ 0 →
      exp (ent d.1 + gain d.1) ≤ testedProduct P d.1 (F.del d g)) :
    F.exposure P ≤ B * ∑ t ∈ E, exp (-(gain t)) := by
  have hrow (d) (hd : d ∈ F.old P) : F.rowMeanBound P d ≤ B / exp (ent d.1 + gain d.1) := by
    exact F.rowMeanBound_le_div P d (exp_pos _) (hc d hd) (hp d hd)
  unfold exposure
  rw [← sum_fiberwise_of_maps_to hE, mul_sum]
  apply sum_le_sum
  intro t ht
  calc
    _ ≤ ∑ _d ∈ (F.old P).filter (fun d ↦ d.1 = t), B / exp (ent t + gain t) :=
      sum_le_sum fun d hd ↦ (mem_filter.mp hd).2 ▸ hrow d (mem_filter.mp hd).1
    _ = (((F.old P).filter (fun d ↦ d.1 = t)).card : ℝ) * (B / exp (ent t + gain t)) := by simp
    _ ≤ exp (ent t) * (B / exp (ent t + gain t)) :=
      mul_le_mul_of_nonneg_right (hn t ht) (div_nonneg hB (exp_pos _).le)
    _ = _ := by rw [exp_add, exp_neg]; field_simp

/-- Chosen-tilt tail of the *literal* pool on the union of the pieces. There are no
conditional law, measurability, or independence assumptions besides address disjointness. -/
theorem measure_pool_inter (F : Batch) (P : SitePlan) (n : ℕ) (hg : F.Geometry P n) (hu : F.Units P)
    (hsep : Disjoint (F.old P) (F.hubs P n)) {B : ℝ} (hB : 0 < B)
    (hc : ∀ d ∈ F.old P, (F.rowCap d : ℝ) ≤ B) {m s z : ℝ} (hm : F.exposure P ≤ m) (hz : 0 ≤ z) :
    P.tableLaw.real {x | s ≤ (((P.host (P.shift x)).pool n ∩ F.sites).card : ℝ)} ≤
      exp ((exp (z*B)-1)*m/B-z*s) := by
  let X (d : F.old P) (l : Subtable P (F.hubs P n)) (r : P.Row d.val) :=
    F.leaf P n d.val (fill P (F.hubs P n) l) r
  have hb d l r : X d l r ∈ Set.Icc 0 B :=
    ⟨(F.leaf_mem_Icc P n hg d.2 _ r).1, (F.leaf_mem_Icc P n hg d.2 _ r).2.trans (hc d d.2)⟩
  have hmean l : (∑ d : F.old P, ∫ r, X d l r ∂P.rowLaw d.val) ≤ m := by
    apply le_trans _ hm
    unfold exposure
    rw [← sum_coe_sort (F.old P) (F.rowMeanBound P)]
    exact sum_le_sum fun (d : F.old P) _ ↦ F.integral_leaf_le P n hg hu d.2 _
  apply le_trans _ (measure_upper_frozen_hubs P _ _ hsep X hB hz hb hmean)
  refine measureReal_mono ?_ (measure_ne_top P.tableLaw _)
  intro x hx
  exact (hx.trans (F.card_pool_inter_le P n x)).trans_eq
    (sum_congr rfl fun _ _ ↦ (F.leaf_fill ..).symm)

/-- If the total conditional mean is at most `B * exp (-u)`, the tail at `(K+1)*B/u`
costs `exp (-K)`. In particular this works with `K = 2*k` in every dyadic band. -/
theorem measure_pool_inter_rare (F : Batch) (P : SitePlan) (n : ℕ) (hg : F.Geometry P n) (hu : F.Units P)
    (hsep : Disjoint (F.old P) (F.hubs P n)) {B u : ℝ} (hB : 0 < B) (hu₀ : 0 < u)
    (hc : ∀ d ∈ F.old P, (F.rowCap d : ℝ) ≤ B) (hm : F.exposure P ≤ B*exp (-u)) (K : ℝ) :
    P.tableLaw.real {x | (K+1)*B/u ≤ (((P.host (P.shift x)).pool n ∩ F.sites).card : ℝ)} ≤ exp (-K) := by
  apply (F.measure_pool_inter P n hg hu hsep hB hc hm (div_nonneg hu₀.le hB.le)).trans
  apply exp_le_exp.mpr
  rw [div_mul_cancel₀ u hB.ne']
  calc
    _ = exp u * exp (-u) - exp (-u) - (K+1) := by field_simp
    _ ≤ _ := by rw [← exp_add, add_neg_cancel, exp_zero]; linarith [exp_pos (-u)]

end Batch

/-- A target-specific cut and finite right-era menu, plus the batch of many-promotion sites.
The few-promotion intermediate error is *not* asserted to be raw-small. -/
structure Slice where
  cutoff : ℕ
  eras : Finset ℕ
  middle : Batch

namespace Slice

def raw (V : Slice) (P : SitePlan) (n : ℕ) (x : P.Master) : Finset ℕ :=
  let S := (P.host (P.shift x)).pool n
  S.filter (· ≤ V.cutoff) ∪ (S ∩ V.middle.sites)

/-- Geometry and numerical margin needed at ONE target. The quarter-scale choice is not
baked in: the cutoff only has to fit both right half-block sizes, when two eras occur. -/
structure Valid (V : Slice) (P : SitePlan) (n : ℕ) (B u : ℝ) : Prop where
  reg : ∀ t ∈ V.eras, (P.layout t).Regular
  tags : ∀ t ∈ V.eras, 0 < P.tagMod t
  fits : ∀ t ∈ V.eras, V.cutoff ≤ 2^(P.layout t).half
  menu : ∀ a ≤ V.cutoff, a < n-a → P.era (n-a) ∈ V.eras
  geom : V.middle.Geometry P n
  units : V.middle.Units P
  sep : Disjoint (V.middle.old P) (V.middle.hubs P n)
  posB : 0 < B
  posU : 0 < u
  cap : ∀ d ∈ V.middle.old P, (V.middle.rowCap d : ℝ) ≤ B
  mean : V.middle.exposure P ≤ B * exp (-u)

theorem measure_raw (V : Slice) (P : SitePlan) (n : ℕ) {B u : ℝ} (h : V.Valid P n B u) (K : ℝ) :
    P.tableLaw.real {x | (prefixCap P V.eras : ℝ) + (K+1)*B/u ≤ ((V.raw P n x).card : ℝ)} ≤ exp (-K) := by
  apply le_trans _ (V.middle.measure_pool_inter_rare P n h.geom h.units h.sep h.posB h.posU h.cap h.mean K)
  refine measureReal_mono ?_ (measure_ne_top P.tableLaw _)
  intro x hx
  have h₁ := card_pool_prefix P (P.shift x) n V.cutoff V.eras h.reg h.tags h.fits h.menu
  have h₂ : (V.raw P n x).card ≤ prefixCap P V.eras + ((P.host (P.shift x)).pool n ∩ V.middle.sites).card :=
    (card_union_le ..).trans (Nat.add_le_add_right h₁ _)
  have hr : ((V.raw P n x).card : ℝ) ≤ (prefixCap P V.eras : ℝ) + (((P.host (P.shift x)).pool n ∩ V.middle.sites).card : ℝ) := by exact_mod_cast h₂
  exact le_of_add_le_add_left (hx.trans hr)

/-- If old rows of one right-era comparison might be hubs of the other, analyze the two
comparisons **separately on the same table**. The loss is only one unit of log probability.
The two prefixes, if both used, are charged twice; still no factor for the number of old eras. -/
theorem measure_union (V₁ V₂ : Slice) (P : SitePlan) (n : ℕ) {B₁ B₂ u₁ u₂ : ℝ}
    (h₁ : V₁.Valid P n B₁ u₁) (h₂ : V₂.Valid P n B₂ u₂) (K : ℝ)
    (R : P.Master → Finset ℕ) (hR : ∀ x, R x ⊆ V₁.raw P n x ∪ V₂.raw P n x) :
    P.tableLaw.real {x | (prefixCap P V₁.eras + (K+2)*B₁/u₁) +
      (prefixCap P V₂.eras + (K+2)*B₂/u₂) ≤ ((R x).card : ℝ)} ≤ exp (-K) := by
  let s₁ : ℝ := prefixCap P V₁.eras + (K+2)*B₁/u₁
  let s₂ : ℝ := prefixCap P V₂.eras + (K+2)*B₂/u₂
  let E₁ := {x | s₁ ≤ ((V₁.raw P n x).card : ℝ)}
  let E₂ := {x | s₂ ≤ ((V₂.raw P n x).card : ℝ)}
  have ht₁ : P.tableLaw.real E₁ ≤ exp (-(K+1)) := by
    simpa only [E₁,s₁,add_assoc,one_add_one_eq_two] using V₁.measure_raw P n h₁ (K+1)
  have ht₂ : P.tableLaw.real E₂ ≤ exp (-(K+1)) := by
    simpa only [E₂,s₂,add_assoc,one_add_one_eq_two] using V₂.measure_raw P n h₂ (K+1)
  have hs : {x | s₁+s₂ ≤ ((R x).card : ℝ)} ⊆ E₁ ∪ E₂ := by
    intro x hx
    change _ ∨ _
    by_contra! hg
    have hc : ((R x).card : ℝ) ≤ ((V₁.raw P n x).card : ℝ) + ((V₂.raw P n x).card : ℝ) := by
      exact_mod_cast (card_le_card (hR x)).trans (card_union_le ..)
    exact (add_lt_add (lt_of_not_ge hg.1) (lt_of_not_ge hg.2)).not_ge (hx.trans hc)
  calc
    _ ≤ P.tableLaw.real (E₁ ∪ E₂) := measureReal_mono hs
    _ ≤ _ + _ := measureReal_union_le E₁ E₂
    _ ≤ exp (-(K+1)) + exp (-(K+1)) := add_le_add ht₁ ht₂
    _ ≤ exp 1 * exp (-(K+1)) := by rw [← two_mul]; gcongr; linarith [Real.add_one_le_exp (1:ℝ)]
    _ = _ := by rw [← exp_add]; congr 1; ring

end Slice

open Filter E66Certificate
open scoped Topology

/-- Exact `Marginal.rareTail` shape (and it can be used in `ae_normalized_diff`). `W` bounds
the deterministic prefix cost plus any extra deterministic allowance beyond this slice.
The latter can, for example, pay for a separately estimated diagonal remainder. `B/u → 0`
is what is required, *not* a lower bound on widths down to the very first calendar era. -/
theorem rareTail_of_slices (P : SitePlan) (V : ℕ → ℕ → Slice) (R : P.Master → ℕ → Finset ℕ)
    (W B u : ℕ → ℝ)
    (hV : ∀ᶠ k : ℕ in atTop, ∀ n ∈ band k, (V k n).Valid P n (B k) (u k))
    (hR : ∀ᶠ k : ℕ in atTop, ∀ n ∈ band k, ∀ x, ((R x n).card : ℝ) + prefixCap P (V k n).eras ≤
      W k + (((V k n).raw P n x).card : ℝ))
    (hW : Tendsto (fun k ↦ W k / (k : ℝ)) atTop (𝓝 0))
    (hBu : Tendsto (fun k ↦ B k / u k) atTop (𝓝 0)) :
    ∀ ε > (0 : ℝ), ∀ᶠ k : ℕ in atTop, ∀ n ∈ band k,
      P.tableLaw.real {x | ε*k ≤ ((R x n).card : ℝ)} ≤ exp (-(2:ℝ)*k) := by
  intro ε hε
  have hl : Tendsto (fun k : ℕ ↦ W k/(k : ℝ) + 3*(B k/u k)) atTop (𝓝 0) := by
    simpa using hW.add (hBu.const_mul 3)
  filter_upwards [hV,hR,hl.eventually_lt_const hε,eventually_ge_atTop 1] with k hv hr hsmall hk
  intro n hn
  have h := hv n hn
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have h₀ : 0 < (k : ℝ) := by linarith
  have hp : 0 ≤ B k / u k := div_nonneg h.posB.le h.posU.le
  have hcost : W k + (2*(k:ℝ)+1)*B k/u k ≤ ε*k := by
    have hfrac : W k/(k : ℝ) + 3*(B k/u k) ≤ ε := hsmall.le
    have h₁ := mul_le_mul_of_nonneg_right hfrac h₀.le
    rw [add_mul, div_mul_cancel₀ _ h₀.ne'] at h₁
    have h₂ : 2*(k:ℝ)+1 ≤ 3*k := by linarith
    have h₃ := mul_le_mul_of_nonneg_right h₂ hp
    linarith only [show (2*(k:ℝ)+1)*(B k/u k) ≤ 3*(B k/u k)*k by convert! h₃ using 1; ring, h₁,
      show (2*(k:ℝ)+1)*B k/u k = (2*k+1)*(B k/u k) by ring]
  refine (measureReal_mono ?_).trans ((V k n).measure_raw P n h (2*k) |>.trans_eq (by rw [neg_mul]))
  intro x hx
  change ε*k ≤ _ at hx
  change _ ≤ (((V k n).raw P n x).card : ℝ)
  linarith only [hcost,hx,hr n hn x]

/-- First Borel–Cantelli on the dyads, *uniformly over all ordinary targets*, then divide by
`log n`. No independence across targets, cut positions, or dyads is assumed. -/
theorem ae_negligible (P : SitePlan) (R : P.Master → ℕ → Finset ℕ)
    (ht : ∀ ε > (0 : ℝ), ∀ᶠ k : ℕ in atTop, ∀ n ∈ band k,
      P.tableLaw.real {x | ε*k ≤ ((R x n).card : ℝ)} ≤ exp (-(2:ℝ)*k)) :
    ∀ᵐ x ∂P.tableLaw, Tendsto (fun n : ℕ ↦ ((R x n).card : ℝ) / log n) atTop (𝓝 0) := by
  simpa using ae_normalized_diff P.tableLaw (fun x n ↦ ((R x n).card : ℝ)) 0
    (by simpa only [Pi.zero_apply, sub_zero, Nat.abs_cast] using ht)

end E66Far
