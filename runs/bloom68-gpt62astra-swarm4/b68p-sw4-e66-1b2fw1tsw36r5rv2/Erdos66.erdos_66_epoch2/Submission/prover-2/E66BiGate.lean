import Submission.E66FarTail

/-!
# Two-stage concentration of realized pool mass

Rows are indexed by the actual `(era, macro, tag)` addresses. A deterministic set `S` of
smaller endpoints indexes the pairs `(a, n-a)`. The geometry handoff is `Cap P n S del C`:
with the right row fixed, count left candidates *before* testing the deleted links. `Units`
only tests denominators on deleted, active, physical left links. Neither predicate assumes
independence of the sites of a cell, or of cells incident to the same address.

`stages` groups all contributions at each left address into one leaf. Its conditional mean
regroups by right address into independent hub scores, bounded using `E66Far.integral_rowCount_le`.
`measure_abs_sub_mean` and `measure_upper_tiny` are on `P.tableLaw`; `mass` and `mean` abbreviate
literal `Host.mass n (S ∩ pool n)` and its actual integral. No model-price or fixed-era hypothesis
is used for concentration.
-/
noncomputable section
open E66Layout E66Layout.SitePlan MeasureTheory ProbabilityTheory Finset
open scoped Classical

namespace E66BiGate

def lefts (P : SitePlan) (S : Finset ℕ) : Finset Address := S.image P.addr

def rights (P : SitePlan) (n : ℕ) (S : Finset ℕ) : Finset Address :=
  S.image (fun a ↦ P.addr (n-a))

/-- The only order and separation assumptions used on the master table. -/
structure Sites (P : SitePlan) (n : ℕ) (S : Finset ℕ) : Prop where
  ordered : ∀ a ∈ S, a < n-a
  sep : Disjoint (lefts P S) (rights P n S)

/-- The addresses of *different* pairs must also be checked, but the eras need not be distinct. -/
theorem disjoint_iff (P : SitePlan) (n : ℕ) (S : Finset ℕ) :
    Disjoint (lefts P S) (rights P n S) ↔ ∀ a ∈ S, ∀ b ∈ S, P.addr a ≠ P.addr (n-b) := by
  rw [disjoint_left]
  constructor
  · intro h a ha b hb he
    exact h (mem_image_of_mem _ ha) (he ▸ mem_image_of_mem (fun i ↦ P.addr (n-i)) hb)
  · intro h d hd he
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hd
    obtain ⟨b, hb, he⟩ := mem_image.mp he
    exact h a ha b hb he.symm

/-- For ordered pairs a cross-address collision can occur only in the *same* era and its
macro containing `n/2`. Even there, disjoint left/right tags suffice. In particular it is
enough to clip this macro on just one side of each overlapping era. -/
theorem sites_of_midpoint {P : SitePlan} {n : ℕ} {S : Finset ℕ} (ho : ∀ a ∈ S, a < n-a)
    (hc : ∀ a ∈ S, ∀ b ∈ S, P.era a = P.era (n-b) →
      P.idx (P.era a) a = P.idx (P.era a) (n/2) →
      P.idx (P.era (n-b)) (n-b) = P.idx (P.era (n-b)) (n/2) →
      P.tag (P.era a) a ≠ P.tag (P.era (n-b)) (n-b)) : Sites P n S := by
  refine ⟨ho, (disjoint_iff ..).2 ?_⟩
  intro a ha b hb he
  have ht : P.era a = P.era (n-b) := congrArg Prod.fst he
  have hj : P.idx (P.era a) a = P.idx (P.era (n-b)) (n-b) := congrArg (fun d : Address ↦ d.2.1) he
  rw [← ht] at hj
  have hl : P.idx (P.era a) a ≤ P.idx (P.era a) (n/2) := Nat.div_le_div_right (by have := ho a ha; omega)
  have hr : P.idx (P.era a) (n/2) ≤ P.idx (P.era a) (n-b) := Nat.div_le_div_right (by have := ho b hb; omega)
  have hjl := le_antisymm hl (hr.trans_eq hj.symm)
  exact hc a ha b hb ht hjl (by rw [← ht, ← hj, hjl]) (congrArg (fun d : Address ↦ d.2.2) he)

theorem Sites.mono {P : SitePlan} {n : ℕ} {S T : Finset ℕ} (h : Sites P n S) (hT : T ⊆ S) :
    Sites P n T := ⟨fun a ha ↦ h.ordered a (hT ha),
    h.sep.mono (image_subset_image hT) (image_subset_image hT)⟩

/-- One entry of the deterministic incidence matrix. -/
def cell (P : SitePlan) (n : ℕ) (S : Finset ℕ) (d e : Address) : Finset ℕ :=
  S.filter (fun a ↦ P.addr a = d ∧ P.addr (n-a) = e)

@[simp] theorem mem_cell {P : SitePlan} {n a : ℕ} {S : Finset ℕ} {d e : Address} :
    a ∈ cell P n S d e ↔ a ∈ S ∧ P.addr a = d ∧ P.addr (n-a) = e := mem_filter

/-- Inside a cell only the single right row `u`, not a whole hub table, is needed. -/
def rightSites (P : SitePlan) (n : ℕ) (S : Finset ℕ) (d e : Address) (u : P.Row e) : Finset ℕ :=
  (cell P n S d e).filter (fun a ↦ P.PassAt e.1 (n-a) u)

/-- Geometric candidate bound with independent row *arguments*: no joint-law estimate is input. -/
def Cap (P : SitePlan) (n : ℕ) (S : Finset ℕ) (del : Address → Address → Finset Link)
    (C : Address → Address → ℕ) : Prop :=
  ∀ d ∈ lefts P S, ∀ e ∈ rights P n S, ∀ (r : P.Row d) (u : P.Row e),
    E66Far.frozenCount P d.1 (del d e) (rightSites P n S d e u) r ≤ C d e

/-- Off-incidence cells cost no candidates; in particular `C` may be zero there. -/
theorem cap_of_incident {P : SitePlan} {n : ℕ} {S : Finset ℕ}
    {del : Address → Address → Finset Link} {C : Address → Address → ℕ}
    (h : ∀ d e, (cell P n S d e).Nonempty → ∀ (r : P.Row d) (u : P.Row e),
      E66Far.frozenCount P d.1 (del d e) (rightSites P n S d e u) r ≤ C d e) :
    Cap P n S del C := by
  intro d _ e _ r u
  by_cases hc : (cell P n S d e).Nonempty
  · exact h d e hc r u
  · simp [E66Far.frozenCount, rightSites, not_nonempty_iff_eq_empty.mp hc]

/-- Exactly the unit tests used to extract the reciprocal prime product. -/
def Units (P : SitePlan) (n : ℕ) (S : Finset ℕ) (del : Address → Address → Finset Link) : Prop :=
  ∀ a ∈ S, P.DenomsNonzero (P.era a) a (del (P.addr a) (P.addr (n-a)) ∩ P.activeLinks (P.era a))

/-- Raw cell score: both actual `PassAt` tests, with rows supplied separately. -/
def K (P : SitePlan) (n : ℕ) (S : Finset ℕ) (d e : Address) (r : P.Row d) (u : P.Row e) : ℕ :=
  E66Far.rowCount P d.1 (rightSites P n S d e u) r

/-- First-stage mean at a fixed right row. -/
def meanK (P : SitePlan) (n : ℕ) (S : Finset ℕ) (d e : Address) (u : P.Row e) : ℝ :=
  ∫ r, (K P n S d e r u : ℝ) ∂P.rowLaw d

variable {P : SitePlan} {n : ℕ} {S : Finset ℕ} {del : Address → Address → Finset Link}
  {C : Address → Address → ℕ}

/-- A candidate bound on all sites remains valid on a deterministic subfamily (e.g. bad sites). -/
theorem Cap.mono {T : Finset ℕ} (hc : Cap P n S del C) (hT : T ⊆ S) : Cap P n T del C := by
  intro d hd e he r u
  exact (card_le_card (filter_subset_filter _ (filter_subset_filter _ (filter_subset_filter _ hT)))).trans
    (hc d (image_subset_image hT hd) e (image_subset_image hT he) r u)

theorem Units.mono {T : Finset ℕ} (hu : Units P n S del) (hT : T ⊆ S) : Units P n T del :=
  fun a ha ↦ hu a (hT ha)

theorem K_le (hc : Cap P n S del C) {d e : Address} (hd : d ∈ lefts P S) (he : e ∈ rights P n S)
    (r : P.Row d) (u : P.Row e) : K P n S d e r u ≤ C d e :=
  (E66Far.rowCount_le_frozenCount P d.1 (del d e) _ r).trans (hc d hd e he r u)

theorem meanK_le (hc : Cap P n S del C) (hu : Units P n S del) {d e : Address}
    (hd : d ∈ lefts P S) (he : e ∈ rights P n S) (u : P.Row e) :
    meanK P n S d e u ≤ C d e / E66Far.testedProduct P d.1 (del d e) := by
  apply E66Far.integral_rowCount_le _ _ _ _ _ (fun r ↦ hc d hd e he r u)
  intro a ha
  obtain ⟨hs, rfl, rfl⟩ := mem_cell.mp (mem_filter.mp ha).1
  exact hu a hs

/-- The actual host price is constant on an address. -/
def beta (P : SitePlan) (d : Address) : ℝ := P.chance d.1 d.2.1

@[simp] theorem beta_addr (P : SitePlan) (a : ℕ) : beta P (P.addr a) = P.price a := rfl

def weight (P : SitePlan) (d e : Address) : ℝ := beta P d * beta P e

theorem weight_nonneg (P : SitePlan) (d e : Address) : 0 ≤ weight P d e :=
  mul_nonneg (P.chance d.1 d.2.1).property.1 (P.chance e.1 e.2.1).property.1

/-- Price the raw caps without any saving in a leaf bound. -/
def rowCap (P : SitePlan) (n : ℕ) (S : Finset ℕ) (C : Address → Address → ℕ) (d : Address) : ℝ :=
  ∑ e ∈ rights P n S, weight P d e * C d e

/-- In a hub bound each cell gets its *own* left-row prime-product saving. -/
def colCap (P : SitePlan) (S : Finset ℕ) (del : Address → Address → Finset Link)
    (C : Address → Address → ℕ) (e : Address) : ℝ :=
  ∑ d ∈ lefts P S, weight P d e * C d e / E66Far.testedProduct P d.1 (del d e)

theorem rowCap_mono {T : Finset ℕ} (hT : T ⊆ S) (d : Address) : rowCap P n T C d ≤ rowCap P n S C d :=
  sum_le_sum_of_subset_of_nonneg (image_subset_image hT) fun _ _ _ ↦ mul_nonneg (weight_nonneg ..) (Nat.cast_nonneg _)

theorem colCap_mono {T : Finset ℕ} (hT : T ⊆ S) (e : Address) : colCap P T del C e ≤ colCap P S del C e :=
  sum_le_sum_of_subset_of_nonneg (image_subset_image hT) fun _ _ _ ↦
    div_nonneg (mul_nonneg (weight_nonneg ..) (Nat.cast_nonneg _)) (E66Far.testedProduct_pos ..).le

abbrev law (P : SitePlan) (A : Finset Address) := E66Hub.uniformTable (fun d : A ↦ P.Row d.val)

/-- One complete leaf, with all hub rows fixed. -/
def rowScore (P : SitePlan) (n : ℕ) (S : Finset ℕ) (d : Address)
    (y : E66Far.Subtable P (rights P n S)) (r : P.Row d) : ℝ :=
  ∑ e : rights P n S, weight P d e * K P n S d e r (y e)

/-- All the contributions to the conditional mean incident to one hub. -/
def colMean (P : SitePlan) (n : ℕ) (S : Finset ℕ) (e : Address) (u : P.Row e) : ℝ :=
  ∑ d ∈ lefts P S, weight P d e * meanK P n S d e u

def Y (P : SitePlan) (n : ℕ) (S : Finset ℕ) (d : lefts P S)
    (l : E66Far.Subtable P (lefts P S)) (y : E66Far.Subtable P (rights P n S)) : ℝ :=
  rowScore P n S d.val y (l d)

def Z (P : SitePlan) (n : ℕ) (S : Finset ℕ) (e : rights P n S)
    (y : E66Far.Subtable P (rights P n S)) : ℝ := colMean P n S e.val (y e)

theorem rowScore_mem_Icc (hc : Cap P n S del C) {d : Address} (hd : d ∈ lefts P S)
    (y : E66Far.Subtable P (rights P n S)) (r : P.Row d) :
    rowScore P n S d y r ∈ Set.Icc 0 (rowCap P n S C d) := by
  constructor
  · exact sum_nonneg fun _ _ ↦ mul_nonneg (weight_nonneg ..) (Nat.cast_nonneg _)
  · calc
      _ ≤ ∑ e : rights P n S, weight P d e * C d e := sum_le_sum fun e _ ↦
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (K_le hc hd e.2 r (y e))) (weight_nonneg ..)
      _ = _ := sum_coe_sort (rights P n S) (fun e ↦ weight P d e * C d e)

theorem colMean_mem_Icc (hc : Cap P n S del C) (hu : Units P n S del) {e : Address}
    (he : e ∈ rights P n S) (u : P.Row e) : colMean P n S e u ∈ Set.Icc 0 (colCap P S del C e) := by
  constructor
  · exact sum_nonneg fun _ _ ↦ mul_nonneg (weight_nonneg ..) (integral_nonneg fun _ ↦ Nat.cast_nonneg _)
  · apply sum_le_sum
    intro d hd
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (meanK_le hc hu hd he u) (weight_nonneg ..)

theorem integral_rowScore (P : SitePlan) (n : ℕ) (S : Finset ℕ) (d : Address)
    (y : E66Far.Subtable P (rights P n S)) :
    (∫ r, rowScore P n S d y r ∂P.rowLaw d) =
      ∑ e : rights P n S, weight P d e * meanK P n S d e (y e) := by
  unfold rowScore meanK
  rw [integral_finsetSum univ (fun _ _ ↦ Integrable.of_finite)]
  simp only [integral_const_mul]

/-- Sum over the leaf addresses first or the hub addresses first: this is pointwise in `y`. -/
theorem sum_integral_rowScore (P : SitePlan) (n : ℕ) (S : Finset ℕ)
    (y : E66Far.Subtable P (rights P n S)) :
    (∑ d : lefts P S, ∫ r, rowScore P n S d.val y r ∂P.rowLaw d.val) =
      ∑ e : rights P n S, Z P n S e y := by
  simp_rw [integral_rowScore]
  rw [sum_comm]
  exact sum_congr rfl fun e _ ↦ sum_coe_sort _ (fun d ↦ weight P d e.val * meanK P n S d e.val (y e))

/-- The actual row-pair matrix verifies the two stages on the product of the two finite
subtables. On this product no separation is needed; `Sites.sep` is used only at pullback. -/
theorem stages (hc : Cap P n S del C) (hu : Units P n S del) {b₁ b₂ : ℝ}
    (h₁ : ∀ d ∈ lefts P S, rowCap P n S C d ≤ b₁)
    (h₂ : ∀ e ∈ rights P n S, colCap P S del C e ≤ b₂) :
    E66Hub.Stages (law P (lefts P S)) (law P (rights P n S)) univ univ (Y P n S) (Z P n S) b₁ b₂ where
  leaf_meas _ _ := measurable_of_finite _
  leaf_bound d _ := ae_of_all _ fun p ↦ let h := rowScore_mem_Icc hc d.2 p.2 (p.1 d)
                                        ⟨h.1, h.2.trans (h₁ d d.2)⟩
  leaf_indep := ae_of_all _ fun y ↦ iIndepFun.precomp Subtype.val_injective
    (iIndepFun_infinitePi (X := fun (d : lefts P S) ↦ rowScore P n S d.val y) (fun _ ↦ measurable_of_finite _))
  hub_meas _ _ := (measurable_of_finite _).aemeasurable
  hub_bound e _ := ae_of_all _ fun y ↦ let h := colMean_mem_Icc hc hu e.2 (y e)
                                       ⟨h.1, h.2.trans (h₂ e e.2)⟩
  hub_indep := iIndepFun.precomp Subtype.val_injective
    (iIndepFun_infinitePi (X := fun (e : rights P n S) ↦ colMean P n S e.val) (fun _ ↦ measurable_of_finite _))
  mean_eq := ae_of_all _ fun y ↦ by
    refine Eq.trans ?_ (sum_integral_rowScore P n S y)
    apply sum_congr rfl
    intro d _
    exact (measurePreserving_eval_infinitePi (fun i : lefts P S ↦ P.rowLaw i.val) d).hasLaw.integral_comp
      (measurable_of_finite (rowScore P n S d.val y)).aestronglyMeasurable

/-- The fibers partition the original site sum exactly, including empty rows/cells. -/
theorem sum_cells {M : Type*} [AddCommMonoid M] (P : SitePlan) (n : ℕ) (S : Finset ℕ) (f : ℕ → M) :
    (∑ d ∈ lefts P S, ∑ e ∈ rights P n S, ∑ a ∈ cell P n S d e, f a) = ∑ a ∈ S, f a := by
  calc
    _ = ∑ d ∈ lefts P S, ∑ a ∈ S with P.addr a = d, f a := by
      apply sum_congr rfl
      intro d _
      simpa only [cell, filter_filter] using sum_fiberwise_of_maps_to
        (s := S.filter (fun a ↦ P.addr a = d)) (t := rights P n S) (g := fun a ↦ P.addr (n-a))
        (fun _ h ↦ mem_image_of_mem _ (mem_filter.mp h).1) f
    _ = _ := sum_fiberwise_of_maps_to (fun _ h ↦ mem_image_of_mem P.addr h) f

/-- At the rows of a master table, a priced cell is exactly the sum of the actual priced gates. -/
theorem weight_mul_K_eq_sum (P : SitePlan) (n : ℕ) (S : Finset ℕ) (d e : Address) (x : P.Master) :
    weight P d e * K P n S d e (x d) (x e) = ∑ a ∈ cell P n S d e,
      P.pricedGateAt (P.era a) a x * P.pricedGateAt (P.era (n-a)) (n-a) x := by
  unfold K E66Far.rowCount rightSites
  rw [← sum_boole, sum_filter, mul_sum]
  apply sum_congr rfl
  intro a ha
  obtain ⟨_, rfl, rfl⟩ := mem_cell.mp ha
  change weight P (P.addr a) (P.addr (n-a)) *
    (if P.PassAt (P.era (n-a)) (n-a) (x (P.addr (n-a))) then
      (if P.PassAt (P.era a) a (x (P.addr a)) then 1 else 0) else 0) = _
  by_cases hl : P.PassAt (P.era a) a (x (P.addr a)) <;>
    by_cases hr : P.PassAt (P.era (n-a)) (n-a) (x (P.addr (n-a))) <;>
    simp [weight, SitePlan.gate, hl, hr]

/-- No new random variable: this is the literal certificate mass on the realized pool. -/
abbrev mass (P : SitePlan) (n : ℕ) (S : Finset ℕ) (x : P.Master) : ℝ :=
  (P.host (P.shift x)).mass n (S ∩ (P.host (P.shift x)).pool n)

abbrev mean (P : SitePlan) (n : ℕ) (S : Finset ℕ) : ℝ := ∫ x, mass P n S x ∂P.tableLaw

abbrev split (P : SitePlan) (n : ℕ) (S : Finset ℕ) :=
  E66Hub.splitTable (α := P.Row) (lefts P S : Set Address) (rights P n S : Set Address)

theorem measurePreserving_split (hs : Disjoint (lefts P S) (rights P n S)) :
    MeasurePreserving (split P n S) P.tableLaw ((law P (lefts P S)).prod (law P (rights P n S))) :=
  E66Hub.measurePreserving_uniformSplit (disjoint_coe.mpr hs)

/-- Pointwise, not just in distribution. Ordering identifies the sum with the literal pool;
no disjointness is needed for this identity, even if `split` repeats coordinates. -/
theorem score_split_eq_mass (ho : ∀ a ∈ S, a < n-a) (x : P.Master) :
    E66Hub.score univ (Y P n S) (split P n S x) = mass P n S x := by
  let f (d e : Address) := weight P d e * K P n S d e (x d) (x e)
  calc
    _ = ∑ d : lefts P S, ∑ e : rights P n S, f d.val e.val := rfl
    _ = ∑ d ∈ lefts P S, ∑ e ∈ rights P n S, f d e := by
      rw [sum_coe_sort (lefts P S) (fun d ↦ ∑ e : rights P n S, f d e.val)]
      exact sum_congr rfl fun d _ ↦ sum_coe_sort _ (f d)
    _ = ∑ a ∈ S, P.pricedGateAt (P.era a) a x * P.pricedGateAt (P.era (n-a)) (n-a) x := by
      simp_rw [f, weight_mul_K_eq_sum]
      exact sum_cells ..
    _ = _ := (P.poolMass_inter_eq n S ho x).symm

theorem integrable_mass (ho : ∀ a ∈ S, a < n-a) : Integrable (mass P n S) P.tableLaw := by
  change Integrable (fun x ↦ mass P n S x) P.tableLaw
  simp_rw [mass, P.poolMass_inter_eq n S ho]
  exact integrable_finsetSum S fun a _ ↦ P.integrable_pricedGateAt_pair _ _ a (n-a)

/-- Optional deterministic center formula, directly from `E66GateMean`. Unlike concentration,
this evaluation needs the full active unit tests and prescribed prices at both endpoints. -/
theorem mean_eq_mask_sum (hs : Sites P n S)
    (h₀ : ∀ a ∈ S, P.DenomsNonzero (P.era a) a (P.activeLinks (P.era a)))
    (h₁ : ∀ a ∈ S, P.DenomsNonzero (P.era (n-a)) (n-a) (P.activeLinks (P.era (n-a))))
    (hp₀ : ∀ a ∈ S, P.PriceAt (P.era a) a) (hp₁ : ∀ a ∈ S, P.PriceAt (P.era (n-a)) (n-a)) :
    mean P n S = ∑ a ∈ S, (P.normalizedMask (P.era a) a * P.normalizedMask (P.era (n-a)) (n-a)) *
      (P.roundedWeight (P.era a) a * P.roundedWeight (P.era (n-a)) (n-a)) := by
  simp_rw [mean, mass, P.poolMass_inter_eq n S hs.ordered]
  exact P.integral_sum_price_gate S n (fun a ha ↦ (disjoint_iff ..).mp hs.sep a ha a ha) h₀ h₁ hp₀ hp₁

/-- The center used by `Stages` is the integral of the realized mass on the master law. -/
theorem mean_eq_hub (hs : Sites P n S) {b₁ b₂ : ℝ}
    (h : E66Hub.Stages (law P (lefts P S)) (law P (rights P n S)) univ univ (Y P n S) (Z P n S) b₁ b₂) :
    mean P n S = E66Chernoff.meanSum (law P (rights P n S)) univ (Z P n S) := by
  calc
    _ = ∫ x, E66Hub.score univ (Y P n S) (split P n S x) ∂P.tableLaw :=
      integral_congr_ae (ae_of_all _ fun x ↦ (score_split_eq_mass hs.ordered x).symm)
    _ = ∫ p, E66Hub.score univ (Y P n S) p ∂(law P (lefts P S)).prod (law P (rights P n S)) :=
      (measurePreserving_split hs.sep).hasLaw.integral_comp h.measurable_score.aestronglyMeasurable
    _ = _ := h.integral_score

/-- Two-sided tail for the literal restricted pool mass centered at its actual expectation. -/
theorem measure_abs_sub_mean (hs : Sites P n S) (hc : Cap P n S del C) (hu : Units P n S del)
    {ε A L : ℝ} (hε : 0 < ε) (hA : 0 < A) (hL : 0 ≤ L)
    (h₁ : ∀ d ∈ lefts P S, rowCap P n S C d ≤ E66Hub.cap ε A)
    (h₂ : ∀ e ∈ rights P n S, colCap P S del C e ≤ E66Hub.cap ε A)
    (hM : mean P n S ≤ A * L) :
    P.tableLaw.real {x | ε * L ≤ |mass P n S x - mean P n S|} ≤ 2 * Real.exp (-3 * L) := by
  have h := stages hc hu h₁ h₂
  have hm := mean_eq_hub hs h
  simpa only [score_split_eq_mass hs.ordered, ← hm] using h.measure_abs_sub_mean_map
    (measurePreserving_split hs.sep) hε hA hL le_rfl le_rfl (hm ▸ hM)

/-- Tiny-mean one-sided tail, for example on the deterministic near-bad sites. -/
theorem measure_upper_tiny (hs : Sites P n S) (hc : Cap P n S del C) (hu : Units P n S del)
    {η L : ℝ} (hη : 0 < η) (hL : 0 ≤ L)
    (h₁ : ∀ d ∈ lefts P S, rowCap P n S C d ≤ η / 2000)
    (h₂ : ∀ e ∈ rights P n S, colCap P S del C e ≤ η / 2000)
    (hM : mean P n S ≤ η * L / 2) :
    P.tableLaw.real {x | η * L ≤ mass P n S x} ≤ Real.exp (-3 * L) := by
  have h := stages hc hu h₁ h₂
  simpa only [score_split_eq_mass hs.ordered] using h.measure_upper_tiny_map
    (measurePreserving_split hs.sep) hη hL le_rfl le_rfl (mean_eq_hub hs h ▸ hM)

/-- Conditional one-stage alternative: a bound on the **sum** of the column caps bounds the
whole conditional mean for every hub assignment. No uniform small column cap is needed. -/
theorem measure_upper_of_sum_colCap (hs : Sites P n S) (hc : Cap P n S del C) (hu : Units P n S del)
    {B m s z : ℝ} (hB : 0 < B) (hz : 0 ≤ z) (h₁ : ∀ d ∈ lefts P S, rowCap P n S C d ≤ B)
    (hM : ∑ e ∈ rights P n S, colCap P S del C e ≤ m) :
    P.tableLaw.real {x | s ≤ mass P n S x} ≤ Real.exp ((Real.exp (z * B) - 1) * m / B - z * s) := by
  have h := E66Far.measure_upper_frozen_hubs P _ _ hs.sep (fun d ↦ rowScore P n S d.val)
    (s := s) (m := m) hB hz (fun d y r ↦ by
      have hb := rowScore_mem_Icc hc d.2 y r
      exact ⟨hb.1, hb.2.trans (h₁ d d.2)⟩) (fun y ↦ by
      rw [sum_integral_rowScore]
      calc
        _ ≤ ∑ e : rights P n S, colCap P S del C e.val :=
          sum_le_sum fun e _ ↦ (colMean_mem_Icc hc hu e.2 (y e)).2
        _ = _ := sum_coe_sort _ (colCap P S del C)
        _ ≤ _ := hM)
  change P.tableLaw.real {x | s ≤ E66Hub.score univ (Y P n S) (split P n S x)} ≤ _ at h
  simpa only [score_split_eq_mass hs.ordered] using h

end E66BiGate
