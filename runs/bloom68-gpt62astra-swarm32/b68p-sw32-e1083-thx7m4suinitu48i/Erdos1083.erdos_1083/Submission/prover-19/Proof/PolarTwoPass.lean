import FormalConjecturesUtil

/-!
# Finite budgets for two successive strict-cell cuts

In the first pass `source` counts X and `crossing` counts Y. In a second pass **these
roles reverse**. `edge` counts selected edges, a separately balanced measure; control of
crossings alone does not bound edge loss. All populations are real (finite cardinalities
can be cast), and only the cell index sets must be finite.

`twoPass_budget` takes arbitrary positive shrink factors and independent constants for
edge balance, source balance and crossing multiplicity. `twoPass_pow_budget` is the
natural-degree-power version with unit balance constants. Strict inequalities define
heavy cells: ties survive. Nothing requires positive total mass or a nonempty cell.
`twoPass_mass_split` keeps the unassigned masses (in particular wall masses) separate.
All results are conditional finite accounting, not assertions that cuts exist.
-/

namespace Polar24

set_option autoImplicit false

open Finset

noncomputable section

variable {ι : Type*} {κ : ι → Type*}

/-- Strict cells of one pass; the cut need not assign all parent mass to strict cells. -/
structure Cut (I : Type*) where
  cells : Finset I
  edge : I → ℝ
  source : I → ℝ
  crossing : I → ℝ

namespace Cut

variable (P : Cut ι)

/-- Numerical input bounds on the strict cells. `edgeCap` and `sourceCap` need not
use the same balance constant. `crossTotal` bounds a **sum**, not a cell maximum. -/
structure Bounds (edgeCap sourceCap crossTotal : ℝ) : Prop where
  edge_nonneg : ∀ i ∈ P.cells, 0 ≤ P.edge i
  source_nonneg : ∀ i ∈ P.cells, 0 ≤ P.source i
  crossing_nonneg : ∀ i ∈ P.cells, 0 ≤ P.crossing i
  edge_le : ∀ i ∈ P.cells, P.edge i ≤ edgeCap
  source_le : ∀ i ∈ P.cells, P.source i ≤ sourceCap
  crossing_sum_le : ∑ i ∈ P.cells, P.crossing i ≤ crossTotal

/-- The cells discarded at threshold `t`. -/
def heavy (t : ℝ) : Finset ι := P.cells.filter fun i ↦ t < P.crossing i

/-- The cells retained at threshold `t` (including ties). -/
def light (t : ℝ) : Finset ι := P.cells.filter fun i ↦ P.crossing i ≤ t

/-- Selected edge mass of strict cells before pruning. -/
def strictMass : ℝ := ∑ i ∈ P.cells, P.edge i

/-- Selected edge mass discarded by the crossing-list test alone. -/
def loss (t : ℝ) : ℝ := ∑ i ∈ P.heavy t, P.edge i

@[simp] theorem mem_heavy {t : ℝ} {i : ι} : i ∈ P.heavy t ↔ i ∈ P.cells ∧ t < P.crossing i :=
  mem_filter

@[simp] theorem mem_light {t : ℝ} {i : ι} : i ∈ P.light t ↔ i ∈ P.cells ∧ P.crossing i ≤ t :=
  mem_filter

/-- Splitting the strict mass by the pruning test loses no terms. -/
theorem loss_add_light (t : ℝ) : P.loss t + ∑ i ∈ P.light t, P.edge i = P.strictMass := by
  simpa [loss, heavy, light, strictMass, not_lt] using
    sum_filter_add_sum_filter_not P.cells (fun i ↦ t < P.crossing i) P.edge

/-- Counting Markov bound with a strict test. If the mean allowance `b` is zero,
all crossing populations vanish, and the heavy set is empty. -/
theorem heavy_card_le {n b L : ℝ} (hn : 0 ≤ n) (hb : 0 ≤ b) (hL : 0 < L)
    (hq : ∀ i ∈ P.cells, 0 ≤ P.crossing i)
    (hs : ∑ i ∈ P.cells, P.crossing i ≤ n * b) :
    ((P.heavy (L * b)).card : ℝ) ≤ n / L := by
  by_cases hb' : 0 < b
  · let H := P.heavy (L * b)
    have h : ((H.card : ℝ) * L) * b ≤ n * b := calc
      _ = ∑ _i ∈ H, L * b := by simp [mul_assoc]
      _ ≤ ∑ i ∈ H, P.crossing i :=
        sum_le_sum fun _ hi ↦ ((P.mem_heavy.mp hi).2).le
      _ ≤ ∑ i ∈ P.cells, P.crossing i :=
        sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun i hi _ ↦ hq i hi
      _ ≤ _ := hs
    exact (le_div_iff₀ hL).mpr (le_of_mul_le_mul_right h hb')
  · obtain rfl : b = 0 := le_antisymm (le_of_not_gt hb') hb
    have hs0 := (sum_eq_zero_iff_of_nonneg hq).mp
      (le_antisymm (by simpa using hs) (sum_nonneg hq))
    have hem : P.heavy 0 = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi ↦ by
      obtain ⟨hi', hlt⟩ := P.mem_heavy.mp hi
      simp [hs0 i hi'] at hlt
    simpa [hem] using div_nonneg hn hL.le

end Cut

/-- `n` is the balanced denominator and `c` the crossing shrink. The mean crossing
allowance before pruning is `crossFactor * opposite / c`. `edgeFactor` and
`sourceFactor` belong to two different partitioned measures. -/
structure CutFactors where
  n : ℝ
  c : ℝ
  edgeFactor : ℝ
  sourceFactor : ℝ
  crossFactor : ℝ
  n_pos : 0 < n
  c_pos : 0 < c
  edgeFactor_pos : 0 < edgeFactor
  sourceFactor_nonneg : 0 ≤ sourceFactor
  crossFactor_nonneg : 0 ≤ crossFactor

/-- Inflate the threshold by the edge balance constant to keep the loss at `M/K`. -/
def CutFactors.threshold (F : CutFactors) (K opposite : ℝ) : ℝ :=
  K * F.edgeFactor * F.crossFactor * opposite / F.c

/-- One pass: convert the count of high-crossing cells to discarded **edge** mass
using edge balance. The statement never divides by a population, crossing constant or edge total. -/
theorem Cut.loss_le (P : Cut ι) (F : CutFactors) {K M y sourceCap : ℝ}
    (hK : 0 < K) (hM : 0 ≤ M) (hy : 0 ≤ y)
    (h : P.Bounds (F.edgeFactor * M / F.n) sourceCap (F.crossFactor * (F.n / F.c) * y)) :
    P.loss (F.threshold K y) ≤ M / K := by
  let b := F.crossFactor * y / F.c
  have hb : 0 ≤ b := div_nonneg (mul_nonneg F.crossFactor_nonneg hy) F.c_pos.le
  have hc := P.heavy_card_le F.n_pos.le hb (mul_pos hK F.edgeFactor_pos) h.crossing_nonneg
    (h.crossing_sum_le.trans_eq (show F.crossFactor * (F.n / F.c) * y = F.n * b by
      dsimp [b]; ring))
  have ht : F.threshold K y = K * F.edgeFactor * b := by unfold CutFactors.threshold b; ring
  rw [Cut.loss, ht]
  calc
    _ ≤ ∑ _i ∈ P.heavy (K * F.edgeFactor * b), F.edgeFactor * M / F.n :=
      sum_le_sum fun _ hi ↦ h.edge_le _ (P.mem_heavy.mp hi).1
    _ = ((P.heavy (K * F.edgeFactor * b)).card : ℝ) * (F.edgeFactor * M / F.n) := by simp
    _ ≤ F.n / (K * F.edgeFactor) * (F.edgeFactor * M / F.n) :=
      mul_le_mul_of_nonneg_right hc (div_nonneg (mul_nonneg F.edgeFactor_pos.le hM) F.n_pos.le)
    _ = _ := by field_simp [F.n_pos.ne', F.edgeFactor_pos.ne']

variable (P : Cut ι) (Q : (i : ι) → Cut (κ i))

/-- All strict-strict leaves before any pruning. The second index type can depend on `i`. -/
def strictLeaves : Finset (Sigma κ) := P.cells.sigma fun i ↦ (Q i).cells

/-- Only fibers over retained first cells are visited by the second pass. -/
def keptLeaves (t₁ : ℝ) (t₂ : ι → ℝ) : Finset (Sigma κ) :=
  (P.light t₁).sigma fun i ↦ (Q i).light (t₂ i)

/-- Second-pass discarded edge mass, not charging any first-heavy cell again. -/
def secondLoss (t₁ : ℝ) (t₂ : ι → ℝ) : ℝ :=
  ∑ i ∈ P.light t₁, (Q i).loss (t₂ i)

/-- Every retained leaf belongs to the original strict forest. -/
theorem keptLeaves_subset (t₁ : ℝ) (t₂ : ι → ℝ) : keptLeaves P Q t₁ t₂ ⊆ strictLeaves P Q :=
  sigma_mono (filter_subset ..) fun _ ↦ filter_subset ..

/-- Product bound on the entire strict forest, allowing nonuniform second fibers. -/
theorem strictLeaves_card_le {num₁ num₂ : ℕ} (h₁ : P.cells.card ≤ num₁)
    (h₂ : ∀ i ∈ P.cells, (Q i).cells.card ≤ num₂) : (strictLeaves P Q).card ≤ num₁ * num₂ := by
  rw [strictLeaves, card_sigma]
  calc
    _ ≤ ∑ _i ∈ P.cells, num₂ := sum_le_sum h₂
    _ = P.cells.card * num₂ := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ h₁

/-- Counting just the surviving leaves needs a second fanout bound only on branches
actually visited by the second pass. No condition on a pruned branch's fiber. -/
theorem keptLeaves_card_le (t₁ : ℝ) (t₂ : ι → ℝ) {num₁ num₂ : ℕ} (h₁ : P.cells.card ≤ num₁)
    (h₂ : ∀ i ∈ P.light t₁, (Q i).cells.card ≤ num₂) :
    (keptLeaves P Q t₁ t₂).card ≤ num₁ * num₂ := by
  calc
    _ ≤ (strictLeaves {P with cells := P.light t₁} Q).card :=
      card_le_card (sigma_mono (by rfl) fun _ ↦ filter_subset ..)
    _ ≤ _ := strictLeaves_card_le _ Q ((card_filter_le ..).trans h₁) h₂

/-- Integral fanouts and their real ceilings. For example, set `cap₁ = C₁ * D₁^h`
and `cap₂ = C₂ * D₂^j`; there is no rounding loss in the product inequality. -/
theorem twoPass_leaf_counts (t₁ : ℝ) (t₂ : ι → ℝ) {num₁ num₂ : ℕ} {cap₁ cap₂ : ℝ}
    (h₁ : P.cells.card ≤ num₁) (h₂ : ∀ i ∈ P.cells, (Q i).cells.card ≤ num₂)
    (hc₁ : (num₁ : ℝ) ≤ cap₁) (hc₂ : (num₂ : ℝ) ≤ cap₂) :
    (keptLeaves P Q t₁ t₂).card ≤ (strictLeaves P Q).card ∧
      (strictLeaves P Q).card ≤ num₁ * num₂ ∧ ((strictLeaves P Q).card : ℝ) ≤ cap₁ * cap₂ := by
  have hn := strictLeaves_card_le P Q h₁ h₂
  refine ⟨card_le_card (keptLeaves_subset P Q t₁ t₂), hn, ?_⟩
  calc
    _ ≤ (num₁ : ℝ) * num₂ := by exact_mod_cast hn
    _ ≤ cap₁ * cap₂ := mul_le_mul hc₁ hc₂ (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hc₁)

/-- The second pruning loss can in fact use only the mass left *after* first pruning. -/
theorem secondLoss_le_of_local {t₁ K : ℝ} {t₂ : ι → ℝ}
    (h : ∀ i ∈ P.light t₁, (Q i).loss (t₂ i) ≤ P.edge i / K) :
    secondLoss P Q t₁ t₂ ≤ (P.strictMass - P.loss t₁) / K := by
  calc
    _ ≤ ∑ i ∈ P.light t₁, P.edge i / K := sum_le_sum h
    _ = (∑ i ∈ P.light t₁, P.edge i) / K := (sum_div ..).symm
    _ = _ := by rw [← P.loss_add_light t₁]; ring

/-- Accounting for both walls and both pruning operations. The first difference is
unassigned first mass; the fiberwise differences are unassigned second masses, **only**
for first-light cells. There is no assertion that boundary mass is small. -/
theorem twoPass_mass_split (M t₁ : ℝ) (t₂ : ι → ℝ) :
    (M - P.strictMass) + P.loss t₁ + (∑ i ∈ P.light t₁, (P.edge i - (Q i).strictMass)) +
      secondLoss P Q t₁ t₂ + (∑ p ∈ keptLeaves P Q t₁ t₂, (Q p.1).edge p.2) = M := by
  have h₂ := sum_congr (s₁ := P.light t₁) rfl fun i _ ↦ (Q i).loss_add_light (t₂ i)
  rw [sum_add_distrib] at h₂
  rw [keptLeaves, sum_sigma, secondLoss, sum_sub_distrib]
  linarith only [P.loss_add_light t₁, h₂]

/-- The wall/unassigned terms in `twoPass_mass_split` are nonnegative under the
usual mass inequalities; strict-mass *equalities* are not needed. -/
theorem twoPass_residuals_nonneg {M t₁ : ℝ} (h₁ : P.strictMass ≤ M)
    (h₂ : ∀ i ∈ P.light t₁, (Q i).strictMass ≤ P.edge i) :
    0 ≤ M - P.strictMass ∧ 0 ≤ ∑ i ∈ P.light t₁, (P.edge i - (Q i).strictMass) :=
  ⟨sub_nonneg.mpr h₁, sum_nonneg fun i hi ↦ sub_nonneg.mpr (h₂ i hi)⟩

/-- Output of the two balancing/pruning passes. In a leaf, X is the *crossing*
population and Y is the *source* population of the second pass. -/
structure TwoPassBudget (t₁ : ℝ) (t₂ : ι → ℝ) (M K₁ K₂ eMax xMax yMax : ℝ) : Prop where
  first_loss : P.loss t₁ ≤ M / K₁
  local_loss : ∀ i ∈ P.light t₁, (Q i).loss (t₂ i) ≤ P.edge i / K₂
  second_loss : secondLoss P Q t₁ t₂ ≤ M / K₂
  leaf_bounds : ∀ p ∈ keptLeaves P Q t₁ t₂,
    (Q p.1).edge p.2 ≤ eMax ∧ (Q p.1).crossing p.2 ≤ xMax ∧ (Q p.1).source p.2 ≤ yMax

/-- Flexible two-pass budget. A second pass is required **only at surviving parents**.
The local `P.edge i / K₂` bounds sum against the parent strict edge mass, not against
the number of first cells. -/
theorem twoPass_budget (F G : CutFactors) {M x y K₁ K₂ : ℝ}
    (hM : 0 ≤ M) (hy : 0 ≤ y) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (htotal : P.strictMass ≤ M)
    (h₁ : P.Bounds (F.edgeFactor * M / F.n) (F.sourceFactor * x / F.n)
      (F.crossFactor * (F.n / F.c) * y))
    (h₂ : ∀ i ∈ P.light (F.threshold K₁ y),
      (Q i).Bounds (G.edgeFactor * P.edge i / G.n) (G.sourceFactor * P.crossing i / G.n)
        (G.crossFactor * (G.n / G.c) * P.source i)) :
    TwoPassBudget P Q (F.threshold K₁ y) (fun i ↦ G.threshold K₂ (P.source i)) M K₁ K₂
      (G.edgeFactor * F.edgeFactor * M / (F.n * G.n))
      (K₂ * G.edgeFactor * G.crossFactor * F.sourceFactor * x / (F.n * G.c))
      (G.sourceFactor * K₁ * F.edgeFactor * F.crossFactor * y / (F.c * G.n)) := by
  have hlocal (i) (hi : i ∈ P.light (F.threshold K₁ y)) :=
    (Q i).loss_le G hK₂ (h₁.edge_nonneg i (P.mem_light.mp hi).1)
      (h₁.source_nonneg i (P.mem_light.mp hi).1) (h₂ i hi)
  refine ⟨P.loss_le F hK₁ hM hy h₁, hlocal, ?_, ?_⟩
  · have hl : 0 ≤ P.loss (F.threshold K₁ y) :=
      sum_nonneg fun i hi ↦ h₁.edge_nonneg i (P.mem_heavy.mp hi).1
    exact (secondLoss_le_of_local P Q hlocal).trans <|
      div_le_div_of_nonneg_right ((sub_le_self _ hl).trans htotal) hK₂.le
  · intro p hp
    obtain ⟨hi, hj⟩ := mem_sigma.mp hp
    obtain ⟨hi', hy₁⟩ := P.mem_light.mp hi
    obtain ⟨hj', hx₂⟩ := (Q p.1).mem_light.mp hj
    refine ⟨(h₂ _ hi).edge_le _ hj' |>.trans ?_, hx₂.trans ?_, (h₂ _ hi).source_le _ hj' |>.trans ?_⟩
    · calc
        _ ≤ G.edgeFactor * (F.edgeFactor * M / F.n) / G.n :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h₁.edge_le _ hi')
            G.edgeFactor_pos.le) G.n_pos.le
        _ = _ := by ring
    · calc
        G.threshold K₂ (P.source p.1) ≤ G.threshold K₂ (F.sourceFactor * x / F.n) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h₁.source_le _ hi')
            (mul_nonneg (mul_nonneg hK₂.le G.edgeFactor_pos.le) G.crossFactor_nonneg)) G.c_pos.le
        _ = _ := by unfold CutFactors.threshold; ring
    · calc
        _ ≤ G.sourceFactor * F.threshold K₁ y / G.n := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hy₁ G.sourceFactor_nonneg) G.n_pos.le
        _ = _ := by unfold CutFactors.threshold; ring

namespace TwoPassBudget

variable {P Q} {t₁ M K₁ K₂ eMax xMax yMax : ℝ} {t₂ : ι → ℝ}

/-- Only the two disjoint heavy charges, not the wall terms, enter this bound. -/
theorem total_loss_le (B : TwoPassBudget P Q t₁ t₂ M K₁ K₂ eMax xMax yMax) :
    P.loss t₁ + secondLoss P Q t₁ t₂ ≤ M / K₁ + M / K₂ :=
  add_le_add B.first_loss B.second_loss

/-- Read the real-valued leaf budgets as bounds on cardinalities of actual finite
parameter lists (e.g. in affine charts). The only bridge needed from a chart is the
indicated bound on its population; no geometry is assumed here. -/
theorem parameter_cards_le (B : TwoPassBudget P Q t₁ t₂ M K₁ K₂ eMax xMax yMax)
    {p : Sigma κ} (hp : p ∈ keptLeaves P Q t₁ t₂) {X Y : Type*} (A : Finset X) (D : Finset Y)
    (hx : (A.card : ℝ) ≤ (Q p.1).crossing p.2) (hy : (D.card : ℝ) ≤ (Q p.1).source p.2) :
    (A.card : ℝ) ≤ xMax ∧ (D.card : ℝ) ≤ yMax :=
  ⟨hx.trans (B.leaf_bounds _ hp).2.1, hy.trans (B.leaf_bounds _ hp).2.2⟩

/-- In particular, distinct markers on the *finite lists* suffice to transfer the
population bound back to the original parameter records. No globally injective
parametrization is required. -/
theorem parameter_cards_of_injOn (B : TwoPassBudget P Q t₁ t₂ M K₁ K₂ eMax xMax yMax)
    {p : Sigma κ} (hp : p ∈ keptLeaves P Q t₁ t₂) {X Y U V : Type*} [DecidableEq U] [DecidableEq V]
    (A : Finset X) (D : Finset Y) (u : X → U) (v : Y → V) (hu : Set.InjOn u A) (hv : Set.InjOn v D)
    (hx : ((A.image u).card : ℝ) ≤ (Q p.1).crossing p.2)
    (hy : ((D.image v).card : ℝ) ≤ (Q p.1).source p.2) :
    (A.card : ℝ) ≤ xMax ∧ (D.card : ℝ) ≤ yMax := by
  simpa only [card_image_of_injOn hu, card_image_of_injOn hv] using
    B.parameter_cards_le hp (A.image u) (D.image v) hx hy

private theorem rescale {a : ℕ} {u R r L d : ℝ} (hu : u ≤ R ^ a) (hR : 0 ≤ R)
    (hL : 0 ≤ L) (hd : 0 < d) (hs : L ≤ r ^ a * d) : L * u / d ≤ (r * R) ^ a := by
  apply (div_le_iff₀ hd).mpr
  calc
    L * u ≤ L * R ^ a := mul_le_mul_of_nonneg_left hu hL
    _ ≤ (r ^ a * d) * R ^ a := mul_le_mul_of_nonneg_right hs (pow_nonneg hR a)
    _ = _ := by rw [mul_pow]; ring

/-- Prescribed-scale form. For parent caps `x ≤ R^a`, `y ≤ R^b`, it suffices that
the two net denominators absorb `Lx/r^a` and `Ly/r^b` (stated without division by `r`).
This is a size bound, not an inheritance assertion for other caps inside a leaf. -/
theorem scaled_sizes {a b : ℕ} {x y R r Lx Ly dx dy : ℝ}
    (B : TwoPassBudget P Q t₁ t₂ M K₁ K₂ eMax (Lx * x / dx) (Ly * y / dy))
    (hR : 0 ≤ R) (hx : x ≤ R ^ a) (hy : y ≤ R ^ b) (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly)
    (hdx : 0 < dx) (hdy : 0 < dy) (hsx : Lx ≤ r ^ a * dx) (hsy : Ly ≤ r ^ b * dy)
    {p : Sigma κ} (hp : p ∈ keptLeaves P Q t₁ t₂) :
    (Q p.1).crossing p.2 ≤ (r * R) ^ a ∧ (Q p.1).source p.2 ≤ (r * R) ^ b :=
  ⟨(B.leaf_bounds _ hp).2.1.trans (rescale hx hR hLx hdx hsx),
   (B.leaf_bounds _ hp).2.2.trans (rescale hy hR hLy hdy hsy)⟩

end TwoPassBudget

/-- An omitted pass can be represented by a single cell carrying the original masses. -/
def Cut.skip (M x y : ℝ) : Cut Unit := ⟨{()}, fun _ ↦ M, fun _ ↦ x, fun _ ↦ y⟩

/-- A degree-one identity pass has no wall, and a threshold at least the opposite
population leaves its unique cell untouched. -/
theorem Cut.skip_spec {M x y t : ℝ} (hM : 0 ≤ M) (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : y ≤ t) :
    (Cut.skip M x y).Bounds M x y ∧ (Cut.skip M x y).strictMass = M ∧
      (Cut.skip M x y).light t = {()} ∧ (Cut.skip M x y).loss t = 0 := by
  constructor
  · constructor <;> simp [Cut.skip, hM, hx, hy]
  · simp [Cut.skip, Cut.strictMass, Cut.light, Cut.loss, Cut.heavy, ht, not_lt.mpr ht]

/- Degree-power specialization. -/

/-- Use `D^h` and `D^codim` as the two factors, with freely chosen balance and
crossing constants. `D = 1` gives two unit factors for an omitted pass. -/
def CutFactors.powers (D : ℝ) (h codim : ℕ) (A B C : ℝ) (hD : 1 ≤ D) (hA : 0 < A)
    (hB : 0 ≤ B) (hC : 0 ≤ C) : CutFactors where
  n := D ^ h
  c := D ^ codim
  edgeFactor := A
  sourceFactor := B
  crossFactor := C
  n_pos := pow_pos (zero_lt_one.trans_le hD) _
  c_pos := pow_pos (zero_lt_one.trans_le hD) _
  edgeFactor_pos := hA
  sourceFactor_nonneg := hB
  crossFactor_nonneg := hC

/-- Converting the ratio to a *natural* difference exponent needs `codim ≤ h`,
except at unit degree. Without this condition truncated subtraction would be unsound. -/
theorem degree_ratio {D : ℝ} {h codim : ℕ} (hD : 1 ≤ D) (hc : codim ≤ h ∨ D = 1) :
    D ^ h / D ^ codim = D ^ (h - codim) := by
  rcases hc with hc | rfl
  · exact (div_eq_iff (pow_pos (zero_lt_one.trans_le hD) codim).ne').mpr (pow_sub_mul_pow D hc).symm
  · simp

/-- Natural-power two-pass rule with the stated `K*C` tests and unit edge/source
balance constants. Its `first_loss` and `second_loss` are each `≤ M/K`; `leaf_bounds`
gives the edge cap and the two coordinate caps in the order E, X, Y. Fanout is
independent of balance: use `twoPass_leaf_counts` with ceilings `C₁*D₁^h`, `C₂*D₂^j`.
For non-unit balance constants use `CutFactors.powers` with `twoPass_budget`. -/
theorem twoPass_pow_budget {D₁ D₂ M x y K C : ℝ} {h j cX cY : ℕ}
    (hD₁ : 1 ≤ D₁) (hD₂ : 1 ≤ D₂) (hcX : cX ≤ h ∨ D₁ = 1) (hcY : cY ≤ j ∨ D₂ = 1)
    (hM : 0 ≤ M) (hy : 0 ≤ y) (hK : 0 < K) (hC : 0 ≤ C) (htotal : P.strictMass ≤ M)
    (h₁ : P.Bounds (M / D₁ ^ h) (x / D₁ ^ h) (C * D₁ ^ (h - cX) * y))
    (h₂ : ∀ i ∈ P.light (K * C * y / D₁ ^ cX),
      (Q i).Bounds (P.edge i / D₂ ^ j) (P.crossing i / D₂ ^ j)
        (C * D₂ ^ (j - cY) * P.source i)) :
    TwoPassBudget P Q (K * C * y / D₁ ^ cX) (fun i ↦ K * C * P.source i / D₂ ^ cY) M K K
      (M / (D₁ ^ h * D₂ ^ j)) (K * C * x / (D₁ ^ h * D₂ ^ cY))
      (K * C * y / (D₁ ^ cX * D₂ ^ j)) := by
  let F := CutFactors.powers D₁ h cX 1 1 C hD₁ zero_lt_one zero_le_one hC
  let G := CutFactors.powers D₂ j cY 1 1 C hD₂ zero_lt_one zero_le_one hC
  have B := twoPass_budget P Q F G hM hy hK hK htotal
    (by simpa [F, CutFactors.powers, degree_ratio hD₁ hcX] using h₁)
    (by simpa [F, G, CutFactors.powers, CutFactors.threshold, degree_ratio hD₂ hcY] using h₂)
  simpa [F, G, CutFactors.powers, CutFactors.threshold] using B

end

end Polar24
