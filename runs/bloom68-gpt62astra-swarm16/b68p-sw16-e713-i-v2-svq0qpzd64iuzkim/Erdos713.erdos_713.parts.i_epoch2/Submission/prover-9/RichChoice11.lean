import Submission.RichSelect2
import Submission.UnaryPivot4

/-!
# Choosing disjoint darts at good leader pairs

A pivot and each sampled unary edge are oriented darts of `J`. Only the *logical*
ends are assigned sides. The first endpoint of each sampled dart is its leader;
`RichMass.walks` is exactly the unnormalized joint weight of the two leaders.
The forbidden-pair predicate and the dart footprints are arbitrary.
-/

namespace E713.RichChoice
open Finset Filter RichMass RichSelect UnaryPivot
open scoped Classical

/-- Fraction of the reference walk mass allowed to be bad, independent of the host. -/
noncomputable abbrev epsilon (I : Type*) [Fintype I] : ℝ :=
  1 / (10 * ((Fintype.card I : ℝ) + 1))

theorem epsilon_pos (I : Type*) [Fintype I] : 0 < epsilon I := by
  unfold epsilon
  positivity

/-- The `false` anchor is the pivot's first endpoint, the `true` anchor its second. -/
def anchor {V : Type*} {J : SimpleGraph V} (p : J.Dart) : Bool → V
  | false => p.fst
  | true => p.snd

theorem anchor_mem {V : Type*} {J : SimpleGraph V} (p : J.Dart) (s : Bool) :
    anchor p s ∈ J.support := by
  cases s
  · exact p.adj.mem_support_left
  · exact p.adj.symm.mem_support_left

section Graph
variable {V : Type*} [Fintype V] (J : SimpleGraph V) [DecidableRel J.Adj]

noncomputable abbrev sideMass (p : J.Dart) (s : Bool) : ℝ := mass J (anchor p s)
noncomputable abbrev sideSigma (p : J.Dart) (s : Bool) (x : V) : ℝ := sigma J x (anchor p s)
noncomputable abbrev sideWeight (p : J.Dart) (s : Bool) : J.Dart → ℝ := weight J (anchor p s)

/-- The total unnormalized mass of the concrete ordered leader pairs. -/
noncomputable def totalWeight : ℝ := ∑ x, ∑ y, (walks J x y : ℝ)

theorem pairMass_eq_walks (x y : V) : pairMass (sideSigma J) x y = (walks J x y : ℝ) := by
  simp only [pairMass, sideSigma, anchor, walks, Nat.cast_sum, Nat.cast_mul]

theorem sum_pivotMass_eq : (∑ p, pivotMass (sideMass J) p) = totalWeight J := by
  change (∑ p : J.Dart, (mass J p.fst : ℝ) * mass J p.snd) = ∑ x, ∑ y, (walks J x y : ℝ)
  exact_mod_cast (total_walks J).symm

/-- Exact (not an upper bound) bad-pair mass of the two-slot pivot mixture. -/
theorem bad_pivot_mass (Good : V → V → Prop) :
    (∑ p, pivotMass (sideMass J) p * pairEval (sideWeight J p false) (sideWeight J p true)
      (fun a b ↦ penalty (Good a.fst b.fst))) =
      ∑ x, ∑ y, if Good x y then (0 : ℝ) else (walks J x y : ℝ) := by
  calc
    _ = ∑ x, ∑ y, pairMass (sideSigma J) x y * penalty (Good x y) :=
      pivot_marginal (sideMass J) (sideSigma J) (sideWeight J) (fun d : J.Dart ↦ d.fst)
        (fun p s x ↦ mass_mul_sum_weight_row J (anchor p s) x) (fun x y ↦ penalty (Good x y))
    _ = _ := by
      refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
      by_cases h : Good x y <;> simp [pairMass_eq_walks, penalty, h]

/-- The reference `n³√n` is no larger than the denominator of the pivot mixture. -/
theorem scale_le_totalWeight {n : ℕ} (hv : Fintype.card V ≤ n)
    (hd : ∀ v ∈ J.support, 2 * Real.sqrt n ≤ J.degree v)
    (he : (n : ℝ) * Real.sqrt n ≤ J.edgeFinset.card) :
    (n : ℝ)^3 * Real.sqrt n ≤ totalWeight J := by
  have hW : 8 * (J.edgeFinset.card : ℝ) * (n : ℝ)^2 ≤ totalWeight J := by
    unfold totalWeight
    exact_mod_cast total_walks_lower J hv hd
  calc
    _ = ((n : ℝ) * Real.sqrt n) * (n : ℝ)^2 := by ring
    _ ≤ (J.edgeFinset.card : ℝ) * (n : ℝ)^2 := mul_le_mul_of_nonneg_right he (sq_nonneg _)
    _ ≤ 8 * (J.edgeFinset.card : ℝ) * (n : ℝ)^2 := mul_le_mul_of_nonneg_right
      (by linarith only [Nat.cast_nonneg (α := ℝ) J.edgeFinset.card]) (sq_nonneg _)
    _ ≤ _ := hW

/-- Uniform normalized unary collision mean for any two supported anchors, even equal ones.
The load counts oriented darts and no reversal invariance of the footprints is used. -/
theorem collision_mean_le [DecidableEq V] {n P : ℕ} {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hn : 0 < n) (hv : Fintype.card V ≤ n) (hd : ∀ v ∈ J.support, 2 * Real.sqrt n ≤ J.degree v)
    (hΔ : (J.maxDegree : ℝ) ≤ A * Real.sqrt n) (F : J.Dart → Finset V)
    (hs : ∀ d, (F d).card ≤ P) (hl : ∀ z, (#{d : J.Dart | z ∈ F d} : ℝ) ≤ C * Real.sqrt n)
    {a b : V} (ha : a ∈ J.support) (hb : b ∈ J.support) :
    pairEval (weight J a) (weight J b) (fun d e ↦ penalty (Disjoint (F d) (F e))) ≤
      (P : ℝ) * C * A / (4 * Real.sqrt n) := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hr : 0 < Real.sqrt n := Real.sqrt_pos.2 hn'
  let L := ⌊C * Real.sqrt n⌋₊
  have hL : ∀ z, #{d : J.Dart | z ∈ F d} ≤ L := fun z ↦ Nat.le_floor (hl z)
  have hL' : (L : ℝ) ≤ C * Real.sqrt n := Nat.floor_le (mul_nonneg hC hr.le)
  have hb' : 2 * (n : ℝ) ≤ mass J b := by exact_mod_cast two_mul_order_le_mass J hv hd hb
  have ha' : 0 < mass J a := (by omega : 0 < 2*n).trans_le (two_mul_order_le_mass J hv hd ha)
  calc
    _ ≤ (P : ℝ) * L * (A * Real.sqrt n) / ((2 * (n : ℝ)) * (2 * Real.sqrt n)) :=
      sum_pair_collision_le J (by positivity) (by positivity) hb' hd hΔ F ha' hs hL
    _ ≤ (P : ℝ) * (C * Real.sqrt n) * (A * Real.sqrt n) / ((2 * (n : ℝ)) * (2 * Real.sqrt n)) := by
      gcongr
    _ = ((P : ℝ) * C * A * n) / ((4 * Real.sqrt n) * n) := by
      congr 1
      · calc
          _ = (P : ℝ) * C * A * (Real.sqrt n)^2 := by ring
          _ = _ := by rw [Real.sq_sqrt hn'.le]
      · ring
    _ = _ := mul_div_mul_right _ _ hn'.ne'

end Graph

/-- Both normalized estimates with their concrete constants, and the strict union budget.
`bad` is the unnormalized bad mass, `X` the reference `n³√n`, and `W` the true denominator. -/
theorem mean_bounds (U I : Type*) [Fintype U] [Fintype I] {ρ bad X W : ℝ}
    (hX : 0 < X) (hXW : X ≤ W) (hu : (Fintype.card U : ℝ)^2 * ρ ≤ 1/4)
    (hi : bad ≤ epsilon I * X) :
    bad / W ≤ epsilon I ∧
    (Fintype.card U : ℝ)^2 * (ρ * W) ≤ W/4 ∧ (Fintype.card I : ℝ) * bad ≤ W/10 ∧
    (Fintype.card U : ℝ)^2 * (ρ * W) + (Fintype.card I : ℝ) * bad < W := by
  have hW := hX.trans_le hXW
  have hb := hi.trans (mul_le_mul_of_nonneg_left hXW (epsilon_pos I).le)
  have hI : (Fintype.card I : ℝ) * epsilon I ≤ 1/10 := by
    rw [epsilon, ← mul_div_assoc, mul_one]
    apply (div_le_iff₀ (by positivity)).2
    linarith
  have h₁ : (Fintype.card U : ℝ)^2 * (ρ * W) ≤ W/4 := calc
    _ = ((Fintype.card U : ℝ)^2 * ρ) * W := (mul_assoc ..).symm
    _ ≤ (1/4) * W := mul_le_mul_of_nonneg_right hu hW.le
    _ = _ := by ring
  have h₂ : (Fintype.card I : ℝ) * bad ≤ W/10 := calc
    _ ≤ (Fintype.card I : ℝ) * (epsilon I * W) := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)
    _ = ((Fintype.card I : ℝ) * epsilon I) * W := (mul_assoc ..).symm
    _ ≤ (1/10) * W := mul_le_mul_of_nonneg_right hI hW.le
    _ = _ := by ring
  exact ⟨(div_le_iff₀ hW).2 hb, h₁, h₂, by linarith only [h₁, h₂, hW]⟩

variable {U I : Type*} [Fintype U] [Fintype I] (side : U → Bool) (ends : I → Bool → U)
    (hside : ∀ i s, side (ends i s) = s)
include hside

/-- Finite selection at an explicit square-root threshold. The mass hypothesis weights
bad *ordered* pairs by their actual valid walks, not by their cardinality. -/
theorem choose_at {n P : ℕ} {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hn : 0 < n)
    (hlarge : (Fintype.card U : ℝ)^2 * ((P : ℝ) * C * A) ≤ Real.sqrt n)
    {V : Type*} [Fintype V] [DecidableEq V] (J : SimpleGraph V) [DecidableRel J.Adj]
    (hv : Fintype.card V ≤ n) (hd : ∀ v ∈ J.support, 2 * Real.sqrt n ≤ J.degree v)
    (hΔ : (J.maxDegree : ℝ) ≤ A * Real.sqrt n) (he : (n : ℝ) * Real.sqrt n ≤ J.edgeFinset.card)
    (F : J.Dart → Finset V) (Good : V → V → Prop) (hs : ∀ d, (F d).card ≤ P)
    (hl : ∀ z, (#{d : J.Dart | z ∈ F d} : ℝ) ≤ C * Real.sqrt n)
    (hi : (∑ x, ∑ y, if Good x y then (0 : ℝ) else (walks J x y : ℝ)) ≤
      epsilon I * (n : ℝ)^3 * Real.sqrt n) :
    ∃ f : U → J.Dart, (Pairwise fun u v ↦ Disjoint (F (f u)) (F (f v))) ∧
      ∀ i, Good (f (ends i false)).fst (f (ends i true)).fst := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hr := Real.sqrt_pos.2 hn'
  let ρ := (P : ℝ) * C * A / (4 * Real.sqrt n)
  let bad := ∑ x, ∑ y, if Good x y then (0 : ℝ) else (walks J x y : ℝ)
  have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hu : (Fintype.card U : ℝ)^2 * ρ ≤ 1/4 := by
    dsimp only [ρ]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).2
    linarith only [hlarge]
  have budget := (mean_bounds U I (ρ := ρ) (bad := bad) (by positivity)
    (scale_le_totalWeight J hv hd he) hu (by simpa only [← mul_assoc] using hi)).2.2.2
  have hpos (p : J.Dart) (s : Bool) : 0 < mass J (anchor p s) :=
    (by omega : 0 < 2*n).trans_le (two_mul_order_le_mass J hv hd (anchor_mem p s))
  obtain ⟨_, f, _, _, hsep, hgood⟩ := choose_leaders side ends hside
    (sideMass J) (fun _ _ ↦ Nat.cast_nonneg _) (sideSigma J) (sideWeight J)
    (fun p s e ↦ weight_nonneg J (anchor p s) e) (fun p _ s ↦ sum_weight J (hpos p s))
    (fun d : J.Dart ↦ d.fst) (fun p s x ↦ mass_mul_sum_weight_row J (anchor p s) x)
    F Good (β := bad) hρ (fun p _ s t ↦ collision_mean_le J hA hC hn hv hd hΔ F hs hl
      (anchor_mem p s) (anchor_mem p t)) (by simp only [pairMass_eq_walks, bad, le_refl])
    (by rwa [sum_pivotMass_eq])
  exact ⟨f, hsep, hgood⟩

/-- Uniform in the graph, footprints and `Good`. No bipartition of the host, symmetry
of `Good`, symmetry of the masks, or positive minimum degree on isolates is needed. -/
theorem eventually_choose.{v} (P : ℕ) {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ {V : Type v} [Fintype V] [DecidableEq V]
      (J : SimpleGraph V) [DecidableRel J.Adj], Fintype.card V ≤ n →
      (∀ v ∈ J.support, 2 * Real.sqrt n ≤ J.degree v) →
      (J.maxDegree : ℝ) ≤ A * Real.sqrt n → (n : ℝ) * Real.sqrt n ≤ J.edgeFinset.card →
      ∀ (F : J.Dart → Finset V) (Good : V → V → Prop), (∀ d, (F d).card ≤ P) →
      (∀ z, (#{d : J.Dart | z ∈ F d} : ℝ) ≤ C * Real.sqrt n) →
      (∑ x, ∑ y, if Good x y then (0 : ℝ) else (walks J x y : ℝ)) ≤ epsilon I * (n : ℝ)^3 * Real.sqrt n →
      ∃ f : U → J.Dart, (Pairwise fun u v ↦ Disjoint (F (f u)) (F (f v))) ∧
        ∀ i, Good (f (ends i false)).fst (f (ends i true)).fst := by
  have hlarge : ∀ᶠ n : ℕ in atTop, (Fintype.card U : ℝ)^2 * ((P : ℝ) * C * A) ≤ Real.sqrt n :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [eventually_gt_atTop 0, hlarge] with n hn hN V _ _ J _ hv hd hΔ he F Good hs hl hi
  exact choose_at side ends hside hA hC hn hN J hv hd hΔ he F Good hs hl hi

end E713.RichChoice
