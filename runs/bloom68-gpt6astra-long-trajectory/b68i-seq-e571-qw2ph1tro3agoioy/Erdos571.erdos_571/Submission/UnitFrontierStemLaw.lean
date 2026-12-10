import Submission.UnitFrontierSharing

/-!
# The actual two-step conditioning law and homogeneous source moment

The middle of the stem is integrated out by the actual host transition
kernel. Given `(X,Y)`, all repeated whole-Q tests have moment `f(X,Y)^b`.
The equality is derived for the literal source; no independence hypothesis,
shadow graph, or renormalization on injectivity is used.
-/

noncomputable section
open scoped Classical
attribute [local instance 2000] Erdos571.BlockEntropy.Source.withoutFintype
attribute [local instance 2000] Erdos571.BlockEntropy.Source.assignmentFintype
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Erdos571.UnitFrontier
open SimpleGraph Finset StationaryTree TreeCut RootedPacking BlockEntropy

variable {W I V : Type*}

/-- The base source is literally the pruned source of a new-leaf extension. -/
def addLeafPruneIso (Q : SimpleGraph W) (x : W) : Q ≃g prune (addLeaf Q x) none where
  toEquiv := Equiv.ofBijective (fun w => (⟨some w, by simp⟩ : Without (none : Option W))) (by
    constructor
    · intro a b he; exact Option.some.inj (congrArg Subtype.val he)
    · rintro ⟨(_ | w),hw⟩
      · exact (hw rfl).elim
      · exact ⟨w,rfl⟩)
  map_rel_iff' := Iff.rfl

variable [Fintype W] [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]

theorem weight_addLeaf (hG : ∀ z, 0 < G.degree z) (Q : SimpleGraph W) (x : W)
    (φ : Option W → V) : weight G (addLeaf Q x) φ =
      weight G Q (φ ∘ some) * transition G (φ (some x)) (φ none) := by
  rw [weight_leaf G hG (addLeaf_leaf Q x)]
  congr 1
  exact (weight_comp_iso G (addLeafPruneIso Q x) (fun w => φ w.val)).symm

theorem orientedWeight_addLeaf (hG : ∀ z, 0 < G.degree z) {Q : SimpleGraph W}
    (hQ : Q.IsTree) (x : W) (side : V → Bool) (σ : W → Bool)
    (hside : ProperColor G side) (hσ : ProperColor Q σ) (φ : Option W → V) :
    orientedWeight G (addLeaf Q x) side (addLeafColor σ x) φ =
      orientedWeight G Q side σ (φ ∘ some) * transition G (φ (some x)) (φ none) := by
  rw [orientedWeight_eq_anchor G (addLeaf_tree hQ x).connected side (addLeafColor σ x)
      hside (addLeafColor_proper hσ x) (some x),
    orientedWeight_eq_anchor G hQ.connected side σ hside hσ x]
  simp only [anchorWeight, addLeafColor, Option.elim', Function.comp_apply]
  rw [weight_addLeaf G hG]
  split_ifs <;> ring

/-- Fubini for a new leaf, independent of graph structure. -/
theorem sum_option_assignments (f : (Option W → V) → ℝ) :
    ∑ φ, f φ = ∑ ψ : W → V, ∑ y : V, f (Option.elim' y ψ) := by
  rw [← (Equiv.piOptionEquivProd (α := W) (β := fun _ => V)).symm.sum_comp f,
    Fintype.sum_prod_type, Finset.sum_comm]
  apply sum_congr (by ext; simp)
  intro ψ _
  apply sum_congr rfl
  intro y _
  congr 1
  funext w
  cases w <;> rfl

/-- Arbitrary two-step stem payload, before any injectivity condition. -/
theorem stem_profile (hG : ∀ z, 0 < G.degree z) {Q : SimpleGraph W}
    (hQ : Q.IsTree) (x : W) (side : V → Bool) (σ : W → Bool)
    (hside : ProperColor G side) (hσ : ProperColor Q σ)
    (P : (W → V) → V → ℝ) :
    (∑ φ : Option (Option W) → V,
      orientedWeight G (stem Q x) side (stemColor σ x) φ *
        P (fun w => φ (some (some w))) (φ none)) =
      ∑ y : V, ∑ ψ : W → V,
        orientedWeight G Q side σ ψ * walkKernel G 2 (ψ x) y * P ψ y := by
  rw [sum_option_assignments]
  rw [sum_option_assignments]
  simp_rw [orientedWeight_addLeaf G hG (addLeaf_tree hQ x) none side (addLeafColor σ x)
      hside (addLeafColor_proper hσ x),
    orientedWeight_addLeaf G hG hQ x side σ hside hσ]
  simp only [Function.comp_def, Option.elim']
  conv_lhs => enter [2, ψ]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply sum_congr (by ext; simp)
  intro y _
  apply sum_congr (by ext; simp)
  intro ψ _
  rw [walkKernel_succ]
  simp_rw [walkKernel_one]
  rw [Finset.mul_sum, Finset.sum_mul]
  apply sum_congr rfl
  intro z _
  ring

/-- Root disintegration with the original whole-block conditional law. -/
theorem root_profile (hG : ∀ z, 0 < G.degree z) {Q : SimpleGraph W}
    (hQ : Q.IsTree) (x : W) (side : V → Bool) (σ : W → Bool)
    (hside : ProperColor G side) (hσ : ProperColor Q σ)
    (P : (W → V) → ℝ) (k : V → ℝ) :
    (∑ ψ : W → V, orientedWeight G Q side σ ψ * k (ψ x) * P ψ) =
      ∑ z : V, partWeight G side (σ x) z * k z * branchMean G Q x P z := by
  rw [sum_assignments x, Finset.sum_comm]
  apply sum_congr (by ext; simp)
  intro z _
  unfold branchMean
  rw [Finset.mul_sum]
  apply sum_congr (by ext; simp)
  intro ψ _
  rw [orientedWeight_eq_anchor G hQ.connected side σ hside hσ x]
  simp only [anchorWeight, extend_at, branchWeight, partWeight]
  by_cases hz : side z = σ x
  · rw [if_pos hz, if_pos hz]
    field_simp [ne_of_gt (pi_pos G hG z)]
  · simp only [if_neg hz, zero_mul]

/-- Stationary two-step law in the recorded host part, not an adjacency law of
an auxiliary/shadow graph. The middle is an actual random host neighbor. -/
def twoStepLaw (hG : ∀ z, 0 < G.degree z) (side : V → Bool)
    (hside : ProperColor G side) (c : Bool) : Law (V × V) where
  mass z := partWeight G side c z.1 * walkKernel G 2 z.1 z.2
  nonneg z := mul_nonneg (partWeight_nonneg G side c _) (walkKernel_nonneg G _ _ _)
  total := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, sum_walkKernel G hG, mul_one]
    exact sum_partWeight G hG side hside c

/-- The single input is conditioned on `(x,y)` using that exact two-step law. -/
theorem stem_profile_mean (hG : ∀ z, 0 < G.degree z) {Q : SimpleGraph W}
    (hQ : Q.IsTree) (x : W) (side : V → Bool) (σ : W → Bool)
    (hside : ProperColor G side) (hσ : ProperColor Q σ)
    (P : (W → V) → V → ℝ) :
    (∑ φ : Option (Option W) → V,
      orientedWeight G (stem Q x) side (stemColor σ x) φ *
        P (fun w => φ (some (some w))) (φ none)) =
      (twoStepLaw G hG side hside (σ x)).expect
        (fun z => branchMean G Q x (fun ψ => P ψ z.2) z.1) := by
  rw [stem_profile G hG hQ x side σ hside hσ]
  calc
    _ = ∑ y : V, ∑ z : V, partWeight G side (σ x) z * walkKernel G 2 z y *
        branchMean G Q x (fun ψ => P ψ y) z := by
      apply sum_congr rfl
      intro y _
      exact root_profile G hG hQ x side σ hside hσ (fun ψ => P ψ y) (fun z => walkKernel G 2 z y)
    _ = _ := by
      rw [Law.expect, Fintype.sum_prod_type, Finset.sum_comm]
      rfl

/-- FULL source sharing given `(X,Y)`: all repeated Q blocks are the same
conditional experiment. This theorem is derived from the literal atom product
and integration of the actual stem-middle, with no caller-supplied independence. -/
theorem homogeneous_stem_moment [Fintype I]
    (hG : ∀ z, 0 < G.degree z) {Q : SimpleGraph W}
    (hQ : Q.IsTree) (x : W) (side : V → Bool) (σ : W → Bool)
    (hside : ProperColor G side) (hσ : ProperColor Q σ)
    (P : (W → V) → V → ℝ) :
    (∑ φ : Option (Option (BouquetVertex I x)) → V,
      orientedWeight G (stem (bouquet Q x I) none) side (stemColor (bouquetColor σ x) none) φ *
        ∏ i : I, P (fun w => φ (some (some (bouquetVertex x i w)))) (φ none)) =
      (twoStepLaw G hG side hside (σ x)).expect
        (fun z => (branchMean G Q x (fun ψ => P ψ z.2) z.1) ^ Fintype.card I) := by
  have hstem := stem_profile G hG (bouquet_tree (I := I) hQ x) none side (bouquetColor σ x)
    hside (bouquetColor_proper hσ x)
    (fun ψ y => ∏ i : I, P (ψ ∘ bouquetVertex x i) y)
  calc
    _ = ∑ y : V, ∑ ψ : BouquetVertex I x → V,
        orientedWeight G (bouquet Q x I) side (bouquetColor σ x) ψ *
          walkKernel G 2 (ψ none) y * ∏ i : I, P (ψ ∘ bouquetVertex x i) y := by
      convert hstem using 1
      apply sum_congr (by ext; simp)
      intro φ _
      rfl
    _ = ∑ y : V, ∑ z : V, partWeight G side (σ x) z * walkKernel G 2 z y *
        (branchMean G Q x (fun ψ => P ψ y) z) ^ Fintype.card I := by
      apply sum_congr rfl
      intro y _
      exact bouquet_same_profile G hG hQ x side σ hside hσ
        (fun ψ => P ψ y) (fun z => walkKernel G 2 z y)
    _ = _ := by
      rw [Law.expect, Fintype.sum_prod_type, Finset.sum_comm]
      rfl

/-- The finite Jensen step includes zero means and the zero power. -/
theorem pow_mean_le_mean_pow {A : Type*} [Fintype A] (p : Law A)
    (f : A → ℝ) (hf : ∀ a, 0 ≤ f a) (b : ℕ) : (p.expect f)^b ≤ p.expect (fun a => (f a)^b) := by
  have h := (convexOn_pow (𝕜 := ℝ) b).map_sum_le
    (fun a (_ : a ∈ univ) => p.nonneg a) p.total (fun a (_ : a ∈ univ) => hf a)
  simpa only [smul_eq_mul, Law.expect] using h

end Erdos571.UnitFrontier
