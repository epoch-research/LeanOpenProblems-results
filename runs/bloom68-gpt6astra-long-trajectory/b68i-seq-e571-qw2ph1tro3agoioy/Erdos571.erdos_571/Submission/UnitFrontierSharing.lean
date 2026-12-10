import Submission.UnitFrontierBouquet

/-!
# Derived conditional sharing of whole source blocks

All identities below concern the actual stationary law of the literal source.
The conditional block law is derived from its stationary atoms, and the
product at a shared coordinate is proved from source degrees and edges.
Neither conditional independence nor a source-law certificate is an input.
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

variable {W I V : Type*} [Fintype W] [Fintype I] [Fintype V] [Nonempty V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Conditional law of the ENTIRE Q assignment, represented by all coordinates
other than its fixed root. It is not conditioned on injectivity or success. -/
def branchWeight (Q : SimpleGraph W) (x : W) (z : V) (ψ : Without x → V) : ℝ :=
  weight G Q (extend x z ψ) / pi G z

theorem branchWeight_nonneg (Q : SimpleGraph W) (x : W) (z : V) (ψ : Without x → V) :
    0 ≤ branchWeight G Q x z ψ := div_nonneg (weight_nonneg G _ _) (pi_nonneg G _)

theorem sum_branchWeight (hG : ∀ z, 0 < G.degree z) {Q : SimpleGraph W}
    (hQ : Q.IsTree) (x : W) (z : V) : ∑ ψ : Without x → V, branchWeight G Q x z ψ = 1 := by
  have hm := vertex_marginal G hG hQ x z
  rw [sum_assignments x] at hm
  simp only [extend_at, sum_ite_eq', mem_univ, if_true] at hm
  unfold branchWeight
  rw [← Finset.sum_div]
  have hs : (∑ ψ : Without x → V, weight G Q (extend x z ψ)) = pi G z := by
    convert hm using 1
    congr 1
    ext; simp
  rw [hs, div_self (ne_of_gt (pi_pos G hG z))]

/-- The explicit conditional atom, obtained from the stationary degree formula. -/
theorem branchWeight_of_hom (hG : ∀ z, 0 < G.degree z) (Q : SimpleGraph W)
    (x : W) (z : V) (ψ : Without x → V) (hh : IsHom G Q (extend x z ψ)) :
    branchWeight G Q x z ψ =
      (G.degree z : ℝ) ^ (-(Q.degree x : ℤ)) *
        ∏ w : Without x, (G.degree (ψ w) : ℝ) ^ (1 - (Q.degree w.val : ℤ)) := by
  have hn : (G.degree z : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt (hG z)
  have hv := ne_of_gt (volume_pos G hG)
  rw [branchWeight, weight_of_hom G hh,
    Fintype.prod_eq_mul_prod_subtype_ne _ x]
  have he : (G.degree z : ℝ) ^ (1 - (Q.degree x : ℤ)) / (G.degree z : ℝ) =
      (G.degree z : ℝ) ^ (-(Q.degree x : ℤ)) := by
    have hh := zpow_sub₀ hn (1 - (Q.degree x : ℤ)) 1
    rw [zpow_one] at hh
    calc
      _ = (G.degree z : ℝ) ^ ((1 - (Q.degree x : ℤ)) - 1) := hh.symm
      _ = _ := by congr 1; omega
  calc
    _ = ((G.degree z : ℝ) ^ (1 - (Q.degree x : ℤ)) / (G.degree z : ℝ)) *
        ∏ w : Without x, (G.degree (ψ w) : ℝ) ^ (1 - (Q.degree w.val : ℤ)) := by
      rw [StationaryTree.pi]
      field_simp
      simp only [degree_eq_natCard, extend_at, extend_other]
    _ = _ := by rw [he]

/-- Full assignments on the bouquet, with a single common coordinate. -/
def bouquetAssignment (x : W) (z : V) (η : I → Without x → V) : BouquetVertex I x → V :=
  Option.elim' z (fun p => η p.1 p.2)

def bouquetAssignmentEquiv (x : W) :
    (BouquetVertex I x → V) ≃ V × (I → Without x → V) where
  toFun φ := (φ none, fun i w => φ (some (i,w)))
  invFun z := bouquetAssignment x z.1 z.2
  left_inv φ := by funext w; cases w <;> rfl
  right_inv z := rfl

theorem bouquetAssignment_copy (x : W) (z : V) (η : I → Without x → V) (i : I) :
    bouquetAssignment x z η ∘ bouquetVertex x i = extend x z (η i) := by
  funext w
  by_cases hw : w = x
  · subst w
    simp [bouquetAssignment]
  · have he := extend_other x z (η i) ⟨w,hw⟩
    simpa [bouquetAssignment, bouquetVertex, hw] using he.symm

/-- Exact homomorphism support on the literal wedge. -/
theorem isHom_bouquet (Q : SimpleGraph W) (x : W) (φ : BouquetVertex I x → V) :
    IsHom G (bouquet Q x I) φ ↔ ∀ i : I, IsHom G Q (φ ∘ bouquetVertex x i) := by
  constructor
  · intro h i a b hab
    exact h ((bouquetCopy Q x i).toHom.map_rel hab)
  · intro h a b hab
    rcases a with _ | ⟨i,a⟩ <;> rcases b with _ | ⟨j,b⟩
    · exact hab.elim
    · have hh := h j hab
      simpa only [Function.comp_apply, bouquetVertex_root, bouquetVertex_other] using hh
    · have hh := h i hab
      simpa only [Function.comp_apply, bouquetVertex_root, bouquetVertex_other] using hh
    · obtain ⟨rfl,hab⟩ := hab
      have hh := h i hab
      simpa only [Function.comp_apply, bouquetVertex_other] using hh

/-- Actual stationary atoms are a product of the original conditional blocks,
with precisely one stationary root factor. Also valid for zero branches. -/
theorem weight_bouquet (hG : ∀ z, 0 < G.degree z) (Q : SimpleGraph W) (x : W)
    (z : V) (η : I → Without x → V) :
    weight G (bouquet Q x I) (bouquetAssignment x z η) =
      pi G z * ∏ i : I, branchWeight G Q x z (η i) := by
  have hs : IsHom G (bouquet Q x I) (bouquetAssignment x z η) ↔
      ∀ i, IsHom G Q (extend x z (η i)) := by
    rw [isHom_bouquet]
    simp only [bouquetAssignment_copy]
  by_cases hh : ∀ i, IsHom G Q (extend x z (η i))
  · rw [weight_of_hom G (hs.mpr hh)]
    simp_rw [branchWeight_of_hom G hG Q x z _ (hh _)]
    rw [Fintype.prod_option, Fintype.prod_prod_type, bouquet_degree_root]
    simp_rw [bouquet_degree_other]
    simp only [bouquetAssignment, Option.elim']
    rw [Finset.prod_mul_distrib]
    simp only [prod_const, card_univ]
    have hn : (G.degree z : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt (hG z)
    have hp : ((G.degree z : ℝ) ^ (-(Q.degree x : ℤ))) ^ Fintype.card I =
        (G.degree z : ℝ) ^ (-((Fintype.card I * Q.degree x : ℕ) : ℤ)) := by
      rw [← zpow_natCast, ← zpow_mul]
      congr 1
      push_cast
      ring
    rw [hp]
    have he : (G.degree z : ℝ) ^ (1 - ((Fintype.card I * Q.degree x : ℕ) : ℤ)) =
        (G.degree z : ℝ) * (G.degree z : ℝ) ^ (-((Fintype.card I * Q.degree x : ℕ) : ℤ)) := by
      rw [sub_eq_add_neg, zpow_add₀ hn, zpow_one]
    rw [he, StationaryTree.pi]
    ring
  · rw [weight_of_not_hom G (fun h => hh (hs.mp h))]
    push Not at hh
    obtain ⟨i,hi⟩ := hh
    have hz : branchWeight G Q x z (η i) = 0 := by simp [branchWeight, weight_of_not_hom G hi]
    rw [Finset.prod_eq_zero (mem_univ i) hz, mul_zero]

/-- The individually prescribed host-part factor; no conditioning on success. -/
def partWeight (side : V → Bool) (c : Bool) (z : V) : ℝ := if side z = c then 2 * pi G z else 0

theorem partWeight_nonneg (side : V → Bool) (c : Bool) (z : V) : 0 ≤ partWeight G side c z := by
  unfold partWeight
  split_ifs <;> positivity [pi_nonneg G z]

theorem sum_partWeight (hG : ∀ z, 0 < G.degree z) (side : V → Bool)
    (hside : ProperColor G side) (c : Bool) : ∑ z, partWeight G side c z = 1 := by
  simpa only [partWeight, eventMass] using sum_two_pi_color G hG side hside c

theorem orientedWeight_bouquet (hG : ∀ z, 0 < G.degree z) {Q : SimpleGraph W}
    (hQ : Q.IsTree) (x : W) (side : V → Bool) (σ : W → Bool)
    (hside : ProperColor G side) (hσ : ProperColor Q σ) (z : V) (η : I → Without x → V) :
    orientedWeight G (bouquet Q x I) side (bouquetColor σ x) (bouquetAssignment x z η) =
      partWeight G side (σ x) z * ∏ i : I, branchWeight G Q x z (η i) := by
  rw [orientedWeight_eq_anchor G (bouquet_tree hQ x).connected side (bouquetColor σ x)
    hside (bouquetColor_proper hσ x) none]
  simp only [anchorWeight, bouquetAssignment, Option.elim', bouquetColor]
  rw [show Option.elim' z (fun p : I × Without x => η p.1 p.2) = bouquetAssignment x z η from rfl,
    weight_bouquet G hG Q x z η]
  unfold partWeight
  split_ifs <;> ring

/-- Conditional expectation of a complete block test. -/
def branchMean (Q : SimpleGraph W) (x : W) (P : (W → V) → ℝ) (z : V) : ℝ :=
  ∑ ψ : Without x → V, branchWeight G Q x z ψ * P (extend x z ψ)

theorem branchMean_nonneg (Q : SimpleGraph W) (x : W) (P : (W → V) → ℝ)
    (hP : ∀ ψ, 0 ≤ P ψ) (z : V) : 0 ≤ branchMean G Q x P z :=
  sum_nonneg fun ψ _ => mul_nonneg (branchWeight_nonneg G Q x z ψ) (hP _)

/-- Fubini for the ACTUAL bouquet law. Conditional sharing is a conclusion of
`weight_bouquet`, not a premise inferred from individual marginals. -/
theorem bouquet_same_profile (hG : ∀ z, 0 < G.degree z) {Q : SimpleGraph W}
    (hQ : Q.IsTree) (x : W) (side : V → Bool) (σ : W → Bool)
    (hside : ProperColor G side) (hσ : ProperColor Q σ)
    (P : (W → V) → ℝ) (k : V → ℝ) :
    (∑ φ : BouquetVertex I x → V,
      orientedWeight G (bouquet Q x I) side (bouquetColor σ x) φ * k (φ none) *
        ∏ i : I, P (φ ∘ bouquetVertex x i)) =
      ∑ z, partWeight G side (σ x) z * k z * (branchMean G Q x P z) ^ Fintype.card I := by
  rw [← (bouquetAssignmentEquiv (I := I) (V := V) x).symm.sum_comp,
    Fintype.sum_prod_type]
  apply sum_congr rfl
  intro z _
  change (∑ η : I → Without x → V,
    orientedWeight G (bouquet Q x I) side (bouquetColor σ x) (bouquetAssignment x z η) * k z *
      ∏ i, P (bouquetAssignment x z η ∘ bouquetVertex x i)) = _
  simp_rw [orientedWeight_bouquet G hG hQ x side σ hside hσ, bouquetAssignment_copy]
  calc
    _ = partWeight G side (σ x) z * k z *
        (∑ η : I → Without x → V, ∏ i, branchWeight G Q x z (η i) * P (extend x z (η i))) := by
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro η _
      rw [Finset.prod_mul_distrib]
      ring
    _ = _ := by
      congr 1
      calc
        _ = ∏ _i : I, ∑ ψ : Without x → V, branchWeight G Q x z ψ * P (extend x z ψ) := by
          convert (Fintype.prod_sum (fun _i : I => fun ψ : Without x → V =>
            branchWeight G Q x z ψ * P (extend x z ψ))).symm using 1
        _ = _ := by simp only [branchMean, prod_const, card_univ]

end Erdos571.UnitFrontier
