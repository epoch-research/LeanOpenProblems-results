import Submission.TreeCutOrientation
import Submission.TreeCutAlternative

/-!
# Prescribed-orientation cuts and the automatic heavy alternative

The exact displayed all-residual inequality has clean coefficient `2`, sharp
collision coefficient `choose(e+1,2)`, and the sum of the *individually
prescribed* ordinary residual tails. The source coloring on each residual is
inherited through its actual inclusion into the target. The theorem can be
applied independently to either source coloring; it does not pool orientations.
-/

noncomputable section
open scoped Classical

namespace Erdos571.TreeCut
open Finset SimpleGraph StationaryTree RootedPacking

variable {W R U V : Type*} [Fintype V] [Nonempty V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Any oriented cut is at most twice the proved ordinary cut mass. -/
theorem oriented_cut_bound (hG : ∀ v, 0 < G.degree v)
    {d : ℝ} (hd : 0 < d) (hmin : ∀ v, d ≤ (G.degree v : ℝ))
    [Fintype W] {T : SimpleGraph W} (hT : T.IsTree)
    (side : V → Bool) (σ : W → Bool) (D : W → Prop) (hr : ∃ r, ¬D r)
    (E : (W → V) → Prop) (B : ℕ)
    (hB : ∀ ψ : Exterior D → V,
      (Finset.univ.filter (fun φ : W → V => E φ ∧ (fun w => φ w.val) = ψ)).card ≤ B) :
    orientedProb G T side σ E ≤ 2 * B * (Fintype.card V : ℝ) ^
      ((incidentGraph T D).edgeFinset.card - Fintype.card (Moving D)) /
        d ^ (incidentGraph T D).edgeFinset.card := by
  calc
    _ ≤ 2 * prob G T E := orientedProb_le_two G T side σ E
    _ ≤ 2 * (B * (Fintype.card V : ℝ) ^
        ((incidentGraph T D).edgeFinset.card - Fintype.card (Moving D)) /
          d ^ (incidentGraph T D).edgeFinset.card) :=
      mul_le_mul_of_nonneg_left (stationary_cut_bound G hG hd hmin hT D hr E B hB) (by norm_num)
    _ = _ := by ring

lemma ProperColor.flip {X : Type*} {H : SimpleGraph X} {σ : X → Bool}
    (hσ : ProperColor H σ) : ProperColor H (fun x => !(σ x)) := by
  intro x y hxy he
  apply hσ hxy
  simpa using congrArg Bool.not he

variable [Fintype R] [Fintype U] (T : SimpleGraph (R ⊕ U))

/-- The exact ordinary residual tail in the inherited prescribed orientation. -/
def orientedResidualTail (side : V → Bool) (σ : R ⊕ U → Bool) (j : ResidualIndex T) (q : ℕ) : ℝ :=
  orientedProb G (residual T j.val) side (σ ∘ residualCopy T j.val)
    (fun ψ => Function.Injective ψ ∧ Ample (residual T j.val) G (fun b => ψ (.inl b)) q)

lemma orientedResidualTail_nonneg (side : V → Bool) (σ : R ⊕ U → Bool)
    (j : ResidualIndex T) (q : ℕ) : 0 ≤ orientedResidualTail G T side σ j q :=
  orientedProb_nonneg G _ _ _ _

/-- Clean mass is obtained from physical packings, not postulated fibre counts. -/
theorem oriented_clean_mass_le {d : ℝ} (hd : 0 < d)
    (hmin : ∀ v, d ≤ (G.degree v : ℝ)) (hT : T.IsTree) (he : 1 ≤ T.edgeFinset.card)
    {t q : ℕ} (ht : 0 < t) (hq : 0 < q) (hfree : (RootedGraph.power T (Fin t)).Free G)
    (side : V → Bool) (σ : R ⊕ U → Bool) :
    orientedProb G T side σ (fun φ => Function.Injective φ ∧ Clean G T q φ) ≤
      2 * (fibreConstant (Fintype.card U) t q : ℝ) *
        (Fintype.card V : ℝ)^(Fintype.card R-1) / d^T.edgeFinset.card := by
  calc
    _ ≤ 2 * injectiveEvent G T (Clean G T q) := orientedProb_le_two G T side σ _
    _ ≤ 2 * ((fibreConstant (Fintype.card U) t q : ℝ) *
        (Fintype.card V : ℝ)^(Fintype.card R-1) / d^T.edgeFinset.card) :=
      mul_le_mul_of_nonneg_left (clean_mass_le G T hd hmin hT he ht hq hfree) (by norm_num)
    _ = _ := by ring

/-- The automatic all-residual alternative, in either individually specified
orientation. It holds in particular for every leaf-rooted target with `a≥2`.
No desired count, residual small-tail estimate, balance, or regularity bound is
an assumption. `σ` merely records the chosen source bipartition. -/
theorem oriented_all_residual_alternative (hG : ∀ v, 0 < G.degree v)
    {d : ℝ} (hd : 0 < d) (hmin : ∀ v, d ≤ (G.degree v : ℝ)) (hT : T.IsTree)
    (ha : 2 ≤ Fintype.card U) {t q : ℕ} (ht : 2 ≤ t) (hq : 2 ≤ q)
    (hfree : (RootedGraph.power T (Fin t)).Free G)
    (side : V → Bool) (σ : R ⊕ U → Bool)
    (hside : ProperColor G side) (hσ : ProperColor T σ) :
    1 ≤ 2 * (fibreConstant (Fintype.card U) t q : ℝ) *
          (Fintype.card V : ℝ)^(Fintype.card R-1) / d^T.edgeFinset.card +
        (Nat.choose (T.edgeFinset.card+1) 2 : ℝ) / d +
        ∑ j : ResidualIndex T, orientedResidualTail G T side σ j q := by
  have he : 1 ≤ T.edgeFinset.card := by
    have hc := hT.card_edgeFinset
    rw [Fintype.card_sum] at hc
    omega
  have hl := oriented_clean_prob_ge G hG hd hmin
    (fun j : ResidualIndex T => residual T j.val) hT
    (fun j => residual_connected T j.val j.property.2) (fun j => residualCopy T j.val)
    side σ hside hσ (fun j ψ => Ample (residual T j.val) G (fun b => ψ (.inl b)) q)
  have hl' : 1 - (Nat.choose (T.edgeFinset.card+1) 2 : ℝ) / d -
      ∑ j : ResidualIndex T, orientedResidualTail G T side σ j q ≤
        orientedProb G T side σ (fun φ => Function.Injective φ ∧ Clean G T q φ) := by
    convert hl using 1
    · simp only [← hT.card_edgeFinset, orientedResidualTail]
    · apply orientedProb_congr G T side σ
      intro φ
      simp only [Clean, Function.comp_apply, residualCopy_root]
  have hu := oriented_clean_mass_le G T hd hmin hT he (by omega : 0 < t) (by omega : 0 < q)
    hfree side σ
  simp only [edgeCard_eq_natCard] at *
  linarith

/-- An explicit fixed-threshold heavy residual once the displayed clean and
collision allowance is at most one half, in this prescribed orientation. -/
theorem exists_oriented_heavy_residual (hG : ∀ v, 0 < G.degree v)
    {d : ℝ} (hd : 0 < d) (hmin : ∀ v, d ≤ (G.degree v : ℝ)) (hT : T.IsTree)
    (ha : 2 ≤ Fintype.card U) {t q : ℕ} (ht : 2 ≤ t) (hq : 2 ≤ q)
    (hfree : (RootedGraph.power T (Fin t)).Free G)
    (side : V → Bool) (σ : R ⊕ U → Bool)
    (hside : ProperColor G side) (hσ : ProperColor T σ)
    (hsmall : 2 * (fibreConstant (Fintype.card U) t q : ℝ) *
      (Fintype.card V : ℝ)^(Fintype.card R-1) / d^T.edgeFinset.card +
        (Nat.choose (T.edgeFinset.card+1) 2 : ℝ) / d ≤ 1/2) :
    ∃ j : ResidualIndex T,
      1 / (2 * (Fintype.card (ResidualIndex T) : ℝ)) ≤ orientedResidualTail G T side σ j q := by
  have h := oriented_all_residual_alternative G T hG hd hmin hT ha ht hq hfree side σ hside hσ
  have hs : (1/2 : ℝ) ≤ ∑ j : ResidualIndex T, orientedResidualTail G T side σ j q := by linarith
  have hn : 0 < Fintype.card (ResidualIndex T) := by
    by_contra hn
    have hz : Fintype.card (ResidualIndex T) = 0 := by omega
    haveI := Fintype.card_eq_zero_iff.mp hz
    simp at hs
    linarith
  have hnR : 0 < (Fintype.card (ResidualIndex T) : ℝ) := by exact_mod_cast hn
  by_contra hnone
  push Not at hnone
  have hlt : (∑ j : ResidualIndex T, orientedResidualTail G T side σ j q) <
      ∑ _j : ResidualIndex T, 1 / (2 * (Fintype.card (ResidualIndex T) : ℝ)) := by
    apply Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp hn))
    intro j _
    exact hnone j
  have heq : (∑ _j : ResidualIndex T, 1 / (2 * (Fintype.card (ResidualIndex T) : ℝ))) = 1/2 := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  linarith

end Erdos571.TreeCut
