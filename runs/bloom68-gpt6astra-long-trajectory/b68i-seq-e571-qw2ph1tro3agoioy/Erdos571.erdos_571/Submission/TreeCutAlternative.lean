import Submission.TreeCutResidual

/-!
# Automatic all-connected-residual heavy alternative

For every actual tree, forbidden-power freeness and physical residual
ampleness imply the clean-fibre bound. The ordinary stationary atom estimate
and ordinary connected-subtree marginals then give the quantitative heavy
alternative. No residual negligibility, balance, almost regularity, or desired
completion count is assumed.

This file uses the *unoriented* stationary law, and obtains the stronger clean
coefficient `1` instead of `2`. The prescribed-orientation version is supplied
separately, with its own normalized law and sharp collision bound.
-/

noncomputable section
open scoped Classical

namespace Erdos571.TreeCut
open Finset SimpleGraph StationaryTree RootedPacking

variable {R U V : Type*} [Fintype R] [Fintype U] [Fintype V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (T : SimpleGraph (R ⊕ U))

/-- The constant depends only on target size and the two packing thresholds. -/
def fibreConstant (a t q : ℕ) : ℕ := a^2 * (t-1) * (a^2 * (q-1))^(a-1)

/-- Exact ordinary injective-heavy tail of the actual rooted residual. -/
def residualTail (j : ResidualIndex T) (q : ℕ) : ℝ :=
  injectiveEvent G (residual T j.val)
    (fun ψ => Ample (residual T j.val) G (fun b => ψ (.inl b)) q)

lemma residualTail_nonneg (j : ResidualIndex T) (q : ℕ) : 0 ≤ residualTail G T j q :=
  injectiveEvent_nonneg G _ _

/-- Global clean counts follow from the proved physical fibre bound and at
most `n^r` labelled root maps. -/
theorem clean_count_le {t q : ℕ} (ht : 0 < t) (hq : 0 < q)
    (hfree : (RootedGraph.power T (Fin t)).Free G) :
    homEventCount G T (fun φ => Function.Injective φ ∧ Clean G T q φ) ≤
      fibreConstant (Fintype.card U) t q * (Fintype.card V)^(Fintype.card R) := by
  let C := Finset.univ.filter (fun φ : R ⊕ U → V => CleanCopy G T q φ)
  have hbound : C.card ≤ fibreConstant (Fintype.card U) t q * (Finset.univ : Finset (R → V)).card := by
    apply Finset.card_le_mul_card_image_of_maps_to
      (f := fun φ : R ⊕ U → V => fun r : R => φ (.inl r))
      (s := C) (fun _ _ => Finset.mem_univ _) (fibreConstant (Fintype.card U) t q)
    intro w _
    apply clean_fibre_bound G T _ ht hq hfree ?_ w ?_
    · intro φ hφ
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hφ).1).2
    · intro φ hφ r
      exact congrFun (Finset.mem_filter.mp hφ).2 r
  have heq : homEventCount G T (fun φ => Function.Injective φ ∧ Clean G T q φ) = C.card := by
    unfold homEventCount
    congr 1
    ext φ
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  rw [heq]
  simpa using hbound

lemma pow_le_mul_pred {n : ℝ} (hn : 1 ≤ n) (r : ℕ) : n^r ≤ n * n^(r-1) := by
  cases r with
  | zero => simpa using hn
  | succ r => simp [pow_succ, mul_comm]

/-- Clean mass: a consequence, not an input, of actual rooted copy packings. -/
theorem clean_mass_le [Nonempty V] {d : ℝ} (hd : 0 < d)
    (hmin : ∀ v, d ≤ (G.degree v : ℝ)) (hT : T.IsTree) (he : 1 ≤ T.edgeFinset.card)
    {t q : ℕ} (ht : 0 < t) (hq : 0 < q) (hfree : (RootedGraph.power T (Fin t)).Free G) :
    injectiveEvent G T (Clean G T q) ≤
      (fibreConstant (Fintype.card U) t q : ℝ) *
        (Fintype.card V : ℝ)^(Fintype.card R-1) / d^T.edgeFinset.card := by
  have hn : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hn1 : 1 ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hc : (homEventCount G T (fun φ => Function.Injective φ ∧ Clean G T q φ) : ℝ) ≤
      (fibreConstant (Fintype.card U) t q : ℝ) * (Fintype.card V : ℝ)^(Fintype.card R) := by
    exact_mod_cast clean_count_le G T ht hq hfree
  calc
    _ ≤ (homEventCount G T (fun φ => Function.Injective φ ∧ Clean G T q φ) : ℝ) /
        ((Fintype.card V : ℝ) * d^T.edgeFinset.card) :=
      prob_le_homEventCount_div G hd hmin hT he _
    _ ≤ ((fibreConstant (Fintype.card U) t q : ℝ) * (Fintype.card V : ℝ)^(Fintype.card R)) /
        ((Fintype.card V : ℝ) * d^T.edgeFinset.card) :=
      div_le_div_of_nonneg_right hc (mul_nonneg hn.le (pow_nonneg hd.le _))
    _ ≤ ((fibreConstant (Fintype.card U) t q : ℝ) *
        ((Fintype.card V : ℝ) * (Fintype.card V : ℝ)^(Fintype.card R-1))) /
        ((Fintype.card V : ℝ) * d^T.edgeFinset.card) := by
      apply div_le_div_of_nonneg_right _ (mul_nonneg hn.le (pow_nonneg hd.le _))
      exact mul_le_mul_of_nonneg_left (pow_le_mul_pred hn1 _) (Nat.cast_nonneg _)
    _ = _ := by field_simp

/-- Automatic all-connected-residual inequality in the ordinary stationary
law. It applies to every leaf-rooted tree, and even without a leaf-root or
balance assumption. Every displayed tail is an actual connected-subtree tail. -/
theorem all_residual_alternative [Nonempty V] (hG : ∀ v, 0 < G.degree v)
    {d : ℝ} (hd : 0 < d) (hmin : ∀ v, d ≤ (G.degree v : ℝ)) (hT : T.IsTree)
    (ha : 2 ≤ Fintype.card U) {t q : ℕ} (ht : 2 ≤ t) (hq : 2 ≤ q)
    (hfree : (RootedGraph.power T (Fin t)).Free G) :
    1 ≤ (fibreConstant (Fintype.card U) t q : ℝ) *
          (Fintype.card V : ℝ)^(Fintype.card R-1) / d^T.edgeFinset.card +
        (Nat.choose (T.edgeFinset.card+1) 2 : ℝ) / d +
        ∑ j : ResidualIndex T, residualTail G T j q := by
  have he : 1 ≤ T.edgeFinset.card := by
    have hc := hT.card_edgeFinset
    rw [Fintype.card_sum] at hc
    omega
  have hl := clean_prob_ge G (fun j : ResidualIndex T => residual T j.val)
    hG hd hmin (fun j => residual_connected T j.val j.property.2) hT
    (fun j => residualCopy T j.val)
    (fun j ψ => Ample (residual T j.val) G (fun b => ψ (.inl b)) q)
  have hl' : 1 - (Nat.choose (T.edgeFinset.card+1) 2 : ℝ) / d -
      ∑ j : ResidualIndex T, residualTail G T j q ≤ injectiveEvent G T (Clean G T q) := by
    convert hl using 1
    · simp only [← hT.card_edgeFinset, residualTail]
    · apply prob_congr G T
      intro φ
      simp only [Clean, Function.comp_apply, residualCopy_root]
  have hu := clean_mass_le G T hd hmin hT he (by omega : 0 < t) (by omega : 0 < q) hfree
  simp only [edgeCard_eq_natCard] at *
  linarith

/-- A quantitative heavy occurrence, with no asymptotic machinery hidden in
the statement: if the explicit clean/collision allowance is at most `1/2`,
one of the finitely many ordinary residual tails has mass at least `1/(2M)`. -/
theorem exists_heavy_residual [Nonempty V] (hG : ∀ v, 0 < G.degree v)
    {d : ℝ} (hd : 0 < d) (hmin : ∀ v, d ≤ (G.degree v : ℝ)) (hT : T.IsTree)
    (ha : 2 ≤ Fintype.card U) {t q : ℕ} (ht : 2 ≤ t) (hq : 2 ≤ q)
    (hfree : (RootedGraph.power T (Fin t)).Free G)
    (hsmall : (fibreConstant (Fintype.card U) t q : ℝ) *
      (Fintype.card V : ℝ)^(Fintype.card R-1) / d^T.edgeFinset.card +
        (Nat.choose (T.edgeFinset.card+1) 2 : ℝ) / d ≤ 1/2) :
    ∃ j : ResidualIndex T,
      1 / (2 * (Fintype.card (ResidualIndex T) : ℝ)) ≤ residualTail G T j q := by
  have h := all_residual_alternative G T hG hd hmin hT ha ht hq hfree
  have hs : (1/2 : ℝ) ≤ ∑ j : ResidualIndex T, residualTail G T j q := by linarith
  have hn : 0 < Fintype.card (ResidualIndex T) := by
    by_contra hn
    have hz : Fintype.card (ResidualIndex T) = 0 := by omega
    haveI := Fintype.card_eq_zero_iff.mp hz
    simp at hs
    linarith
  have hnR : 0 < (Fintype.card (ResidualIndex T) : ℝ) := by exact_mod_cast hn
  by_contra hnone
  push Not at hnone
  have hlt : (∑ j : ResidualIndex T, residualTail G T j q) <
      ∑ _j : ResidualIndex T, 1 / (2 * (Fintype.card (ResidualIndex T) : ℝ)) := by
    apply Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp hn))
    intro j _
    exact hnone j
  have heq : (∑ _j : ResidualIndex T, 1 / (2 * (Fintype.card (ResidualIndex T) : ℝ))) = 1/2 := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  linarith

end Erdos571.TreeCut
