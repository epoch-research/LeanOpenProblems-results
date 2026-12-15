import Submission.Lift

/-! # Polynomial charts for the null vectors of a labelled subspace -/

noncomputable section
namespace Erdos1083.Dist
open Inc Module Finset
open scoped EuclideanGeometry
variable {d : ℕ}

/-- Positive rescaling puts one basis component on one of three fixed slices. -/
private lemma scale_component {D : Type} [AddCommGroup D] [Module ℝ D] [DecidableEq D]
    (v : D) (c : ℝ) :
    ∃ r : ℝ, 0 < r ∧ (r * c) • v ∈ ({0, v, -v} : Finset D) := by
  rcases lt_trichotomy c 0 with h | h | h
  · refine ⟨(-c)⁻¹, inv_pos.mpr (neg_pos.mpr h), ?_⟩
    rw [inv_neg, neg_mul, inv_mul_cancel₀ h.ne]
    simp
  · exact ⟨1, one_pos, by simp [h]⟩
  · exact ⟨c⁻¹, inv_pos.mpr h, by simp [inv_mul_cancel₀ h.ne']⟩

/-- Construct the charts inside `M`. Taking the direction zero in the linear
case makes the quadratic correction in `param` vanish. -/
private lemma section_charts {I : Type} [Fintype I] {Q : Form I} (hs : Q.IsSymm)
    {M : P I} {j : ℕ} (hM : Label Q M j) :
    let B := Q.restrict M
    ∃ (v : M) (e : Fin j → M) (A : Finset M), A.card ≤ 5 ∧
      ∀ w : M, B w w = 0 → ∃ a ∈ A, ∃ (t : Fin j → ℝ) (r : ℝ), 0 < r ∧
        Cut.Growth.param B v e a t = r • w := by
  intro B
  by_cases hi : IsoPlane Q M
  · let b := finBasisOfFinrankEq ℝ M (hM.null hi)
    refine ⟨0, fun i => b i.succ, {0, b 0, -b 0}, ?_, fun w _ => ?_⟩
    · iterate 2 refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      simp
    obtain ⟨r, hr, ha⟩ := scale_component (b 0) (b.repr w 0)
    refine ⟨_, ha, fun i => r * b.repr w i.succ, r, hr, ?_⟩
    have hw := b.sum_repr w
    rw [Fin.sum_univ_succ] at hw
    simpa only [Cut.Growth.param, smul_zero, add_zero, smul_add, smul_sum, smul_smul] using
      congrArg (fun z : M => r • z) hw
  -- If every null vector annihilated M, so would their span, namely M.
  have hp : ∃ v : M, B v v = 0 ∧ B v ≠ 0 := by
    by_contra! h
    apply hi
    change M ≤ ann Q M
    refine hM.span.ge.trans (Submodule.span_le.mpr ?_)
    intro x hx y hy
    exact DFunLike.congr_fun (h ⟨x, hx.1⟩ hx.2) ⟨y, hy⟩
  obtain ⟨v, hv, hn⟩ := hp
  obtain ⟨u, hu⟩ := LinearMap.surjective hn 1
  exact Cut.Growth.cone_charts (hM.quad hi).2 (hs.restrict M) hv hu

lemma label_charts {I : Type} [Fintype I] {Q : Form I} (hs : Q.IsSymm)
    {M : P I} {j : ℕ} (hM : Label Q M j) :
    ∃ T : Finset ((Fin j → ℝ) → I → ℝ), T.card ≤ 5 ∧ (∀ f ∈ T, Chart2 j f) ∧
      ∀ x ∈ M, Q x x = 0 → ∃ f ∈ T, ∃ (u : Fin j → ℝ) (r : ℝ), 0 < r ∧ f u = r • x := by
  classical
  obtain ⟨v, e, A, hA, hcov⟩ := section_charts hs hM
  let f (a : M) (t : Fin j → ℝ) := M.subtype (Cut.Growth.param (Q.restrict M) v e a t)
  refine ⟨A.image f, card_image_le.trans hA, forall_mem_image.mpr ?_, ?_⟩
  · intro a _ i
    exact Cut.Growth.param_poly (Q.restrict M) v e a ((LinearMap.proj i).comp M.subtype)
  · intro x hx hq
    obtain ⟨a, ha, t, r, hr, he⟩ := hcov ⟨x, hx⟩ hq
    exact ⟨f a, mem_image_of_mem f ha, t, r, hr, congrArg M.subtype he⟩

end Erdos1083.Dist
