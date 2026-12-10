import Submission.Proof.Work12.SplitBaseGeom
import Submission.Proof.Work12.OrthAgreement
import Submission.Proof.Work.CliqueMerge
import Submission.Proof.Work.ResidualRich32

/-! # Two-color packing of the true large maximal null spaces

The color is chosen just once for the whole quadratic space, independently of the
family or radius. Same-color intersections have codimension at least two. Thus the
intrinsic caps on a good family control all the intersections needed by `SideBounds`,
including when the effective budget is one, in which case the overlap is empty.
-/
namespace Erdos1083.SplitPacking
open Module QuadraticMap PolarClaims5 SplitBaseGeom Finset

section Color
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- The source of an intersection of graphs is exactly the agreement space. -/
theorem fst_graph_inter (A C : E ≃ₗᵢ[ℝ] E) :
    (A.toLinearMap.graph ⊓ C.toLinearMap.graph).map (LinearMap.fst ℝ E E) =
      LinearMap.ker (A.toLinearMap - C.toLinearMap) := by
  ext x
  constructor
  · rintro ⟨⟨y,z⟩,⟨hA,hC⟩,rfl⟩
    exact sub_eq_zero.mpr ((show z = A y from hA).symm.trans (show z = C y from hC))
  · intro h
    exact ⟨(x,A x),⟨rfl,(sub_eq_zero.mp (show A x - C x = 0 from h))⟩,rfl⟩

/-- Rank inequality, in the original coordinates of the graph model. -/
theorem finrank_graph_inter (A C : E ≃ₗᵢ[ℝ] E) (hne : A ≠ C)
    (hsame : A.toLinearMap.det = C.toLinearMap.det) :
    finrank ℝ (A.toLinearMap.graph ⊓ C.toLinearMap.graph : Space (E × E)) + 2 ≤ finrank ℝ E := by
  have hnull : Split.IsNull (A.toLinearMap.graph ⊓ C.toLinearMap.graph) := by
    intro p hp
    rw [(show p.2 = A p.1 from hp.1), A.norm_map]
  rw [← Split.finrank_fst _ hnull, fst_graph_inter]
  exact A.finrank_ker_sub_add_two_le_of_det_eq C hne hsame

private theorem det_or (A : E ≃ₗᵢ[ℝ] E) : A.toLinearMap.det = 1 ∨ A.toLinearMap.det = -1 := by
  apply (abs_eq (by norm_num)).mp
  rw [← LinearMap.normDet_eq_abs_det]
  exact A.toLinearIsometry.normDet_eq_one

end Color

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- Every split signature model admits a uniform two-coloring of all its maximal nulls,
with true linear intersection rank at most `d-1` in one color. No chosen coordinates
or normalization of the maximal-null names are required from the caller. -/
theorem exists_color {d : ℕ} (Q : QuadraticForm ℝ V) (hdim : finrank ℝ V = 2*d+2)
    (hp : sigPos Q = d+1) (hn : sigNeg Q = d+1) : ∃ color : Space V → Bool,
      ∀ M N, MaxNull (associated Q) d M → MaxNull (associated Q) d N → M ≠ N →
      color M = color N → finrank ℝ (M ⊓ N : Space V) + 2 ≤ d+1 := by
  classical
  let E := EuclideanSpace ℝ (Fin (d+1))
  have hE : finrank ℝ E = d+1 := finrank_euclideanSpace_fin
  obtain ⟨T,hT⟩ := Split.exists_linearEquiv_splitForm_of_signature Q hp hn hdim
  have hG (M : Space V) := maxNull_iff_exists_graphPullback hT hE (M := M)
  let A (M : Space V) : E ≃ₗᵢ[ℝ] E := if hM : MaxNull (associated Q) d M then
    ((hG M).mp hM).choose else LinearIsometryEquiv.refl ℝ E
  have hs (M : Space V) (hM : MaxNull (associated Q) d M) : M = graphPullback T (A M) := by
    dsimp only [A]; rw [dif_pos hM]; exact ((hG M).mp hM).choose_spec
  refine ⟨fun M => decide ((A M).toLinearMap.det = 1), ?_⟩
  intro M N hM hN hne hc
  have hA : A M ≠ A N := fun h => hne ((hs M hM).trans ((congrArg (graphPullback T) h).trans (hs N hN).symm))
  have hd : (A M).toLinearMap.det = (A N).toLinearMap.det := by
    have h := decide_eq_decide.mp hc
    rcases det_or (A M) with hm | hm
    · exact hm.trans (h.mp hm).symm
    · rcases det_or (A N) with hn' | hn'
      · have := h.mpr hn'; linarith
      · exact hm.trans hn'.symm
  have hh : M ⊓ N = ((A M).toLinearMap.graph ⊓ (A N).toLinearMap.graph).comap T.toLinearMap := by
    rw [Submodule.comap_inf]; exact congrArg₂ (· ⊓ ·) (hs M hM) (hs N hN)
  rw [hh, (T.ofSubmodule' _).finrank_eq]
  exact (finrank_graph_inter (A M) (A N) hA hd).trans_eq hE

section Bounds
variable {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {B : LinearMap.BilinForm ℝ V}

private theorem rank_le_of_canonical {e : ℕ} {U : Space V} (h : RealCanon B e U) :
    e+1 ≤ finrank ℝ U := by
  rcases (show QuadricCore.Carrier B e U from h) with h | h
  · exact h.2.ge
  · rw [h.2]; omega

private theorem inside_empty_of_rank_lt {d e R : ℕ} {X : Finset (Space V)}
    (hX : Good (RealCanon B) d e R X) (W : Space V) (hr : finrank ℝ W < e+1) : inside X W = ∅ := by
  apply eq_empty_of_forall_notMem
  intro U hu
  obtain ⟨hUX,hUW⟩ := mem_inside.mp hu
  exact Nat.not_lt_of_ge ((rank_le_of_canonical (hX.mem_carrier U hUX)).trans (Submodule.finrank_mono hUW)) hr

omit [FiniteDimensional ℝ V] in
private theorem inside_inter (X : Finset (Space V)) (M N : Space V) :
    inside X M ∩ inside X N = inside X (M ⊓ N) := by
  classical ext U; simp only [mem_inter, mem_inside, le_inf_iff]; tauto

open Classical in
/-- Instantiate the exact two-color overlap oracle of `CliqueMerge` on any chosen finite
list of maximal null spaces and all labels of one good configuration. -/
theorem side_bounds_of_color {d e R : ℕ} {color : Space V → Bool}
    (hc : ∀ M N, MaxNull B d M → MaxNull B d N → M ≠ N →
      color M = color N → finrank ℝ (M ⊓ N : Space V) + 2 ≤ d+1) (he : e < d) (hR : 1 ≤ R)
    {X : Finset (Space V)} (hX : Good (RealCanon B) d e R X) (J : Finset (Space V))
    (hJ : ∀ M ∈ J, MaxNull B d M) :
    CliqueMerge.SideBounds J X (inside X) color R (R^(d-e-1)) := by
  have hpop : R^(d-e) = R * R^(d-e-1) := by
    nth_rw 1 [show d-e = (d-e-1)+1 by omega]; rw [pow_succ, mul_comm]
  refine ⟨fun _ _ _ h => (mem_inside.mp h).1, hX.size.trans_eq hpop, ?_⟩
  by_cases hone : d-e = 1
  · refine ⟨0, by simp, ?_⟩
    intro M hM N hN hne hcol
    have hh := hc M N (hJ M hM) (hJ N hN) hne hcol
    rw [inside_inter, inside_empty_of_rank_lt hX _ (by omega)]; simp
  · refine ⟨R^(d-e-2), ?_, ?_⟩
    · rw [show d-e-1 = (d-e-2)+1 by omega, pow_succ, mul_comm]
    · intro M hM N hN hne hcol
      have hh := hc M N (hJ M hM) (hJ N hN) hne hcol
      rw [inside_inter]
      by_cases hr : finrank ℝ (M ⊓ N : Space V) < e+1
      · simp [inside_empty_of_rank_lt hX _ hr]
      · let t := finrank ℝ (M ⊓ N : Space V) - 1
        have ht : e ≤ t := by dsimp [t]; omega
        have htd : t < d := by dsimp [t]; omega
        have hcr : RealCanon B t (M ⊓ N) := by
          apply Or.inl
          exact ⟨fun x hx y hy => ((perp_iff ..).mp (hJ M hM).2) x hx.1 y hy.1,
            by dsimp [t]; omega⟩
        exact (hX.cap t ht htd _ hcr).trans (Nat.pow_le_pow_right hR (by dsimp [t]; omega))

/-- No geometry oracle remains in the richness-packing hypothesis of the child mask lift. -/
theorem good_packing {d e R L : ℕ} (Q : QuadraticForm ℝ V) (hdim : finrank ℝ V = 2*d+2)
    (hp : sigPos Q = d+1) (hn : sigNeg Q = d+1) (he : e < d) (hR : 1 ≤ R) (hL : 2 ≤ L) :
    ResidualRich32.GoodPacking (associated Q) (RealCanon (associated Q)) d e R L 4 := by
  classical
  obtain ⟨color,hc⟩ := exists_color Q hdim hp hn
  intro X hX J hJ
  have hS := side_bounds_of_color hc he hR hX J (fun M hM => (hJ M hM).1)
  have hν (M) (hM : M ∈ J) : 2 * R^(d-e-1) ≤ (inside X M).card :=
    (Nat.mul_le_mul_right _ hL).trans (hJ M hM).2.le
  have hb := (hS.of_rich univ (fun M _ => mem_univ _) hν).1
  rw [card_univ,Fintype.card_bool] at hb
  have hh : R^(d-e) = R^(d-e-1)*R := by
    nth_rw 1 [show d-e = (d-e-1)+1 by omega]; rw [pow_succ]
  calc _ ≤ 2 * 2 * R * R^(d-e-1) := hb
       _ = 4 * R^(d-e) := by rw [hh]; ring

end Bounds
end Erdos1083.SplitPacking
