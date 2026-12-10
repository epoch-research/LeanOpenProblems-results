import Submission.HNMeas.OptMin
import Submission.HNMeas.PartOpen
import Submission.HNMeas.PartShift

/-! # Successive open pieces for an a.e. feasible finite palette -/

open Set MeasureTheory CircleShadow
namespace OptMin

private def residual {n : ℕ} {Ω : Set ℂ} (A : Part (n+1) Ω)
    (O : Set ℂ) (hΩ : IsOpen Ω) (he : A.s (Fin.last n) =ᵐ[volume] O) :
    Part n (Ω \ closure O) where
  s i := A.s i.castSucc ∩ (Ω \ closure O)
  meas i := (A.meas _).inter (hΩ.sdiff isClosed_closure).measurableSet
  disj i j hij := (A.disj (by simpa using hij : i.castSucc ≠ j.castSucc)).mono
    inter_subset_left inter_subset_left
  sub _ := inter_subset_right
  cov := by
    filter_upwards [A.cov, he] with x hx he hxr
    obtain ⟨j, hj⟩ := hx hxr.1
    revert hj
    refine Fin.lastCases ?_ ?_ j
    · intro hlast
      exact (hxr.2 (subset_closure (he.mp hlast))).elim
    · exact fun i hi => ⟨i, hi, hxr⟩
  apart i := by
    filter_upwards [A.apart i.castSucc] with x hx hs
    filter_upwards [hx hs.1] with u hu using fun hmem => hu hmem.1

/-- A new finite partition by pairwise disjoint open independent classes whose union is
relatively dense in the original open region. No topological regularity of the input
coloring, beyond the a.e. feasibility constraints, is presumed. -/
theorem exists_dense_open (F : HNMin.TestFamily CircleAC.σ) {n : ℕ} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (h : ∃ p : Fin n → ℂ → ℝ, HNMin.Feas CircleAC.σ Ω p) :
    ∃ U : Fin n → Set ℂ, (∀ i, IsOpen (U i)) ∧ (∀ i, U i ⊆ Ω) ∧ Pairwise (fun i j => Disjoint (U i) (U j)) ∧
      (∀ i, ∀ x ∈ U i, ∀ y ∈ U i, ‖x-y‖ ≠ 1) ∧ Ω ⊆ closure (⋃ i, U i) := by
  classical
  induction n generalizing Ω with
  | zero =>
    obtain ⟨p, hp⟩ := h
    have hnull : volume Ω = 0 := by
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [hp.2.2.1] with x hx hxΩ
      simp [hxΩ] at hx
    have hem : Ω = ∅ := eq_empty_iff_forall_notMem.mpr (fun x hx => (hΩ.measure_ne_zero volume ⟨x,hx⟩) hnull)
    refine ⟨Fin.elim0, (fun i => i.elim0), (fun i => i.elim0), (fun i => i.elim0), (fun i => i.elim0), ?_⟩
    rw [hem]; exact empty_subset _
  | succ n ih =>
    obtain ⟨A, hm⟩ := exists_min_part F hΩ h
    obtain ⟨O, ho, hs, he, hf⟩ := open_last_of_null_shift hΩ A (Fin.last n) fun _ hir _ hmV hsV ha =>
      null_if_shift A hir hmV hsV ha hm
    obtain ⟨U, hUo, hUs, hUd, hUf, hUc⟩ := ih (hΩ.sdiff isClosed_closure) ((residual A O hΩ he).feas)
    let P : Fin (n+1) → Set ℂ := Fin.lastCases O U
    have pc (i : Fin n) : P i.castSucc = U i := Fin.lastCases_castSucc ..
    have pl : P (Fin.last n) = O := Fin.lastCases_last ..
    have hinO : O ⊆ ⋃ i, P i := pl ▸ subset_iUnion P (Fin.last n)
    have hinU : (⋃ i, U i) ⊆ ⋃ j, P j := iUnion_subset fun i => pc i ▸ subset_iUnion P i.castSucc
    have hOD (i : Fin n) : Disjoint O (U i) := disjoint_left.mpr fun _ hxo hxu => (hUs i hxu).2 (subset_closure hxo)
    refine ⟨P, Fin.lastCases (pl ▸ ho) (fun i => pc i ▸ hUo i),
      Fin.lastCases (pl ▸ hs) (fun i => pc i ▸ (hUs i).trans sdiff_subset), ?_,
      Fin.lastCases (pl ▸ hf) (fun i => pc i ▸ hUf i), ?_⟩
    · intro i j
      induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
        simp only [pl, pc, ne_eq, Fin.castSucc_inj] <;> intro h
      · exact (h trivial).elim
      · exact hOD _
      · exact (hOD _).symm
      · exact hUd h
    · intro x hx
      by_cases hxo : x ∈ closure O
      · exact closure_mono hinO hxo
      · exact closure_mono hinU (hUc ⟨hx, hxo⟩)

end OptMin
#print axioms OptMin.exists_dense_open
