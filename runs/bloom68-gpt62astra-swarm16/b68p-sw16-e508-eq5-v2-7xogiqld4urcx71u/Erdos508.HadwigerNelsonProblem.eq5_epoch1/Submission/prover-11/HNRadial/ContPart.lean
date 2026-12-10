import Submission.HNRadial.LinearCancel
import Submission.HNRadial.PolyCancel
/-! Polynomial testing of an arbitrary matrix coefficient is determined by its continuous part. -/
noncomputable section
open LocalIntegral Filter Topology Polynomial
namespace RadialAction
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
/-- Vectors in a real orthogonal representation having a continuous orbit map. -/
def Rep.contSpace (T : Rep H) : Submodule ℝ H where
  carrier := {v | Continuous (fun s : ℝ => T.U s v)}
  zero_mem' := by
    change Continuous (fun s : ℝ => T.U s 0)
    simpa only [map_zero] using (continuous_const : Continuous (fun _ : ℝ => (0 : H)))
  add_mem' {x y} hx hy := by
    change Continuous (fun s : ℝ => T.U s x) at hx
    change Continuous (fun s : ℝ => T.U s y) at hy
    change Continuous (fun s : ℝ => T.U s (x + y)); simpa only [map_add, Pi.add_def] using hx.add hy
  smul_mem' r x hx := by
    change Continuous (fun s : ℝ => T.U s x) at hx
    change Continuous (fun s : ℝ => T.U s (r • x)); simpa only [map_smul, Pi.smul_def] using hx.const_smul r
@[simp] lemma Rep.mem_contSpace (T : Rep H) (v : H) : v ∈ T.contSpace ↔ Continuous (fun s => T.U s v) := Iff.rfl
lemma Rep.contSpace_closed (T : Rep H) : IsClosed (T.contSpace : Set H) := by
  rw [← isSeqClosed_iff_isClosed]
  intro f v hf hv
  have hu : TendstoUniformly (fun i s => T.U s (f i)) (fun s => T.U s v) atTop := by
    refine Metric.tendstoUniformly_iff.mpr fun ε he => ?_
    filter_upwards [Metric.tendsto_nhds.mp hv ε he] with i hi
    intro s; simpa [dist_comm] using hi
  exact hu.continuous (Eventually.of_forall (p := fun i : ℕ => Continuous (fun s : ℝ => T.U s (f i))) fun i => (T.mem_contSpace _).1 (hf i)).frequently
/-- Continuous part of any real translation matrix coefficient, tested by polynomial phases. -/
theorem Rep.exists_continuousPart (T : Rep H) [CompleteSpace H] (v w : H) :
    ∃ g : ℝ → ℝ, Continuous g ∧ ∀ (P : ℝ[X]), 0 < P.natDegree → ∀ (ψ : LocalFun),
      Continuous (ψ : ℝ → ℝ) → Λ (T.weightedCoeff ψ v w P.eval) = ∫ t, ψ t * g (P.eval t) := by
  let S := T.contSpace
  let : CompleteSpace S := T.contSpace_closed.completeSpace_coe
  let vc := S.starProjection v
  let vs := v - vc
  have hc : Continuous (fun s : ℝ => T.U s vc) := (T.mem_contSpace _).mp (S.orthogonalProjectionOnto v).prop
  have hs : ∀ x : H, Continuous (fun s : ℝ => T.U s x) → inner ℝ vs x = 0 := by
    intro x hx
    apply (Submodule.mem_orthogonal' S vs).1 (Submodule.sub_starProjection_mem_orthogonal v) x
    exact hx
  refine ⟨fun s => inner ℝ (T.U s vc) w, hc.inner continuous_const, fun P hp ψ hψ => ?_⟩
  have hdec : v = vs+vc := (sub_add_cancel ..).symm
  have hsplit : T.weightedCoeff ψ v w P.eval = T.weightedCoeff ψ vs w P.eval + T.weightedCoeff ψ vc w P.eval := by
    apply LocalIntegral.ext; intro t; simp only [Rep.weightedCoeff_apply, LocalIntegral.add_apply]
    conv_lhs => rw [hdec, map_add, inner_add_left, mul_add]
  rw [hsplit, map_add, T.cancel_polynomial (T.cancel_linear hs) P hp w ψ hψ, zero_add]
  exact Λ_eq_integral_of_continuous _ (hψ.mul ((hc.comp P.continuous).inner continuous_const))
#print axioms Rep.exists_continuousPart
end RadialAction
