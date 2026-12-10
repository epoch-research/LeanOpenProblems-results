import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Topology.Algebra.MvPolynomial
namespace Erdos104.UnisolventWall
open MvPolynomial
section Algebra
variable {σ K : Type*} [Field K]
def unisolventLocus (W : Submodule K (MvPolynomial σ K)) (n : ℕ) : Set (Fin n → σ → K) :=
  {x | ∀ p ∈ W, (∀ i, eval (x i) p = 0) → p = 0}
theorem exists_unisolvent_in_box {n : ℕ} (W : Submodule K (MvPolynomial σ K))
    [FiniteDimensional K W] (hn : Module.finrank K W ≤ n) (s : Fin n → σ → Set K)
    (hs : ∀ i j, (s i j).Infinite) :
    ∃ x ∈ unisolventLocus W n, ∀ i j, x i j ∈ s i j := by
  classical
  induction n generalizing W with
  | zero =>
    have hW := Submodule.finrank_eq_zero.mp (Nat.le_zero.mp hn)
    subst W
    exact ⟨Fin.elim0, fun _ hp _ ↦ (Submodule.mem_bot K).1 hp, fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    by_cases hW : W = ⊥
    · subst W
      exact ⟨fun i j ↦ (hs i j).nonempty.choose, fun _ hp _ ↦ (Submodule.mem_bot K).1 hp,
        fun i j ↦ (hs i j).nonempty.choose_spec⟩
    obtain ⟨p, hp, hp0⟩ := W.ne_bot_iff.mp hW
    obtain ⟨a, ha, hpa⟩ : ∃ a ∈ Set.univ.pi (s 0), eval a p ≠ 0 := by
      by_contra! h
      exact hp0 (MvPolynomial.funext_set _ (hs 0) fun y hy ↦ (h y hy).trans (map_zero _).symm)
    let V := W ⊓ LinearMap.ker (aeval (R := K) a).toLinearMap
    have hVW : V < W := lt_of_le_not_ge inf_le_left fun h ↦ hpa (h hp).2
    have hdim := Submodule.finrank_lt_finrank_of_lt hVW
    obtain ⟨y, hy, hys⟩ := ih V (Nat.le_of_lt_succ (hdim.trans_le hn))
      (fun i ↦ s i.succ) (fun i ↦ hs i.succ)
    refine ⟨Fin.cons a y, fun q hq hv ↦ ?_, Fin.cases (fun j ↦ ha j (Set.mem_univ j)) hys⟩
    exact hy q ⟨hq, hv 0⟩ (fun i ↦ hv i.succ)
end Algebra
variable {σ : Type*}
theorem isOpen_unisolventLocus (W : Submodule ℝ (MvPolynomial σ ℝ))
    [FiniteDimensional ℝ W] (n : ℕ) : IsOpen (unisolventLocus W n) := by
  let E (x : Fin n → σ → ℝ) : W →ₗ[ℝ] (Fin n → ℝ) :=
    LinearMap.pi fun i ↦ (aeval (R := ℝ) (x i)).toLinearMap.comp W.subtype
  let b := Module.finBasis ℝ W
  have hc : Continuous (fun x ↦ E x ∘ b) :=
    continuous_pi fun j ↦ continuous_pi fun i ↦
      (b j : MvPolynomial σ ℝ).continuous_eval.comp (continuous_apply i)
  have heq : unisolventLocus W n = (fun x ↦ E x ∘ b) ⁻¹' {f | LinearIndependent ℝ f} := by
    ext x
    have hker : x ∈ unisolventLocus W n ↔ LinearMap.ker (E x) = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      exact ⟨fun h p hp ↦ Subtype.ext (h p p.2 (congrFun hp)),
        fun h p hp hv ↦ congrArg Subtype.val (h ⟨p, hp⟩ (funext hv))⟩
    exact hker.trans ⟨b.linearIndependent.map' _,
      fun h ↦ LinearMap.ker_eq_bot.mpr (LinearMap.injective_of_linearIndependent b.span_eq h)⟩
  rw [heq]
  exact isOpen_setOfPred_linearIndependent.preimage hc
theorem dense_unisolventLocus [Fintype σ] (W : Submodule ℝ (MvPolynomial σ ℝ))
    [FiniteDimensional ℝ W] {n : ℕ} (hn : Module.finrank ℝ W ≤ n) :
    Dense (unisolventLocus W n) := by
  refine Metric.dense_iff.2 fun x ε hε ↦ ?_
  obtain ⟨y, hy, hys⟩ := exists_unisolvent_in_box W hn (fun i j ↦ Metric.ball (x i j) ε)
    (fun i j ↦ infinite_of_mem_nhds _ (Metric.ball_mem_nhds _ hε))
  exact ⟨y, (dist_pi_lt_iff hε).2 fun i ↦ (dist_pi_lt_iff hε).2 (hys i), hy⟩
theorem finrank_restrictDegree (r D : ℕ) :
    Module.finrank ℝ (restrictDegree (Fin r) ℝ D) = (D + 1) ^ r := by
  let e : {a : Fin r →₀ ℕ // ∀ j, a j ≤ D} ≃ (Fin r → Fin (D + 1)) :=
    { toFun := fun a j ↦ ⟨a.1 j, Nat.lt_succ_of_le (a.2 j)⟩
      invFun := fun f ↦ ⟨Finsupp.equivFunOnFinite.symm (fun j ↦ (f j).val),
        fun j ↦ Nat.le_of_lt_succ (f j).isLt⟩
      left_inv := fun _ ↦ Subtype.ext (Finsupp.ext fun _ ↦ rfl)
      right_inv := fun _ ↦ rfl }
  let b := (basisRestrictSupport ℝ {a : Fin r →₀ ℕ | ∀ j, a j ≤ D}).reindex e
  exact (Module.finrank_eq_card_basis b).trans (by simp)
def freeLocus (r D : ℕ) : Set (Fin ((D + 1) ^ r) → Fin r → ℝ) :=
  {x | ∀ p : MvPolynomial (Fin r) ℝ, p.totalDegree ≤ D → (∀ i, eval (x i) p = 0) → p = 0}
private theorem freeLocus_eq (r D : ℕ) :
    freeLocus r D = unisolventLocus (restrictTotalDegree (Fin r) ℝ D) ((D + 1) ^ r) := by
  ext x
  simp [freeLocus, unisolventLocus, mem_restrictTotalDegree]
theorem isOpen_freeLocus (r D : ℕ) : IsOpen (freeLocus r D) := by
  rw [freeLocus_eq]
  exact isOpen_unisolventLocus _ _
theorem dense_freeLocus (r D : ℕ) : Dense (freeLocus r D) := by
  rw [freeLocus_eq]
  apply dense_unisolventLocus
  exact (Submodule.finrank_mono (restrictTotalDegree_le_restrictDegree (Fin r) ℝ D)).trans_eq
    (finrank_restrictDegree r D)
end Erdos104.UnisolventWall
