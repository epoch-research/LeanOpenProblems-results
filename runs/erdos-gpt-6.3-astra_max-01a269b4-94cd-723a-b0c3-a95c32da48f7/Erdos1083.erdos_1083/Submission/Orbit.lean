import Submission.Chart
import Submission.Send
import Submission.VecRank
import Submission.Disjoint
/-! # Orbits under embeddings -/

noncomputable section
namespace Erdos1083
open Module

variable {K I J : Type} [Field K] [Fintype I] [Fintype J]
  {F : Subfield K} {A C : Plane I K} {B : LinearMap.BilinForm K (I → K)}

def Fixes (F : Subfield K) (σ : K →+* K) := ∀ x ∈ F, σ x = x

/-- Over a relatively algebraically closed base, the pair of images is as
independent as the ranks permit. -/
structure Apart (F : Subfield K) (s t : Finset K) : Prop where
  ct : Countable F
  mv : FreeLinear.Movable F (adj F s)
  fr : Free F s t

/-- Two copies have all upper bounds on their dimensions and all incidences
shared with all other pairs in the orbit. -/
structure UniformOrbit (F : Subfield K) (A : Plane I K) (σ : K →+* K) : Prop where
  fix : Fixes F σ
  closure : ∀ x : K, (∀ τ, Fixes F τ → τ x = x) → x ∈ F
  bound : ∀ τ υ, Fixes F τ → Fixes F υ →
    finrank K (send τ A ⊔ send υ A : Plane I K) ≤ finrank K (A ⊔ send σ A : Plane I K)

omit [Fintype I] in
theorem Chart.lift {L : Type} [Field L] (p : Chart A J) (φ : K →+* L) :
    ∃ q : Chart (send φ A) J, q.vec = fun i => φ ∘ p.vec i := by
  classical
  have H := send_span φ (Set.range p.vec)
  rw [p.span, ← Set.range_comp] at H
  let w := fun i => φ ∘ p.vec i
  have hw : ∀ i j, w i (p.piv j) = if i=j then 1 else 0 := by
    intro i j
    simp only [w, Function.comp_apply, p.coeff, apply_ite φ, map_one, map_zero]
  refine ⟨⟨p.piv, w,hw,fun i => send_mem φ (p.mem i),?_⟩, rfl⟩
  intro x hx
  rw [H] at hx
  change x ∈ Submodule.span L (Set.range w) at hx
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨j,rfl⟩ := hz
    simp [hw, ite_smul]
  | zero => simp
  | add z z' _ _ hz hz' => simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, hz, hz']
  | smul c z _ hz => simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, hz]

omit [Fintype I] in
theorem DefOver.fixed {σ : K →+* K} (h : DefOver F A) (hf : Fixes F σ) : send σ A = A := by
  have eq : (fun x => σ ∘ x) '' {x | x ∈ A ∧ Over F x} = {x | x ∈ A ∧ Over F x} := by
    refine (Set.image_congr (g := id) ?_).trans (Set.image_id _)
    exact fun x hx => funext fun i => hf _ (hx.2 i)
  have h' := send_span σ {x | x ∈ A ∧ Over F x}
  rwa [eq, show Submodule.span K {x | x ∈ A ∧ Over F x} = A from h] at h'

theorem DefOver.of_fixed (h : ∀ σ, Fixes F σ → send σ A = A)
    (hc : ∀ x : K, (∀ τ, Fixes F τ → τ x = x) → x ∈ F) : DefOver F A := by
  obtain ⟨p⟩ := exists_chart A (Fintype.card_fin (finrank K A))
  apply p.def_iff.mpr
  intro i j
  apply hc
  intro σ hσ
  have hx := send_mem σ (p.mem i)
  rw [h σ hσ] at hx
  have he := p.reconstruct _ hx
  have he' : p.vec i = σ ∘ p.vec i := by
    simpa [p.coeff, apply_ite σ, ite_smul] using he
  exact congrFun he'.symm j

omit [Fintype I] in
theorem send_id (A : Plane I K) : send (RingHom.id K) A = A := by
  simp [send]

omit [Fintype I] in
theorem send_comp {L R : Type} [Field L] [Field R] (σ : K →+* L) (τ : L →+* R) (A : Plane I K) :
    send (τ.comp σ) A = send τ (send σ A) := by
  conv => rhs; arg 2; unfold send
  rw [send_span,Set.image_image]
  rfl

end Erdos1083
