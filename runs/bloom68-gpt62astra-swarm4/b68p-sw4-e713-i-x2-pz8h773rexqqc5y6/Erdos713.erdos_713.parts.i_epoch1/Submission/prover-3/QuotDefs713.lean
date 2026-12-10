import Submission.StabDefs713
import Submission.FanLift713

/-! Quotients and restrictions to edges on a collection of disjoint blocks. -/

namespace Erdos713.Quotient
open SimpleGraph Finset Stab
open scoped Classical
variable {V : Type*} [Fintype V]

noncomputable abbrev miss (G : SimpleGraph V) (U W : Finset V) : ℝ :=
  (FanLift.missing G U W).card

omit [Fintype V] in
theorem miss_comm (G : SimpleGraph V) (U W : Finset V) : miss G U W = miss G W U := by
  classical
  suffices (FanLift.missing G U W).card = (FanLift.missing G W U).card by exact_mod_cast this
  apply card_bij' (fun p _ => p.swap) (fun p _ => p.swap)
  all_goals simp [FanLift.missing, G.adj_comm] <;> tauto

/-- Dense in the relative sense, with the diagonal always removed. -/
noncomputable def dense (G : SimpleGraph V) (B : Finset (Finset V)) (θ : ℝ) : SimpleGraph B where
  Adj u v := u ≠ v ∧ miss G u v ≤ θ * (u.val.card : ℝ) * (v.val.card : ℝ)
  symm.symm u v h := ⟨h.1.symm, by rw [miss_comm, mul_right_comm]; exact h.2⟩
  loopless.irrefl _ h := h.1 rfl

/-- The retained graph on the original host. -/
noncomputable def under (G : SimpleGraph V) {B : Finset (Finset V)} (F : SimpleGraph B) :
    SimpleGraph V where
  Adj x y := G.Adj x y ∧ ∃ u v : B, x ∈ u.val ∧ y ∈ v.val ∧ F.Adj u v
  symm.symm x y := by
    rintro ⟨a,u,v,hx,hy,h⟩; exact ⟨a.symm,v,u,hy,hx,h.symm⟩
  loopless.irrefl _ h := h.1.ne rfl

omit [Fintype V] in
theorem under_le (G : SimpleGraph V) {B : Finset (Finset V)} (F : SimpleGraph B) : under G F ≤ G :=
  fun _ _ h => h.1

omit [Fintype V] in
theorem under_mono (G : SimpleGraph V) {B : Finset (Finset V)} {F F' : SimpleGraph B}
    (h : F ≤ F') : under G F ≤ under G F' := by
  rintro x y ⟨a,u,v,hx,hy,hadj⟩; exact ⟨a,u,v,hx,hy,h hadj⟩

end Erdos713.Quotient
