import FormalConjecturesUtil
/-! Function graph construction, orientation and size. -/
open SimpleGraph Finset Fintype
namespace Erdos571
variable {X Z W : Type*}
def funcGraph (f : X → Z → W) : SimpleGraph (X ⊕ (Z × W)) where
  Adj
  | .inl x, .inr (z,w) | .inr (z,w), .inl x => f x z = w
  | _, _ => False
  symm.symm u v := by cases u <;> cases v <;> simp
@[simp] theorem funcGraph_adj_lr (f : X → Z → W) (x : X) (p : Z × W) :
    (funcGraph f).Adj (.inl x) (.inr p) ↔ f x p.1 = p.2 := .rfl
@[simp] theorem funcGraph_adj_rl (f : X → Z → W) (p : Z × W) (x : X) :
    (funcGraph f).Adj (.inr p) (.inl x) ↔ f x p.1 = p.2 := .rfl
@[simp] theorem funcGraph_not_adj_ll (f : X → Z → W) (x y : X) :
    ¬ (funcGraph f).Adj (.inl x) (.inl y) := not_false
@[simp] theorem funcGraph_not_adj_rr (f : X → Z → W) (p q : Z × W) :
    ¬ (funcGraph f).Adj (.inr p) (.inr q) := not_false
instance funcGraph_decidableRel (f : X → Z → W) [DecidableEq W] :
    DecidableRel (funcGraph f).Adj
  | .inl x, .inr (z,w) | .inr (z,w), .inl x => inferInstanceAs (Decidable (f x z = w))
  | .inl _, .inl _ | .inr _, .inr _ => isFalse not_false
noncomputable def funcGraphEdgeEquiv (f : X → Z → W) : X × Z ≃ (funcGraph f).edgeSet :=
  Equiv.ofBijective (fun p => ⟨s(Sum.inl p.1, Sum.inr (p.2, f p.1 p.2)), by simp⟩) (by
    constructor
    · rintro ⟨x,z⟩ ⟨x',z'⟩ h
      have h' : x = x' ∧ z = z' ∧ f x z = f x' z' := by simpa using congrArg Subtype.val h
      exact Prod.ext h'.1 h'.2.1
    · rintro ⟨e,he⟩
      induction e with | _ u v
      change (funcGraph f).Adj u v at he
      rcases u with x | ⟨z,w⟩ <;> rcases v with y | ⟨t,g⟩
      · exact he.elim
      · refine ⟨(x,t), Subtype.ext ?_⟩
        simp [show f x t = g from he]
      · refine ⟨(y,z), Subtype.ext ?_⟩
        simp [show f y z = w from he]
      · exact he.elim)
@[simp] theorem funcGraphEdgeEquiv_apply_val (f : X → Z → W) (p : X × Z) :
    (funcGraphEdgeEquiv f p).val = s(.inl p.1, .inr (p.2, f p.1 p.2)) := rfl
theorem funcGraph_edge_eq (f : X → Z → W) (e : (funcGraph f).edgeSet) :
    let p := (funcGraphEdgeEquiv f).symm e
    e.val = s(Sum.inl p.1, Sum.inr (p.2, f p.1 p.2)) := by
  exact congrArg Subtype.val ((funcGraphEdgeEquiv f).apply_symm_apply e).symm
theorem funcGraph_copy_endpoints {T : Type*} {H : SimpleGraph T} {f : X → Z → W}
    (h : H.Copy (funcGraph f)) (e : H.edgeSet) :
    let p := (funcGraphEdgeEquiv f).symm (h.mapEdgeSet e)
    (∃ u ∈ e.val, h u = Sum.inl p.1) ∧ (∃ v ∈ e.val, h v = Sum.inr (p.2, f p.1 p.2)) := by
  dsimp only
  constructor <;> apply Sym2.mem_map.mp
  all_goals change _ ∈ (h.mapEdgeSet e).val
  all_goals rw [funcGraph_edge_eq f (h.mapEdgeSet e)]
  · exact Sym2.mem_mk_left ..
  · exact Sym2.mem_mk_right ..
theorem funcGraph_edgeFinset_card (f : X → Z → W) [Fintype X] [Fintype Z] [Fintype W]
    [DecidableEq W] : (funcGraph f).edgeFinset.card = Fintype.card X * Fintype.card Z := by
  rw [SimpleGraph.edgeFinset_card, ← Fintype.card_congr (funcGraphEdgeEquiv f), Fintype.card_prod]
theorem funcGraph_free_le_extremalNumber {T : Type*} (H : SimpleGraph T)
    [Fintype X] [Fintype Z] [Fintype W] {f : X → Z → W} (h : H.Free (funcGraph f)) :
    Fintype.card X * Fintype.card Z ≤ extremalNumber (Fintype.card X + Fintype.card Z * Fintype.card W) H := by
  classical
  convert (card_edgeFinset_le_extremalNumber h) using 1 <;> simp [funcGraph_edgeFinset_card]
theorem polyHost_free_le_extremalNumber {K T : Type*} [Fintype K] (H : SimpleGraph T)
    {a b : ℕ} (hab : a ≤ b) {f : (Fin b → K) → (Fin (b-a) → K) → (Fin a → K)}
    (h : H.Free (funcGraph f)) :
    Fintype.card K ^ (2*b-a) ≤ extremalNumber (2 * Fintype.card K ^ b) H := by
  have h₁ : b + (b-a) = 2*b-a := by omega
  have h₂ : (b-a)+a=b := by omega
  simpa [Fintype.card_fun, ← pow_add, h₁, h₂, two_mul] using funcGraph_free_le_extremalNumber H h
end Erdos571
