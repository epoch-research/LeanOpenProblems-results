import Submission.SplitApexOpenEmbedding

/-!
# Connected edgeless parents

Such a parent is a singleton. Its literal envelope has just that old vertex
and the ONE used apex, joined by an arm. There are no subdivision middles,
for any `n`. Its extremal number is zero at every order, including order zero.
-/
noncomputable section
set_option linter.style.openClassical false
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Erdos571.SplitApex.Open
open SimpleGraph Finset Filter Asymptotics
variable {V W : Type*} {B : SimpleGraph V} {G : SimpleGraph W}

/-- Embed the actual one-used-apex envelope into ANY physical host edge. -/
def singletonEnvelopeCopy [Subsingleton V] (σ : B.Coloring Bool) (n : ℕ)
    {x y : W} (hxy : G.Adj x y) : Copy (envelope σ n) G := by
  letI : IsEmpty (OEdge B σ) := ⟨fun e => e.property.1.ne (Subsingleton.elim _ _)⟩
  letI : Subsingleton (Used σ (Function.Embedding.refl V)) := ⟨by
    rintro ⟨b,⟨v,hv⟩⟩ ⟨c,⟨u,hu⟩⟩
    apply Subtype.ext
    have hvu : v = u := Subsingleton.elim _ _
    subst u
    exact hv.symm.trans hu⟩
  let f : ArmedVertex σ (Function.Embedding.refl V) n → W
    | .inl _ => x
    | .inr (.inl _) => y
    | .inr (.inr (e,_)) => isEmptyElim e
  refine {
    toHom := {
      toFun := f
      map_rel' := ?_ }
    injective' := ?_ }
  · intro a b hab
    obtain ⟨i,hi⟩ := (armed_adj_iff σ (Function.Embedding.refl V) n a b).mp hab
    have hmap : (armedEdge σ (Function.Embedding.refl V) n i).map f ∈ G.edgeSet := by
      cases i with
      | inl e => exact isEmptyElim e.1
      | inr v => exact hxy
    change s(f a,f b) ∈ G.edgeSet
    simpa only [hi,Sym2.map_mk] using hmap
  · rintro (a | (v | ⟨e,k⟩)) (b | (u | ⟨e',k'⟩)) h
    all_goals dsimp only [f] at h
    · exact congrArg Sum.inl (Subsingleton.elim _ _)
    · exact (hxy.ne h).elim
    · exact isEmptyElim e'
    · exact (hxy.ne h.symm).elim
    · exact congrArg (fun v => Sum.inr (Sum.inl v)) (Subsingleton.elim _ _)
    · exact isEmptyElim e'
    · exact isEmptyElim e
    · exact isEmptyElim e
    · exact isEmptyElim e

/-- Literal singleton envelopes forbid every host edge. -/
theorem singleton_extremal_zero [Subsingleton V] (σ : B.Coloring Bool) (n N : ℕ) :
    extremalNumber N (envelope σ n) = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [←Fintype.card_fin N,extremalNumber_le_iff]
  intro G _ hf
  have hbot : G = ⊥ := eq_bot_iff_forall_not_adj.mpr (fun x y hxy =>
    hf ⟨singletonEnvelopeCopy σ n hxy⟩)
  simp [hbot]

/-- No bad-path-library input is required for this exceptional parent. -/
theorem singleton_upper [Subsingleton V] (σ : B.Coloring Bool) (n : ℕ) (β : ℚ) :
    Upper (envelope σ n) β := by
  unfold Upper
  apply isBigO_iff.mpr
  refine ⟨1,Eventually.of_forall (fun N => ?_)⟩
  rw [singleton_extremal_zero σ n N]
  simp

/-- Connectedness, not a hidden assumption that the parent has an edge. -/
theorem connected_edgeless_subsingleton (hB : B.Connected)
    (hno : ¬ ∃ x y, B.Adj x y) : Subsingleton V := by
  have hbot : B = ⊥ := eq_bot_iff_forall_not_adj.mpr (by
    intro x y hxy
    exact hno ⟨x,y,hxy⟩)
  rw [hbot] at hB
  exact (connected_bot_iff.mp hB).1

end Erdos571.SplitApex.Open
