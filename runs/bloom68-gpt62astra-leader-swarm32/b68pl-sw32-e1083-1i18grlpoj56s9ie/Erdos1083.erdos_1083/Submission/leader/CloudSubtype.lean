import Submission.CloudInputs

/-! # Passing physical input inequalities to the finite type of retained tags

Frames and unramified shifts can be chosen using only a finite family of samples, even
when the physical label type of the ambient cloud is infinite. This reindexes all four
input predicates without changing their constants, fields or polynomial coordinates.
-/
namespace Erdos1083.CloudSubtype
open CloudCharge

variable {τ : Type*} {E B : Finset τ} {k K : Type} [Field k] [Field K] [Algebra k K]
variable {d s D m : ℕ} {a b : τ → Fin d → k} {u : τ → Fin d ⊕ Fin d → k}

private abbrev tags (U : Finset E) := U.map (Function.Embedding.subtype (· ∈ E))

private theorem tags_sub (U : Finset E) : tags U ⊆ E := fun _ hx => by
  obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hx
  exact v.2

private theorem lift_all (U : Finset E) {H : τ → Prop} (h : ∀ v ∈ U, H v.val) : ∀ z ∈ tags U, H z := by
  intro z hz
  obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hz
  exact h v hv

private theorem lift_pair (U : Finset E) {H : τ → τ → Prop} (h : ∀ v ∈ U, ∀ w ∈ U, H v.val w.val) :
    ∀ z ∈ tags U, ∀ z' ∈ tags U, H z z' :=
  lift_all U fun v hv => lift_all U (h v hv)

/-- The ambient labels can lie in a larger cloud `B`. -/
theorem point_reg (hE : E ⊆ B) (h : PointReg (K := K) B a b s m) :
    PointReg (K := K) (Finset.univ : Finset E) (a ∘ Subtype.val) (b ∘ Subtype.val) s m := by
  intro U _ A _ _ φ hk
  simpa only [tags, Finset.card_map] using h (tags U) ((tags_sub U).trans hE) A φ (lift_all U hk)

theorem point_clip (hE : E ⊆ B) (h : PointClip B a b D m) :
    PointClip (Finset.univ : Finset E) (a ∘ Subtype.val) (b ∘ Subtype.val) D m := by
  intro U _ he
  simpa only [tags, Finset.card_map] using h (tags U) ((tags_sub U).trans hE) (lift_pair U he)

theorem ray_reg (hE : E ⊆ B) (h : RayReg (K := K) B u s D m) :
    RayReg (K := K) (Finset.univ : Finset E) (u ∘ Subtype.val) s D m := by
  intro U _ A _ _ φ hk
  simpa only [tags, Finset.card_map] using h (tags U) ((tags_sub U).trans hE) A φ (lift_all U hk)

theorem ray_clip (hE : E ⊆ B) (h : RayClip B u D m) :
    RayClip (Finset.univ : Finset E) (u ∘ Subtype.val) D m := by
  intro U _ he
  simpa only [tags, Finset.card_map] using h (tags U) ((tags_sub U).trans hE) (lift_pair U he)

end Erdos1083.CloudSubtype
