import FormalConjecturesUtil

/-! Selecting the coordinate injection through color-equivalent active profiles. -/
namespace Erdos595.Static

theorem exists_rich.{u} (I L M D : Type u)
    (unif : ∀ f : L → (D → I → Prop), ∃ e : I ↪ L, ∀ i j, f (e i) = f (e j))
    (active : M → Prop) (code : M → D) (key : M → I ↪ L) :
    ∃ e : I ↪ L, ∀ m, active m → key m = e → ∀ i j,
      ∃ m', active m' ∧ code m' = code m ∧ key m' j = key m i := by
  let sig : L → D → I → Prop := fun x d p => ∃ z, active z ∧ code z = d ∧ key z p = x
  obtain ⟨e, he⟩ := unif sig
  refine ⟨e, ?_⟩
  intro m hm hkey i j
  have hj : sig (e j) (code m) j := ⟨m, hm, rfl, by rw [hkey]⟩
  have hi : sig (e i) (code m) j := by rwa [he i j]
  simpa only [hkey] using hi
end Erdos595.Static
