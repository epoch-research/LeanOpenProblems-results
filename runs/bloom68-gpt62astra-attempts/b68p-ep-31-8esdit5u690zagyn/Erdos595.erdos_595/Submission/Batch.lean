import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.SetTheory.Cardinal.Arithmetic

namespace Mask595

open Cardinal Set

/-- Choose fresh, mutually nonadjacent witnesses whose neighbors in `old` are allowed. -/
theorem choose_batch {V K : Type} (m : Cardinal.{0}) (hm : Cardinal.aleph0 ≤ m)
    (hk : Cardinal.mk K ≤ m) (G : SimpleGraph V) (old : Set V) (hold : Cardinal.mk old ≤ m)
    (allow : K → Set V) (hallow : ∀ k, allow k ⊆ old) (R : K → V → Prop)
    (live : ∀ k (S : Set V), Cardinal.mk S ≤ m → ∃ y : V,
      y ∉ S ∧ R k y ∧ ∀ v ∈ S, G.Adj y v → v ∈ allow k) :
    ∃ f : K → V, Function.Injective f ∧
      (∀ k, f k ∉ old ∧ R k (f k) ∧ ∀ v ∈ old, G.Adj (f k) v → v ∈ allow k) ∧
      (∀ k l, ¬G.Adj (f k) (f l)) := by
  classical
  obtain ⟨_, hwo⟩ := exists_wellFoundedLT K
  have available (k : K) (g : Iio k → V) := live k (old ∪ range g)
    ((mk_union_le _ _).trans (add_le_of_le hm hold
      (mk_range_le.trans ((mk_set_le (Iio k)).trans hk))))
  let step (k : K) (prev : ∀ j : K, j < k → V) : V :=
    (available k (fun j ↦ prev j.val j.property)).choose
  let f : K → V := hwo.wf.fix step
  let seen (k : K) : Set V := old ∪ range (fun j : Iio k ↦ f j.val)
  have spec (k : K) : f k ∉ seen k ∧ R k (f k) ∧
      ∀ v ∈ seen k, G.Adj (f k) v → v ∈ allow k := by
    have eqn : f k = step k (fun j _ ↦ f j) := hwo.wf.fix_eq step k
    rw [eqn]
    exact (available k (fun j ↦ f j.val)).choose_spec
  have fresh (k : K) : f k ∉ old := fun h ↦ (spec k).1 (Or.inl h)
  -- An earlier witness has been seen, but lies outside every allowed set.
  have earlier {j k : K} (h : j < k) : f j ≠ f k ∧ ¬G.Adj (f k) (f j) := by
    have hj : f j ∈ seen k := Or.inr ⟨⟨j, h⟩, rfl⟩
    exact ⟨fun e ↦ (spec k).1 (e ▸ hj), fun a ↦ fresh j (hallow k ((spec k).2.2 _ hj a))⟩
  refine ⟨f, ?_, ?_, ?_⟩
  · intro k l he
    rcases lt_trichotomy k l with h | h | h
    · exact ((earlier h).1 he).elim
    · exact h
    · exact ((earlier h).1 he.symm).elim
  · intro k
    exact ⟨fresh k, (spec k).2.1, fun v hv ↦ (spec k).2.2 v (Or.inl hv)⟩
  · intro k l
    rcases lt_trichotomy k l with h | rfl | h
    · exact fun a ↦ (earlier h).2 a.symm
    · exact G.irrefl
    · exact (earlier h).2

end Mask595
