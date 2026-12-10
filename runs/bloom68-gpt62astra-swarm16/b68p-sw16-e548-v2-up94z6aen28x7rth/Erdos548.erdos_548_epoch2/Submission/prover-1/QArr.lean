import Submission.QueueDefs

/-! Finiteness of arrangements, and separation of the reserves from the embedded tree. -/

noncomputable section
open scoped BigOperators

namespace Queue548
open SimpleGraph

universe u v
variable {A : Type u} {V : Type v} [Fintype A] [Fintype V]
variable {T : SimpleGraph A} {G : SimpleGraph V}

namespace Arr
variable (s : Arr T G)

/-- A vertex of the embedded tree cannot be in the first reserve. -/
theorem not_mem_U (p : A) : s.f p ∉ s.U := by
  have h0 : ({s.f p} : Multiset V) ≤ ∑ x : A, ({s.f x} : Multiset V) :=
    Finset.single_le_sum_of_canonicallyOrdered (f := fun x ↦ ({s.f x} : Multiset V)) (Finset.mem_univ p)
  have h1 : ({s.f p} : Multiset V) + (s.U : Multiset V) ≤ Finset.univ.val := by
    rw [← s.inv, inventory]
    exact (add_le_add (h0.trans le_self_add) (le_refl _)).trans le_self_add
  have hd := Multiset.disjoint_of_nodup_add (Multiset.nodup_of_le h1 Finset.univ.nodup)
  exact fun h => Multiset.disjoint_left.mp hd (Multiset.mem_singleton_self _) (Multiset.mem_coe.mpr h)

theorem not_mem_f {z : V} (hz : z ∈ s.U) : z ∉ Set.range s.f := by
  rintro ⟨x, rfl⟩
  exact s.not_mem_U x hz

/-- A vertex of the embedded tree cannot be in the second reserve. -/
theorem not_mem_Z (p : A) : s.f p ∉ s.Z := by
  have h0 : ({s.f p} : Multiset V) ≤ ∑ x : A, ({s.f x} : Multiset V) :=
    Finset.single_le_sum_of_canonicallyOrdered (f := fun x ↦ ({s.f x} : Multiset V)) (Finset.mem_univ p)
  have h1 : ({s.f p} : Multiset V) + (s.Z : Multiset V) ≤ Finset.univ.val := by
    rw [← s.inv, inventory]
    exact add_le_add ((h0.trans le_self_add).trans le_self_add) (le_refl _)
  have hd := Multiset.disjoint_of_nodup_add (Multiset.nodup_of_le h1 Finset.univ.nodup)
  exact fun h => Multiset.disjoint_left.mp hd (Multiset.mem_singleton_self _) (Multiset.mem_coe.mpr h)

theorem U_nodup : s.U.Nodup := by
  apply Multiset.coe_nodup.mp
  apply Multiset.nodup_of_le _ Finset.univ.nodup
  rw [← s.inv, inventory]
  exact le_add_self.trans le_self_add

theorem Z_nodup : s.Z.Nodup := by
  apply Multiset.coe_nodup.mp
  apply Multiset.nodup_of_le _ Finset.univ.nodup
  rw [← s.inv, inventory]
  exact le_add_self

theorem skip_nodup (p : A) (i : Fin (slots T p)) : (s.skip p i).Nodup := by
  have h1 : (↑(s.skip p i) : Multiset V) ≤ ∑ j, (s.skip p j : Multiset V) :=
    Finset.single_le_sum_of_canonicallyOrdered (f := fun j ↦ (s.skip p j : Multiset V)) (Finset.mem_univ i)
  have h2 : (∑ j, (s.skip p j : Multiset V)) ≤ ∑ x, ∑ j, (s.skip x j : Multiset V) :=
    Finset.single_le_sum_of_canonicallyOrdered (f := fun x ↦ ∑ j, (s.skip x j : Multiset V)) (Finset.mem_univ p)
  apply Multiset.coe_nodup.mp
  apply Multiset.nodup_of_le _ Finset.univ.nodup
  rw [← s.inv, inventory]
  exact (((h1.trans h2).trans le_add_self).trans le_self_add).trans le_self_add

/-- All lists are words of length bounded by the ambient number of vertices. -/
private abbrev BWord (H : Type*) [Fintype H] := {l : List H // l.length ≤ Nat.card H}

private instance {H : Type*} [Fintype H] : Finite (BWord H) :=
  (List.finite_length_le H (Nat.card H)).to_subtype

instance instFinite : Finite (Arr T G) := by
  let code (s : Arr T G) : (A → V) × ((p : A) → Fin (slots T p) → BWord V) × BWord V × BWord V :=
    (s.f, fun p i ↦ ⟨s.skip p i, (s.skip_nodup p i).length_le_natCard⟩,
      ⟨s.U, s.U_nodup.length_le_natCard⟩, ⟨s.Z, s.Z_nodup.length_le_natCard⟩)
  apply Finite.of_injective code
  intro a b h
  apply Arr.ext
  · exact DFunLike.coe_injective (congrArg Prod.fst h)
  · funext p i
    exact congrArg (fun t => ((t.2.1 p i : BWord V) : List V)) h
  · exact congrArg (fun t => ((t.2.2.1 : BWord V) : List V)) h
  · exact congrArg (fun t => ((t.2.2.2 : BWord V) : List V)) h

end Arr
end Queue548
