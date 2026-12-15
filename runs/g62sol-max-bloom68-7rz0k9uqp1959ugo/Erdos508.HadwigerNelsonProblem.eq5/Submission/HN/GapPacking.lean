import Mathlib.Topology.Connected.Clopen
import Mathlib.Tactic.ITauto

/-! Abstract topological step of `angular-packing.md`. No geometric or
ordinary-to-open transfer assumptions are axiomatized here. -/

namespace HNFourfoldVariation

open Set Function Topology

/-- The closed root traces and their open complement cannot obey the
adjacency and opposition constraints of an order-six rotation. -/
theorem no_closed_gap_packing {X : Type*} [TopologicalSpace X] [ConnectedSpace X]
    (r : X → X) (hr : Continuous r) (hr6 : ∀ x, (r^[6]) x = x)
    (A B : Set X) (hA : IsClosed A) (hB : IsClosed B)
    (adjA : ∀ x, ¬ (x ∈ A ∧ r x ∈ A))
    (adjB : ∀ x, ¬ (x ∈ B ∧ r x ∈ B))
    (opp : ∀ x, ¬ ((x ∈ A ∧ (r^[3]) x ∈ B) ∨ (x ∈ B ∧ (r^[3]) x ∈ A)))
    (adjS : ∀ x, ¬ (x ∈ (A ∪ B)ᶜ ∧ r x ∈ (A ∪ B)ᶜ)) : False := by
  classical
  let S : Set X := (A ∪ B)ᶜ
  have hS : IsOpen S := (hA.union hB).isOpen_compl
  have ms (x : X) : x ∈ S ↔ ¬ (x ∈ A ∨ x ∈ B) := Iff.rfl
  have root (x : X) (h : x ∉ S) : x ∈ A ∨ x ∈ B :=
    Classical.byContradiction fun h' => h ((ms x).2 h')
  have adj (C : Set X) (hc : ∀ x, ¬ (x ∈ C ∧ r x ∈ C)) (j : ℕ) (x : X) :
      ¬ ((r^[j]) x ∈ C ∧ (r^[j+1]) x ∈ C) := by
    rw [iterate_succ_apply']
    exact hc _
  have wrap (C : Set X) (hc : ∀ x, ¬ (x ∈ C ∧ r x ∈ C)) (x : X) :
      ¬ ((r^[5]) x ∈ C ∧ x ∈ C) := by
    simpa only [hr6] using adj C hc 5 x
  have opp' (j : ℕ) (x : X) :
      ¬ (((r^[j]) x ∈ A ∧ (r^[3+j]) x ∈ B) ∨
        ((r^[j]) x ∈ B ∧ (r^[3+j]) x ∈ A)) := by
    simpa only [iterate_add_apply] using opp ((r^[j]) x)
  let D : Set X := S ∩ (r^[3]) ⁻¹' S
  have hDopen : IsOpen D := hS.inter (hS.preimage (hr.iterate 3))
  let P : Set X := (r^[1]) ⁻¹' A ∩ (r^[2]) ⁻¹' B ∩ (r^[4]) ⁻¹' A ∩ (r^[5]) ⁻¹' B
  let Q : Set X := (r^[1]) ⁻¹' B ∩ (r^[2]) ⁻¹' A ∩ (r^[4]) ⁻¹' B ∩ (r^[5]) ⁻¹' A
  have repr : D = P ∪ Q := by
    ext x
    simp only [D, P, Q, mem_inter_iff, mem_union, mem_preimage]
    constructor
    · rintro ⟨hs0, hs3⟩
      have ns1 : ¬ ((r^[1]) x ∈ S) := fun h => adjS x ⟨hs0, h⟩
      have ns2 : ¬ ((r^[2]) x ∈ S) := fun h => adj S adjS 2 x ⟨h, hs3⟩
      have ns4 : ¬ ((r^[4]) x ∈ S) := fun h => adj S adjS 3 x ⟨hs3, h⟩
      have ns5 : ¬ ((r^[5]) x ∈ S) := fun h => wrap S adjS x ⟨h, hs0⟩
      have a12 := adj A adjA 1 x
      have b12 := adj B adjB 1 x
      have a45 := adj A adjA 4 x
      have b45 := adj B adjB 4 x
      have o14 := opp' 1 x
      rcases root _ ns1 with a1 | b1
      · have b2 := (root _ ns2).resolve_left fun a2 => a12 ⟨a1, a2⟩
        have a4 := (root _ ns4).resolve_right fun b4 => o14 (Or.inl ⟨a1, b4⟩)
        have b5 := (root _ ns5).resolve_left fun a5 => a45 ⟨a4, a5⟩
        exact Or.inl ⟨⟨⟨a1, b2⟩, a4⟩, b5⟩
      · have a2 := (root _ ns2).resolve_right fun b2 => b12 ⟨b1, b2⟩
        have b4 := (root _ ns4).resolve_left fun a4 => o14 (Or.inr ⟨b1, a4⟩)
        have a5 := (root _ ns5).resolve_right fun b5 => b45 ⟨b4, b5⟩
        exact Or.inr ⟨⟨⟨b1, a2⟩, b4⟩, a5⟩
    · intro h
      have m0 := ms x
      have m3 := ms ((r^[3]) x)
      have a01 := adjA x
      have b01 := adjB x
      have a50 := wrap A adjA x
      have b50 := wrap B adjB x
      have a23 := adj A adjA 2 x
      have b23 := adj B adjB 2 x
      have a34 := adj A adjA 3 x
      have b34 := adj B adjB 3 x
      itauto!
  have cP : IsClosed P :=
    (((hA.preimage (hr.iterate 1)).inter (hB.preimage (hr.iterate 2))).inter
      (hA.preimage (hr.iterate 4))).inter (hB.preimage (hr.iterate 5))
  have cQ : IsClosed Q :=
    (((hB.preimage (hr.iterate 1)).inter (hA.preimage (hr.iterate 2))).inter
      (hB.preimage (hr.iterate 4))).inter (hA.preimage (hr.iterate 5))
  have hDclosed : IsClosed D := by rw [repr]; exact cP.union cQ
  have hD0 : D = ∅ := by
    rcases isClopen_iff.mp ⟨hDclosed, hDopen⟩ with h | h
    · exact h
    · obtain ⟨x⟩ := (inferInstance : Nonempty X)
      have sub (y : X) : y ∈ D := by rw [h]; exact mem_univ _
      exact False.elim (adjS x ⟨(sub x).1, (sub (r x)).1⟩)
  have noOppS (j : ℕ) (x : X) : ¬ ((r^[j]) x ∈ S ∧ (r^[3+j]) x ∈ S) := by
    intro h
    rw [iterate_add_apply] at h
    change (r^[j]) x ∈ D at h
    simp only [hD0, mem_empty_iff_false] at h
  let Even : Set X := S ∪ (r^[2]) ⁻¹' S ∪ (r^[4]) ⁻¹' S
  let Odd : Set X := (r^[1]) ⁻¹' S ∪ (r^[3]) ⁻¹' S ∪ (r^[5]) ⁻¹' S
  have hEven : IsOpen Even := (hS.union (hS.preimage (hr.iterate 2))).union (hS.preimage (hr.iterate 4))
  have hOdd : IsOpen Odd :=
    ((hS.preimage (hr.iterate 1)).union (hS.preimage (hr.iterate 3))).union (hS.preimage (hr.iterate 5))
  have cover (x : X) : x ∈ Even ∨ x ∈ Odd := by
    simp only [Even, Odd, mem_union, mem_preimage]
    by_contra h
    have r0 := root x fun s0 => h (Or.inl (Or.inl (Or.inl s0)))
    have r1 := root ((r^[1]) x) fun s1 => h (Or.inr (Or.inl (Or.inl s1)))
    have r2 := root ((r^[2]) x) fun s2 => h (Or.inl (Or.inl (Or.inr s2)))
    have r3 := root ((r^[3]) x) fun s3 => h (Or.inr (Or.inl (Or.inr s3)))
    rcases r0 with a0 | b0
    · have b1 := r1.resolve_left fun a1 => adjA x ⟨a0, a1⟩
      have a2 := r2.resolve_right fun b2 => adj B adjB 1 x ⟨b1, b2⟩
      have b3 := r3.resolve_left fun a3 => adj A adjA 2 x ⟨a2, a3⟩
      exact opp x (Or.inl ⟨a0, b3⟩)
    · have a1 := r1.resolve_right fun b1 => adjB x ⟨b0, b1⟩
      have b2 := r2.resolve_left fun a2 => adj A adjA 1 x ⟨a1, a2⟩
      have a3 := r3.resolve_right fun b3 => adj B adjB 2 x ⟨b2, b3⟩
      exact opp x (Or.inr ⟨b0, a3⟩)
  have separated (x : X) : ¬ (x ∈ Even ∧ x ∈ Odd) := by
    simp only [Even, Odd, mem_union, mem_preimage]
    have s01 := adjS x
    have s12 := adj S adjS 1 x
    have s23 := adj S adjS 2 x
    have s34 := adj S adjS 3 x
    have s45 := adj S adjS 4 x
    have s50 := wrap S adjS x
    have s03 : ¬ (x ∈ S ∧ (r^[3]) x ∈ S) := noOppS 0 x
    have s14 := noOppS 1 x
    have s25 := noOppS 2 x
    itauto!
  have odd_compl : Odd = Evenᶜ := by
    ext x
    have hc := cover x
    have hd := separated x
    rw [mem_compl_iff]
    itauto!
  have csEven : IsClosed Even := by
    rw [← isOpen_compl_iff, ← odd_compl]
    exact hOdd
  have hSne : S.Nonempty := by
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    have hc := cover x
    simp only [Even, Odd, mem_union, mem_preimage] at hc
    rcases hc with ((h | h) | h) | ((h | h) | h) <;> exact ⟨_, h⟩
  obtain ⟨y, hy⟩ := hSne
  have ey : y ∈ Even := Or.inl (Or.inl hy)
  have ry : (r^[1]) ((r^[5]) y) = y := by rw [← iterate_add_apply]; exact hr6 y
  have oy : (r^[5]) y ∈ Odd := Or.inl (Or.inl (show (r^[1]) ((r^[5]) y) ∈ S from by rw [ry]; exact hy))
  rcases isClopen_iff.mp ⟨csEven, hEven⟩ with h | h
  · rw [h] at ey
    exact ey
  · have he : (r^[5]) y ∈ Even := h.symm ▸ mem_univ _
    exact separated _ ⟨he, oy⟩


end HNFourfoldVariation
