import FormalConjecturesUtil

/-! # Rooted partial copies on finite vertex sets -/

open SimpleGraph
namespace Erdos548
namespace Rooted
variable {V W : Type*} (T : SimpleGraph V) (G : SimpleGraph W)

/-- A copy of the induced target on `U`, rooted at `r ↦ u`, whose non-root
vertices lie in the reservoir `S`. The function off `U` is immaterial. -/
def Realizes (U : Finset V) (r : V) (u : W) (S : Finset W) : Prop :=
  ∃ f : V → W, f r = u ∧
    (∀ i ∈ U, ∀ j ∈ U, f i = f j → i = j) ∧
    (∀ i ∈ U, ∀ j ∈ U, T.Adj i j → G.Adj (f i) (f j)) ∧
    (∀ i ∈ U, i ≠ r → f i ∈ S)

variable {T G} {U A B : Finset V} {r b : V} {u v : W} {S S' SA SB : Finset W}

theorem Realizes.mono (h : Realizes T G U r u S) (hs : S ⊆ S') : Realizes T G U r u S' := by
  obtain ⟨f, hf, hi, he, hm⟩ := h
  exact ⟨f, hf, hi, he, fun i h₁ h₂ ↦ hs (hm i h₁ h₂)⟩

theorem Realizes.single (T : SimpleGraph V) (G : SimpleGraph W) (r : V) (u : W) (S : Finset W) :
    Realizes T G {r} r u S := by
  refine ⟨fun _ ↦ u, rfl, ?_, ?_, ?_⟩ <;> simp

theorem Realizes.of_univ [Fintype V] (h : Realizes T G Finset.univ r u S) : T.IsContained G := by
  obtain ⟨f, -, hi, he, -⟩ := h
  exact ⟨⟨⟨f, fun {i j} ↦ he i (Finset.mem_univ i) j (Finset.mem_univ j)⟩,
      fun {i j} ↦ hi i (Finset.mem_univ i) j (Finset.mem_univ j)⟩⟩

/-- Add a new root with at most one neighbor `b` in the old domain. -/
theorem Realizes.addRoot [DecidableEq V] [DecidableEq W]
    (hr : r ∉ B) (hb : b ∈ B) (hn : ∀ i ∈ B, T.Adj r i → i = b)
    (huv : G.Adj u v) (hus : u ∉ S) (h : Realizes T G B b v S) :
    Realizes T G (insert r B) r u (insert v S) := by
  obtain ⟨f, hfv, hfi, hfe, hfm⟩ := h
  let g (i : V) := if i = r then u else f i
  have gr : g r = u := by simp [g]
  have gold {i : V} (hi : i ∈ B) : g i = f i := by
    have hir : i ≠ r := by rintro rfl; exact hr hi
    simp [g, hir]
  have fold_ne {i : V} (hi : i ∈ B) : f i ≠ u := by
    by_cases hib : i = b
    · simpa [hib, hfv] using huv.ne.symm
    · exact fun hh ↦ hus (hh ▸ hfm i hi hib)
  refine ⟨g, gr, ?_, ?_, ?_⟩
  · intro i hi j hj h
    by_cases eir : i = r
    · subst i
      by_contra! hne
      have hjB := (Finset.mem_insert.mp hj).resolve_left (Ne.symm hne)
      exact fold_ne hjB (by simpa [gold hjB, gr] using h.symm)
    · have hiB := (Finset.mem_insert.mp hi).resolve_left eir
      by_cases ejr : j = r
      · subst j
        exact False.elim (fold_ne hiB (by simpa [gold hiB, gr] using h))
      · have hjB := (Finset.mem_insert.mp hj).resolve_left ejr
        exact hfi i hiB j hjB (by simpa [gold hiB, gold hjB] using h)
  · intro i hi j hj h
    by_cases eir : i = r
    · subst i
      have hjB := (Finset.mem_insert.mp hj).resolve_left h.ne.symm
      have hjb := hn j hjB h
      subst j
      rw [gr, gold hb, hfv]
      exact huv
    · have hiB := (Finset.mem_insert.mp hi).resolve_left eir
      by_cases ejr : j = r
      · subst j
        have hib := hn i hiB h.symm
        subst i
        rw [gold hb, hfv, gr]
        exact huv.symm
      · have hjB := (Finset.mem_insert.mp hj).resolve_left ejr
        simpa [gold hiB, gold hjB] using hfe i hiB j hjB h
  · intro i hi hir
    have hiB := (Finset.mem_insert.mp hi).resolve_left hir
    by_cases hib : i = b
    · subst i
      rw [gold hb, hfv]
      exact Finset.mem_insert_self ..
    · exact Finset.mem_insert_of_mem ((gold hiB).symm ▸ hfm i hiB hib)

/-- Glue two copies at their common root when no target edge crosses the
open branches and their image reservoirs are disjoint. -/
theorem Realizes.glue [DecidableEq V] [DecidableEq W]
    (hrA : r ∈ A) (hrB : r ∈ B) (hAB : ∀ i ∈ A, i ∈ B → i = r)
    (hedge : ∀ i ∈ A ∪ B, ∀ j ∈ A ∪ B, T.Adj i j → (i ∈ A ∧ j ∈ A) ∨ (i ∈ B ∧ j ∈ B))
    (hs : Disjoint SA SB) (hA : Realizes T G A r u SA) (hB : Realizes T G B r u SB) :
    Realizes T G (A ∪ B) r u (SA ∪ SB) := by
  obtain ⟨fA, hfAr, hiA, heA, hmA⟩ := hA
  obtain ⟨fB, hfBr, hiB, heB, hmB⟩ := hB
  let f (i : V) := if i ∈ A then fA i else fB i
  have hfa (i : V) (hi : i ∈ A) : f i = fA i := by simp [f, hi]
  have hfb (i : V) (hi : i ∈ B) : f i = fB i := by
    by_cases hi' : i ∈ A
    · have e := hAB i hi' hi
      simp [f, e, hfAr, hfBr, hrA]
    · simp [f, hi']
  have injAB (i j : V) (hi : i ∈ A) (hj : j ∈ B) (he : fA i = fB j) : i = j := by
    by_cases eir : i = r
    · subst i
      exact (hiB j hj r hrB (by simpa [hfAr, hfBr] using he.symm)).symm
    by_cases ejr : j = r
    · subst j
      exact hiA i hi r hrA (by simpa [hfAr,hfBr] using he)
    · exact False.elim (Finset.disjoint_left.mp hs (hmA i hi eir) (he.symm ▸ hmB j hj ejr))
  refine ⟨f, (hfa r hrA).trans hfAr, ?_, ?_, ?_⟩
  · intro i hi j hj he
    rcases Finset.mem_union.mp hi with hi|hi <;> rcases Finset.mem_union.mp hj with hj|hj
    · exact hiA i hi j hj (by simpa [hfa i hi,hfa j hj] using he)
    · exact injAB i j hi hj (by simpa [hfa i hi,hfb j hj] using he)
    · exact (injAB j i hj hi (by simpa [hfa j hj,hfb i hi] using he.symm)).symm
    · exact hiB i hi j hj (by simpa [hfb i hi,hfb j hj] using he)
  · intro i hi j hj he
    rcases hedge i hi j hj he with ⟨hi, hj⟩|⟨hi,hj⟩
    · simpa [hfa i hi,hfa j hj] using heA i hi j hj he
    · simpa [hfb i hi,hfb j hj] using heB i hi j hj he
  · intro i hi hir
    rcases Finset.mem_union.mp hi with hi|hi
    · exact Finset.mem_union_left _ ((hfa i hi).symm ▸ hmA i hi hir)
    · exact Finset.mem_union_right _ ((hfb i hi).symm ▸ hmB i hi hir)

/-- Merge interface directly in terms of a singly overlapping pair and the
absence of edges between the open branches. -/
theorem Realizes.merge [DecidableEq V] [DecidableEq W]
    (hrA : r ∈ A) (hrB : r ∈ B) (hAB : A ∩ B = {r})
    (hcross : ∀ i ∈ A, ∀ j ∈ B, T.Adj i j → i = r ∨ j = r)
    (hs : Disjoint SA SB) (hA : Realizes T G A r u SA) (hB : Realizes T G B r u SB) :
    Realizes T G (A ∪ B) r u (SA ∪ SB) := by
  apply Realizes.glue hrA hrB ?_ ?_ hs hA hB
  · intro i hi hj
    simpa [hAB] using (Finset.mem_inter.mpr ⟨hi,hj⟩ : i ∈ A ∩ B)
  · intro i hi j hj he
    rcases Finset.mem_union.mp hi with hi|hi <;> rcases Finset.mem_union.mp hj with hj|hj
    · exact Or.inl ⟨hi,hj⟩
    · rcases hcross i hi j hj he with rfl|rfl
      · exact Or.inr ⟨hrB,hj⟩
      · exact Or.inl ⟨hi,hrA⟩
    · rcases hcross j hj i hi he.symm with rfl|rfl
      · exact Or.inr ⟨hi,hrB⟩
      · exact Or.inl ⟨hrA,hj⟩
    · exact Or.inr ⟨hi,hj⟩

end Rooted
end Erdos548
