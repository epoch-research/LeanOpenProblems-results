import FormalConjecturesUtil

/-! Rooted copies with non-root image in a prescribed set. -/

open SimpleGraph Finset
namespace Erdos548.Root13
variable {V W : Type*} (T : SimpleGraph V) (G : SimpleGraph W)

def Fits (A : Finset V) (r : V) (u : W) (S : Finset W) : Prop :=
  ∃ f : V → W, f r = u ∧
    (∀ i ∈ A, ∀ j ∈ A, f i = f j → i = j) ∧
    (∀ i ∈ A, ∀ j ∈ A, T.Adj i j → G.Adj (f i) (f j)) ∧
    (∀ i ∈ A, i ≠ r → f i ∈ S)

variable {T G} {A B : Finset V} {r b : V} {u v : W} {S S' SA SB : Finset W}

theorem Fits.mono (h : Fits T G A r u S) (hs : S ⊆ S') : Fits T G A r u S' := by
  obtain ⟨f, hf, hi, he, hm⟩ := h
  exact ⟨f, hf, hi, he, fun i h₁ h₂ ↦ hs (hm i h₁ h₂)⟩

theorem single : Fits T G {r} r u S := by
  refine ⟨fun _ ↦ u, rfl, ?_, ?_, ?_⟩ <;> simp

theorem Fits.contained [Fintype V] (h : Fits T G univ r u S) : T.IsContained G := by
  obtain ⟨f, -, hi, he, -⟩ := h
  exact ⟨⟨⟨f, fun {i j} ↦ he i (mem_univ i) j (mem_univ j)⟩,
      fun {i j} ↦ hi i (mem_univ i) j (mem_univ j)⟩⟩

theorem addRoot [DecidableEq V] [DecidableEq W]
    (hr : r ∉ B) (hb : b ∈ B) (hn : ∀ i ∈ B, T.Adj r i → i = b)
    (huv : G.Adj u v) (hus : u ∉ S) (h : Fits T G B b v S) :
    Fits T G (insert r B) r u (insert v S) := by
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
      rw [gr, gold hjB, hn j hjB h, hfv]
      exact huv
    · have hiB := (Finset.mem_insert.mp hi).resolve_left eir
      by_cases ejr : j = r
      · subst j
        rw [gold hiB, gr, hn i hiB h.symm, hfv]
        exact huv.symm
      · have hjB := (Finset.mem_insert.mp hj).resolve_left ejr
        simpa [gold hiB, gold hjB] using hfe i hiB j hjB h
  · intro i hi hir
    have hiB := (mem_insert.mp hi).resolve_left hir
    by_cases hib : i = b
    · subst i; rw [gold hb, hfv]; exact mem_insert_self ..
    · exact mem_insert_of_mem ((gold hiB).symm ▸ hfm i hiB hib)

theorem merge [DecidableEq V] [DecidableEq W]
    (hrA : r ∈ A) (hrB : r ∈ B) (hcap : A ∩ B = {r})
    (hcross : ∀ i ∈ A, ∀ j ∈ B, T.Adj i j → i = r ∨ j = r)
    (hs : Disjoint SA SB) (hA : Fits T G A r u SA) (hB : Fits T G B r u SB) :
    Fits T G (A ∪ B) r u (SA ∪ SB) := by
  have hAB (i : V) (hi : i∈A) (hj : i∈B) : i=r := by
    simpa [hcap] using (mem_inter.mpr ⟨hi,hj⟩ : i∈A∩B)
  obtain ⟨fA,hfAr,hiA,heA,hmA⟩ := hA
  obtain ⟨fB,hfBr,hiB,heB,hmB⟩ := hB
  let f (i : V) := if i∈A then fA i else fB i
  have hfa (i) (hi : i∈A) : f i = fA i := by simp [f,hi]
  have hfb (i) (hi : i∈B) : f i = fB i := by
    by_cases hi' : i∈A
    · simp [f,hAB i hi' hi,hfAr,hfBr,hrA]
    · simp [f,hi']
  have ij (i j : V) (hi : i∈A) (hj : j∈B) (he : fA i = fB j) : i=j := by
    by_cases h : i=r
    · subst i; exact (hiB j hj r hrB (by simpa [hfAr,hfBr] using he.symm)).symm
    by_cases h' : j=r
    · subst j; exact hiA i hi r hrA (by simpa [hfAr,hfBr] using he)
    exact False.elim (disjoint_left.mp hs (hmA i hi h) (he.symm ▸ hmB j hj h'))
  refine ⟨f,(hfa r hrA).trans hfAr,?_,?_,?_⟩
  · intro i hi j hj he
    rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
    · exact hiA i hi j hj (by simpa [hfa i hi,hfa j hj] using he)
    · exact ij i j hi hj (by simpa [hfa i hi,hfb j hj] using he)
    · exact (ij j i hj hi (by simpa [hfa j hj,hfb i hi] using he.symm)).symm
    · exact hiB i hi j hj (by simpa [hfb i hi,hfb j hj] using he)
  · intro i hi j hj he
    have hedge : (i∈A ∧ j∈A) ∨ (i∈B ∧ j∈B) := by
      rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
      · exact Or.inl ⟨hi,hj⟩
      · rcases hcross i hi j hj he with rfl|rfl
        · exact Or.inr ⟨hrB,hj⟩
        · exact Or.inl ⟨hi,hrA⟩
      · rcases hcross j hj i hi he.symm with rfl|rfl
        · exact Or.inr ⟨hi,hrB⟩
        · exact Or.inl ⟨hrA,hj⟩
      · exact Or.inr ⟨hi,hj⟩
    rcases hedge with ⟨hi,hj⟩|⟨hi,hj⟩
    · simpa [hfa i hi,hfa j hj] using heA i hi j hj he
    · simpa [hfb i hi,hfb j hj] using heB i hi j hj he
  · intro i hi hir
    rcases mem_union.mp hi with hi|hi
    · exact mem_union_left _ ((hfa i hi).symm ▸ hmA i hi hir)
    · exact mem_union_right _ ((hfb i hi).symm ▸ hmB i hi hir)

end Erdos548.Root13
