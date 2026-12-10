import Submission.Interfaces

/-! Finite disjoint allocations for the fan construction. -/

namespace E571.Fan
noncomputable section
open Finset Fintype
open scoped Classical

variable {S I J W : Type}

/-- Join two embeddings with disjoint images. -/
def join {A B : Type} (f : A ↪ W) (g : B ↪ W) (h : ∀ a b, f a ≠ g b) : A ⊕ B ↪ W where
  toFun := Sum.elim f g
  inj' := Sum.elim_injective.mpr ⟨f.injective, g.injective, h⟩

private theorem packFin [Fintype J] (T : ℕ) (m : ℕ) (Q : Fin m → (J → W) → Prop)
    (avail : ∀ i (s : Finset W), s.card ≤ T →
      ∃ p : J ↪ W, Q i p ∧ ∀ t, p t ∉ s)
    (s : Finset W) (budget : s.card + m * card J ≤ T) :
    ∃ p : Fin m × J ↪ W, (∀ i, Q i (fun t => p (i,t))) ∧ ∀ u, p u ∉ s := by
  classical
  induction m generalizing s with
  | zero =>
    exact ⟨⟨fun u => u.1.elim0, fun u => u.1.elim0⟩, fun i => i.elim0, fun u => u.1.elim0⟩
  | succ m ih =>
    obtain ⟨p,hp,hfree⟩ := avail 0 s (by omega)
    let s' := s ∪ univ.map p
    have hbudget : s'.card + m * card J ≤ T := by
      have h := card_union_le s (univ.map p)
      simp only [card_map, card_univ] at h
      dsimp only [s']; rw [Nat.succ_mul] at budget; omega
    obtain ⟨g,hg,havoid⟩ := ih (fun i => Q i.succ) (fun i => avail i.succ) s' hbudget
    let row : Fin (m+1) → J → W := Fin.cons (fun t => p t) (fun i t => g (i,t))
    have hne (i : Fin m) (t u : J) : g (i,t) ≠ p u := by
      intro he
      apply havoid (i,t)
      exact mem_union_right _ (he ▸ mem_map_of_mem p (mem_univ u))
    refine ⟨⟨fun z => row z.1 z.2, ?_⟩, ?_, ?_⟩
    · rintro ⟨a,x⟩ ⟨b,y⟩ he
      cases a using Fin.cases <;> cases b using Fin.cases <;>
        simp only [row, Fin.cons_zero, Fin.cons_succ] at he
      · exact Prod.ext rfl (p.injective he)
      · exact (hne _ _ _ he.symm).elim
      · exact (hne _ _ _ he).elim
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (g.injective he); rfl
    · intro i
      change Q i (row i)
      cases i using Fin.cases <;> simp only [row, Fin.cons_zero, Fin.cons_succ] <;>
        first | exact hp | apply hg
    · rintro ⟨i,t⟩
      cases i using Fin.cases with
      | zero => exact hfree t
      | succ i =>
        change row i.succ t ∉ s
        simp only [row, Fin.cons_succ]
        exact fun h => havoid (i,t) (mem_union_left _ h)

/-- Starting with occupied slots `S`, allocate one private block of slots `J` for each `i : I`.
The test `Q` can prescribe the whole block, not just its individual entries. -/
theorem pack [Fintype S] [Fintype I] [Fintype J] (f : S ↪ W) (T : ℕ)
    (budget : card S + card I * card J ≤ T) (Q : I → (J → W) → Prop)
    (avail : ∀ i (s : Finset W), s.card ≤ T →
      ∃ p : J ↪ W, Q i p ∧ ∀ t, p t ∉ s) :
    ∃ g : S ⊕ I × J ↪ W, (∀ x, g (.inl x) = f x) ∧
      ∀ i, Q i (fun t => g (.inr (i,t))) := by
  classical
  let e := Fintype.equivFin I
  obtain ⟨p,hp,havoid⟩ := packFin T (card I) (fun i => Q (e.symm i))
    (fun i => avail (e.symm i)) (univ.map f) (by simpa using budget)
  let q := (e.prodCongr (Equiv.refl J)).toEmbedding.trans p
  have hne (x : S) (z : I × J) : f x ≠ q z := by
    intro he
    apply havoid (e z.1, z.2)
    exact he ▸ mem_map_of_mem f (mem_univ x)
  refine ⟨join f q hne, fun _ => rfl, fun i => ?_⟩
  change Q i (fun t => p (e i,t))
  simpa only [Equiv.symm_apply_apply] using hp (e i)

/-- Single-vertex version, for layers of the skeleton. -/
theorem addLayer [Fintype S] [Fintype I] (f : S ↪ W) (T : ℕ)
    (budget : card S + card I ≤ T) (Q : I → W → Prop)
    (avail : ∀ i (s : Finset W), s.card ≤ T → ∃ y, Q i y ∧ y ∉ s) :
    ∃ g : S ⊕ I ↪ W, (∀ x, g (.inl x) = f x) ∧ ∀ i, Q i (g (.inr i)) := by
  obtain ⟨g,hg,hQ⟩ := pack (J := Unit) f T (by simpa using budget) (fun i u => Q i (u ())) (by
    intro i s hs
    obtain ⟨y,hy,hys⟩ := avail i s hs
    exact ⟨⟨fun _ => y, fun _ _ _ => Subsingleton.elim ..⟩, hy, fun _ => hys⟩)
  let lift : I ↪ I × Unit := ⟨fun i => (i,()), fun _ _ h => congrArg Prod.fst h⟩
  exact ⟨((Function.Embedding.refl S).sumMap lift |>.trans g), hg, hQ⟩

end
end E571.Fan
