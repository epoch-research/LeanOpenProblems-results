import Submission.Core

/-! # Bounded branching over exceptional edges -/

open SimpleGraph
namespace E74

/-- A bound on the number of vertices in a branching certificate of depth `r`,
constructed by branching at each step over all pairs in a set of at most `D` vertices. -/
def branchBound (D : ℕ) : ℕ → ℕ
  | 0 => D
  | r + 1 => D + (D*D)*branchBound D r

variable {V : Type*} {G : SimpleGraph V} {S : Finset V} {k D : ℕ}

private theorem branchWitness_aux [DecidableEq V]
    (hsmall : ∀ F : Finset (Sym2 V), F.card ≤ k →
      ∃ W : Finset V, W ⊆ S ∧ W.card ≤ D ∧ ¬ Hit G W F)
    (r : ℕ) (F : Finset (Sym2 V)) (hsz : F.card + r ≤ k) :
    ∃ U : Finset V, U ⊆ S ∧ U.card ≤ branchBound D r ∧
      ∀ Z : Finset (Sym2 V), Z.card ≤ r → ¬ Hit G U (F ∪ Z) := by
  classical
  induction r generalizing F with
  | zero =>
    obtain ⟨W, hW, hcard, hbad⟩ := hsmall F (by omega)
    refine ⟨W, hW, hcard, ?_⟩
    intro Z hz
    have he : Z = ∅ := Finset.card_eq_zero.mp (by omega)
    simpa [he] using hbad
  | succ r ih =>
    obtain ⟨W, hW, hcard, hbad⟩ := hsmall F (by omega)
    let C : Finset (Sym2 V) := (W ×ˢ W).image (fun (p : V × V) ↦ s(p.1,p.2))
    have hc : C.card ≤ D*D := Finset.card_image_le.trans <| (Finset.card_product W W).le.trans
      (Nat.mul_le_mul hcard hcard)
    have hc_mem {x y : V} (hx : x ∈ W) (hy : y ∈ W) : s(x,y) ∈ C :=
      Finset.mem_image.mpr ⟨(x,y), Finset.mem_product.mpr ⟨hx,hy⟩, rfl⟩
    have recurse (e : Sym2 V) := ih (insert e F) (by
      have := Finset.card_insert_le e F
      omega)
    choose Us hUs hNum hHard using recurse
    refine ⟨W ∪ C.biUnion Us, Finset.union_subset hW ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨e, _, he⟩ := Finset.mem_biUnion.mp hx
      exact hUs e he
    · calc
        _ ≤ W.card + (C.biUnion Us).card := Finset.card_union_le ..
        _ ≤ D + ∑ _e ∈ C, branchBound D r :=
          Nat.add_le_add hcard ((Finset.card_biUnion_le).trans (Finset.sum_le_sum fun e _ ↦ hNum e))
        _ ≤ _ := by simpa [branchBound] using Nat.add_le_add_left (Nat.mul_le_mul_right (branchBound D r) hc) D
    · intro Z hz
      rintro ⟨c, hcZ⟩
      have bad : ∃ x ∈ W, ∃ y ∈ W, G.Adj x y ∧ s(x,y) ∉ F ∧ c x = c y := by
        by_contra! h
        exact hbad ⟨c, h⟩
      obtain ⟨x,hx,y,hy,hxy,hF,heq⟩ := bad
      let e := s(x,y)
      have heZ : e ∈ Z := by
        by_contra he
        exact hcZ x (Finset.mem_union_left _ hx) y (Finset.mem_union_left _ hy) hxy
          (by simpa [e] using (Finset.notMem_union.mpr ⟨hF, he⟩ : e ∉ F ∪ Z)) heq
      have hZsz : (Z.erase e).card ≤ r := by rw [Finset.card_erase_of_mem heZ]; omega
      apply hHard e (Z.erase e) hZsz
      refine ⟨c, ?_⟩
      have hu : Us e ⊆ W ∪ C.biUnion Us := fun a ha ↦ Finset.mem_union_right _ <|
        Finset.mem_biUnion.mpr ⟨e, hc_mem hx hy, ha⟩
      have heSub : F ∪ Z ⊆ insert e F ∪ Z.erase e := by
        intro a ha
        rcases Finset.mem_union.mp ha with hf | hz'
        · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hf)
        · by_cases hae : a = e
          · exact Finset.mem_union_left _ (Finset.mem_insert.mpr (Or.inl hae))
          · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hae,hz'⟩)
      intro a ha b hb hab hn
      exact hcZ a (hu ha) b (hu hb) hab (fun he ↦ hn (heSub he))

/-- If the failure of any given deletion set has a bounded certificate, then failure
of all small deletion sets also has a bounded certificate (a finite search tree). -/
theorem branchReduce
    (hcert : ∀ F : Finset (Sym2 V), F.card ≤ k → ¬ Hit G S F →
      ∃ W : Finset V, W ⊆ S ∧ W.card ≤ D ∧ ¬ Hit G W F)
    (hloc : ∀ W : Finset V, W ⊆ S → W.card ≤ branchBound D k →
      ∃ F : Finset (Sym2 V), F.card ≤ k ∧ Hit G W F) :
    ∃ F : Finset (Sym2 V), F.card ≤ k ∧ Hit G S F := by
  classical
  by_contra! hfail
  obtain ⟨U, hu, hcard, hbad⟩ := branchWitness_aux (fun F hs ↦ hcert F hs (hfail F hs))
    k ∅ (by simp)
  obtain ⟨F, hf, hh⟩ := hloc U hu hcard
  exact hbad F hf (by simpa using hh)

end E74
