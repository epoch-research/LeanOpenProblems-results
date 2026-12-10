import Submission.RepairPatch

/-! Combining anticomplete local repairs. -/

open SimpleGraph
namespace E74.Repair
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {c : V → Bool}

lemma cluster_isolated (P : Clustering G (badEdges G c))
    (hsep : ∀ A ∈ P.parts, ∀ B ∈ P.parts, A ≠ B → ¬ Close G A B)
    {A : Finset (Sym2 V)} (hA : A ∈ P.parts) :
    ∀ x ∈ near G (ends A) (16^A.card), ∀ y,
      G.Adj x y → c x = c y → s(x,y) ∈ A := by
  intro x hx y hxy hc
  have he := (mem_badEdges G c x y).mpr ⟨hxy,hc⟩
  obtain ⟨B,hB,heB⟩ := (P.cover s(x,y)).mp he
  by_cases hAB : A = B
  · simpa [hAB] using heB
  · have hxB := mem_near_self G (show x ∈ ends B from ⟨s(x,y),heB,by simp⟩) (16^B.card)
    exact (Set.disjoint_left.mp (not_close_disjoint (hsep A hA B hB hAB)) hx hxB).elim

lemma combine_patches (P : Clustering G (badEdges G c))
    (hsep : ∀ A ∈ P.parts, ∀ B ∈ P.parts, A ≠ B → ¬ Close G A B)
    (hpatch : ∀ A ∈ P.parts, Patch G c A) : Localized G c := by
  classical
  have hp : ∀ A : P.parts, Patch G c A.val := fun A => hpatch A.val A.property
  choose p hout hgood using hp
  let U (A : P.parts) := near G (ends A.val) (16^A.val.card)
  have hdis (A B : P.parts) (hne : A ≠ B) : Disjoint (U A) (U B) :=
    not_close_disjoint (hsep A.val A.property B.val B.property (fun h => hne (Subtype.ext h)))
  have hanti (A B : P.parts) (hne : A ≠ B) {x y : V} (hx : x ∈ U A) (hy : y ∈ U B) :
      ¬ G.Adj x y :=
    not_close_anticomplete
      (hsep A.val A.property B.val B.property (fun h => hne (Subtype.ext h))) hx hy
  let active (x : V) := ∃ A : P.parts, x ∈ U A
  let q : V → Fin 3 := fun x => if h : active x then p (Classical.choose h) x else bit (c x)
  have hagree (A : P.parts) {x : V} (hx : x ∈ U A) : q x = p A x := by
    have ha : active x := ⟨A,hx⟩
    have hchoice : Classical.choose ha = A := by
      by_contra hne
      exact Set.disjoint_left.mp (hdis _ _ hne) (Classical.choose_spec ha) hx
    simp [q,ha,hchoice]
  have hinactive {x : V} (hx : ¬ active x) : q x = bit (c x) := by simp [q,hx]
  have hincident (A : P.parts) {x : V} (hx : x ∈ U A) {y : V} (hxy : G.Adj x y) :
      q x ≠ q y := by
    rw [hagree A hx]
    by_cases hy : active y
    · obtain ⟨B,hyB⟩ := hy
      have hAB : A = B := by
        by_contra hne
        exact hanti A B hne hx hyB hxy
      subst B
      rw [hagree A hyB]
      exact hgood A x hx y hxy
    · rw [hinactive hy, ← hout A y (fun hyA => hy ⟨A,hyA⟩)]
      exact hgood A x hx y hxy
  refine ⟨q, ?_, ?_⟩
  · intro x y hxy
    by_cases hx : active x
    · obtain ⟨A,hxA⟩ := hx
      exact hincident A hxA hxy
    · by_cases hy : active y
      · obtain ⟨A,hyA⟩ := hy
        exact (hincident A hyA hxy.symm).symm
      · rw [hinactive hx,hinactive hy]
        apply bit_inj.ne.mpr
        intro hc
        obtain ⟨A,hA,heA⟩ := (P.cover s(x,y)).mp ((mem_badEdges G c x y).mpr ⟨hxy,hc⟩)
        exact hx ⟨⟨A,hA⟩,mem_near_self G (show x ∈ ends A from ⟨s(x,y),heA,by simp⟩) (16^A.card)⟩
  · intro x hx
    have ha : active x := by
      by_contra ha
      exact hx (hinactive ha)
    obtain ⟨A,hA⟩ := ha
    exact near_mono G (ends_mono (P.subset A.property))
      (pow_mono (Finset.card_le_card (P.subset A.property))) hA

end E74.Repair
