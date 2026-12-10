import Submission.CKTemplateDef

/-! Counting interior vertices and edges of the anchored-subdivision transform. -/

namespace Erdos571.CK
variable {R I : Type*} (T : SimpleGraph (R ⊕ I)) (c : R ⊕ I → Bool) (l : ℕ)

private lemma oe_sym_injective : Function.Injective fun e : OE T c => s(e.val.1,e.val.2) := by
  rintro ⟨⟨a,b⟩,hab,h1,h2⟩ ⟨⟨u,v⟩,huv,h3,h4⟩ h
  rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  · exact False.elim (Bool.false_ne_true (h1.symm.trans h4))

private lemma mid_inj : Function.Injective (fun (a : OE T c × Fin l) => subv T c l a.1 a.2) := by
  intro a b h
  exact Sum.inr.inj (Sum.inr.inj h)

private lemma nodene (e : OE T c) (h : Fin (l+2)) (s : Side c) : chain T c l e h ≠ anchor T c l s := by
  rcases Chain.slot_cases h with rfl|rfl|⟨j,rfl⟩
  · change Chain.node .. ≠ _
    rw [Chain.node_zero]
    rcases hz : e.val.1 with r|i
    · exact fun h => Sum.inl_ne_inr (Sum.inl.inj h)
    · exact Sum.inr_ne_inl
  · change Chain.node .. ≠ _
    rw [Chain.node_last]
    rcases hz : e.val.2 with r|i
    · exact fun h => Sum.inl_ne_inr (Sum.inl.inj h)
    · exact Sum.inr_ne_inl
  · change Chain.node .. ≠ _
    rw [Chain.node_inner]
    exact Sum.inr_ne_inl

private lemma seg_ne_cap (e : OE T c × Fin (l+1)) (i : I) :
    edgeOf T c l (.inl e) ≠ edgeOf T c l (.inr i) := by
  rcases e with ⟨e,j⟩
  intro h
  rcases Sym2.eq_iff.mp h with ⟨-,h⟩|⟨h,-⟩ <;> exact nodene T c l e _ _ h

/-- Each horizontal path segment and each apex edge has its own index. -/
theorem edgeOf_injective : Function.Injective (edgeOf T c l) := by
  intro x y h
  rcases x with x|i <;> rcases y with y|j
  · apply congrArg Sum.inl
    exact Chain.seg_injective (old T c l) _ (fun e : OE T c => e.val.1) (fun e => e.val.2)
      (old T c l).injective (mid_inj T c l) (fun v w => old_ne_subv T c l v w.1 w.2)
      (fun e => e.property.1.ne) (oe_sym_injective T c) h
  · exact (seg_ne_cap T c l x j h).elim
  · exact (seg_ne_cap T c l y i h.symm).elim
  · rcases Sym2.eq_iff.mp h with ⟨h,-⟩|⟨h,-⟩
    · exact congrArg Sum.inr <| Sum.inr.inj ((old T c l).injective h)
    · contradiction

/-- Universe-free enumeration of the target graph's edge set. -/
noncomputable def edgeOfEquiv : ((OE T c × Fin (l+1)) ⊕ I) ≃ (transform T c l).edgeSet := by
  let emb (x : (OE T c × Fin (l+1)) ⊕ I) : (transform T c l).edgeSet := ⟨edgeOf T c l x, by
    change edgeOf T c l x ∈ (SimpleGraph.fromEdgeSet _).edgeSet
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact ⟨⟨x,rfl⟩,edgeOf_not_isDiag T c l x⟩⟩
  refine Equiv.ofBijective emb ⟨fun _ _ h => edgeOf_injective T c l (congrArg Subtype.val h), ?_⟩
  rintro ⟨e, he⟩
  change e ∈ (SimpleGraph.fromEdgeSet _).edgeSet at he
  rw [SimpleGraph.edgeSet_fromEdgeSet] at he
  rcases he.1 with ⟨x,hx⟩
  exact ⟨x,Subtype.ext hx⟩

open scoped Classical in
theorem transform_card_inner [Fintype R] [Fintype I] (hc : IsColor T c) :
    Fintype.card (NewI T c l) = Fintype.card I + l * Fintype.card T.edgeSet := by
  classical
  simp [NewI, Fintype.card_congr (oeEquivEdgeSet T c hc), Nat.mul_comm]

open scoped Classical in
theorem transform_card_edges [Fintype R] [Fintype I] (hc : IsColor T c) :
    Fintype.card (transform T c l).edgeSet = Fintype.card I + (l+1) * Fintype.card T.edgeSet := by
  classical
  rw [← Fintype.card_congr (edgeOfEquiv T c l)]
  simp [Fintype.card_congr (oeEquivEdgeSet T c hc), Nat.mul_comm, Nat.add_comm]

end Erdos571.CK
