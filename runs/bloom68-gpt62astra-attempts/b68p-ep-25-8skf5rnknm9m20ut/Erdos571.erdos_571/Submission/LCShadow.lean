import Submission.HRAssembly

/-! Ordinary bipartite shadows, and lifting a fit in either orientation. -/
namespace E571.LC
open Finset SimpleGraph Function
variable {A X Y V : Type} {m : ℕ}

def side : X ⊕ Y → Bool := Sum.elim (fun _ ↦ false) (fun _ ↦ true)

/-- Edges of the ordinary shadow forget the label `a` of a connector. -/
def shadow (L : A → X) (R : A → Y) : SimpleGraph (X ⊕ Y) where
  Adj u v := ∃ a, s(u,v) = s(Sum.inl (L a), Sum.inr (R a))
  symm := ⟨by rintro u v ⟨a, ha⟩; exact ⟨a, Sym2.eq_swap.trans ha⟩⟩
  loopless := ⟨by rintro v ⟨a, ha⟩; cases v <;> simp at ha⟩

theorem shadow_proper (L : A → X) (R : A → Y) : Proper (shadow L R) side := by
  rintro u v ⟨a, ha⟩
  rcases Sym2.eq_iff.mp ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [side]

theorem shadow_card [Fintype A] [Fintype X] [Fintype Y] (L : A → X) (R : A → Y)
    (hinj : Injective fun a ↦ (L a, R a)) :
    Fintype.card A ≤ (open Classical in (shadow L R).edgeFinset.card) := by
  classical
  change (univ : Finset A).card ≤ _
  apply card_le_card_of_injOn (fun a ↦ s(Sum.inl (L a), Sum.inr (R a)))
  · intro a _
    exact mem_edgeFinset.mpr ((shadow L R).mem_edgeSet.mpr ⟨a, rfl⟩)
  · intro a _ b _ h
    apply hinj
    simpa [Sym2.eq_iff] using h

/-- A simultaneous realization of all labeled edges, with two caps. -/
structure Realization (G : SimpleGraph V) (m : ℕ) (L : A → X) (R : A → Y) where
  caps : Bool ↪ V
  pts : X ⊕ Y ↪ V
  inside : A × Fin m ↪ V
  cap_pt : ∀ b v, caps b ≠ pts v
  cap_in : ∀ b t, caps b ≠ inside t
  pt_in : ∀ v t, pts v ≠ inside t
  cap_adj : ∀ v, G.Adj (caps (side v)) (pts v)
  path : ∀ a, HR.Interior G (pts (.inl (L a))) (pts (.inr (R a))) (fun k ↦ inside (a,k))

/-- Reverse an entire connector, including the order of its private positions. -/
private theorem rev_interior {G : SimpleGraph V} {x y : V} {f : Fin m → V}
    (h : HR.Interior G x y f) : HR.Interior G y x (fun k ↦ f k.rev) := by
  obtain ⟨p, ⟨pinj, padj⟩, h0, hl, hm⟩ := h
  refine ⟨p ∘ Fin.rev, ⟨pinj.comp Fin.rev_injective, ?_⟩, ?_, ?_, ?_⟩
  · intro i
    simpa only [comp_apply, Fin.rev_castSucc, Fin.rev_succ] using (padj i.rev).symm
  · simpa only [comp_apply, Fin.rev_zero] using hl
  · simpa only [comp_apply, Fin.rev_last] using h0
  · intro k
    simpa only [comp_apply, Fin.rev_succ, Fin.rev_castSucc, Fin.succ_castSucc] using hm k.rev

/-- A fit uses distinct shadow edges exactly because the indexed parent has no
repeated port pair. The cap swap is global; a connector in the opposite order
is read backwards. Neither step requires that the pattern have no isolates. -/
theorem lift_fit {G : SimpleGraph V} {L : A → X} {R : A → Y} (H : Realization G m L R)
    (P : Pat) (hsimple : Injective fun e : Fin P.e ↦ (P.left e, P.right e))
    (hfit : Fits P (shadow L R) side) : Route P m G := by
  obtain ⟨z, he, b, hL, hR⟩ := hfit
  let swap (t : Bool) := b ^^ t
  have hswap : Injective swap := by
    intro i j h
    cases b <;> cases i <;> cases j <;> first | rfl | contradiction
  let term : Bool ⊕ P.Vert ↪ V :=
    ⟨Sum.elim (H.caps ∘ swap) (H.pts ∘ z), (H.caps.injective.comp hswap).sumElim
      (H.pts.injective.comp z.injective) (fun _ _ ↦ H.cap_pt _ _)⟩
  have adjL (i : Fin P.l) : G.Adj (term (.inl false)) (term (.inr (.inl i))) := by
    change G.Adj (H.caps (b ^^ false)) (H.pts (z (.inl i)))
    simpa only [Bool.xor_false, hL] using H.cap_adj (z (.inl i))
  have adjR (i : Fin P.r) : G.Adj (term (.inl true)) (term (.inr (.inr i))) := by
    change G.Adj (H.caps (b ^^ true)) (H.pts (z (.inr i)))
    simpa only [Bool.xor_true, hR] using H.cap_adj (z (.inr i))
  have edge (e : Fin P.e) : ∃ a,
      s(z (.inl (P.left e)), z (.inr (P.right e))) = s(Sum.inl (L a), Sum.inr (R a)) := he e
  choose a ha using edge
  have ainj : Injective a := by
    intro e f hef
    have h := (ha e).trans ((congrArg (fun i ↦ s(Sum.inl (L i), Sum.inr (R i))) hef).trans (ha f).symm)
    rcases Sym2.eq_iff.mp h with ⟨hl, hr⟩ | ⟨hl, _⟩
    · exact hsimple (Prod.ext (Sum.inl.inj (z.injective hl)) (Sum.inr.inj (z.injective hr)))
    · cases z.injective hl
  have path (e : Fin P.e) : ∃ g : Fin m ↪ Fin m,
      HR.Interior G (H.pts (z (.inl (P.left e)))) (H.pts (z (.inr (P.right e))))
        (fun k ↦ H.inside (a e, g k)) := by
    rcases Sym2.eq_iff.mp (ha e) with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;> rw [hl, hr]
    · exact ⟨Function.Embedding.refl _, H.path _⟩
    · exact ⟨Fin.revPerm.toEmbedding, rev_interior (H.path _)⟩
  choose g hg using path
  let f : Fin P.e × Fin m ↪ V := ⟨fun t ↦ H.inside (a t.1, g t.1 t.2), by
    rintro ⟨e,i⟩ ⟨e',j⟩ h
    have hh := H.inside.injective h
    have heq : e = e' := ainj (congrArg Prod.fst hh)
    subst e'
    exact Prod.ext rfl ((g e).injective (congrArg Prod.snd hh))⟩
  apply HR.assemble P term f _ adjL adjR (fun e ↦ hg e)
  rintro (c | p) i
  · exact H.cap_in _ _
  · exact H.pt_in _ _

end E571.LC
