import Submission.BipBound
import Submission.WindingInit
import Submission.ParityCorrection

/-! ## The Erdős–Gallai linear bound for bipartite graphs. -/
open SimpleGraph Finset
namespace Erdos184.Bip

open scoped Classical in
theorem even_covered {A B : Type*} [Fintype A] [Fintype B]
    (G : SimpleGraph (A ⊕ B)) (hG : G ≤ completeBipartiteGraph A B)
    (heven : ∀u, Even (G.degree u)) : Has G (Fintype.card A + Fintype.card B) := by
  classical
  letI : LinearOrder A := linearOrderOfSTO WellOrderingRel
  letI : LinearOrder B := linearOrderOfSTO WellOrderingRel
  let a (e : BipEdge G) := e.1.1
  let b (e : BipEdge G) := e.1.2
  have ha (x : A) : Even (univ.filter fun e => a e = x).card := by
    rw [← Fintype.card_subtype]
    dsimp only [a]
    have H := bipEdge_left_card G hG x
    rw [Fintype.card_eq_nat_card] at H ⊢
    rw [H]; convert! heven (.inl x) using 1
  have hb (y : B) : Even (univ.filter fun e => b e = y).card := by
    rw [← Fintype.card_subtype]
    dsimp only [b]
    have H := bipEdge_right_card G hG y
    rw [Fintype.card_eq_nat_card] at H ⊢
    rw [H]; convert! heven (.inr y) using 1
  obtain ⟨R,hR₁,hR₂⟩ := exists_balanced_bipcolor a b ha hb
  have hij : Function.Injective fun e => (a e,b e) := Subtype.val_injective
  obtain ⟨p,hf,hi,hc⟩ := Winding.exists_transition a b hij R hR₁ hR₂
  exact Bip.has_of_transition G hG R p hf hi hc

/- Assemble the even bound and a sparse parity correction. The two carrier-graph
bookkeeping hypotheses are shared between multiple parts of the full proof. -/
open scoped Classical in
theorem bip_covered_using {V : Type*} [Fintype V]
    (singles : ∀ G : SimpleGraph V, Has G G.edgeFinset.card)
    (union : ∀ {G H : SimpleGraph V} {k l}, Has G k → Has H l → Disjoint G H → Has (G ⊔ H) (k+l))
    (G : SimpleGraph V) (s : Set V) (h : ∀ {u v}, G.Adj u v → (u∈s ↔ v∉s)) :
    Has G (2 * Fintype.card V) := by
  classical
  obtain ⟨F,hF,hcard,hh⟩ := exists_parity_correction G
  let T := G \ F
  have ht : T ≤ G := sdiff_le
  let e := Equiv.Set.sumCompl s
  let H := T.comap e
  have hH : H ≤ completeBipartiteGraph s (sᶜ : Set V) := by
    rintro (x|x) (y|y) hx <;> simp [completeBipartiteGraph]
    · exact (h (u := x.val) (v := y.val) (ht hx)).mp x.prop y.prop
    · exact x.prop ((h (u := x.val) (v := y.val) (ht hx)).mpr y.prop)
  have hev (x) : Even (H.degree x) := by
    have hd := (Iso.comap e T).degree_eq x
    have h' := hh (e x)
    convert! hd ▸ h' using 1
  have hg := has_of_iso (Iso.comap e T) (even_covered H hH (fun z => by convert! hev z using 1; congr 1; exact Subsingleton.elim _ _))
  have hc : Fintype.card s + Fintype.card (sᶜ : Set V) = Fintype.card V := by
    simpa only [Fintype.card_sum] using Fintype.card_congr e
  rw [hc] at hg
  have h' := union hg (singles F) (show Disjoint T F from disjoint_sdiff_self_left)
  rw [show T ⊔ F = G by exact sdiff_sup_cancel hF] at h'
  obtain ⟨D,hD,hdec,hd⟩ := h'
  exact ⟨D,hD,hdec,by omega⟩
end Erdos184.Bip
