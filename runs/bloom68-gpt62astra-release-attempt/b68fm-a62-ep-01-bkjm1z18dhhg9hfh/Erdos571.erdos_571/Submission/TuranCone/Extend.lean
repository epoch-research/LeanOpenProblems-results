import Submission.TuranCone.Graph
import Submission.TuranCone.Link
import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Put the ordinary copy in the balanced link and extend it by its two pins. -/
namespace TuranCone
open Finset SimpleGraph
open scoped Sym2
variable {V W : Type*} (G : SimpleGraph V) (X Y : Finset V)

private def tag {A B : Type*} : A ⊕ B → Bool := Sum.elim (fun _ ↦ false) (fun _ ↦ true)
private def proj : X ⊕ Y → V := Sum.elim Subtype.val Subtype.val

/-- The link host has just its two parts and just its cross edges. -/
def rect : SimpleGraph (X ⊕ Y) where
  Adj u v := tag u ≠ tag v ∧ G.Adj (proj X Y u) (proj X Y v)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private theorem mass_le_edges [DecidableRel G.Adj] [DecidableRel (rect G X Y).Adj] :
    mass G X Y ≤ (rect G X Y).edgeFinset.card := by
  classical
  let row := (x : X) × ↑(nb G Y x.val)
  let edge (p : row) : (rect G X Y).edgeSet :=
    ⟨s(Sum.inl p.1, Sum.inr (⟨p.2.val, (mem_filter.mp p.2.prop).1⟩ : Y)),
      ⟨Bool.false_ne_true, (mem_filter.mp p.2.prop).2⟩⟩
  have inj : Function.Injective edge := by
    rintro ⟨x,i⟩ ⟨y,j⟩ h
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨h₁,h₂⟩ | ⟨h₁,_⟩
    · cases Sum.inl.inj h₁; congr 1; exact Subtype.ext (congrArg (Subtype.val : Y → V) (Sum.inr.inj h₂))
    · contradiction
  have h := Fintype.card_le_of_injective edge inj
  unfold mass; rw [← sum_coe_sort X (fun x ↦ (nb G Y x).card)]
  simpa only [row, Fintype.card_sigma, Fintype.card_coe, card_edgeSet] using h

private def pin (s t : V) : Bool → V | false => s | true => t

/-- Ordinary (not oriented) containment in the rectangle suffices. Both
independent choices of which apex is on the left are allowed. -/
theorem extend_pinned {s t : V} {X Y : Finset V} (p : Pinned G s t X Y) {H : SimpleGraph W}
    {c : W → Bool} (hc : Proper H c) (hH : H.Preconnected) (hf : H ⊑ rect G X Y) : cone H c ⊑ G := by
  obtain ⟨f⟩ := hf
  obtain ⟨e, he⟩ := colors_unique H hc (d := fun x ↦ tag (f x)) (fun _ _ h ↦ (f.toHom.map_adj h).1) hH
  have old {x : X ⊕ Y} {b : Bool} (h : tag x ≠ b) : G.Adj (proj X Y x) (pin s t b) := by
    cases x with
    | inl u => cases b; exact (h rfl).elim; exact p.left u u.prop
    | inr v => cases b; exact (p.right v v.prop).symm; exact (h rfl).elim
  have pins {b d : Bool} (h : b ≠ d) : G.Adj (pin s t b) (pin s t d) := by
    cases b <;> cases d
    exact (h rfl).elim; exact p.edge; exact p.edge.symm; exact (h rfl).elim
  have valInj : Function.Injective (proj X Y) :=
    Subtype.val_injective.sumElim Subtype.val_injective (fun x y eq ↦
      Finset.disjoint_left.mp p.disj x.prop (eq ▸ y.prop))
  have pinInj : Function.Injective (pin s t) := by
    rintro (_|_) (_|_) h; rfl; exact (p.edge.ne h).elim; exact (p.edge.ne h.symm).elim; rfl
  have clean (z : X ⊕ Y) (b : Bool) : proj X Y z ≠ pin s t b := by
    cases z with
    | inl x => cases b; exact (p.cleanX x x.prop).1; exact (p.cleanX x x.prop).2
    | inr y => cases b; exact (p.cleanY y y.prop).1; exact (p.cleanY y y.prop).2
  refine ⟨⟨⟨Sum.elim ((proj X Y) ∘ f) ((pin s t) ∘ e), ?_⟩, ?_⟩⟩
  · rintro (u|b) (v|d) h
    · exact (f.toHom.map_adj h).2
    · exact old (by rw [he u]; exact e.injective.ne h)
    · exact (old (by rw [he v]; exact e.injective.ne (Ne.symm h))).symm
    · exact pins (e.injective.ne h)
  · exact (valInj.comp f.injective).sumElim (pinInj.comp e.injective) (fun x b ↦ clean (f x) (e b))

/-- Finite coning inequality in unrestricted hosts. No big-O hypotheses. -/
theorem finite_cone_bound [Fintype V] [DecidableRel G.Adj] {H : SimpleGraph W} {c : W → Bool}
    (hc : Proper H c) (hH : H.Preconnected) (hf : (cone H c).Free G)
    {n k : ℕ} (hn : Fintype.card V = n) (hn₀ : 0 < n) (hk : 0 < k)
    (he : 8*n*k ≤ G.edgeFinset.card) : k^3 ≤ n*(extremalNumber (2*k) H + k) := by
  classical
  obtain ⟨s,t,X,Y,p,hX,hY,h⟩ := pinned_link G hn hn₀ hk he
  have free : H.Free (rect G X Y) := fun f ↦ hf (extend_pinned G p hc hH f)
  have bound := (mass_le_edges G X Y).trans (card_edgeFinset_le_extremalNumber free)
  simp only [Fintype.card_sum, Fintype.card_coe, hX, hY, ← two_mul] at bound
  exact h.trans (by gcongr)

end TuranCone
