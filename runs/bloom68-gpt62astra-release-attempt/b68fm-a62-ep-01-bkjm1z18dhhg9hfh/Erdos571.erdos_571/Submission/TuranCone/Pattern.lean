import Submission.TuranCone.Graph
import Submission.TuranLower.Power

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The independent-root subtemplate inside a full cone. Unlike a full
cone, its two new roots only see opposite-colored *nonroots*. -/
namespace TuranCone
open SimpleGraph TuranLower
open scoped Sym2
variable {r a b h : ℕ} (T : Pattern r a b) (c : BaseVert r a → Bool)

/-- Extend a template coloring over its disjoint power, without coloring
copies by their index. -/
def paint (c : BaseVert r a → Bool) : PowerVert r a h → Bool := c ∘ Sum.map id Prod.snd

@[simp] lemma paint_place (c : BaseVert r a → Bool) (j : Fin h) (u : BaseVert r a) :
    paint c (place j u) = c u := by cases u <;> rfl

private def shuffle (A B C : Type*) : (A ⊕ B) ⊕ C ≃ (A ⊕ C) ⊕ B where
  toFun | .inl (.inl x) => .inl (.inl x) | .inl (.inr x) => .inr x | .inr x => .inl (.inr x)
  invFun | .inl (.inl x) => .inl (.inl x) | .inl (.inr x) => .inr x | .inr x => .inl (.inr x)
  left_inv := by rintro ((x|y)|z) <;> rfl
  right_inv := by rintro ((x|z)|y) <;> rfl

/-- Pack the two fresh pin labels as the last two root indices. -/
def pack (r : ℕ) (Z : Type) : (Fin r ⊕ Z) ⊕ Bool ≃ Fin (r+2) ⊕ Z :=
  (shuffle (Fin r) Z Bool).trans <| Equiv.sumCongr
    (((Equiv.refl (Fin r)).sumCongr finTwoEquiv.symm).trans finSumFinEquiv) (Equiv.refl Z)

private def src : Fin b ⊕ Fin a → BaseVert r a ⊕ Bool
  | .inl e => .inl (T.src e)
  | .inr i => .inl (.inr i)
private def dst : Fin b ⊕ Fin a → BaseVert r a ⊕ Bool
  | .inl e => .inl (T.dst e)
  | .inr i => .inr (!c (.inr i))

private lemma raw_simple : Function.Injective (fun e ↦ s(src T e, dst T c e)) := by
  rintro (e|i) (f|j) h
  · have he : s(T.src e,T.dst e) = s(T.src f,T.dst f) := by
      apply Sym2.map.injective (f := Sum.inl (β := Bool)) Sum.inl_injective; exact h
    exact congrArg Sum.inl (T.simple he)
  · rcases Sym2.eq_iff.mp h with ⟨_,h⟩|⟨h,_⟩ <;> contradiction
  · rcases Sym2.eq_iff.mp h with ⟨_,h⟩|⟨_,h⟩ <;> contradiction
  · rcases Sym2.eq_iff.mp h with ⟨h,_⟩|⟨h,_⟩
    · exact congrArg Sum.inr (Sum.inr.inj (Sum.inl.inj h : (Sum.inr i : BaseVert r a) = Sum.inr j))
    · contradiction

/-- Keep all `b` old edges. Add precisely one new root edge per nonroot,
using the same opposite pin for every nonroot of a given color. -/
def adjoin : Pattern (r+2) a (b+a) where
  src e := pack r _ (src T (finSumFinEquiv.symm e))
  dst e := pack r _ (dst T c (finSumFinEquiv.symm e))
  loopFree e := by
    apply (pack r _).injective.ne
    cases eq : finSumFinEquiv.symm e with
    | inl i => exact Sum.inl_injective.ne (T.loopFree i)
    | inr i => exact Sum.inl_ne_inr
  simple := by
    intro e f eq
    apply finSumFinEquiv.symm.injective
    apply raw_simple T c
    exact (Sym2.map.injective (pack r _).injective) eq
  touchesFree e := by
    cases eq : finSumFinEquiv.symm e with
    | inl i =>
      obtain ⟨v,hv|hv⟩ := T.touchesFree i
      · exact ⟨v, Or.inl (by change pack r _ (.inl (T.src i)) = _; rw [hv]; rfl)⟩
      · exact ⟨v, Or.inr (by change pack r _ (.inl (T.dst i)) = _; rw [hv]; rfl)⟩
    | inr i => exact ⟨i, Or.inl rfl⟩

def adjoinSide : BaseVert (r+2) a → Bool := coneSide c ∘ (pack r _).symm

private lemma place_pack (j : Fin h) (u : BaseVert r a ⊕ Bool) :
    place j (pack r _ u) = pack r _ (Sum.map (place j) id u) := by
  rcases u with ((v|i)|d) <;> rfl

private lemma paint_pack (u : PowerVert r a h ⊕ Bool) :
    paint (adjoinSide c) (pack r _ u) = coneSide (paint c) u := by
  have eq : Sum.map id Prod.snd (pack r _ u) = pack r _ (Sum.map (Sum.map id Prod.snd) id u) := by
    rcases u with ((v|i)|d) <;> rfl
  unfold paint adjoinSide; simp only [Function.comp_apply, eq, Equiv.symm_apply_apply]
  cases u <;> rfl

/-- Lift any color-compatible copy into the full cone, keeping the two new
root labels shared across all powers. The pins see more in the target than
in the template; this is a non-induced copy. -/
theorem adjoin_copy {V : Type*} {H : SimpleGraph V} {g : V → Bool} (f : (T.power h).Copy H)
    (hf : ∀ v, g (f v) = paint c v) :
    ∃ f' : ((adjoin T c).power h).Copy (cone H g), ∀ v, coneSide g (f' v) = paint (adjoinSide c) v := by
  let F := Sum.map f (id : Bool → Bool) ∘ (pack r (Fin h × Fin a)).symm
  have maps (j : Fin h) (e : Fin (b+a)) : (cone H g).Adj (F (place j ((adjoin T c).src e)))
      (F (place j ((adjoin T c).dst e))) := by
    simp only [adjoin, place_pack, F, Function.comp_apply, Equiv.symm_apply_apply]
    cases eq : finSumFinEquiv.symm e with
    | inl i => exact f.toHom.map_adj (T.power_adj j i)
    | inr i =>
      change g (f (place j (.inr i))) ≠ !c (.inr i)
      rw [hf, paint_place]; cases c (.inr i) <;> decide
  have inj : Function.Injective F := (Sum.map_injective.mpr ⟨f.injective, Function.injective_id⟩).comp
    (pack r _).symm.injective
  let f' : ((adjoin T c).power h).Copy (cone H g) := ⟨⟨F, by
    intro u v huv
    obtain ⟨⟨⟨j,e⟩,hh⟩,_⟩ := (fromEdgeSet_adj _).mp huv
    rcases Sym2.eq_iff.mp hh with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · subst u; subst v; exact maps j e
    · subst u; subst v; exact (maps j e).symm⟩, inj⟩
  refine ⟨f',fun v ↦ ?_⟩
  obtain ⟨u,rfl⟩ := (pack r _).surjective v
  change coneSide g (F _) = _
  rw [paint_pack]; simp only [F, Function.comp_apply, Equiv.symm_apply_apply]
  cases u with | inl u => exact hf u | inr d => rfl

end TuranCone
