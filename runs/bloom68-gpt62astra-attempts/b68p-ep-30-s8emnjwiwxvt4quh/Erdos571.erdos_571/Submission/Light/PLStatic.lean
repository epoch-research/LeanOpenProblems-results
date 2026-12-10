import Submission.Light.PLSift

/-! # Sieve for an interval with no shortened ends

No off-leaf charge or mobility operation is required. A whole fixed-leaf
fibre is either hit by J vertices, or admits an avoiding realization for
every list of J vertices. This specialization avoids a dependency on the
iterated movable-end restoration library for the unshortened cases. -/
namespace PP.PL
open Finset
noncomputable section
open Classical
local instance staticFunDecEq {α β : Type} : DecidableEq (α→β) := fun _ _ => propDecidable _
variable {T : Page} {h : T.lo<T.hi} {i : Pin T} (W : Foot T i) {K : ℕ}

def FreshRows (w : Host K) (S : Finset (Restr W w)) (J : ℕ) := ∀ p∈S, ∀ F : Finset (Fin w.n), F.card≤J →
  ∃ g∈(pages T h w).image W.proj, W.Agree g p ∧ ∀ x : W.dom, x.val∉W.leaves → g x∉F

theorem static_peel (J : ℕ) (R : (w : Host K)→Finset (Restr W w)→Prop)
    (mk : ∀ (w : Host K) (S : Finset (Restr W w)), S⊆(pages T h w).image W.proj → FreshRows (h := h) W w S J → R w S) : Peel W h K R := by
  refine ⟨fun _ => J,fun _ => 0,?_⟩; intro w
  let S := (pages T h w).image W.proj
  let hit (p : Restr W w) := ∃ F : Finset (Fin w.n), F.card≤J ∧ ∀ q∈S, W.Agree q p → ∃ x : W.dom, x.val∉W.leaves ∧ q x∈F
  let small := S.filter hit
  let core := S\small
  refine ⟨small,∅,core,?_,?_,by simp,mk w core sdiff_subset ?_⟩
  · intro p hp; by_cases h : p∈small
    · exact mem_union_left _ (mem_union_left _ h)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hp,h⟩)
  · intro p hp; obtain ⟨F,hF,hh⟩ := (mem_filter.mp hp).2
    exact ⟨F,hF,fun q hq => hh q (mem_filter.mp hq).1⟩
  · intro p hp F hF; obtain ⟨hS,hn⟩ := mem_sdiff.mp hp; by_contra! bad
    exact hn (mem_filter.mpr ⟨hS,F,hF,by simpa only [not_forall,exists_prop,not_not] using bad⟩)

end
end PP.PL
