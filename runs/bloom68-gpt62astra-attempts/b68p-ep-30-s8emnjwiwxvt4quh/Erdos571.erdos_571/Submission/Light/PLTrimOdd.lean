import Submission.Light.PLTrim
import Submission.Light.PLOdd

/-! # Compile the one-edge shifts and every restored interval edge -/
namespace PP.PL.Shape
open Finset
noncomputable section
open Classical
variable {T : Page} {P : Pin T} (B : Shape P)

def sur (a : B.missing) := B.shortPos (B.rayOf a) (B.ray_spec a).1
def inn (a : B.missing) := B.keyPos (B.rayOf a) (B.ray_spec a).1
lemma key_inj {r p} (hr : r∈B.I.rays) (hp : p∈B.I.rays) (e : B.keyPos r hr=B.keyPos p hp) : r=p :=
  (B.I.rpUnique hr hp (by have := B.lengths hr; omega) ((B.lengths hr).2.1.trans (B.nLe r)) (by have := B.lengths hp; omega) ((B.lengths hp).2.1.trans (B.nLe p)) (congrArg Subtype.val e)).1
lemma sur_inj {r p} (hr : r∈B.I.rays) (hp : p∈B.I.rays) (e : B.shortPos r hr=B.shortPos p hp) : r=p :=
  (B.I.rpUnique hr hp (by have := B.lengths hr; omega) (B.nLe r) (by have := B.lengths hp; omega) (B.nLe p) (congrArg Subtype.val e)).1
lemma short_leaf {r} (hr : r∈B.I.rays) : (B.shortPos r hr).val∈B.foot.leaves := (B.Dleaf _).mpr ((B.pinned_ray hr (by have := B.lengths hr; omega) le_rfl).mpr rfl)
lemma N_eq {r} (hr : r∈B.I.rays) (sh : B.shift r) : B.A r+1=B.N r ∧ B.N r+1=T.k := by have := B.big hr sh; simp [A,N,sh]; omega
lemma actual_short (x : B.foot.dom) : (x.val∈B.I.O ∨ x.val∈B.I.X) ↔ x.val∈B.foot.leaves ∧ ∀ a, B.sur a≠x := by
  rw [B.Dleaf]; rcases B.I.inModel.mp (show x.val∈B.dom from x.prop) with hm|⟨r,hr,s,hpos,hs,eq⟩
  · rw [B.anchored_base hm]; refine ⟨fun h => ⟨h,?_⟩,And.left⟩
    intro a he; have ha := B.ray_spec a; have hn := B.lengths ha.1
    exact B.I.offBase ha.1 (by omega : 0< B.N (B.rayOf a)) (B.nLe _) (show (B.sur a).val∈B.I.base.vertices from he ▸ hm)
  rw [← eq,B.anchored_ray hr hpos (hs.trans (B.nLe r)),B.pinned_ray hr hpos hs]
  refine ⟨fun e => ⟨by have := B.nLe r; omega,?_⟩,?_⟩
  · intro a he; have ha := B.ray_spec a; have ha' := B.lengths ha.1
    have rel := B.I.rpUnique ha.1 hr (by omega : 0< B.N (B.rayOf a)) (B.nLe _) hpos (hs.trans (B.nLe r)) ((congrArg Subtype.val he).trans eq.symm)
    have := B.N_eq ha.1 ha.2.1; omega
  · rintro ⟨h,hn⟩; by_cases sh : B.shift r
    · let a : B.missing := ⟨_,B.missing_end hr sh⟩; have re := B.ray_eq hr a rfl
      exact (hn a (Subtype.ext (by change B.I.rp (B.rayOf a) (B.N _)=_; rw [re,←h]; exact eq))).elim
    · exact h.trans (if_neg sh)

lemma edges_odd {e} (he : e∈B.I.innerEdges) : (e.1∈B.dom ∧ e.2∈B.dom ∧ Touch T e.1 e.2) ∨
    ∃ a : B.missing, e=(a.val,(B.sur a).val) ∨ e=((B.sur a).val,a.val) := by
  have hh := (mem_filter.mp he).1
  rcases B.I.inner_split he with hb|⟨r,hr,s,hs,either⟩
  · exact Or.inl ⟨B.I.model_base (edge_ends hb).1,B.I.model_base (edge_ends hb).2,Or.inl hh⟩
  by_cases h : s+1≤ B.N r
  · have h₁ := B.I.model_ray B.pos hr (show s≤ B.N r by omega); have h₂ := B.I.model_ray B.pos hr h
    rcases either with rfl|rfl; exacts [Or.inl ⟨h₁,h₂,Or.inl hh⟩,Or.inl ⟨h₂,h₁,Or.inl hh⟩]
  have sh : B.shift r := by by_contra! no; have hN : B.N r=T.k := if_neg no; omega
  have hN := B.N_eq hr sh; have es : s+1=T.k := by omega
  let a : B.missing := ⟨_,B.missing_end hr sh⟩; have re := B.ray_eq hr a rfl
  have eq : (B.sur a).val=B.I.rp r s := by change B.I.rp (B.rayOf a) (B.N _)=_; rw [re,show B.N r=s by omega]
  exact Or.inr ⟨a,by rw [eq]; change e=(B.I.rp r T.k,B.I.rp r s) ∨ e=(B.I.rp r s,B.I.rp r T.k); rw [← es]; exact either.symm⟩

def odd : Odd B.foot (B.I.bigMiddle B.pos) where
  sub := B.sub
  sur := B.sur
  inn := B.inn
  inj := by intro a b e; have eq := B.key_inj _ _ e; exact Subtype.ext ((B.ray_spec a).2.2.symm.trans ((congrArg (fun r => B.I.rp r T.k) eq).trans (B.ray_spec b).2.2))
  leaf a := B.short_leaf (B.ray_spec a).1
  inter a := by
    rw [B.Dleaf]; have sp := B.ray_spec a; have ha := B.lengths sp.1; have hh := B.N_eq sp.1 sp.2.1
    exact fun h => (by have := (B.pinned_ray sp.1 (by omega : 0< B.A (B.rayOf a)) ha.2.1).mp h; omega)
  near a := by
    have sp := B.ray_spec a; have h := B.N_eq sp.1 sp.2.1; have e := B.I.rayTouch sp.1 (show B.A (B.rayOf a)< T.k by omega)
    rw [h.1] at e; exact e
  missing a := by have sp := B.ray_spec a; rw [← sp.2.2,B.I.endRay B.pos sp.1]; exact B.anchor_end sp.1
  actual := B.actual_short
  edges _ := B.edges_odd

end
end PP.PL.Shape
