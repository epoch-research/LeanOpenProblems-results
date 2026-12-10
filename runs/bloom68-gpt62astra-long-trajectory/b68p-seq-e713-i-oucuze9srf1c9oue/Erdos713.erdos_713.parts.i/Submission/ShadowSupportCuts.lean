import Submission.ShadowSupportBasic
import Submission.ShadowSupportSampling
import Submission.ShadowSupportDetour

/-! Exterior square and hexagon certificates on a single three-coloring
of the original host. The colors constrain membership, not an allocation
made by the marked-lift theorem. -/
namespace Shadow713.Support
open Finset Function SimpleGraph
noncomputable section
variable {V : Type*} {G : SimpleGraph V}

private def Across (c : V → Fin 3) (x y : V) :=
  (c x = 0 ∧ c y = 1) ∨ (c x = 1 ∧ c y = 0)

/-- All the edges between the two active colors. -/
def cross (G : SimpleGraph V) (c : V → Fin 3) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ Across c x y
  symm := ⟨fun _ _ ⟨h,hc⟩ ↦ ⟨h.symm,hc.elim (fun e ↦ Or.inr e.symm) (fun e ↦ Or.inl e.symm)⟩⟩
  loopless := ⟨fun _ h ↦ h.1.ne rfl⟩

theorem cross_le {c : V → Fin 3} : cross G c ≤ G := fun _ _ h ↦ h.1

private theorem cross_active {c : V → Fin 3} {x y : V} (h : (cross G c).Adj x y) : c x ≠ 2 ∧ c y ≠ 2 := by
  rcases h.2 with ⟨hx,hy⟩|⟨hx,hy⟩ <;> rw [hx,hy] <;> decide

/-- Keep an edge only with an actual completely exterior alternate. -/
def sqKeep (G : SimpleGraph V) (c : V → Fin 3) : SimpleGraph V where
  Adj x y := (cross G c).Adj x y ∧ ∃ i j, c i = 2 ∧ c j = 2 ∧ Path3 G x i j y
  symm := ⟨fun _ _ ⟨h,i,j,hi,hj,hp⟩ ↦ ⟨h.symm,j,i,hj,hi,reverse3 hp⟩⟩
  loopless := ⟨fun _ h ↦ h.1.ne rfl⟩

theorem sqKeep_le {c : V → Fin 3} : sqKeep G c ≤ G := fun _ _ h ↦ h.1.1

private theorem triple_inj {a b c : V} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    Injective ![a,b,c] := by
  intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | (dsimp at h; solve_by_elim [False.elim,Ne.symm])

/-- The alternate replaces the actual first segment of the flagged join,
not a prescribed one. The third interior is the original flag middle. -/
theorem sq_restore {c : V → Fin 3} (f : ClosedLift (sqKeep G c)) : J ⊑ G := by
  have ha := f.flags 20
  obtain ⟨e,i,j,ci,cj,hp⟩ := ha.1
  change Path3 G (f.role 6) i j (f.mid 20) at hp
  obtain ⟨ex,ei,ej,_,_,im⟩ := hp
  obtain ⟨hr,hm⟩ := active f (P := fun v ↦ c v ≠ 2) (by intro x y h; exact cross_active h.1)
  apply restore f sqKeep_le ![i,j,f.mid 20] (triple_inj ei.ne im ej.ne) _ _ ex ei ej (sqKeep_le ha.2)
  · intro u j'; fin_cases j'
    · exact fun h ↦ hr u ((congrArg c h).trans ci)
    · exact fun h ↦ hr u ((congrArg c h).trans cj)
    · exact f.disjoint u 20
  · intro u j'; fin_cases j'
    · exact fun h ↦ hm u ((congrArg c h).trans ci)
    · exact fun h ↦ hm u ((congrArg c h).trans cj)
    · exact f.injMid.ne u.2

variable [Fintype V]

theorem sq_sample (G : SimpleGraph V) : ∃ c : V → Fin 3,
    ((sqDarts G).card : ℝ)/81 ≤ (darts (sqKeep G c)).card := by
  classical
  obtain ⟨c,hc⟩ := sample (sqDarts G) ![0,1,2,2] (fun c e ↦ (sqKeep G c).Adj e.1 e.2) (by
    rintro ⟨x,y⟩ he; obtain ⟨he,i,j,hp⟩ := mem_filter.mp he
    have e := mem_darts.mp he
    obtain ⟨xi,ij,jy,xy,xj,iy⟩ := hp
    refine ⟨![x,y,i,j],?_,?_⟩
    · have h₁ := xi.ne; have h₂ := ij.ne; have h₃ := jy.ne
      intro s t h; fin_cases s <;> fin_cases t <;> first | rfl | (dsimp at h; solve_by_elim [False.elim,Ne.symm])
    · intro c h; exact ⟨⟨e,Or.inl ⟨h 0,h 1⟩⟩,i,j,h 2,h 3,xi,ij,jy,xy,xj,iy⟩)
  norm_num at hc
  refine ⟨c,hc.trans ?_⟩; exact_mod_cast card_le_card (t := darts (sqKeep G c)) (fun e he ↦ mem_darts.mpr (mem_filter.mp he).2)

/-- Both ends have active color 0, the short join exists through color 1,
and the three interiors of an actual four-path have color 2. -/
def hexMark (G : SimpleGraph V) (c : V → Fin 3) (x y : V) :=
  c x = 0 ∧ c y = 0 ∧ (∃ i, c i = 1 ∧ G.Adj x i ∧ G.Adj y i) ∧
    ∃ h z m, c h = 2 ∧ c z = 2 ∧ c m = 2 ∧ Path4 G x h z m y

open Classical in
def hexRel (G : SimpleGraph V) (c : V → Fin 3) := univ.filter fun e : V × V ↦ hexMark G c e.1 e.2

theorem hexRel_symm {c : V → Fin 3} {x y : V} (he : (x,y) ∈ hexRel G c) : (y,x) ∈ hexRel G c := by
  classical
  obtain ⟨cx,cy,⟨i,ci,xi,yi⟩,h,z,m,ch,cz,cm,hp⟩ := (mem_filter.mp he).2
  exact mem_filter.mpr ⟨mem_univ _,cy,cx,⟨i,ci,yi,xi⟩,m,z,h,cm,cz,ch,reverse4 hp⟩

theorem hexRel_valid {c : V → Fin 3} {x y : V} (he : (x,y) ∈ hexRel G c) :
    x ≠ y ∧ ∃ i, (cross G c).Adj x i ∧ (cross G c).Adj y i := by
  classical
  obtain ⟨cx,cy,⟨i,ci,xi,yi⟩,h,z,m,_,_,_,hp⟩ := (mem_filter.mp he).2
  exact ⟨hp.2.2.2.2.1,i,⟨xi,Or.inl ⟨cx,ci⟩⟩,yi,Or.inl ⟨cy,ci⟩⟩

theorem hex_restore {c : V → Fin 3} (f : ClosedLift (cross G c)) (he : (f.role 6,f.role 13) ∈ hexRel G c) : J ⊑ G := by
  classical
  obtain ⟨_,_,_,i,z,m,ci,cz,cm,hp⟩ := (mem_filter.mp he).2
  obtain ⟨ai,iz,zm,mb,_,_,_,im,_,_⟩ := hp
  obtain ⟨hr,hm⟩ := active f (P := fun v ↦ c v ≠ 2) (by intro x y h; exact cross_active h)
  apply restore f cross_le ![i,z,m] (triple_inj iz.ne im zm.ne) _ _ ai iz zm mb.symm
  · intro u j; fin_cases j <;> exact fun h ↦ hr u ((congrArg c h).trans (by assumption))
  · intro u j; fin_cases j <;> exact fun h ↦ hm u ((congrArg c h).trans (by assumption))

theorem hex_sample (G : SimpleGraph V) : ∃ c : V → Fin 3,
    ((hexPairs G).card : ℝ)/729 ≤ (hexRel G c).card := by
  classical
  obtain ⟨c,hc⟩ := sample (hexPairs G) ![0,0,1,2,2,2] (fun c e ↦ hexMark G c e.1 e.2) (by
    rintro ⟨x,y⟩ he
    obtain ⟨h,z,m,i,hp,xi,yi,ih,iz,im⟩ := (mem_filter.mp he).2
    obtain ⟨xh,hz,zm,my,xy,xz,xm,hm,hy,zy⟩ := hp
    refine ⟨![x,y,i,h,z,m],?_,?_⟩
    · have h₁ := xh.ne; have h₂ := hz.ne; have h₃ := zm.ne; have h₄ := my.ne; have h₅ := xi.ne; have h₆ := yi.ne
      intro s t e; fin_cases s <;> fin_cases t <;> first | rfl | (dsimp at e; solve_by_elim [False.elim,Ne.symm])
    · intro c hc
      exact ⟨hc 0,hc 1,⟨i,hc 2,xi,yi⟩,h,z,m,hc 3,hc 4,hc 5,xh,hz,zm,my,xy,xz,xm,hm,hy,zy⟩)
  norm_num at hc
  refine ⟨c,hc.trans ?_⟩; exact_mod_cast card_le_card (t := hexRel G c) (fun e he ↦ mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2⟩)

end
end Shadow713.Support
