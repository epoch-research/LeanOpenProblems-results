import Submission.Erdos571.DualLiftSlots

/-! Lift specified representatives. Old roles need not be incident to any
edge: each is read from a terminal witness of its own. -/
namespace E571Work.Dual.Lift
open Finset Function
noncomputable section
open scoped Classical
variable {U E V M : Type} {s L : ℕ} {H : Host V M} {P Q : V} {Y : Finset (Window V s)}

def termAt (p : Window V s) (t : Bool) := if t then Window.right p else Window.left p
def pole (P Q : V) (t : Bool) := if t then Q else P
def termPos (s : ℕ) (t : Bool) : Fin (s+4) := if t then rightPos s else 1
def polePos (s : ℕ) (t : Bool) : Fin (s+4) := if t then Fin.last (s+3) else 0

lemma termPos_ne_polePos (s : ℕ) (t b : Bool) : termPos s t ≠ polePos s b := by
  cases t <;> cases b <;> simp [termPos,polePos,rightPos,Fin.ext_iff]

lemma inner_ne_termPos (i : Fin s) (t : Bool) : innerPos i ≠ termPos s t := by
  intro he; have h := congrArg Fin.val he
  cases t <;> simp [termPos,rightPos] at h; omega

lemma inner_ne_polePos (i : Fin s) (t : Bool) : innerPos i ≠ polePos s t := by
  intro he; have h := congrArg Fin.val he
  cases t <;> simp [polePos] at h; omega

variable (S : Slots H P Q Y)
include S

lemma term_tag {p : Window V s} (hp : p ∈ Y) (b : Bool) : S.vertex (termAt p b) = termPos s b := by
  cases b <;> apply S.position _ hp

lemma pole_tag (hY : Cut H P Q L Y) (hne : Y.Nonempty) (b : Bool) : S.vertex (pole P Q b) = polePos s b := by
  obtain ⟨p,hp⟩ := hne; cases b
  · exact (congrArg S.vertex (hY.start p hp).symm).trans (S.position _ hp _)
  · exact (congrArg S.vertex (hY.stop p hp).symm).trans (S.position _ hp _)

lemma pole_mark_tag {p : Window V s} (hp : p ∈ Y) (b : Bool) {c : M}
    (hc : c ∈ H.marks (pole P Q b) (termAt p b)) : S.mark c = if b then 2 else 0 := by
  cases b
  · exact S.leftMark p hp c hc
  · exact S.rightMark p hp c hc

lemma terminal_clean {p q : Window V s} (hp : p ∈ Y) (hq : q ∈ Y) (a b : Bool)
    (hn : termAt p a ≠ termAt q b) : Disjoint (H.marks (pole P Q a) (termAt p a))
      (H.marks (pole P Q b) (termAt q b)) := by
  cases a <;> cases b
  · exact S.leftClean p hp q hq hn
  · exact disjoint_left.mpr fun c hc hc' ↦ (by decide : (0 : Fin 3) ≠ 2)
      ((S.leftMark _ hp _ hc).symm.trans (S.rightMark _ hq _ hc'))
  · exact disjoint_left.mpr fun c hc hc' ↦ (by decide : (2 : Fin 3) ≠ 0)
      ((S.rightMark _ hp _ hc).symm.trans (S.leftMark _ hq _ hc'))
  · exact S.rightClean p hp q hq hn

/-- The reserved pole stars come from the terminal witnesses `q`; central
routes come from `w`. No further path choices or avoidance hypotheses. -/
theorem fit_of_windows [Fintype V] [Fintype U] (F : Frame U E)
    (hY : Cut H P Q L Y) (hne : Y.Nonempty)
    (q : U → Window V s) (hq : ∀ u, q u ∈ Y) (w : E → Window V s) (hw : ∀ e, w e ∈ Y)
    (hi : Injective (fun u ↦ termAt (q u) (F.side u)))
    (hl : ∀ e, Window.left (w e) = termAt (q (F.src e)) (F.side (F.src e)))
    (hr : ∀ e, Window.right (w e) = termAt (q (F.dst e)) (F.side (F.dst e)))
    (hc : Pairwise (fun e d ↦ Disjoint (Window.coreMarks H (w e)) (Window.coreMarks H (w d)))) :
    Fit (dual F s) H := by
  let old (u : U) := termAt (q u) (F.side u)
  let v : U ⊕ Bool → V := Sum.elim old (pole P Q)
  have inj : Injective v := by
    apply Sum.elim_injective.mpr; refine ⟨hi,?_,?_⟩
    · intro a b he; have he' := congrArg S.vertex he
      rw [pole_tag S hY hne,pole_tag S hY hne] at he'
      cases a <;> cases b <;> first | rfl | simp [polePos,Fin.ext_iff] at he'
    · intro u b he; have he' := congrArg S.vertex he
      change S.vertex (termAt (q u) _) = S.vertex (pole P Q b) at he'
      rw [term_tag S (hq u),pole_tag S hY hne] at he'; exact termPos_ne_polePos _ _ _ he'
  have col (z : U ⊕ Bool) : H.side (v z) = sideD F s (.inl z) := by
    rcases z with u|b
    · cases h : F.side u <;> simp [v,old,termAt,h,sideD,side_left hY (hq u),side_right hY (hq u)]
    · cases b <;> simp [v,pole,sideD,hY.side,side_stop hY hne]
  have adj (u : U) : H.G.Adj (v (.inr (F.side u))) (v (.inl u)) := by
    cases h : F.side u
    · simpa [v,old,pole,termAt,h] using leftAdj hY (hq u)
    · simpa [v,old,pole,termAt,h] using rightAdj hY (hq u)
  -- Only the routed-fit lemma is used. Its skeleton needs no spare routes
  -- (`h = 0`), since every central route has already been specified by `w`.
  let sk : Large.Skeleton F s H 0 := ⟨v,inj,col,adj,
    fun u u' hn ↦ terminal_clean S (hq u) (hq u') _ _ (hi.ne hn),
    fun _ ↦ ⟨Fin.elim0,fun i ↦ i.elim0,fun i ↦ i.elim0⟩⟩
  let r (e : E) := Window.central (w e)
  apply Large.fit_of_routing sk r _ (by simpa only [r,central_bag] using hc)
  intro e
  have good := central_good (hY.good _ (hw e))
  refine ⟨⟨mem_filter.mpr ⟨mem_univ _,good.1,hl e,hr e⟩,good⟩,?_⟩
  apply disjoint_left.mpr; rintro (x|c) hm hres
  · obtain ⟨i,rfl⟩ := (Large.inl_mem_bag ..).mp hm
    obtain ⟨z,hz⟩ : ∃ z, sk.v z = r e (Large.innerPos i) := by simpa [Large.Skeleton.reserve] using hres
    have he := congrArg S.vertex hz
    change S.vertex (v z) = S.vertex (w e (innerPos i)) at he; rw [S.position _ (hw e)] at he
    rcases z with u|b
    · change S.vertex (termAt _ _) = _ at he; rw [term_tag S (hq u)] at he; exact inner_ne_termPos _ _ he.symm
    · change S.vertex (pole P Q b) = _ at he; rw [pole_tag S hY hne] at he; exact inner_ne_polePos _ _ he.symm
  · obtain ⟨i,hi⟩ := (Large.inr_mem_bag ..).mp hm
    obtain ⟨u,hu⟩ : ∃ u, c ∈ sk.poleLab u := by simpa [Large.Skeleton.reserve] using hres
    have he := pole_mark_tag S (hq u) (F.side u) hu
    rw [S.midMark _ (hw e) i c hi] at he
    split at he
    · exact (by decide : (1 : Fin 3) ≠ 2) he
    · exact (by decide : (1 : Fin 3) ≠ 0) he

end
end E571Work.Dual.Lift
