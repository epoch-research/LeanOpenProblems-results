import Submission.EGThinShore

/-! # Geometric recursion for the standalone thinning bound -/
namespace EG.Thin
open Finset
variable {V : Type*} [DecidableEq V]

/-- The two cut inequalities give twice the internal degree in spare spokes. -/
theorem spare_cut (E : Edges V) {A B X Y : Finset V} (hs : X∪Y=A) (hd : Disjoint X Y)
    (first : ∀ v ∈ A, (nbr E A v).card ≤ (nbr E B v).card)
    (second : ∀ v ∈ X, (nbr (inside E A) X v).card ≤ (nbr (inside E A) Y v).card) :
    ∀ v ∈ X, 2*(nbr (inside E X) X v).card ≤ (nbr (cross E X B) B v).card := by
  intro v hv; have hx : X ⊆ A := hs ▸ subset_union_left; have hy : Y ⊆ A := hs ▸ subset_union_right
  have eqn (C : Finset V) (hc : C ⊆ A) : nbr (inside E A) C v = nbr E C v := by
    ext w; have := @hc w; simp [hx hv]; tauto
  have h := second v hv; rw [eqn X hx,eqn Y hy] at h
  have split : nbr E A v = nbr E X v ∪ nbr E Y v := by ext; rw [←hs]; simp; tauto
  have dis : Disjoint (nbr E X v) (nbr E Y v) := hd.mono (filter_subset ..) (filter_subset ..)
  have tot := first v (hx hv); rw [split,card_union_of_disjoint dis] at tot
  rw [nbr_inside E hv, nbr_cross (B := B) E hv]; omega

set_option maxHeartbeats 2000000 in
theorem merge {E : Edges V} {S X Y B : Finset V} (hE : On E S) (hs : (X∪Y)∪B=S)
    (hxy : Disjoint X Y) (hxb : Disjoint X B) (hyb : Disjoint Y B)
    {w x y z a b c d : ℕ}
    (px : Partial (inside E X ∪ cross E X B) w a) (py : Partial (inside E Y ∪ cross E Y B) x b)
    (pb : Partial (inside E B) y c) (pc : Partial (cross E X Y) z d) : Partial E (w+x+y+z) (a+b+c+d) := by
  let U := inside E X ∪ cross E X B
  let T := inside E Y ∪ cross E Y B
  have dis (u : V) : (u∈X → u∉Y) ∧ (u∈X → u∉B) ∧ (u∈Y → u∉B) :=
    ⟨fun h ↦ disjoint_left.mp hxy h,fun h ↦ disjoint_left.mp hxb h,fun h ↦ disjoint_left.mp hyb h⟩
  have ut : Disjoint U T := disjoint_left.mpr (by intro e; induction e using Sym2.inductionOn with | _ u v =>
    have h₁ := dis u; have h₂ := dis v; simp only [U,T,mem_union,mem_inside,mem_cross]; tauto)
  have ub : Disjoint (U∪T) (inside E B) := disjoint_left.mpr (by intro e; induction e using Sym2.inductionOn with | _ u v =>
    have h₁ := dis u; have h₂ := dis v; simp only [U,T,mem_union,mem_inside,mem_cross]; tauto)
  have uc : Disjoint (U∪T∪inside E B) (cross E X Y) := disjoint_left.mpr (by intro e; induction e using Sym2.inductionOn with | _ u v =>
    have h₁ := dis u; have h₂ := dis v; simp only [U,T,mem_union,mem_inside,mem_cross]; tauto)
  have he : U∪T∪inside E B∪cross E X Y = E := by
    apply edge_ext; intro u v; have ends (he : s(u,v)∈E) := hE _ _ he
    rw [←hs] at ends; simp only [U,T,mem_union,mem_inside,mem_cross] at ends ⊢; tauto
  exact he ▸ (((px.join py ut).join pb ub).join pc uc)

private theorem restore {P C : Edges V} (hc : C ⊆ P) {a b m n : ℕ} (p : Partial (P\C) a m) (q : Partial C b n) : Partial P (a+b) (m+n) :=
  sdiff_union_of_subset hc ▸ p.join q (disjoint_left.mpr (fun _ hh ↦ (mem_sdiff.mp hh).2))

/-- With a threshold `t` satisfying the two elementary numeric bounds, even a graph of
arbitrarily large order and maximum degree `M` can be reduced to `1024*t*|S|` edges at
linear cost. Calls on matching marks do not require a hereditary property of the remainder. -/
theorem at_threshold (bip : BipBound V) (t M : ℕ) (hM : 0<M) (ht : 256 ≤ t)
    (hnum : 4*(8*t*(16*M)) ≤ 4^t) (hexp : ((16*M:ℕ):ℝ)^2 ≤ Real.exp ((t:ℝ)/8))
    (E : Edges V) (S : Finset V) (hE : On E S) (bd : ∀ v, (nbr E S v).card ≤ M) :
    Partial E (100000*S.card) (1024*t*S.card) := by
  classical
  by_cases hz : S=∅
  · subst S; have he : E = ∅ := edge_ext (by intro x y; have hh := fun he ↦ (hE x y he).1; simp at hh; simp [hh])
    subst E; simpa using Partial.ofPack (V:=V) Pack.empty
  have hn := card_pos.mpr (nonempty_iff_ne_empty.mpr hz)
  obtain ⟨A,B,hs,hd,hba,first,_⟩ := max_cut E S hE
  obtain ⟨X,Y,hA,hxy,_,sx,sy⟩ := max_cut (inside E A) A (on_inside hE A)
  have hxa : X ⊆ A := hA ▸ subset_union_left
  have hya : Y ⊆ A := hA ▸ subset_union_right
  have has : A ⊆ S := hs ▸ subset_union_left
  have hbs : B ⊆ S := hs ▸ subset_union_right
  have hbnd {C : Edges V} {Z : Finset V} (hC : C ⊆ E) (hZ : Z ⊆ S) (v : V) : (nbr C Z v).card ≤ M :=
    (card_le_card (nbr_mono hC hZ v)).trans (bd v)
  obtain ⟨TX,hTX,hTXn,CX,hCX,honX,px⟩ := shore bip X B (inside E X) (cross E X B) t M hM ht hnum hexp
    (hd.mono_left hxa) (on_inside hE X) (across_cross E X B) (spare_cut E hA hxy first sx)
    (fun v _ ↦ hbnd (cross_sub ..) hbs v) (fun b ↦ hbnd (cross_sub ..) (hxa.trans has) b)
  obtain ⟨TY,hTY,hTYn,CY,hCY,honY,py⟩ := shore bip Y B (inside E Y) (cross E Y B) t M hM ht hnum hexp
    (hd.mono_left hya) (on_inside hE Y) (across_cross E Y B) (spare_cut E (union_comm X Y ▸ hA) hxy.symm first sy)
    (fun v _ ↦ hbnd (cross_sub ..) hbs v) (fun b ↦ hbnd (cross_sub ..) (hya.trans has) b)
  have hcs : A.card+B.card=S.card := (card_union_of_disjoint hd).symm.trans (congrArg Finset.card hs)
  have hca : X.card+Y.card=A.card := (card_union_of_disjoint hxy).symm.trans (congrArg Finset.card hA)
  have hxlt : TX.card < S.card := by omega
  have hylt : TY.card < S.card := by omega
  have hblt : B.card < S.card := by omega
  have cx := at_threshold bip t M hM ht hnum hexp CX TX honX (hbnd (hCX.trans (cross_sub ..)) ((hTX.trans hxa).trans has))
  have cy := at_threshold bip t M hM ht hnum hexp CY TY honY (hbnd (hCY.trans (cross_sub ..)) ((hTY.trans hya).trans has))
  have cb := at_threshold bip t M hM ht hnum hexp (inside E B) B (on_inside hE _) (hbnd (cross_sub ..) hbs)
  have pc := Partial.ofPack (bip (cross E X Y) X Y hxy (across_cross E X Y))
  have p := merge hE (hA ▸ hs) hxy (hd.mono_left hxa) (hd.mono_left hya)
    (restore (hCX.trans subset_union_left) px cx) (restore (hCY.trans subset_union_left) py cy) cb pc
  apply p.mono (by omega)
  have hscaled : 256*X.card+1024*TX.card+256*Y.card+1024*TY.card+1024*B.card ≤ 1024*S.card := by omega
  have hh := Nat.mul_le_mul_left t hscaled
  simpa only [Nat.mul_add, Nat.mul_left_comm t, Nat.add_zero, Nat.add_assoc, Nat.mul_assoc] using hh
termination_by S.card

end EG.Thin
