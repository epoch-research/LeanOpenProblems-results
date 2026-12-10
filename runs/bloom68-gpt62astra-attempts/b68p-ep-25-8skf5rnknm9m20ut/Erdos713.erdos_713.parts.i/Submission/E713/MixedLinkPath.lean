import Submission.E713.MixedLinkDefs

/-! # The deleted-cube lift and the longest-path certificate

At a site of positive degree choose a longest clean path *ending there*.
Every edge to a site of no larger rank introduces a label on this path.
Thus one hitting set per site suffices; no comparison with a residual degree is needed.
-/
namespace E713.MixedLink
open Finset
open scoped BigOperators Classical
noncomputable section
set_option linter.unusedSectionVars false
variable {X Y : Type*} [Fintype X] [Fintype Y] {d : Data X Y} {K L b : ℕ}

/-- Slots 0,...,5 are the path positions in reverse order; 6,7 are the two hubs. -/
private def gateSlot (g : Gate) : Fin 8 :=
  if g.1 = 0 then ![4,3,6,5] g.2 else ![7,2,1,0] g.2

/-- First the two terminals, then the spokes alternating with the middle labels,
from the end back to the start. State `(j,i)` is between gates `i-1` and `i`. -/
private def anchorSlot : Anchor → Fin 13
  | .inl (j,i) => if j = 0 then ![11,9,8,12] i else ![2,6,5,3] i
  | .inr i => ![10,7,4,1,0] i
private def coord (k : Fin 8) (i : Fin 2) : Fin 16 := ⟨2*k.val+i.val, by omega⟩
private def witnessSlot (w : Witness) := coord (gateSlot w.1) w.2
private def table : List (Fin 8 × Fin 13) :=
  [(0,2),(0,3),(0,0), (1,4),(1,3),(1,5), (2,6),(2,5),(2,7),
   (3,8),(3,7),(3,9), (4,10),(4,9),(4,11), (5,12),(5,11),(5,1),
   (6,12),(6,8),(6,4), (7,10),(7,6),(7,2)]

private lemma slots_correct : ∀ a g, AtGate a g → (gateSlot g, anchorSlot a) ∈ table := by
  let inst (a : Anchor) (g : Gate) : Decidable (AtGate a g) := by
    cases a <;> unfold AtGate <;> infer_instance
  decide
private lemma anchorSlot_inj : Function.Injective anchorSlot := by
  unfold Function.Injective; decide
private lemma witnessSlot_inj : Function.Injective witnessSlot := by
  unfold Function.Injective; decide

private theorem table_lift (x : Fin 16 ↪ X) (z : Fin 13 ↪ Y)
    (ht : ∀ e ∈ table, z e.2 ∈ d.N (x (coord e.1 0), x (coord e.1 1))) : ¬ d.Free := by
  intro hf
  apply hf
  refine ⟨⟨fun w ↦ x (witnessSlot w), x.injective.comp witnessSlot_inj⟩,
    ⟨fun a ↦ z (anchorSlot a), z.injective.comp anchorSlot_inj⟩, ?_⟩
  intro a g i hag
  obtain ⟨h0,h1⟩ := (mem_N _).mp (ht _ (slots_correct a g hag))
  fin_cases i <;> assumption

/-- The path carries the complete list of physical labels used so far, including
both hubs. Each step swaps own and opposite hub. -/
inductive Trail (d : Data X Y) : Site X Y → ℕ → List X → List Y → Prop
  | start {p : Site X Y} (hg : Good d p)
      (hx : [p.a.1,p.a.2,p.u.1,p.u.2,p.v.1,p.v.2].Nodup) :
      Trail d p 0 [p.a.1,p.a.2,p.u.1,p.u.2,p.v.1,p.v.2] [p.h]
  | step {p n xs ys y t B} (old : Trail d p n xs ys) (edge : Ext d p y t B)
      (hx : (B.1 :: B.2 :: xs).Nodup) (hy : (t :: y :: ys).Nodup) :
      Trail d (p.flip t B) (n+1) (B.1 :: B.2 :: xs) (t :: y :: ys)

theorem Trail.labels {p n xs ys} (w : Trail d p n xs ys) :
    xs.length = 6+2*n ∧ ys.length = 1+2*n ∧ xs.Nodup ∧ ys.Nodup := by
  induction w with
  | start hg hx => simp [hx]
  | step _ _ hx hy ih => simp [ih.1,ih.2.1,hx,hy,Nat.mul_succ,Nat.add_assoc]

private lemma fresh {Z : Type*} (s : Finset Z) (ys : List Z) (h : ys.length < s.card) :
    ∃ z ∈ s, z ∉ ys := by
  simpa using exists_mem_notMem_of_card_lt_card (ys.toFinset_card_le.trans_lt h)

private lemma terminals (bd : Bounds d K L b) {A B : Pair X} (ha : A ∈ d.W) (hb : B ∈ d.W)
    {ys : List Y} (hy : ys.Nodup) (hlen : ys.length = 11) :
    ∃ z0 z5, z0 ∈ d.N A ∧ z5 ∈ d.N B ∧ (z5 :: z0 :: ys).Nodup := by
  have := bd.large
  have := (bd.layer _ ha).1
  have := (bd.layer _ hb).1
  obtain ⟨z0,h0,n0⟩ := fresh (d.N A) ys (by omega)
  obtain ⟨z5,h5,n5⟩ := fresh (d.N B) (z0 :: ys) (by simp only [List.length_cons]; omega)
  exact ⟨z0,z5,h0,h5,List.nodup_cons.mpr ⟨n5,List.nodup_cons.mpr ⟨n0,hy⟩⟩⟩

/-- A clean five-step walk realizes all 48 designated adjacencies, with distinct
private terminals selected only after the path is fixed. -/
theorem Trail.five {p xs ys} (w : Trail d p 5 xs ys) (bd : Bounds d K L b) : ¬ d.Free := by
  have ⟨_,len,hx,hy⟩ := w.labels
  cases w with | step w e5 _ _ =>
   cases w with | step w e4 _ _ =>
    cases w with | step w e3 _ _ =>
     cases w with | step w e2 _ _ =>
      cases w with | step w e1 _ _ =>
       cases w with | start hg _ =>
        obtain ⟨z0,z5,h0,h5,hy'⟩ := terminals bd ((mem_F _).mp hg.aF).1
          ((mem_F _).mp ((mem_turn _).mp e5.turnB).2.1).1 hy len
        have ha := ((mem_F d).mp hg.aF).2
        have hu := ((mem_F d).mp hg.uF).2
        obtain ⟨a1,b1,c1,d1⟩ := e1.incidences
        obtain ⟨a2,b2,c2,d2⟩ := e2.incidences
        obtain ⟨a3,b3,c3,d3⟩ := e3.incidences
        obtain ⟨a4,b4,c4,d4⟩ := e4.incidences
        obtain ⟨a5,b5,c5,d5⟩ := e5.incidences
        apply table_lift ⟨_,List.nodup_iff_injective_get.mp hx⟩
          ⟨_,List.nodup_iff_injective_get.mp hy'⟩
        intro e he
        simp only [table,List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

def Data.rank (d : Data X Y) (p : Site X Y) : ℕ :=
  Nat.findGreatest (fun n ↦ ∃ xs ys, Trail d p n xs ys) 5

private theorem Good.start {p : Site X Y} (hg : Good d p) (bd : Bounds d K L b) :
    ∃ xs ys, Trail d p 0 xs ys := by
  refine ⟨_,_,.start hg ?_⟩
  have := bd.distinct _ ((mem_F _).mp hg.aF).1
  have := bd.distinct _ ((mem_F _).mp hg.uF).1
  have := bd.distinct _ hg.vW
  obtain ⟨_,_,_,_⟩ := sep_iff.mp hg.au
  obtain ⟨_,_,_,_⟩ := sep_iff.mp hg.av
  obtain ⟨_,_,_,_⟩ := sep_iff.mp hg.uv
  simp_all

/-- Cover just the extensions towards sites of no larger rank. Reversibility
ensures these cover every unoriented edge at least once. -/
theorem blockers (hf : d.Free) (bd : Bounds d K L b) (p : Site X Y) :
    ∃ (Z : Finset X) (P : Finset Y), Z.card ≤ 29 ∧ P.card ≤ 29 ∧
    ∀ y t B, Ext d p y t B → d.rank (p.flip t B) ≤ d.rank p →
      B.1 ∈ Z ∨ B.2 ∈ Z ∨ y ∈ P ∨ t ∈ P := by
  by_cases hg : Good d p
  · obtain ⟨xs,ys,w⟩ : ∃ xs ys, Trail d p (d.rank p) xs ys :=
      Nat.findGreatest_spec (P := fun n ↦ ∃ xs ys, Trail d p n xs ys) (Nat.zero_le 5) (hg.start bd)
    have hr : d.rank p < 5 := by
      have hle : d.rank p ≤ 5 := Nat.findGreatest_le _
      have hne : d.rank p ≠ 5 := fun he ↦ (he ▸ w : Trail d p 5 xs ys).five bd hf
      omega
    obtain ⟨lx,ly,hx,hy⟩ := w.labels
    refine ⟨xs.toFinset,ys.toFinset,xs.toFinset_card_le.trans (by omega),
      ys.toFinset_card_le.trans (by omega),?_⟩
    intro y t B e hr'
    by_contra! miss
    simp only [List.mem_toFinset] at miss
    have bne := bd.distinct _ ((mem_F _).mp ((mem_turn _).mp e.turnB).2.1).1
    have tne := d.I.ne_of_adj ((mem_turn _).mp e.turnB).1.2.1
    have w' := w.step e (by simp [hx,bne,miss.1,miss.2.1])
      (by simp [hy,tne,miss.2.2.1,miss.2.2.2])
    have hh : d.rank p + 1 ≤ d.rank (p.flip t B) :=
      Nat.le_findGreatest (P := fun n ↦ ∃ xs ys, Trail d (p.flip t B) n xs ys) (Nat.succ_le_of_lt hr) ⟨_,_,w'⟩
    omega
  · exact ⟨∅,∅,by simp,by simp,fun _ _ _ e _ ↦ (hg e.good).elim⟩

end
end E713.MixedLink
