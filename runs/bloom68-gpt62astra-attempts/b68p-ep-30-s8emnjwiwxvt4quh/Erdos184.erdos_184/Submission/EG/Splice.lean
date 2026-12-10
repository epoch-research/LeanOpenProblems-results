import Submission.EG.RouteDefs

/-! # Splicing routed cuts into a bounded family of tracks

Tracks available at the start of a level lie in single child cells. A bridge
consumes an end in an even child and a start in its odd sibling. We keep the
joined tracks out of the stock used for the remaining bridges of the level.
-/

namespace EG184
open SimpleGraph Finset
open scoped Classical

namespace Splice
variable {V : Type*}

/-- Invariant before processing level `l`. -/
private def Ready (x : V → ℕ) (l : ℕ) (t : Track V) : Prop :=
  t.Nice x ∧ ∀ v ∈ t.vs, cell x l v = cell x l t.src

private theorem parent_cell (x : V → ℕ) (l : ℕ) (v : V) :
    cell x (l+1) v = cell x l v / 2 := by
  simp [cell, pow_succ, Nat.div_div_eq_div_mul]

private theorem ready_up {x : V → ℕ} {l : ℕ} {t : Track V} (ht : Ready x l t) :
    Ready x (l+1) t :=
  ⟨ht.1, fun v hv => by simp only [parent_cell, ht.2 v hv]⟩

private def join (p q : Track V) : Track V := ⟨p.src, p.rest ++ q.vs⟩

private theorem join_vs (p q : Track V) : (join p q).vs = p.vs ++ q.vs := rfl
private theorem join_src (p q : Track V) : (join p q).src = p.src := rfl

private theorem join_dst (p q : Track V) : (join p q).dst = q.dst := by
  obtain ⟨a,L⟩ := p
  induction L generalizing a with
  | nil => exact List.getLastD_cons
  | cons b L ih => simpa only [join, Track.dst, List.cons_append, List.getLastD_cons] using ih b

private theorem join_arcs (p q : Track V) : (join p q).arcs = p.arcs ++ (p.dst,q.src) :: q.arcs := by
  obtain ⟨a,L⟩ := p
  induction L generalizing a with
  | nil => rfl
  | cons b L ih =>
    change (a,b) :: (join ⟨b,L⟩ q).arcs = (a,b) :: _
    rw [ih]; simp only [Track.dst, List.getLastD_cons]; rfl

/-- The two colorings can use the same four colors: every left coordinate
precedes every right coordinate. -/
private theorem nice_join {x : V → ℕ} {p q : Track V} (hp : p.Nice x) (hq : q.Nice x)
    (sep : ∀ v ∈ p.vs, ∀ w ∈ q.vs, x v < x w) : (join p q).Nice x := by
  classical
  obtain ⟨np,c,hc⟩ := hp
  obtain ⟨nq,d,hd⟩ := hq
  have disj (w : V) (hw : w ∈ q.vs) : w ∉ p.vs := fun hv => (lt_irrefl _ (sep w hv w hw))
  let col (v : V) := if v ∈ p.vs then c v else d v
  refine ⟨List.nodup_append.mpr ⟨np,nq,fun v hv w hw e => disj w hw (e ▸ hv)⟩, col, fun i => ?_⟩
  have hleft : p.vs.filter (fun v => col v == i) = p.vs.filter (fun v => c v == i) :=
    List.filter_congr fun v hv => by simp [col,hv]
  have hright : q.vs.filter (fun v => col v == i) = q.vs.filter (fun v => d v == i) :=
    List.filter_congr fun v hv => by simp [col,disj v hv]
  rw [join_vs, List.filter_append, hleft, hright, List.map_append, List.pairwise_append]
  refine ⟨hc i,hd i,?_⟩
  intro a ha b hb
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hb
  exact sep v (List.mem_filter.mp hv).1 w (List.mem_filter.mp hw).1

private theorem ready_join {x : V → ℕ} {l a : ℕ} {p q : Track V} (hp : Ready x l p)
    (hq : Ready x l q) (hL : cell x l p.src = 2*a) (hR : cell x l q.src = 2*a+1) :
    Ready x (l+1) (join p q) := by
  have left (v : V) (hv : v ∈ p.vs) := (hp.2 v hv).trans hL
  have right (v : V) (hv : v ∈ q.vs) := (hq.2 v hv).trans hR
  constructor
  · apply nice_join hp.1 hq.1
    intro v hv w hw
    apply Nat.lt_of_div_lt_div (c := 2^l)
    change cell x l v < cell x l w
    rw [left v hv,right w hw]; omega
  · intro v hv
    rw [join_src,parent_cell,parent_cell,hL]
    rw [join_vs] at hv
    rcases List.mem_append.mp hv with h | h
    · rw [left v h]
    · rw [right v h]; omega

/-- Count an endpoint in a bag using the indicated projection. -/
private def stock {T : Type*} [DecidableEq V] (g : T → V) (S : Multiset T) (v : V) :=
  (S.map g).count v

private theorem stock_cons {T : Type*} [DecidableEq V] (g : T → V) (t : T) (S : Multiset T) (v : V) :
    stock g (t ::ₘ S) v = stock g S v + if v = g t then 1 else 0 := by
  simp only [stock,Multiset.map_cons,Multiset.count_cons]

private theorem witness_of_stock {T : Type*} [DecidableEq V] {g : T → V} {S : Multiset T} {v : V}
    (h : 0 < stock g S v) : ∃ t ∈ S, g t = v :=
  Multiset.mem_map.mp (Multiset.count_pos.mp h)

private theorem arcs_cons (t : Track V) (F : Multiset (Track V)) :
    arcsOf (t ::ₘ F) = (t.arcs : Multiset _) + arcsOf F := Multiset.cons_bind ..

/-- Independent splices in any number of blocks at a fixed level. Only the
unconsumed child tracks are passed to the recursive call. -/
private theorem splice_bridges (x : V → ℕ) (l : ℕ) (B : Multiset (V × V)) (F : Multiset (Track V))
    (hB : ∀ e ∈ B, ∃ a, cell x l e.1 = 2*a ∧ cell x l e.2 = 2*a+1)
    (hF : ∀ t ∈ F, Ready x l t)
    (hEnd : ∀ v, leftAt x l v → stock Prod.fst B v ≤ stock Track.dst F v)
    (hStart : ∀ v, ¬leftAt x l v → stock Prod.snd B v ≤ stock Track.src F v) :
    ∃ D : Multiset (Track V), (∀ t ∈ D, Ready x (l+1) t) ∧ arcsOf D = arcsOf F + B ∧
      (∀ v, stock Track.dst D v + stock Prod.fst B v = stock Track.dst F v) ∧
      (∀ v, stock Track.src D v + stock Prod.snd B v = stock Track.src F v) := by
  classical
  induction B using Multiset.induction generalizing F with
  | empty =>
    exact ⟨F,fun t ht => ready_up (hF t ht),by simp,by simp [stock],by simp [stock]⟩
  | cons e B ih =>
    obtain ⟨a,hl,hr⟩ := hB e (Multiset.mem_cons_self ..)
    have hend := hEnd e.1 (by simp [leftAt,hl])
    have hstart := hStart e.2 (by simp [leftAt,hr])
    simp [stock_cons] at hend hstart
    obtain ⟨p,hp,hpd⟩ := witness_of_stock (show 0 < stock Track.dst F e.1 by omega)
    obtain ⟨q,hq,hqs⟩ := witness_of_stock (show 0 < stock Track.src F e.2 by omega)
    have hP := hF p hp
    have hQ := hF q hq
    have hpCell : cell x l p.src = 2*a := by
      rw [← hP.2 p.dst List.getLastD_mem_cons,hpd,hl]
    have hqCell : cell x l q.src = 2*a+1 := by rw [hqs,hr]
    have hqDst : cell x l q.dst = 2*a+1 := (hQ.2 q.dst List.getLastD_mem_cons).trans hqCell
    have hne : q ≠ p := by rintro rfl; omega
    obtain ⟨F',rfl⟩ := Multiset.exists_cons_of_mem hp
    obtain ⟨D,rfl⟩ := Multiset.exists_cons_of_mem ((Multiset.mem_cons.mp hq).resolve_left hne)
    have endSupply (v : V) (hv : leftAt x l v) : stock Prod.fst B v ≤ stock Track.dst D v := by
      have hn : v ≠ q.dst := by rintro rfl; simp [leftAt,hqDst] at hv
      have h := hEnd v hv
      simp only [stock_cons,hpd,if_neg hn,add_zero] at h
      omega
    have startSupply (v : V) (hv : ¬leftAt x l v) : stock Prod.snd B v ≤ stock Track.src D v := by
      have hn : v ≠ p.src := by rintro rfl; simp [leftAt,hpCell] at hv
      have h := hStart v hv
      simp only [stock_cons,hqs,if_neg hn,add_zero] at h
      omega
    obtain ⟨D',hD',hA,he,hs⟩ := ih D (fun b hb => hB b (Multiset.mem_cons_of_mem hb))
      (fun t ht => hF t (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem ht))) endSupply startSupply
    refine ⟨join p q ::ₘ D',Multiset.forall_mem_cons.mpr ⟨ready_join hP hQ hpCell hqCell,hD'⟩,?_,?_,?_⟩
    · simp only [arcs_cons, hA, join_arcs, ← Multiset.coe_add, ← Multiset.cons_coe, hpd, hqs,
        Prod.mk.eta]
      simp only [← Multiset.singleton_add]
      ac_rfl
    · intro v
      simp only [stock_cons,join_dst,hpd]
      rw [← he v]
      ac_rfl
    · intro v
      simp only [stock_cons,join_src,hqs]
      rw [← hs v]
      ac_rfl

/-- A vertex's stock in a union of blocks comes from its unique block. -/
private theorem stock_blocks {I T : Type*} [DecidableEq V] (A : Finset I) (P : I → Multiset T)
    (g : T → V) (key : V → I) (loc : ∀ i ∈ A, ∀ t ∈ P i, key (g t) = i)
    (v : V) (hv : key v ∈ A) : stock g (A.val.bind P) v = stock g (P (key v)) v := by
  unfold stock
  rw [Multiset.map_bind,Multiset.count_bind]
  change (∑ i ∈ A, ((P i).map g).count v) = _
  apply sum_eq_single_of_mem _ hv
  intro i hi hne
  apply Multiset.count_eq_zero_of_notMem
  intro hm
  obtain ⟨t,ht,he⟩ := Multiset.mem_map.mp hm
  exact hne ((loc i hi t ht).symm.trans (congrArg key he))

private def endChange [DecidableEq V] (C : CutOutput V) (v : V) : ℤ :=
  (endN C.runs v : ℤ) - bStart C v
private def startChange [DecidableEq V] (C : CutOutput V) (v : V) : ℤ :=
  (startN C.runs v : ℤ) - bEnd C v

private theorem stock_add {T : Type*} [DecidableEq V] (g : T → V) (D U : Multiset T) (v : V) :
    stock g (D + U) v = stock g D v + stock g U v := by simp [stock]

/-- Process all the blocks of a level, inserting the runs after the splices. -/
private theorem splice_level (x : V → ℕ) (l : ℕ) (A : Finset ℕ) (C : ℕ → CutOutput V)
    (valid : ∀ a, (C a).Valid x l a) (covered : ∀ v, cell x (l+1) v ∈ A)
    (F : Multiset (Track V)) (hF : ∀ t ∈ F, Ready x l t)
    (endSupply : ∀ v, bStart (C (cell x (l+1) v)) v ≤ endN F v)
    (startSupply : ∀ v, bEnd (C (cell x (l+1) v)) v ≤ startN F v) :
    ∃ F' : Multiset (Track V), (∀ t ∈ F', Ready x (l+1) t) ∧
      arcsOf F' = arcsOf F + A.val.bind (fun a => asset (C a)) ∧
      (∀ v, (endN F' v : ℤ) = endN F v + endChange (C (cell x (l+1) v)) v) ∧
      (∀ v, (startN F' v : ℤ) = startN F v + startChange (C (cell x (l+1) v)) v) := by
  classical
  let B := A.val.bind fun a => (C a).bridges
  let U := A.val.bind fun a => (C a).runs
  have bloc {a : ℕ} {e : V × V} (he : e ∈ (C a).bridges) :
      cell x (l+1) e.1 = a ∧ cell x (l+1) e.2 = a := by
    obtain ⟨h₁,h₂⟩ := (valid a).1 e he
    simp only [parent_cell,h₁,h₂]; omega
  have fromB (v : V) : stock Prod.fst B v = bStart (C (cell x (l+1) v)) v :=
    stock_blocks A _ Prod.fst _ (fun _ _ _ ht => (bloc ht).1) v (covered v)
  have toB (v : V) : stock Prod.snd B v = bEnd (C (cell x (l+1) v)) v :=
    stock_blocks A _ Prod.snd _ (fun _ _ _ ht => (bloc ht).2) v (covered v)
  have runStock (g : Track V → V) (hg : ∀ t, g t ∈ t.vs) (v : V) :
      stock g U v = stock g (C (cell x (l+1) v)).runs v :=
    stock_blocks A _ g _ (fun a _ t ht => ((valid a).2 t ht).2.2.2 _ (hg t)) v (covered v)
  have goodB (e : V × V) (he : e ∈ B) : ∃ a, cell x l e.1 = 2*a ∧ cell x l e.2 = 2*a+1 := by
    obtain ⟨a,_,ha⟩ := Multiset.mem_bind.mp he
    exact ⟨a,(valid a).1 e ha⟩
  obtain ⟨D,hD,hA,he,hs⟩ := splice_bridges x l B F goodB hF
    (fun v _ => (fromB v).le.trans (endSupply v)) (fun v _ => (toB v).le.trans (startSupply v))
  refine ⟨D + U,?_,?_,?_,?_⟩
  · intro t ht
    rcases Multiset.mem_add.mp ht with ht | ht
    · exact hD t ht
    · obtain ⟨a,_,ht⟩ := Multiset.mem_bind.mp ht
      obtain ⟨hn,_,_,h⟩ := (valid a).2 t ht
      exact ⟨hn,fun v hv => (h v hv).trans (h t.src (List.mem_cons_self ..)).symm⟩
  · have ha : A.val.bind (fun a => asset (C a)) = B + arcsOf U := by
      simp only [asset,B,U,arcsOf,Multiset.bind_add,Multiset.bind_assoc]
    rw [ha,show arcsOf (D + U) = arcsOf D + arcsOf U from Multiset.add_bind ..,hA,add_assoc]
  · intro v
    change (stock Track.dst (D + U) v : ℤ) = stock Track.dst F v +
      ((stock Track.dst (C (cell x (l+1) v)).runs v : ℤ) - bStart _ v)
    rw [stock_add,runStock Track.dst (fun _ => List.getLastD_mem_cons)]
    have h := he v
    rw [fromB] at h
    omega
  · intro v
    change (stock Track.src (D + U) v : ℤ) = stock Track.src F v +
      ((stock Track.src (C (cell x (l+1) v)).runs v : ℤ) - bEnd _ v)
    rw [stock_add,runStock Track.src (fun _ => List.mem_cons_self ..)]
    have h := hs v
    rw [toB] at h
    omega

/-- The initial stock consists of `f v + 1` copies of the empty track at `v`. -/
private theorem placeholders [Fintype V] (x : V → ℕ) (f : V → ℕ) :
    ∃ F : Multiset (Track V), (∀ t ∈ F, Ready x 0 t) ∧ arcsOf F = 0 ∧
      (∀ v, endN F v = f v + 1) ∧ (∀ v, startN F v = f v + 1) := by
  classical
  let P (v : V) := Multiset.replicate (f v + 1) (Track.mk v [])
  let F := univ.val.bind P
  have memF {t : Track V} (ht : t ∈ F) : ∃ v, t = ⟨v,[]⟩ := by
    obtain ⟨v,_,hv⟩ := Multiset.mem_bind.mp ht
    exact ⟨v,Multiset.eq_of_mem_replicate hv⟩
  have num (g : Track V → V) (hg : ∀ v, g ⟨v,[]⟩ = v) (v : V) : stock g F v = f v + 1 := by
    have eqv (u : V) (_ : u ∈ univ) (t : Track V) (ht : t ∈ P u) : id (g t) = u := by
      rw [show t = ⟨u,[]⟩ from Multiset.eq_of_mem_replicate ht]; exact hg u
    rw [stock_blocks univ P g id eqv v (mem_univ _)]
    simp only [id_eq,P,stock,Multiset.map_replicate,hg,Multiset.count_replicate_self]
  refine ⟨F,?_,?_,num Track.dst (fun _ => rfl),num Track.src (fun _ => rfl)⟩
  · intro t ht
    obtain ⟨v,rfl⟩ := memF ht
    refine ⟨⟨by simp [Track.vs],fun _ => 0,fun i => ?_⟩,?_⟩
    · simp [Track.vs,List.pairwise_map,List.pairwise_filter]
    · intro w hw
      obtain rfl : w = v := List.mem_singleton.mp hw
      rfl
  · apply Multiset.eq_zero_of_forall_notMem
    intro e he
    obtain ⟨t,ht,he⟩ := Multiset.mem_bind.mp he
    obtain ⟨v,rfl⟩ := memF ht
    exact Multiset.notMem_zero _ he

end Splice
open Splice

-- Keep the grid-injectivity hypothesis in the interface; the splice itself
-- only needs strict separation across each pair of sibling cells.
set_option linter.unusedVariables false in
/-- Splice the routed cuts from the leaves to the root. The initial unit of
slack pays for every prefix deficit, so only the maximum local bridge demand
at a vertex, not the sum of these demands, is needed. -/
theorem splice {V : Type*} [Fintype V] (G : SimpleGraph V) (K : ℕ) (x : V → ℕ)
    (hx : Function.Injective x) (hr : ∀ v, x v < 2^K) (R : Routing G K x) (f : V → ℕ)
    (hf : ∀ l < K, ∀ v, bStart (R.C l (cell x (l+1) v)) v + bEnd (R.C l (cell x (l+1) v)) v ≤ f v) :
    ∃ F : Multiset (Track V), (∀ t ∈ F, t.Nice x) ∧
      (arcsOf F).map (fun e => s(e.1,e.2)) = G.edgeFinset.val ∧
      (∀ v, startN F v = endN F v) ∧ F.card ≤ ∑ v, (f v + 2) := by
  classical
  let C (l : ℕ) (v : V) := R.C l (cell x (l+1) v)
  let blocks (l : ℕ) := range (2^(K-(l+1)))
  let assets (l : ℕ) := (blocks l).val.bind fun a => asset (R.C l a)
  let ends (j : ℕ) (v : V) := ∑ l ∈ range j, endChange (C l v) v
  let starts (j : ℕ) (v : V) := ∑ l ∈ range j, startChange (C l v) v
  have endBounds (j : ℕ) (hj : j ≤ K) (v : V) : -1 ≤ ends j v ∧ ends j v ≤ 1 :=
    abs_le.mp (R.endStock v j hj)
  have startBounds (j : ℕ) (hj : j ≤ K) (v : V) : -1 ≤ starts j v ∧ starts j v ≤ 1 :=
    abs_le.mp (R.startStock v j hj)
  have stage (j : ℕ) (hj : j ≤ K) : ∃ F : Multiset (Track V), (∀ t ∈ F, Ready x j t) ∧
      arcsOf F = ∑ l ∈ range j, assets l ∧
      (∀ v, (endN F v : ℤ) = (f v : ℤ) + 1 + ends j v) ∧
      (∀ v, (startN F v : ℤ) = (f v : ℤ) + 1 + starts j v) := by
    induction j with
    | zero =>
      obtain ⟨F,hF,hA,he,hs⟩ := placeholders x f
      exact ⟨F,hF,by simpa using hA,fun v => by simp [he v,ends],fun v => by simp [hs v,starts]⟩
    | succ l ih =>
      have hl : l < K := hj
      obtain ⟨F,hF,hA,he,hs⟩ := ih hl.le
      have supply (v : V) : bStart (C l v) v ≤ endN F v ∧ bEnd (C l v) v ≤ startN F v := by
        have demand : bStart (C l v) v + bEnd (C l v) v ≤ f v := hf l hl v
        have h₁ := (endBounds l hl.le v).1
        have h₂ := (startBounds l hl.le v).1
        have h₃ := he v
        have h₄ := hs v
        omega
      have covered (v : V) : cell x (l+1) v ∈ blocks l := by
        apply mem_range.mpr
        apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^(l+1))).mpr
        rw [Nat.pow_sub_mul_pow 2 hj]
        exact hr v
      obtain ⟨F',hF',hA',he',hs'⟩ := splice_level x l (blocks l) (R.C l) (R.valid l hl)
        covered F hF (fun v => (supply v).1) (fun v => (supply v).2)
      refine ⟨F',hF',?_,?_,?_⟩
      · rw [sum_range_succ,← hA]; exact hA'
      · intro v
        rw [he',he,show ends (l+1) v = ends l v + endChange (C l v) v from sum_range_succ ..]
        exact add_assoc ..
      · intro v
        rw [hs',hs,show starts (l+1) v = starts l v + startChange (C l v) v from sum_range_succ ..]
        exact add_assoc ..
  obtain ⟨F,hF,hA,he,hs⟩ := stage K le_rfl
  refine ⟨F,fun t ht => (hF t ht).1,?_,?_,?_⟩
  · rw [hA]; exact R.coverage
  · intro v
    have hb : ends K v = starts K v := R.balanced v
    have h₁ := hs v
    have h₂ := he v
    omega
  · have hcard : (∑ v, startN F v) = F.card :=
      (Multiset.sum_count_eq_card (s := univ) (m := F.map Track.src) (fun v _ => mem_univ v)).trans
        (Multiset.card_map ..)
    rw [← hcard]
    apply sum_le_sum
    intro v _
    have h₁ := (startBounds K le_rfl v).2
    have h₂ := hs v
    omega

end EG184
