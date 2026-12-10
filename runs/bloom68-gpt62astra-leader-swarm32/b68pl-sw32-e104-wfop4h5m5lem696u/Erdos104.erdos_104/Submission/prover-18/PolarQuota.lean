import Submission.YieldQuota
import Submission.ActiveRoster
import Submission.ExceptionalSpill

/-! # Hereditary quotas for coincident profiles and cumulative one-exits

Uses arbitrary mark and role types. Only labels active on the queried
sets enter the size bounds. The transverse and tagged input thresholds are
uniform over all masks of the original properly realized family. -/
namespace Erdos104.PolarQuota
open Finset PreparedAlternative ShearDirections TagLock ActiveRoster SamePivot StarLock YieldQuota
open TerminalSpill ParabolicScale ParabolicChart ParabolicFiber TangentRun TangentTight PolarIntersection FixedSpokes StrictSpokes
attribute [local instance] Classical.decEq Classical.propDecidable
variable {I A B C F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ] (v:Valuation F Γ)

private theorem deq (E:Finset I) (a:I→A) : Classical.decEq (Labels E a) = (Subtype.instDecidableEq : DecidableEq (Labels E a)) := Subsingleton.elim ..

lemma picked_cap {E:Finset I} (ne:E.Nonempty) {a:I→A} {b:I→B} {k:ℕ} (h:Cap E a b k) : @Cap I (Labels E a) (Labels E b) (Classical.decEq _) (Classical.decEq _) E (pick ne a) (pick ne b) k := by
  rw [deq E a,deq E b]; exact (pair_cap_iff ne a b Subset.rfl k).mpr h

theorem recover {E:Finset I} (hE:E.Nonempty) (a:I→A) (b:I→B) (c:I→C) {D n h:ℕ}
    (Y:Yield v D n h E (pick hE a) (pick hE b) (pick hE c)) : Yield v D n h E a b c := by
  obtain ⟨M,hM,⟨hc,hw,x,u,w,inj,sA,sB,sC,tr⟩|⟨hd,u,t,w,hA,hB,hC,eq⟩⟩ := Y
  · simp only [width] at hw
    rw [deq E a,deq E b,deq E c,image_card hE a hM,image_card hE b hM,image_card hE c hM] at hw
    exact ⟨M,hM,Or.inl ⟨hc,hw,x,extend hE b u,extend hE c w,inj,
      fun e he f hf ne ha ↦ sA e he f hf ne (congrArg (label hE a) ha),
      fun e he f hf ne hb ↦ sB e he f hf ne (congrArg (label hE b) hb),
      fun e he f hf ne hc ↦ sC e he f hf ne (congrArg (label hE c) hc),tr⟩⟩
  · rw [deq E a] at hA; rw [deq E b] at hB; rw [deq E c] at hC
    exact ⟨M,hM,Or.inr ⟨hd,extend hE a u,extend hE b t,extend hE c w,extend_injOn hE a hM hA,
      extend_injOn hE b hM hB,extend_injOn hE c hM hC,eq⟩⟩

lemma sizes {E:Finset I} {a:I→A} {b:I→B} {c:I→C} {n:ℕ} (hw:width E a b c≤n) : (E.image a).card≤n ∧ (E.image b).card≤n ∧ (E.image c).card≤n :=
  ⟨(le_max_left ..).trans hw,(le_max_left ..).trans ((le_max_right ..).trans hw),(le_max_right ..).trans ((le_max_right ..).trans hw)⟩

variable (P:Family I A B C F)

/-- Prepared spill bounds on original active labels. -/
theorem prepared_width [IsAlgClosed F] [NeZero (2:Residue v)] (E:Finset I) (s H o y:F) (D:Γ) {k J n:ℕ}
    (hk:0<k) (hJ:0<J) (hn:8*k*J≤n) (hd:n^2≤J*E.card) (hw:width E P.a P.b P.c≤n)
    (ab:Cap E P.a P.b k) (cb:Cap E P.c P.b k) (ac:Cap E P.a P.c k) (inj:Set.InjOn P.q (E:Set I))
    (hD:D≤1) (hs:v (s-o)=1) (marks:∀e∈E,ShearWindows.Mark v s H o y D (P.pa (P.a e)) (P.pb (P.b e)) (P.pc (P.c e)) (P.q e))
    (small:∀e∈E,v (P.bz e-s)<1) (cut:ℕ) : Yield v (yieldCost k J) n cut E P.a P.b P.c := by
  have hE := dnonempty ((show 0<8*k*J by positivity).trans_le hn) hd
  obtain ⟨ha,hb,hc⟩ := sizes hw
  apply recover v hE
  apply PreparedAlternative.main v E (pick hE P.a) (pick hE P.b) (pick hE P.c) (P.pa ∘ Subtype.val) (P.pb ∘ Subtype.val) (P.pc ∘ Subtype.val) P.q s H o y D hk hJ hn hd
    (by rwa [card_labels]) (by rwa [card_labels]) (by rwa [card_labels])
    (picked_cap hE ab) (picked_cap hE cb) (picked_cap hE ac) inj hD hs
  · intro e he; simpa only [comp_pick hE _ _ he] using marks e he
  · intro e he; simpa only [comp_pick hE _ _ he,Family.bz] using small e he

/-- Width-only finite extraction in the coincident profile; unused labels
in the ambient types need not admit a finite roster. -/
theorem same_width [IsAlgClosed F] [NeZero (2:Residue v)] (E:Finset I) (r o y:F) {k J n:ℕ}
    (hk:0<k) (hJ:0<J) (hn:SameProfile.bound k J≤n) (hd:n^2≤J*E.card) (hw:width E P.a P.b P.c≤n)
    (ab:Cap E P.a P.b k) (cb:Cap E P.c P.b k) (ac:Cap E P.a P.c k) (inj:Set.InjOn P.q (E:Set I)) (hr:v (r-o)=1)
    (marks:∀e∈E,SameProfile.Macro v r o y (P.pa (P.a e)) (P.pb (P.b e)) (P.pc (P.c e)) (P.q e)) (cut:ℕ) (hcut:cut<n) :
    Yield v (SameProfile.quota k J) n cut E P.a P.b P.c := by
  have hE := dnonempty ((Nat.zero_le cut).trans_lt hcut) hd
  obtain ⟨ha,hb,hc⟩ := sizes hw
  apply recover v hE
  apply SameProfile.main v E (pick hE P.a) (pick hE P.b) (pick hE P.c) (P.pa ∘ Subtype.val) (P.pb ∘ Subtype.val) (P.pc ∘ Subtype.val) P.q r o y hk hJ hn hd
    (by rwa [card_labels]) (by rwa [card_labels]) (by rwa [card_labels])
    (picked_cap hE ab) (picked_cap hE cb) (picked_cap hE ac) inj hr _ cut hcut
  intro e he; simpa only [comp_pick hE _ _ he] using marks e he

def sameSize (k j:ℕ) (tV tG:ℕ→ℕ) := max (SameProfile.bound k j) (enough (SameProfile.quota k j) tV tG)

/-- Subhereditary same-sign quota on the true finite marks. Both supplied
quota functions run only on submasks of this very diagram. -/
theorem same_quota [IsAlgClosed F] [NeZero (2:Residue v)] (E:Finset I) (r o y:F) {k j n:ℕ} (hk:0<k)
    (tV tG:ℕ→ℕ) (Q:Budget v E P.a P.b P.c tV tG) (hn:sameSize k j tV tG≤n) (hw:width E P.a P.b P.c≤n)
    (ab:Cap E P.a P.b k) (cb:Cap E P.c P.b k) (ac:Cap E P.a P.c k) (inj:Set.InjOn P.q (E:Set I)) (hr:v (r-o)=1)
    (marks:∀e∈E,SameProfile.Macro v r o y (P.pa (P.a e)) (P.pb (P.b e)) (P.pc (P.c e)) (P.q e)) : j*E.card≤n^2 := by
  by_contra! hd
  have hj : 0<j := Nat.pos_of_ne_zero (fun hz ↦ by simp [hz] at hd)
  let D := SameProfile.quota k j
  have h2 : enough D tV tG≤n := (le_max_right ..).trans hn
  have hcut : cutAt D tV<n := (Nat.lt_succ_self _).trans_le ((le_max_left ..).trans h2)
  have Y := same_width v P E r o y hk hj ((le_max_left ..).trans hn) hd.le hw ab cb ac inj hr marks _ hcut
  exact eliminate v P.a P.b P.c D n Q h2 hw Y

/-- Directly from the normalized score records at a common original
position and coincident finite B/C record. No need for an explicit lift
of that residue point or any value representative not in the mark set. -/
theorem normalized_same [IsAlgClosed F] [NeZero (2:Residue v)] (E:Finset I) (χ xy:Residue v×Residue v) {k j n:ℕ} (hk:0<k)
    (tV tG:ℕ→ℕ) (Q:Budget v E P.a P.b P.c tV tG) (hn:sameSize k j tV tG≤n) (hw:width E P.a P.b P.c≤n)
    (ab:Cap E P.a P.b k) (cb:Cap E P.c P.b k) (ac:Cap E P.a P.c k) (inj:Set.InjOn P.q (E:Set I))
    (truth:∀e∈E,Normalized v (P.pa (P.a e)) (P.pb (P.b e)) (P.pc (P.c e)) (P.q e))
    (fix:∀e∈E,point v (P.pb (P.b e))=χ ∧ point v (P.pc (P.c e))=χ ∧ point v (P.q e)=xy)
    (proper:∀e∈E,v (P.cz e)≤1 ∧ P.pb (P.b e)≠P.pc (P.c e)) : j*E.card≤n^2 := by
  by_cases ne:E.Nonempty
  · obtain ⟨t,ht⟩ := ne
    let r:=P.bz t; let o:=P.z t; let y:=P.w t
    apply same_quota v P E r o y hk tV tG Q hn hw ab cb ac inj (truth t ht).mid
    intro e he
    have h := truth e he; have h₀ := truth t ht
    have V := h.valid v; have W := h₀.valid v
    obtain ⟨bs,cs,qq⟩ := fix e he
    obtain ⟨bs₀,cs₀,qq₀⟩ := fix t ht
    exact ⟨h.ha,h.hb,h.hc,h.small,(red_eq_iff v V.center.1 W.center.1).mp (congrArg Prod.fst (qq.trans qq₀.symm)),
      (red_eq_iff v V.center.2 W.center.2).mp (congrArg Prod.snd (qq.trans qq₀.symm)),
      (red_eq_iff v V.bothB.1 W.bothB.1).mp (congrArg Prod.fst (bs.trans bs₀.symm)),
      (red_eq_iff v (proper e he).1 W.bothB.1).mp (congrArg Prod.fst (cs.trans bs₀.symm)),(proper e he).2⟩
  · simp [not_nonempty_iff_eq_empty.mp ne]

lemma budget_flip {E:Finset I} {tV tG:ℕ→ℕ} (Q:Budget v E P.a P.b P.c tV tG) : Budget v E P.flip.a P.flip.b P.flip.c tV tG := by
  constructor
  · intro j M hM test n hn wn
    exact Q.lines j M hM (test.swap v) n hn (by simpa only [width,Family.flip,max_comm (a:=(M.image P.c).card)] using wn)
  · intro j M hM test n hn wn
    exact Q.group j M hM test.swap n hn (by simpa only [width,Family.flip,max_comm (a:=(M.image P.c).card)] using wn)

def spillSize (k j:ℕ) (tV tG:ℕ→ℕ) := max (8*k*j) (enough (yieldCost k j) tV tG)

/-- The threshold applies to every endpoint and depends only on the pair
cap, requested precision, and supplied hereditary proper-mark quotas. -/
theorem one_side [IsAlgClosed F] [NeZero (2:Residue v)] (E T S:Finset I) (hT:T⊆E) (hS:S⊆E) {D:Γ} (tight:Tight v P T D) (hd:D≤1) (t:I) (ht:t∈T)
    (r o y:F) (hu:v (r-o)=1) (marks:∀e∈E,Opp v P r o y e) (inj:Set.InjOn P.q (E:Set I))
    (keep:∀e∈S,Persists P.a T e ∧ Persists P.c T e) (escape:∀e∈S,D≤v (P.bz e-P.bz t)) {k j n:ℕ} (hk:0<k)
    (tV tG:ℕ→ℕ) (Q:Budget v E P.a P.b P.c tV tG) (hn:spillSize k j tV tG≤n) (hw:width E P.a P.b P.c≤n)
    (ab:Cap E P.a P.b k) (cb:Cap E P.c P.b k) (ac:Cap E P.a P.c k) : j*S.card≤n^2 := by
  by_contra! dense
  have hj : 0<j := Nat.pos_of_ne_zero fun h ↦ by simp [h] at dense
  have WS := (width_le P.a P.b P.c hS).trans hw
  have mem := fun e he ↦ prepare v P E T hT D tight t ht hd r o y hu marks (hS he) (keep e he).1 (keep e he).2 (escape e he)
  have mt := marks t (hT ht)
  have Y := prepared_width v P S (P.bz t) 0 (P.z t) (rawY (P.bz t) (P.q t)) D hk hj ((le_max_left ..).trans hn) dense.le WS
    (cap_subset hS ab) (cap_subset hS cb) (cap_subset hS ac) (inj.mono (coe_subset.mpr hS)) hd (first_unit v hu mt.bnear mt.znear) mem
    (fun e he ↦ in_ball' v (marks e (hS he)).bnear mt.bnear) (cutAt (yieldCost k j) tV)
  exact eliminate v P.a P.b P.c (yieldCost k j) n (Q.restrict v hS) ((le_max_right ..).trans hn) WS Y

/-- The actual exceptional-set loss on a WHOLE run is uniformly negligible
in the width of the start node, on genuine marks alone, independently of
run length, depth, observer normalization and the chosen descendant. -/
theorem exceptional [IsAlgClosed F] [NeZero (2:Residue v)] (E T:Finset I) (H:Reach v P E T)
    (r o y:F) (hu:v (r-o)=1) (marks:∀e∈E,Opp v P r o y e) (inj:Set.InjOn P.q (E:Set I))
    {k j n:ℕ} (hk:0<k) (tV tG:ℕ→ℕ) (Q:Budget v E P.a P.b P.c tV tG) (hn:spillSize k (2*j) tV tG≤n) (hw:width E P.a P.b P.c≤n)
    (ab:Cap E P.a P.b k) (cb:Cap E P.c P.b k) (ac:Cap E P.a P.c k) : j*(RunExits.exceptional E T P.a P.b P.c).card≤n^2 := by
  classical
  let B := spillB P E T; let C := spillC P E T
  have run := whole v P H
  have hex := ExceptionalSpill.card_exceptional_eq v P H
  rw [hex]; change j*(B.card+C.card)≤_
  have BM {e} (h:e∈B) : e∈E ∧ e∉T ∧ Persists P.a T e ∧ Persists P.c T e := mem_filter.mp h
  have CM {e} (h:e∈C) : e∈E ∧ e∉T ∧ Persists P.a T e ∧ Persists P.b T e := mem_filter.mp h
  rcases run.last with all|⟨D,-,hd,X,gap⟩
  · have hB : B=∅ := not_nonempty_iff_eq_empty.mp (fun ⟨e,he⟩ ↦ let h := BM he; h.2.1 (all e h.1 h.2.2.1 (Or.inr h.2.2.2)))
    have hC : C=∅ := not_nonempty_iff_eq_empty.mp (fun ⟨e,he⟩ ↦ let h := CM he; h.2.1 (all e h.1 h.2.2.1 (Or.inl h.2.2.2)))
    simp [hB,hC]
  · have hB : (2*j)*B.card≤n^2 := by
      by_cases B0:B.Nonempty
      · obtain ⟨e,he⟩ := B0; obtain ⟨t,ht,-⟩ := (BM he).2.2.1
        exact one_side v P E T B run.sub (filter_subset ..) X hd t ht r o y hu marks inj
          (fun _ h ↦ (BM h).2.2) (fun i hi ↦ let m:=BM hi; (gap i m.1 m.2.1 m.2.2.1).1 m.2.2.2 t ht) hk tV tG Q hn hw ab cb ac
      · simp [not_nonempty_iff_eq_empty.mp B0]
    have hC : (2*j)*C.card≤n^2 := by
      by_cases C0:C.Nonempty
      · obtain ⟨e,he⟩ := C0; obtain ⟨t,ht,-⟩ := (CM he).2.2.1
        exact one_side v P.flip E T C run.sub (filter_subset ..) (X.flip v P) hd t ht (2*o-r) o y (opp_unit v hu) (fun e he ↦ (marks e he).flip v P) inj
          (fun _ h ↦ (CM h).2.2) (fun i hi ↦ let m:=CM hi; (gap i m.1 m.2.1 m.2.2.1).2 m.2.2.2 t ht) hk tV tG (budget_flip v P Q) hn
          (by simpa only [Family.flip,width,max_comm (a:=(E.image P.b).card) (b:=(E.image P.c).card)] using hw) ac (cap_swap cb) ab
      · simp [not_nonempty_iff_eq_empty.mp C0]
    rw [Nat.mul_assoc] at hB hC; rw [Nat.mul_add]; omega

end Erdos104.PolarQuota
