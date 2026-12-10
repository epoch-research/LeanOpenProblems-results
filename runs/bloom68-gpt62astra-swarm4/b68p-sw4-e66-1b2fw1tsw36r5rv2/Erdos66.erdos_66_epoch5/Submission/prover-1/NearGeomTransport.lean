import Submission.NearGeomEdit
import Submission.NearGeomMatch

/-! A bijective local-row substitution at a single wholly hidden digit.
The transport on actual edges keeps their keys and their two-sided regularity. -/
noncomputable section
namespace Erdos66.Geom.Layout
open Finset

def pointCode (A : Layout) (f x : ℕ) := A.code f (digit A.K f x) (digit A.M f x)

def keyPair (A : Layout) (s t : ℕ) (z : ℕ × ℕ) := (A.keyAt s z.1,A.keyAt t z.2)
open Classical in
def mark (A : Layout) (s t n : ℕ) (z : ℕ × ℕ) := (A.keyPair s t z,decide (A.Good s t n z))
/-- Each actual ordered pair contributes once, even if its mark has many preimages. -/
def marked (A : Layout) (s t n : ℕ) := (A.edges s t n).val.map (A.mark s t n)

/-- A single edit of a digit in the intersection of the two hidden windows. -/
structure Step (A : Layout) (s t f n n' : ℕ) : Prop where
  near : A.Near s t
  low : A.sigLo s t ≤ f
  high : f < A.sigHi s t
  outside : Outside A.M f n n'
  table : A.tab f (digit A.K f n) (digit A.M f n) = A.tab f (digit A.K f n') (digit A.M f n')

variable {A : Layout} {s t f n n' : ℕ}
namespace Step
lemma symm (h : A.Step s t f n n') : A.Step s t f n' n :=
  ⟨h.near,h.low,h.high,h.outside.symm,h.table.symm⟩
lemma bounds (h : A.Step s t f n n') : (A.lowEd s ≤ f ∧ f < A.highEd s) ∧
    (A.lowEd t ≤ f ∧ f < A.highEd t) :=
  ⟨⟨(le_max_left ..).trans h.low,h.high.trans_le (min_le_left ..)⟩,
   ⟨(le_max_right ..).trans h.low,h.high.trans_le (min_le_right ..)⟩⟩
lemma common (h : A.Step s t f n n') : A.Common s t f := h.near.hidden_common h.bounds.1.1 h.bounds.1.2
lemma label (h : A.Step s t f n n') {a b g : ℕ} (hab : Outside A.M f a b) (hg : g < max (A.hi s) (A.hi t)) :
    digit A.K g a = digit A.K g b := digit_eq_of_mod (h.near.tag_dvd hg (le_trans (min_le_left ..) h.common.1.1)) hab.bot
lemma row (h : A.Step s t f n n') {z : ℕ × ℕ} (hs : z.1+z.2=n) :
    A.row f (digit A.K f z.1) (digit A.K f z.2) (digit A.M f n) (carry A.M f z) =
    A.row f (digit A.K f z.1) (digit A.K f z.2) (digit A.M f n') (carry A.M f z) := by
  let i := digit A.K f z.1; let j := digit A.K f z.2; let c := carry A.M f z
  have hh := congrFun (congrFun (congrFun h.table i) j) c
  have el := h.label h.outside (h.common.1.2.trans_le (le_max_left ..))
  have ok : A.Compatible f (digit A.K f n) i j ∧ c ≤ 1 := ⟨near_compatible hs,carry_le_one A.hM _ _⟩
  have ok' : A.Compatible f (digit A.K f n') i j ∧ c ≤ 1 := el ▸ ok
  simpa only [tab,if_pos ok,if_pos ok'] using hh
end Step

/-- Chosen local digit bijection on the relevant fiber for the source labels and entry. -/
def newDigits (A : Layout) (f n n' : ℕ) (z : ℕ × ℕ) :=
  A.rowMatch f (digit A.K f z.1) (digit A.K f z.2) (digit A.M f n) (digit A.M f n')
    (carry A.M f z) (digs A.M f z)

def editPair (A : Layout) (f n n' : ℕ) (z : ℕ × ℕ) :=
  (putDigit A.M f z.1 (A.newDigits f n n' z).1, putDigit A.M f z.2 (A.newDigits f n n' z).2)

structure EditFacts (A : Layout) (f n n' : ℕ) (z w : ℕ × ℕ) : Prop where
  left : Outside A.M f z.1 w.1
  right : Outside A.M f z.2 w.2
  digits : digs A.M f w = A.newDigits f n n' z
  sum : w.1+w.2=n'
  allowedL : A.allowed f (digit A.K f w.1) (digit A.M f w.1)
  allowedR : A.allowed f (digit A.K f w.2) (digit A.M f w.2)
  codeL : A.pointCode f z.1 = A.pointCode f w.1
  codeR : A.pointCode f z.2 = A.pointCode f w.2

namespace Step
lemma editFacts (h : A.Step s t f n n') {z : ℕ × ℕ} (hz : z ∈ A.edges s t n) :
    EditFacts A f n n' z (A.editPair f n n' z) := by
  let w := A.editPair f n n' z; let v := A.newDigits f n n' z
  have hs := (A.mem_edges.mp hz).1
  have hm := digs_mem_fiber hz h.common
  have hr := h.row hs
  have hm' := rowMatch_mem hr hm
  have ho := rowMatch_obs hr hm
  change v ∈ _ at hm'; change A.obs _ _ _ _ v = _ at ho
  obtain ⟨hd,he,hmod,had,hae⟩ := mem_fiber.mp hm'
  have ha : Outside A.M f z.1 w.1 := outside_putDigit A.hM hd
  have hb : Outside A.M f z.2 w.2 := outside_putDigit A.hM he
  have de : digit A.M f w.1 = v.1 := digit_putDigit A.hM hd
  have ee : digit A.M f w.2 = v.2 := digit_putDigit A.hM he
  have ei := h.label ha (h.common.1.2.trans_le (le_max_left ..))
  have ej := h.label hb (h.common.1.2.trans_le (le_max_left ..))
  have obsEq := Prod.ext_iff.mp ho
  obtain ⟨oc,oo⟩ := Prod.ext_iff.mp obsEq.2
  have outEq : (v.1+v.2+carry A.M f z)/A.M f = carry A.M (f+1) z := oo.trans (digit_out A.hM hs)
  refine ⟨ha,hb,Prod.ext de ee,sum_of_edit A.hM hs h.outside ha hb ?_ ?_,?_,?_,?_,?_⟩
  · change (digit A.M f w.1+digit A.M f w.2+_)%_=_
    rw [de,ee]; exact hmod
  · change (digit A.M f w.1+digit A.M f w.2+_)/_=_
    rw [de,ee]; exact outEq
  · change A.allowed f _ (digit A.M f w.1); rwa [←ei,de]
  · change A.allowed f _ (digit A.M f w.2); rwa [←ej,ee]
  · change A.pointCode f z.1 = A.pointCode f w.1; unfold pointCode; rw [←ei,de]; exact obsEq.1.symm
  · change A.pointCode f z.2 = A.pointCode f w.2; unfold pointCode; rw [←ej,ee]; exact oc.symm

lemma code_unchanged (h : A.Step s t f n n') {a b g : ℕ} (ha : Outside A.M f a b)
    (eqf : A.pointCode f a = A.pointCode f b) (hg : g < max (A.hi s) (A.hi t)) :
    A.pointCode g a = A.pointCode g b := by
  rcases eq_or_ne g f with rfl|hgf
  · exact eqf
  · unfold pointCode; rw [h.label ha hg,ha.digit_ne hgf]

lemma live_edit (h : A.Step s t f n n') {u a b : ℕ} (wa : A.liveAt u a)
    (hu : A.hi u ≤ max (A.hi s) (A.hi t)) (ha : Outside A.M f a b)
    (ok : A.allowed f (digit A.K f b) (digit A.M f b)) : A.liveAt u b := by
  intro g hl hr; rcases eq_or_ne g f with rfl|hne
  · exact ok
  · rw [←h.label ha (hr.trans_le hu),←ha.digit_ne hne]; exact wa g hl hr

lemma key_edit (h : A.Step s t f n n') {u a b : ℕ} (hu : A.hi u ≤ max (A.hi s) (A.hi t))
    (hl : A.lowEd u ≤ f) (hr : f < A.highEd u) (ha : Outside A.M f a b)
    (eqf : A.pointCode f a = A.pointCode f b) : A.keyAt u a = A.keyAt u b := by
  unfold keyAt; congr 1
  · exact ha.mod_down hl
  · exact ha.div_up hr
  · funext g; split
    · rename_i window; exact h.code_unchanged ha eqf (window.2.trans_le hu)
    · rfl

lemma reg_iff (h : A.Step s t f n n') {z w : ℕ × ℕ} (hs : z.1+z.2=n) (hs' : w.1+w.2=n')
    (ha : Outside A.M f z.1 w.1) (hb : Outside A.M f z.2 w.2) (eqf : A.pointCode f z.1 = A.pointCode f w.1)
    {g : ℕ} (hg : g < max (A.hi s) (A.hi t)) : A.regularAt g n z ↔ A.regularAt g n' w := by
  change A.reg _ _ _ _ _ (A.pointCode g z.1) ↔ A.reg _ _ _ _ _ (A.pointCode g w.1)
  rw [←h.label ha hg,←h.label hb hg,←carries_outside A.hM hs hs' h.outside ha hb g,
    ←h.code_unchanged ha eqf hg]
  rcases eq_or_ne g f with rfl|hne
  · exact reg_eq_of_row (h.row hs)
  · rw [h.outside.digit_ne hne]

lemma maps_edges (h : A.Step s t f n n') (ss : A.StageStable s) (st : A.StageStable t) :
    Set.MapsTo (A.editPair f n n') ↑(A.edges s t n) ↑(A.edges s t n') := by
  intro z hz
  obtain ⟨_,es,et,l,r⟩ := A.mem_edges.mp hz
  have e := h.editFacts hz
  have l' := h.live_edit l (le_max_left ..) e.left e.allowedL
  have r' := h.live_edit r (le_max_right ..) e.right e.allowedR
  exact A.mem_edges.mpr ⟨e.sum,ss _ _ l l' (e.left.div_up h.common.1.2) es,
    st _ _ r r' (e.right.div_up h.common.2.2) et,l',r'⟩

lemma mark_eq (h : A.Step s t f n n') {z : ℕ × ℕ} (hz : z ∈ A.edges s t n) :
    A.mark s t n' (A.editPair f n n' z) = A.mark s t n z := by
  classical
  let w := A.editPair f n n' z
  have e := h.editFacts hz
  have es := (A.mem_edges.mp hz).1
  have kl := h.key_edit (le_max_left ..) h.bounds.1.1 h.bounds.1.2 e.left e.codeL
  have kr := h.key_edit (le_max_right ..) h.bounds.2.1 h.bounds.2.2 e.right e.codeR
  have eqg : A.Good s t n z ↔ A.Good s t n' w := by
    apply forall_congr'; intro g; apply imp_congr_right; intro hg
    have hr := hg.1.2.trans_le (le_max_left (A.hi s) (A.hi t))
    apply and_congr (h.reg_iff es e.sum e.left e.right e.codeL hr)
    apply h.reg_iff (z:=z.swap) (w:=w.swap) _ _ e.right e.left e.codeR hr
    · exact (Nat.add_comm ..).trans es
    · exact (Nat.add_comm ..).trans e.sum
  exact Prod.ext (Prod.ext kl kr).symm (by simp only [eqg, w, mark])

lemma inj (h : A.Step s t f n n') : Set.InjOn (A.editPair f n n') ↑(A.edges s t n) := by
  intro z hz w hw e
  have iz := h.editFacts hz; have iw := h.editFacts hw
  have hl := iz.left.trans (e ▸ iw.left.symm)
  have hr := iz.right.trans (e ▸ iw.right.symm)
  have hf := h.common.1.2.trans_le (le_max_left (A.hi s) (A.hi t))
  have ei := h.label hl hf; have ej := h.label hr hf; have ec := carry_of_bottom hl.bot hr.bot
  have em := iz.digits.symm.trans ((congrArg (digs A.M f) e).trans iw.digits)
  unfold newDigits at em; rw [←ei,←ej,←ec] at em
  have mw := digs_mem_fiber hw h.common; rw [←ei,←ej,←ec] at mw
  have ed := rowMatch_inj (h.row (A.mem_edges.mp hz).1) (digs_mem_fiber hz h.common) mw em
  exact Prod.ext (hl.eq_of_digit (congrArg Prod.fst ed)) (hr.eq_of_digit (congrArg Prod.snd ed))

/-- Single-digit substitution preserves the whole marked key multiset. -/
theorem marked_eq (h : A.Step s t f n n') (ss : A.StageStable s) (st : A.StageStable t) :
    A.marked s t n = A.marked s t n' := by
  apply le_antisymm
  · exact map_le_of_transport _ (h.maps_edges ss st) h.inj (fun _ => h.mark_eq)
  · exact map_le_of_transport _ (h.symm.maps_edges ss st) h.symm.inj (fun _ => h.symm.mark_eq)
end Step
end Erdos66.Geom.Layout
