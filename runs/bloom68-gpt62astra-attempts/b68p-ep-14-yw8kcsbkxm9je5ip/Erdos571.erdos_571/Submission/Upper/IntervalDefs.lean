import Submission.Upper.HubDefs

/-! # Physical coordinates of a path-of-hubs interval

`Interval h` has inclusive endpoints. Nominal short and terminal slots keep
*their original indices* even when their physical names change. `wire` maps
nominal long links to physical links; `place` does the same for all slots.
`leftCap` and `rightCap` specify **all** roles on the two far sides of the cut.
Credits need `2 ≤ k`, so the near names are internal vertices. -/

namespace Erdos571.Hub
open Finset SimpleGraph

structure Interval (h : ℕ) where
  l : Hubs h
  r : Hubs h
  le : l ≤ r

namespace Interval
variable {h k : ℕ} (B : Interval h) {a : Hubs h → ℕ}

def inside := Icc B.l B.r
/-- Left hub of each internal backbone edge. -/
def internal := Ico B.l B.r

def terms (a : Hubs h → ℕ) := univ.filter fun t : Term a ↦ t.1 ∈ B.inside

abbrev BH := ↥B.inside
abbrev Core := ↥B.internal
abbrev TT (a : Hubs h → ℕ) := ↥(B.terms a)
abbrev Long (a : Hubs h → ℕ) := B.Core ⊕ B.TT a
abbrev Label (a : Hubs h → ℕ) := B.BH ⊕ B.TT a
abbrev Pos (a : Hubs h → ℕ) (k : ℕ) := B.Label a ⊕ (B.BH ⊕ (B.Long a × Fin (k-1)))

@[simp] theorem mem_inside {i} : i ∈ B.inside ↔ B.l ≤ i ∧ i ≤ B.r := mem_Icc
@[simp] theorem mem_internal {i} : i ∈ B.internal ↔ B.l ≤ i ∧ i < B.r := mem_Ico
@[simp] theorem mem_terms {t : Term a} : t ∈ B.terms a ↔ t.1 ∈ B.inside := by simp [terms]

def u := B.inside.card
def z (a : Hubs h → ℕ) := B.internal.card + (B.terms a).card

theorem internal_add_one : B.internal.card + 1 = B.u := by
  have he : insert B.r B.internal = B.inside := by
    ext i; simp only [mem_insert,mem_internal,mem_inside]; obtain bl := B.le; grind
  rw [u,← he,card_insert_of_notMem (by simp)]

def left : Prop := 0 < B.l.val
def right : Prop := B.r.val < h
def both : Prop := B.left ∧ B.right ∧ B.l = B.r
def borrow (a : Hubs h → ℕ) : Prop := B.both ∧ 0 < a B.r
def miss (a : Hubs h → ℕ) : Prop := B.both ∧ a B.r = 0

instance : Decidable B.left := inferInstanceAs (Decidable (0 < B.l.val))
instance : Decidable B.right := inferInstanceAs (Decidable (B.r.val < h))
instance : Decidable B.both := inferInstanceAs (Decidable (B.left ∧ B.right ∧ B.l = B.r))
instance : Decidable (B.borrow a) := inferInstanceAs (Decidable (B.both ∧ 0 < a B.r))
instance : Decidable (B.miss a) := inferInstanceAs (Decidable (B.both ∧ a B.r = 0))

def U₀ (a : Hubs h → ℕ) : ℕ := if B.miss a then 1 else 0
def Y (a : Hubs h → ℕ) := B.z a + B.U₀ a

def leftEdge (p : B.left) : Fin h := ⟨B.l.val-1,by have := B.l.isLt; unfold left at p; omega⟩
def rightEdge (p : B.right) : Fin h := ⟨B.r.val,p⟩
def coreEdge (i : B.Core) : Fin h := ⟨i.val.val,by have hb : i.val.val < B.r.val := (B.mem_internal.mp i.property).2; have := B.r.isLt; omega⟩

@[simp] theorem succ_leftEdge (p : B.left) : (B.leftEdge p).succ = B.l :=
  Fin.ext (by unfold left at p; change B.l.val-1+1 = B.l.val; omega)
@[simp] theorem castSucc_rightEdge (p : B.right) : (B.rightEdge p).castSucc = B.r := rfl
@[simp] theorem castSucc_coreEdge (i : B.Core) : (B.coreEdge i).castSucc = i.val := rfl

theorem leftEdge_lt (p : B.left) : (B.leftEdge p).castSucc < B.l := by
  change B.l.val - 1 < B.l.val; exact Nat.sub_lt p (by decide)
theorem rightEdge_lt (p : B.right) : B.r < (B.rightEdge p).succ := by change B.r.val < B.r.val+1; omega

theorem core_src (i : B.Core) : (B.coreEdge i).castSucc ∈ B.inside :=
  B.mem_inside.mpr ⟨(B.mem_internal.mp i.property).1,(B.mem_internal.mp i.property).2.le⟩
theorem core_dst (i : B.Core) : (B.coreEdge i).succ ∈ B.inside := by
  obtain ⟨hl,hr⟩ := B.mem_internal.mp i.property
  change B.l.val ≤ i.val.val at hl; change i.val.val < B.r.val at hr
  apply B.mem_inside.mpr; change B.l.val ≤ i.val.val+1 ∧ i.val.val+1 ≤ B.r.val; omega

private theorem left_ne_core (p : B.left) (i : B.Core) : B.leftEdge p ≠ B.coreEdge i := by
  intro eq; exact (not_lt_of_ge (B.mem_internal.mp i.property).1) (by simpa only [eq,castSucc_coreEdge,castSucc_rightEdge] using B.leftEdge_lt p)
private theorem right_ne_core (p : B.right) (i : B.Core) : B.rightEdge p ≠ B.coreEdge i := by
  intro eq; exact (ne_of_lt (B.mem_internal.mp i.property).2) (congrArg Fin.castSucc eq.symm)
private theorem left_ne_right (p : B.left) (q : B.right) : B.leftEdge p ≠ B.rightEdge q := by
  intro eq; exact (not_lt_of_ge B.le) (by simpa only [eq,castSucc_coreEdge,castSucc_rightEdge] using B.leftEdge_lt p)

def firstMid (hk : 2 ≤ k) : Fin (k-1) := ⟨0,by omega⟩
def lastMid (hk : 2 ≤ k) : Fin (k-1) := ⟨k-2,by omega⟩

def leftNear (p : B.left) (hk : 2 ≤ k) : Role a k := mid (.inl (B.leftEdge p)) (lastMid hk)
def rightNear (p : B.right) (hk : 2 ≤ k) : Role a k := mid (.inl (B.rightEdge p)) (firstMid hk)

/-- Left short has priority; the right short is switched only if still free. -/
def shortName (hk : 2 ≤ k) (i : Hubs h) : Role a k :=
  if p : i = B.l ∧ B.left then B.leftNear p.2 hk else
  if p : i = B.r ∧ B.right then B.rightNear p.2 hk else Hub.short i

/-- Only the true terminal of index zero is borrowed, only at a two-cap singleton. -/
def switched (t : Term a) : Prop := B.both ∧ t.1 = B.r ∧ t.2.val = 0
instance (t : Term a) : Decidable (B.switched t) := inferInstanceAs (Decidable (B.both ∧ t.1 = B.r ∧ t.2.val = 0))

def termWire (t : Term a) : Link a :=
  if p : B.switched t then .inl (B.rightEdge p.1.2.1) else .inr t

def wire : B.Long a → Link a := Sum.elim (fun i ↦ .inl (B.coreEdge i)) (B.termWire ·.val)
def termName (t : Term a) : Role a k := dst (B.termWire t)

def labelName (hk : 2 ≤ k) : B.Label a → Role a k := Sum.elim (B.shortName hk ·.val) (B.termName ·.val)

def place (hk : 2 ≤ k) : B.Pos a k → Role a k :=
  Sum.elim (B.labelName hk) (Sum.elim (hub ·.val) (fun p ↦ mid (B.wire p.1) p.2))

@[simp] theorem src_termWire (t : Term a) : src (B.termWire t) = t.1 := by
  unfold termWire; split <;> rename_i p
  · exact p.2.1.symm
  · rfl

theorem switch_unique {t v : Term a} (ht : B.switched t) (hv : B.switched v) : t = v := by
  rcases t with ⟨i,t⟩; rcases v with ⟨j,v⟩
  obtain rfl : i = j := ht.2.1.trans hv.2.1.symm
  exact congrArg (Sigma.mk i) (Fin.ext (ht.2.2.trans hv.2.2.symm))

theorem termWire_injective : Function.Injective (B.termWire (a:=a)) := by
  intro t v he; unfold termWire at he; split at he <;> split at he
  · exact B.switch_unique ‹_› ‹_›
  · contradiction
  · contradiction
  · exact Sum.inr.inj he

theorem wire_injective : Function.Injective (B.wire (a:=a)) := by
  rintro (i|t) (j|v) he
  · exact congrArg Sum.inl (Subtype.ext (congrArg Fin.castSucc (Sum.inl.inj he)))
  · change Sum.inl _ = B.termWire _ at he; unfold termWire at he; split at he
    · exact False.elim (B.right_ne_core _ i (Sum.inl.inj he).symm)
    · contradiction
  · change B.termWire _ = Sum.inl _ at he; unfold termWire at he; split at he
    · exact False.elim (B.right_ne_core _ j (Sum.inl.inj he))
    · contradiction
  · exact congrArg Sum.inr (Subtype.ext (B.termWire_injective he))

private theorem left_ne_wire (p : B.left) (w : B.Long a) : Sum.inl (B.leftEdge p) ≠ B.wire w := by
  cases w with
  | inl i => exact fun he ↦ B.left_ne_core p i (Sum.inl.inj he)
  | inr t => change _ ≠ B.termWire _; unfold termWire; split
             · exact fun he ↦ B.left_ne_right p _ (Sum.inl.inj he)
             · exact Sum.inl_ne_inr
private theorem right_ne_wire (p : B.right) (ns : ¬B.both) (w : B.Long a) : Sum.inl (B.rightEdge p) ≠ B.wire w := by
  cases w with
  | inl i => exact fun he ↦ B.right_ne_core p i (Sum.inl.inj he)
  | inr t => change _ ≠ B.termWire _; rw [termWire,dif_neg (fun ht ↦ ns ht.1)]; exact Sum.inl_ne_inr

theorem shortName_injective (hk : 2 ≤ k) : Function.Injective (B.shortName (a:=a) hk) := by
  intro i j he
  by_cases pi : i = B.l ∧ B.left <;> by_cases pj : j = B.l ∧ B.left
  · exact pi.1.trans pj.1.symm
  · rw [shortName,dif_pos pi,shortName,dif_neg pj] at he; split at he
    · exact False.elim (B.left_ne_right _ _ (Sum.inl.inj (congrArg Prod.fst (Sum.inr.inj (Sum.inr.inj he)))))
    · contradiction
  · rw [shortName,dif_neg pi,shortName,dif_pos pj] at he; split at he
    · exact False.elim (B.left_ne_right _ _ (Sum.inl.inj (congrArg Prod.fst (Sum.inr.inj (Sum.inr.inj he.symm)))))
    · contradiction
  · simp only [shortName,dif_neg pi,dif_neg pj] at he; split at he <;> split at he
    · exact ‹i = B.r ∧ _›.1.trans ‹j = B.r ∧ _›.1.symm
    · contradiction
    · contradiction
    · exact Sum.inl.inj (Sum.inl.inj he)

theorem short_ne_mid (hk : 2 ≤ k) (i : Hubs h) (w : B.Long a) (j : Fin (k-1)) :
    B.shortName hk i ≠ mid (B.wire w) j := by
  unfold shortName; split <;> rename_i p
  · exact fun he ↦ B.left_ne_wire p.2 w (congrArg Prod.fst (Sum.inr.inj (Sum.inr.inj he)))
  · split <;> rename_i q
    · exact fun he ↦ B.right_ne_wire q.2 (fun hd ↦ p ⟨q.1.trans hd.2.2.symm,hd.1⟩) w
        (congrArg Prod.fst (Sum.inr.inj (Sum.inr.inj he)))
    · simp

/-- No switched short can ever consume a hub name (also across different cuts). -/
theorem short_ne_hub (hk : 2 ≤ k) (i j : Hubs h) : B.shortName (a:=a) hk i ≠ hub j := by
  unfold shortName; split
  · simp [leftNear]
  · split <;> simp [rightNear]
private theorem short_ne_term (hk : 2 ≤ k) (i : Hubs h) (t : Term a) : B.shortName hk i ≠ B.termName (k:=k) t := by
  unfold termName termWire shortName; split <;> repeat' split <;> simp [dst,leftNear,rightNear]

theorem termName_injective : Function.Injective (B.termName (a:=a) (k:=k)) := by
  intro t v he; unfold termName termWire at he; split at he <;> split at he
  · exact B.switch_unique ‹_› ‹_›
  · contradiction
  · contradiction
  · exact Sum.inr.inj (Sum.inl.inj he)

private theorem term_ne_hub (t : Term a) (i : B.BH) : B.termName (k:=k) t ≠ hub i.val := by
  unfold termName termWire; split
  · intro eq; have eq' := Sum.inl.inj (Sum.inr.inj eq)
    exact (not_lt_of_ge (B.mem_inside.mp i.property).2) (eq' ▸ B.rightEdge_lt _)
  · simp [dst]
private theorem term_ne_mid (t : Term a) (w : Link a) (j : Fin (k-1)) : B.termName t ≠ mid w j := by
  unfold termName termWire; split <;> simp [dst]

theorem labelName_injective (hk : 2 ≤ k) : Function.Injective (B.labelName (a:=a) hk) := by
  rintro (i|t) (j|v) he
  · exact congrArg Sum.inl (Subtype.ext (B.shortName_injective hk he))
  · exact False.elim (B.short_ne_term hk _ _ he)
  · exact False.elim (B.short_ne_term hk _ _ he.symm)
  · exact congrArg Sum.inr (Subtype.ext (B.termName_injective he))

theorem label_ne_hub (hk : 2 ≤ k) (v : B.Label a) (i : B.BH) : B.labelName hk v ≠ hub i.val := by
  cases v with
  | inl j => exact B.short_ne_hub hk _ _
  | inr t => exact B.term_ne_hub _ _
theorem label_ne_mid (hk : 2 ≤ k) (v : B.Label a) (w : B.Long a) (j : Fin (k-1)) :
    B.labelName hk v ≠ mid (B.wire w) j := by
  cases v with
  | inl i => exact B.short_ne_mid hk _ _ _
  | inr t => exact B.term_ne_mid _ _ _

theorem place_injective (hk : 2 ≤ k) : Function.Injective (B.place (a:=a) hk) := by
  rintro (v|i|⟨w,j⟩) (u|d|⟨p,q⟩) he
  · exact congrArg Sum.inl (B.labelName_injective hk he)
  · exact False.elim (B.label_ne_hub hk _ _ he)
  · exact False.elim (B.label_ne_mid hk _ _ _ he)
  · exact False.elim (B.label_ne_hub hk _ _ he.symm)
  · exact congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext (Sum.inl.inj (Sum.inr.inj he)))
  · cases Sum.inr.inj he
  · exact False.elim (B.label_ne_mid hk _ _ _ he.symm)
  · cases Sum.inr.inj he
  · have eq := Sum.inr.inj (Sum.inr.inj he)
    obtain rfl := B.wire_injective (congrArg Prod.fst eq)
    obtain rfl := congrArg Prod.snd eq
    rfl

/-- All roles strictly on the left side, including the internals of the left
cut link (through the near vertex at position `k-1`). -/
def leftCap : Set (Role a k)
  | .inl (.inl i) | .inr (.inl i) => i < B.l
  | .inl (.inr t) | .inr (.inr (.inr t,_)) => t.1 < B.l
  | .inr (.inr (.inl e,_)) => e.castSucc < B.l

/-- At a right short credit the cut-link internals are in the cap. At a
terminal credit or miss, the cap stops at the outside hub. -/
def rightCap : Set (Role a k)
  | .inl (.inl i) | .inr (.inl i) => B.r < i
  | .inl (.inr t) | .inr (.inr (.inr t,_)) => B.r < t.1
  | .inr (.inr (.inl e,_)) => B.r < e.castSucc ∨ (B.r = e.castSucc ∧ ¬B.both)

theorem caps_disjoint : Disjoint (B.leftCap (a:=a) (k:=k)) B.rightCap := by
  apply Set.disjoint_left.mpr
  rintro ((i|t)|i|⟨e|t,j⟩) hl hr
  · exact (not_lt_of_ge B.le) (lt_trans (show B.r < i from hr) hl)
  · exact (not_lt_of_ge B.le) (lt_trans (show B.r < t.1 from hr) hl)
  · exact (not_lt_of_ge B.le) (lt_trans (show B.r < i from hr) hl)
  · rcases hr with hr | ⟨hr,-⟩
    · exact (not_lt_of_ge B.le) (lt_trans hr hl)
    · exact (not_lt_of_ge B.le) (hr.symm ▸ (show e.castSucc < B.l from hl))
  · exact (not_lt_of_ge B.le) (lt_trans (show B.r < t.1 from hr) hl)

end Interval
end Erdos571.Hub
