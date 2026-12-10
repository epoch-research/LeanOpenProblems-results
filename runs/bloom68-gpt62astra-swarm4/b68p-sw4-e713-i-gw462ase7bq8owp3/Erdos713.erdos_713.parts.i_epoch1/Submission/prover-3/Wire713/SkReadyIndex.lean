import Submission.Wire713.Pattern

/-! Reindex the skeleton by the order in which its vertices are placed. -/

namespace Wire713.SkBuild

open Finset
noncomputable section

abbrev Flag := {p : Fin 7 × Fin 10 // flag p.1 p.2}
abbrev PositiveFlag := {p : Fin 7 × Fin 10 // flag p.1 p.2 ∧ atLine p.1 p.2 ≠ 0}

/-- Slot of the leaf of the original star indexed by this flag. -/
def leaf : Flag ↪ Fin 7 × Fin 6 where
  toFun p := (p.1.1, ⟨atPoint p.1.1 p.1.2, atPoint_lt _ _ p.2⟩)
  inj' := by
    rintro ⟨⟨i,j⟩,hp⟩ ⟨⟨i',j'⟩,hq⟩ h
    obtain rfl : i = i' := congrArg Prod.fst h
    obtain rfl : j = j' := atPoint_inj _ _ _ hp hq (congrArg (fun p ↦ p.2.val) h)
    rfl

def slot (r : ℕ) (p : Flag) : Port r := flagPort r p.1.1 p.1.2

def firstFlag (j : Fin 10) : Flag :=
  ⟨((ref_present j).choose, j), (ref_present j).choose_spec.1⟩

@[simp] theorem slot_first (r : ℕ) (j : Fin 10) : slot r (firstFlag j) = ref (.inl j) := by
  simp [slot, firstFlag, flagPort, ref, (ref_present j).choose_spec.2]

theorem extra_two {r : ℕ} (hr : 10 ≤ r) : 2 ≤ extra r := by
  have h := Nat.mul_le_mul hr hr
  dsimp [extra, s]
  rw [pow_two]
  omega

theorem slot_injective {r : ℕ} (hr : 10 ≤ r) : Function.Injective (slot r) := by
  rintro ⟨⟨i,j⟩,hp⟩ ⟨⟨i',j'⟩,hq⟩ h
  obtain rfl : j = j' := Sum.inl.inj (congrArg Sigma.fst h)
  have he := congrArg (fun p : Port r ↦ p.2.val) h
  change min (atLine i j) (extra r) = min (atLine i' j) (extra r) at he
  have hE := extra_two hr
  have hp' : atLine i j ≤ extra r := by have := atLine_lt i j hp; omega
  have hq' : atLine i' j ≤ extra r := by have := atLine_lt i' j hq; omega
  rw [min_eq_left hp', min_eq_left hq'] at he
  obtain rfl := atLine_inj _ _ _ hp hq he
  rfl

def IsOld {r : ℕ} (w : Wire r) : Prop := ∃ p : Flag, slot r p = nextPort w
instance {r} (w : Wire r) : Decidable (IsOld w) :=
  inferInstanceAs (Decidable (∃ p : Flag, slot r p = nextPort w))

abbrev OldWire (r : ℕ) := {w : Wire r // IsOld w}
abbrev NewWire (r : ℕ) := {w : Wire r // ¬ IsOld w}

def tip {r : ℕ} (w : OldWire r) : Flag := w.2.choose

theorem slot_tip {r : ℕ} (w : OldWire r) : slot r (tip w) = nextPort w.1 := w.2.choose_spec

theorem old_group {r : ℕ} (w : OldWire r) : w.1.1 = .inl (tip w).1.2 :=
  (congrArg Sigma.fst (slot_tip w)).symm

theorem tip_positive {r : ℕ} (w : OldWire r) : atLine (tip w).1.1 (tip w).1.2 ≠ 0 := by
  have h := congrArg (fun p : Port r ↦ p.2.val) (slot_tip w)
  intro hzero
  simp [slot, flagPort, nextPort, hzero] at h

theorem tip_ne_first {r : ℕ} (w : OldWire r) : tip w ≠ firstFlag (tip w).1.2 := by
  intro h
  exact tip_positive w ((congrArg (fun p : Flag ↦ atLine p.1.1 p.1.2) h).trans
    (ref_present _).choose_spec.2)

theorem next_injective {r : ℕ} : Function.Injective (@nextPort r) := by
  rintro ⟨g,k⟩ ⟨g',k'⟩ h
  obtain rfl : g = g' := congrArg Sigma.fst h
  have h' := congrArg (fun p : Port r ↦ p.2.val) h
  obtain rfl : k = k' := Fin.ext (Nat.succ.inj h')
  rfl

theorem card_old_le (r : ℕ) : Fintype.card (OldWire r) ≤ 16 := by
  let emb : OldWire r ↪ PositiveFlag := ⟨fun w ↦ ⟨(tip w).1, (tip w).2, tip_positive w⟩, by
    intro w w' h
    have he : tip w = tip w' := Subtype.ext (congrArg (fun p : PositiveFlag ↦ p.val) h)
    exact Subtype.ext (next_injective ((slot_tip w).symm.trans
      ((congrArg (slot r) he).trans (slot_tip w'))))⟩
  have sz : Fintype.card PositiveFlag = 16 := by decide
  exact (Fintype.card_le_of_embedding emb).trans sz.le

abbrev Row (r : ℕ) := Fin 7 × Fin (extra r)
abbrev Points (r : ℕ) := Fin 7 ⊕ (OldWire r × Fin r)
abbrev Core (r : ℕ) := Points r ⊕ Flag
abbrev Rows (r : ℕ) := Core r ⊕ (Row r × Option (Fin 2))
abbrev Done (r : ℕ) := Rows r ⊕ (NewWire r × Option (Fin r))

/-- Names in the partially constructed skeleton after the point forks. -/
abbrev pointName {r} (i : Fin 7) : Rows r := .inl (.inl (.inl i))
abbrev flagName {r} (p : Flag) : Rows r := .inl (.inr p)
abbrev oldName {r} (w : OldWire r) (k : Fin r) : Rows r := .inl (.inl (.inr (w,k)))
abbrev rowName {r} (q : Row r) : Rows r := .inr (q, none)
abbrev guardName {r} (g : Guard r) : Rows r := .inr ((g.1,g.2.1), some g.2.2)

def refName {r} : Group r → Rows r
  | .inl j => flagName (firstFlag j)
  | .inr g => guardName g

def nextName {r} (w : Wire r) : Done r :=
  if h : IsOld w then .inl (flagName (tip ⟨w,h⟩)) else .inr (⟨w,h⟩, none)

def midName {r} (m : Mid r) : Done r :=
  if h : IsOld m.1 then .inl (oldName ⟨m.1,h⟩ m.2) else .inr (⟨m.1,h⟩, some m.2)

def name {r} : SkVert r → Done r
  | .inl (.inl (i,k)) => .inl (Fin.cases (pointName i) (fun n ↦ rowName (i,n)) k)
  | .inl (.inr ⟨g,k⟩) => Fin.cases (.inl (refName g)) (fun n ↦ nextName ⟨g,n⟩) k
  | .inr m => midName m

@[simp] theorem name_point {r} (i : Fin 7) :
    name (.tab (i,0)) = .inl (pointName (r := r) i) := rfl
@[simp] theorem name_row {r} (q : Row r) :
    name (.tab (q.1,q.2.succ)) = .inl (rowName q) := rfl
@[simp] theorem name_ref {r} (g : Group r) :
    name (.port (ref g)) = .inl (refName g) := rfl
@[simp] theorem name_next {r} (w : Wire r) :
    name (.port (nextPort w)) = nextName w := rfl
@[simp] theorem name_mid {r} (m : Mid r) : name (.mid m) = midName m := rfl

theorem name_slot {r} (hr : 10 ≤ r) (p : Flag) :
    name (.port (slot r p)) = .inl (flagName p) := by
  generalize h : slot r p = v
  obtain ⟨g,k⟩ := v
  cases k using Fin.cases with
  | zero =>
    obtain rfl : Sum.inl p.1.2 = g := congrArg Sigma.fst h
    have he := slot_injective hr (h.trans (slot_first r p.1.2).symm)
    change Sum.inl (flagName (firstFlag p.1.2)) = _
    rw [← he]
  | succ k =>
    let w : Wire r := ⟨g,k⟩
    have ho : IsOld w := ⟨p,h⟩
    change nextName w = _
    rw [nextName, dif_pos ho, slot_injective hr ((slot_tip ⟨w,ho⟩).trans h.symm)]

/-- Decode a construction name back to the vertex it paid for. -/
def unPoints {r} : Points r → SkVert r
  | .inl i => .tab (i,0)
  | .inr (w,k) => .mid (w.1,k)

def unCore {r} : Core r → SkVert r := Sum.elim unPoints (fun p ↦ .port (slot r p))

def unRows {r} : Rows r → SkVert r
  | .inl c => unCore c
  | .inr ((i,k), none) => .tab (i,k.succ)
  | .inr ((i,k), some z) => .port (ref (.inr (i,k,z)))

def unDone {r} : Done r → SkVert r
  | .inl a => unRows a
  | .inr (w, none) => .port (nextPort w.1)
  | .inr (w, some k) => .mid (w.1,k)

theorem un_refName {r} (g : Group r) : unRows (refName g) = .port (ref g) := by
  cases g with
  | inl j => exact congrArg SkVert.port (slot_first r j)
  | inr g => rfl

theorem un_name {r} : Function.LeftInverse (@unDone r) name := by
  rintro ((⟨i,k⟩ | ⟨g,k⟩) | m)
  · cases k using Fin.cases <;> rfl
  · cases k using Fin.cases with
    | zero => exact un_refName g
    | succ k =>
      change unDone (nextName ⟨g,k⟩) = _
      by_cases ho : IsOld (r := r) ⟨g,k⟩
      · rw [nextName, dif_pos ho]
        exact congrArg SkVert.port (slot_tip ⟨_,ho⟩)
      · rw [nextName, dif_neg ho]; rfl
  · change unDone (midName m) = _
    by_cases ho : IsOld m.1
    · rw [midName, dif_pos ho]; rfl
    · rw [midName, dif_neg ho]; rfl

theorem name_un {r} (hr : 10 ≤ r) : Function.LeftInverse (@name r) unDone := by
  rintro ((((i | ⟨w,k⟩) | p) | ⟨⟨i,k⟩, _ | z⟩) | ⟨w, _ | k⟩)
  · rfl
  · change midName (w.val,k) = _
    simp only [midName, dif_pos w.2]
  · exact name_slot hr p
  · rfl
  · rfl
  · change nextName w.val = _
    simp only [nextName, dif_neg w.2]
  · change midName (w.val,k) = _
    simp only [midName, dif_neg w.2]

def naming {r} (hr : 10 ≤ r) : SkVert r ≃ Done r := ⟨name, unDone, un_name, name_un hr⟩

theorem cost_done {r} (hr : 10 ≤ r) : Fintype.card (Done r) ≤ budget r := calc
  _ = Fintype.card (SkVert r) := Fintype.card_congr (naming hr).symm
  _ ≤ Fintype.card (XVert r) := Fintype.card_le_of_embedding Function.Embedding.inl
  _ ≤ _ := Nat.le_add_right _ _

end
end Wire713.SkBuild
