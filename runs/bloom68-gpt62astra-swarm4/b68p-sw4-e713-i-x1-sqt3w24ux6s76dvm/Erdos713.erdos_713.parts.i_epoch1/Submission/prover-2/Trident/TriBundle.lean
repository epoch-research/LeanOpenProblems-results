import Submission.Trident.TriIndex

/-!
# Physical lines and their logical addresses

There are thirteen labels on each real line. The other lines are private to
one logical point; `role` records this distinction. These certificates are
used in both directions of the cap test.
-/

namespace Trident.TriIndex

/-- A requested line on a single red/blue pair. -/
def low (r : Fin 29) (b : Fin 62) {n : ℕ} (h : n ≤ tri.req r b) (u : Fin n) : tri.Line :=
  .inr ⟨r,b,u.castLE h⟩

theorem low_inj (r : Fin 29) (b : Fin 62) {n : ℕ} (h : n ≤ tri.req r b) :
    Function.Injective (low r b h) := by
  intro u v e
  let serial : tri.Line → ℕ := Sum.elim (fun _ => 0) (fun a => a.2.2.val)
  exact Fin.ext (congrArg serial e)

theorem low_ne {r s : Fin 29} {b c : Fin 62} {m n : ℕ}
    {hr : m ≤ tri.req r b} {hs : n ≤ tri.req s c} (h : r ≠ s ∨ b ≠ c)
    (u : Fin m) (v : Fin n) : low r b hr u ≠ low s c hs v := by
  intro e
  rcases h with h|h
  · exact h (congrArg (Sum.elim (fun _ => 0) (fun a : tri.Low => a.1)) e)
  · exact h (congrArg (Sum.elim (fun _ => 0) (fun a : tri.Low => a.2.1)) e)

@[simp] theorem inc_lowR (r : Fin 29) (b : Fin 62) {n : ℕ} (h : n ≤ tri.req r b) (u : Fin n) :
    tri.Inc (.inl r) (low r b h u) := rfl
@[simp] theorem inc_lowB (r : Fin 29) (b : Fin 62) {n : ℕ} (h : n ≤ tri.req r b) (u : Fin n) :
    tri.Inc (.inr b) (low r b h u) := rfl

theorem req_real (l : Fin 8) : tri.req (realR l) (realB l) = if l.val < 6 then 12 else 13 := by
  decide +revert

/-- Sheet 12 is the center on triples; otherwise the sheet is the serial number
of a degree-two line on the first and second flag. -/
def realLine (l : Fin 8) (u : Fin 13) : tri.Line :=
  if h : l.val < 6 ∧ u.val = 12 then .inl ⟨21+l.val, by omega⟩
  else .inr ⟨realR l, realB l, ⟨u.val, by rw [req_real]; split <;> omega⟩⟩

def highRole (z : Fin 27) : Fin 7 ⊕ Fin 8 :=
  if h : z.val < 21 then .inl ⟨z.val / 3, by omega⟩ else .inr ⟨z.val - 21, by omega⟩

def lowRole (r : Fin 29) (b : Fin 62) : Fin 7 ⊕ Fin 8 :=
  if h : 21 ≤ r.val ∧ 42 ≤ b.val then .inr ⟨r.val-21, by omega⟩ else .inl (redCell r).1

def role : tri.Line → Fin 7 ⊕ Fin 8 := Sum.elim highRole (fun a => lowRole a.1 a.2.1)

def sheet : tri.Line → Fin 13
  | .inl _ => 12
  | .inr ⟨r,b,t⟩ => ⟨t.val,t.isLt.trans_le (tri_capped.1 r b)⟩

theorem role_realLine (l : Fin 8) (u : Fin 13) : role (realLine l u) = .inr l := by
  decide +revert

theorem sheet_realLine (l : Fin 8) (u : Fin 13) : sheet (realLine l u) = u := by
  decide +revert

theorem realLine_injective : Function.Injective (fun a : Fin 8 × Fin 13 => realLine a.1 a.2) := by
  rintro ⟨l,u⟩ ⟨l',u'⟩ e
  have er := congrArg role e
  have es := congrArg sheet e
  exact Prod.ext (by simpa only [role_realLine, Sum.inr.injEq] using er)
    (by simpa only [sheet_realLine] using es)

/-- `role` and `sheet` distinguish all real-line representatives. -/
theorem realLine_of_role (j : tri.Line) (l : Fin 8) (h : role j = .inr l) :
    realLine l (sheet j) = j := by
  rcases j with z|⟨r,b,t⟩
  · decide +revert +kernel
  · change lowRole r b = .inr l at h
    have hpair : r = realR l ∧ b = realB l := by
      have pos : 0 < tri.req r b := Nat.zero_lt_of_lt t.isLt
      clear t
      revert l; revert b; revert r
      decide +kernel
    rcases hpair with ⟨rfl,rfl⟩
    have hlt := t.isLt.trans_le (req_real l).le
    have hs : (sheet (.inr ⟨realR l,realB l,t⟩)).val = t.val := rfl
    unfold realLine
    split
    · rename_i H
      rw [if_pos H.1] at hlt; omega
    · rfl

/-- Incidence projected to the address of a line: either the incident point
belongs to its private group, or it is a flag of that real line. -/
def routed (g : Fin 7) : Fin 7 ⊕ Fin 8 → Prop
  | .inl q => g = q
  | .inr l => F2Inc g l

instance (g : Fin 7) (a : Fin 7 ⊕ Fin 8) : Decidable (routed g a) := by
  cases a <;> unfold routed <;> infer_instance

theorem inc_role (p : tri.Point) (j : tri.Line) (h : tri.Inc p j) :
    routed (cell p).1 (role j) := by
  rcases j with z|⟨r,b,t⟩
  · rcases p with r|b
    · change r = tri.owner z at h; subst r; decide +revert +kernel
    · change b = tri.leaf (z,0) ∨ b = tri.leaf (z,1) at h
      rcases h with rfl|rfl <;> decide +revert +kernel
  · have pos := Nat.zero_lt_of_lt t.isLt
    have H : routed (redCell r).1 (lowRole r b) ∧ routed (blueCell b).1 (lowRole r b) := by
      revert pos; clear h t p; revert b; revert r; decide +kernel
    rcases p with a|c
    · change a = r at h; subst a; exact H.1
    · change c = b at h; subst c; exact H.2

theorem real_endpoints (l : Fin 8) (u : Fin 13) :
    tri.Inc (.inl (realR l)) (realLine l u) ∧ tri.Inc (.inr (realB l)) (realLine l u) := by
  decide +revert +kernel

theorem real_groups (l : Fin 8) : (redCell (realR l)).1 = first l ∧
    (blueCell (realB l)).1 = second l ∧ first l ≠ second l := by decide +revert

theorem real_flag (p : Fin 7) (l : Fin 8) (h : F2Inc p l) :
    ∃ a : tri.Point, (cell a).1 = p ∧ tri.Inc a (realLine l 12) := by decide +revert +kernel

/-- The disjoint physical blocks, one of size 13 for each of the fifteen logical objects. -/
def block : ((Fin 7 ⊕ Fin 8) × Fin 13) → tri.Vertex
  | (.inl g,u) => .inl (coords.symm (g,u))
  | (.inr l,u) => .inr (realLine l u)

theorem block_injective : Function.Injective block := by
  rintro ⟨g|l,u⟩ ⟨g'|l',u'⟩ e
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (coords.symm.injective (Sum.inl.inj e)); rfl
  · contradiction
  · contradiction
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (@realLine_injective (l,u) (l',u') (Sum.inr.inj e)); rfl

end Trident.TriIndex
