import Submission.Tables.Encoding

/-! # Whole-mask clauses and their inference rules

The two natural numbers in a clause store sets of atom indices at positive
and negative polarity. Atom `32*s.id + m` means that the *entire* value at
`s` is `m`. Input clauses are constructed here from the semantic hypotheses,
not trusted DIMACS input. Resolution removes one positive and one negative
occurrence of the same atom. -/

namespace Erdos508.Tables.Checked

structure Clause where
  pos : Nat
  neg : Nat
  deriving Inhabited, Lean.ToExpr

def atom (s : Site) (m : Code) := 32*s.id + m.val

def labels (X : Assignment) (i : Nat) : Prop := ∃ s, atom s (X s) = i

theorem labels_iff {X : Assignment} {s : Site} {m : Code} : labels X (atom s m) ↔ X s = m := by
  constructor
  · rintro ⟨t, h⟩
    simp only [atom] at h
    have h₁ : t.id = s.id := by omega
    have h₂ := Site.id_injective h₁
    subst t; apply Fin.ext; omega
  · rintro h; exact ⟨s, congrArg (atom s) h⟩

def Clause.TrueAt (v : Nat → Prop) (c : Clause) : Prop :=
  (∃ i, c.pos.testBit i = true ∧ v i) ∨ ∃ i, c.neg.testBit i = true ∧ ¬v i

def Claim (q : Bool) (c : Clause) : Prop := ∀ X : Assignment, Model q X → c.TrueAt (labels X)

def eraseBit (d i : Nat) := d ^^^ (d &&& bit i)

def resolve (i : Nat) (c d : Clause) : Clause :=
  ⟨eraseBit c.pos i ||| d.pos, c.neg ||| eraseBit d.neg i⟩

theorem resolve_claim (q : Bool) (i : Nat) (c d : Clause) (hc : Claim q c) (hd : Claim q d) :
    Claim q (resolve i c d) := by
  intro X h
  have C := hc X h
  have D := hd X h
  by_cases hi : labels X i
  · rcases D with ⟨j, hj, h'⟩ | ⟨j, hj, h'⟩
    · exact Or.inl ⟨j, by simp [resolve, hj], h'⟩
    · have hij : i ≠ j := fun e => h' (e ▸ hi)
      exact Or.inr ⟨j, by simp [resolve, eraseBit, bit, hij, hj], h'⟩
  · rcases C with ⟨j, hj, h'⟩ | ⟨j, hj, h'⟩
    · have hij : i ≠ j := fun e => hi (e ▸ h')
      exact Or.inl ⟨j, by simp [resolve, eraseBit, bit, hij, hj], h'⟩
    · exact Or.inr ⟨j, by simp [resolve, hj], h'⟩

theorem no_model {q : Bool} (h : Claim q ⟨0,0⟩) (X : Assignment) : ¬ Model q X := by
  intro hx
  simpa [Clause.TrueAt] using h X hx

private def join (c d : Clause) : Clause := ⟨c.pos ||| d.pos, c.neg ||| d.neg⟩
private def posAt (s : Site) (d : Nat) : Clause := ⟨d <<< (32*s.id),0⟩
private def negAt (s : Site) (m : Code) : Clause := ⟨0,bit (atom s m)⟩

private theorem join_left {v c d} (h : Clause.TrueAt v c) : (join c d).TrueAt v := by
  rcases h with ⟨i, hi, hv⟩ | ⟨i, hi, hv⟩
  · exact Or.inl ⟨i, by simp [join, hi], hv⟩
  · exact Or.inr ⟨i, by simp [join, hi], hv⟩

private theorem join_right {v c d} (h : Clause.TrueAt v d) : (join c d).TrueAt v := by
  rcases h with ⟨i, hi, hv⟩ | ⟨i, hi, hv⟩
  · exact Or.inl ⟨i, by simp [join, hi], hv⟩
  · exact Or.inr ⟨i, by simp [join, hi], hv⟩

private theorem posAt_true {X : Assignment} {s d} (h : Nat.testBit d (X s).val = true) :
    (posAt s d).TrueAt (labels X) := by
  exact Or.inl ⟨atom s (X s), by simp [posAt, atom, h], labels_iff.mpr rfl⟩

private theorem negAt_true {X : Assignment} {s m} (h : X s ≠ m) : (negAt s m).TrueAt (labels X) :=
  Or.inr ⟨atom s m, Nat.testBit_two_pow_self, fun hh => h (labels_iff.mp hh)⟩

private def collect (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => collect f n ||| (if f n then bit n else 0)

private theorem bit_collect {f : Nat → Bool} {i} (hi : f i = true) {n} (hn : i < n) :
    (collect f n).testBit i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : i = n
    · subst i; simp [collect, hi, bit]
    · simp [collect, ih (by omega)]

private def project (q : Bool) (t : Site) (ok : Nat → Bool) :=
  posAt t (dom q t &&& collect ok 32)

private theorem project_true {q X t ok} (h : Model q X) (hh : ok (X t).val = true) :
    (project q t ok).TrueAt (labels X) := posAt_true (by simp [h.domain t, bit_collect hh (X t).isLt])

/-- `ban` emits the forbidden tuple, `support` emits the disjunction of all
partners still compatible with the specified inputs. An invalid request for
a ban emits a valid domain clause instead. -/
inductive Source where
  | domain (s : Site)
  | ban₂ (e : Edge) (m n : Code)
  | support₂ (e : Edge) (rev : Bool) (m : Code)
  | ban₃ (e : Triple) (p m n : Code)
  | support₃ (e : Triple) (rev : Bool) (p m : Code)
  deriving Lean.ToExpr

private def orient (r : Binary) (rev : Bool) : Binary :=
  if rev then ⟨r.t, r.s, fun m n => r.ok n m⟩ else r

private def orient₃ (r : Ternary) (rev : Bool) : Ternary :=
  if rev then ⟨r.p, r.t, r.s, fun p m n => r.ok p n m⟩ else r

def Source.clause (q : Bool) : Source → Clause
  | .domain s => posAt s (dom q s)
  | .ban₂ e m n =>
    let r := e.rule
    if r.ok m n then posAt r.s (dom q r.s) else join (negAt r.s m) (negAt r.t n)
  | .support₂ e rev m =>
    let r := orient e.rule rev
    join (negAt r.s m) (project q r.t (r.ok m))
  | .ban₃ e p m n =>
    let r := e.rule q
    if r.ok p m n then posAt r.p (dom q r.p)
    else join (negAt r.p p) (join (negAt r.s m) (negAt r.t n))
  | .support₃ e rev p m =>
    let r := orient₃ (e.rule q) rev
    join (negAt r.p p) (join (negAt r.s m) (project q r.t (r.ok p m)))

theorem source_claim (q : Bool) (s : Source) : Claim q (s.clause q) := by
  intro X h; cases s with
  | domain => exact posAt_true (h.domain _)
  | ban₂ e m n =>
    simp only [Source.clause]; split
    · exact posAt_true (h.domain _)
    · rename_i hbad
      by_cases hs : X e.rule.s = m
      · apply join_right; apply negAt_true; intro ht; exact hbad (hs ▸ ht ▸ h.binary e)
      · exact join_left (negAt_true hs)
  | support₂ e rev m =>
    let r := orient e.rule rev
    have hok : r.ok (X r.s) (X r.t) = true := by cases rev <;> exact h.binary e
    by_cases hs : X r.s = m
    · exact join_right (project_true h (hs ▸ hok))
    · exact join_left (negAt_true hs)
  | ban₃ e p m n =>
    let r := e.rule q
    simp only [Source.clause]; split
    · exact posAt_true (h.domain _)
    · rename_i hbad
      by_cases hp : X r.p = p
      · apply join_right; by_cases hs : X r.s = m
        · apply join_right; apply negAt_true; intro ht
          have hh : r.ok (X r.p) (X r.s) (X r.t) = true := h.ternary e
          exact hbad (hp ▸ hs ▸ ht ▸ hh)
        · exact join_left (negAt_true hs)
      · exact join_left (negAt_true hp)
  | support₃ e rev p m =>
    let r := orient₃ (e.rule q) rev
    have hok : r.ok (X r.p) (X r.s) (X r.t) = true := by cases rev <;> exact h.ternary e
    by_cases hp : X r.p = p
    · apply join_right; by_cases hs : X r.s = m
      · exact join_right (project_true h (hp ▸ hs ▸ hok))
      · exact join_left (negAt_true hs)
    · exact join_left (negAt_true hp)

end Erdos508.Tables.Checked
