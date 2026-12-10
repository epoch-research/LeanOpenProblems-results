import FormalConjecturesUtil

/-!
# Carry transitions for two graph digits separated by free guard digits

The addition of a pair of digits in radix `p` with an incoming carry is split
into its target residue and its outgoing carry. In a free guard of radix `S`
the number of pairs inducing each carry is sandwiched between quantities that
are independent of the input carry. No primality is needed here.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos66.SlotGuard

open scoped BigOperators Classical
noncomputable section

abbrev Bit := Fin 2

def outCarry {p : ℕ} (a b : Fin p) (c : Bit) : Bit :=
  ⟨(a.val+b.val+c.val)/p, (Nat.div_lt_iff_lt_mul (by have := a.isLt; omega)).2 (by
      have := a.isLt; have := b.isLt; have := c.isLt; omega)⟩

def matchDigit {p : ℕ} (a b T : Fin p) (c : Bit) : Prop := (a.val+b.val+c.val)%p=T.val

theorem matchDigit_iff {p : ℕ} (a b T : Fin p) (c : Bit) :
    matchDigit a b T c ↔ a.val+b.val+c.val=T.val+p*(outCarry a b c).val := by
  change _ % p = _ ↔ _ = _ + p * (_ / p)
  constructor
  · intro h; rw [← h]; exact (Nat.mod_add_div _ _).symm
  · intro h; have h' := congrArg (·%p) h
    simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt T.isLt] using h'

theorem exact_iff {p : ℕ} (a b T : Fin p) (c d : Bit) :
    a.val+b.val+c.val=T.val+p*d.val ↔ matchDigit a b T c ∧ outCarry a b c=d := by
  have hp : 0 < p := by have := a.isLt; omega
  constructor
  · intro h
    have h' := (Nat.div_mod_unique hp).2 ⟨h.symm,T.isLt⟩
    exact ⟨h'.2, Fin.ext h'.1⟩
  · rintro ⟨h,rfl⟩; exact (matchDigit_iff ..).1 h

abbrev GuardSol {S : ℕ} (G : Fin S) (e b : Bit) :=
  {z : Fin S × Fin S // z.1.val+z.2.val+e.val=G.val+S*b.val}

def lo {S : ℕ} (G : Fin S) (b : Bit) : ℕ := if b=0 then G.val else S-G.val-1

def hi {S : ℕ} (G : Fin S) (b : Bit) : ℕ := if b=0 then G.val+1 else S-G.val

def guardWeight {S : ℕ} (G : Fin S) (e b : Bit) : ℕ :=
  if b=0 then G.val+1-e.val else S-G.val-1+e.val

theorem guardWeight_bounds {S} (G : Fin S) (e b : Bit) :
    lo G b ≤ guardWeight G e b ∧ guardWeight G e b ≤ hi G b := by
  have := G.isLt
  have := e.isLt
  by_cases h : b=0 <;> simp [lo,hi,guardWeight,h] <;> omega

/-- For no outgoing carry, use the first guard digit. With an outgoing carry,
subtract the first digit from `S-1`, parametrizing in the reverse direction. -/
def guardEquiv {S : ℕ} (G : Fin S) (e b : Bit) :
    GuardSol G e b ≃ Fin (guardWeight G e b) := by
  have hG := G.isLt
  have he := e.isLt
  by_cases hb : b=0
  · subst b
    refine { toFun := fun z => ⟨z.val.1.val, ?_⟩,
             invFun := fun z => ⟨(⟨z.val, ?_⟩,⟨G.val-e.val-z.val, ?_⟩), ?_⟩,
             left_inv := ?_, right_inv := ?_ }
    · have h := z.property
      change _ + _ + _ = G.val + S*0 at h
      change _ < G.val+1-e.val
      omega
    · have h := z.isLt; change _ < G.val+1-e.val at h; omega
    · omega
    · have h := z.isLt; change _ < G.val+1-e.val at h
      change z.val + (G.val-e.val-z.val) + e.val = G.val + S*0; omega
    · rintro ⟨⟨x,y⟩,h⟩; apply Subtype.ext; apply Prod.ext
      · rfl
      · apply Fin.ext
        change G.val-e.val-x.val=y.val
        change x.val+y.val+e.val=G.val+S*0 at h
        omega
    · intro z; rfl
  · obtain rfl : b = 1 := by
      apply Fin.ext; have := b.isLt
      have hn : b.val ≠ 0 := by intro h; exact hb (Fin.ext h)
      change b.val = 1; omega
    refine { toFun := fun z => ⟨S-1-z.val.1.val, ?_⟩,
             invFun := fun z => ⟨(⟨S-1-z.val, ?_⟩,⟨G.val+1+z.val-e.val, ?_⟩), ?_⟩,
             left_inv := ?_, right_inv := ?_ }
    · have h := z.property; have := z.val.1.isLt; have := z.val.2.isLt
      change _ + _ + _ = G.val + S*1 at h
      change _ < S-G.val-1+e.val; omega
    · omega
    · have h := z.isLt; change _ < S-G.val-1+e.val at h; omega
    · have h := z.isLt; change _ < S-G.val-1+e.val at h
      change S-1-z.val + (G.val+1+z.val-e.val) + e.val = G.val+S*1; omega
    · rintro ⟨⟨x,y⟩,h⟩; apply Subtype.ext; apply Prod.ext
      · apply Fin.ext; change S-1-(S-1-x.val)=x.val; have := x.isLt; omega
      · apply Fin.ext; change G.val+1+(S-1-x.val)-e.val=y.val
        change x.val+y.val+e.val=G.val+S*1 at h
        have := x.isLt; omega
    · intro z; apply Fin.ext; change S-1-(S-1-z.val)=z.val
      have h := z.isLt; change _ < S-G.val-1+e.val at h
      omega

@[simp] theorem card_guard {S : ℕ} (G : Fin S) (e b : Bit) :
    Fintype.card (GuardSol G e b) = guardWeight G e b := by
  simpa using Fintype.card_congr (guardEquiv G e b)

@[simp] theorem sum_lo {S : ℕ} (G : Fin S) : ∑ b : Bit, lo G b = S-1 := by
  simp [Fin.sum_univ_two,lo]; have := G.isLt; omega

@[simp] theorem sum_hi {S : ℕ} (G : Fin S) : ∑ b : Bit, hi G b = S+1 := by
  simp [Fin.sum_univ_two,hi]; have := G.isLt; omega

theorem peel {p : ℕ} (a b T : Fin p) (c : Bit) (A B N : ℕ) :
    a.val+p*A+(b.val+p*B)+c.val=T.val+p*N ↔
    matchDigit a b T c ∧ A+B+(outCarry a b c).val=N := by
  have e : a.val+p*A+(b.val+p*B)+c.val = (a.val+b.val+c.val)+p*(A+B) := by ring
  rw [e]
  have hp : 0<p := by have := a.isLt; omega
  constructor
  · intro h
    have hh := congrArg (·%p) h
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt T.isLt] at hh
    refine ⟨hh,?_⟩
    rw [(matchDigit_iff ..).1 hh] at h
    apply Nat.eq_of_mul_eq_mul_left hp
    simpa only [Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using Nat.add_left_cancel (show T.val + (p*(outCarry a b c).val+p*(A+B)) = T.val+p*N by simpa only [Nat.add_assoc] using h)
  · rintro ⟨h,rfl⟩; rw [(matchDigit_iff ..).1 h]; ring

/-- The free digits are in slots two and four (least significant first). -/
abbrev Word (p S : ℕ) := Fin p × Fin S × Fin p × Fin S

def wordVal {p S : ℕ} (w : Word p S) : ℕ :=
  w.1.val+p*(w.2.1.val+S*(w.2.2.1.val+p*w.2.2.2.val))

def wordBase (p S : ℕ) := p*S*p*S

theorem wordEq_iff {p S : ℕ} (a b T : Word p S) (c d : Bit) :
    wordVal a + wordVal b + c.val = wordVal T + wordBase p S * d.val ↔
      matchDigit a.1 b.1 T.1 c ∧
      matchDigit a.2.1 b.2.1 T.2.1 (outCarry a.1 b.1 c) ∧
      matchDigit a.2.2.1 b.2.2.1 T.2.2.1 (outCarry a.2.1 b.2.1 (outCarry a.1 b.1 c)) ∧
      a.2.2.2.val+b.2.2.2.val+
          (outCarry a.2.2.1 b.2.2.1 (outCarry a.2.1 b.2.1 (outCarry a.1 b.1 c))).val =
        T.2.2.2.val+S*d.val := by
  simp only [wordVal,wordBase]
  rw [show T.1.val+p*(T.2.1.val+S*(T.2.2.1.val+p*T.2.2.2.val))+p*S*p*S*d.val =
      T.1.val+p*(T.2.1.val+S*(T.2.2.1.val+p*(T.2.2.2.val+S*d.val))) by ring]
  rw [peel,peel,peel]

abbrev Root {p : ℕ} (P Q : Fin p → Fin p → Prop) (X Y : Fin p) (c v : Bit) :=
  {r : (Fin p × Fin p) × (Fin p × Fin p) //
     P r.1.1 r.2.1 ∧ Q r.1.2 r.2.2 ∧
     matchDigit r.1.1 r.1.2 X c ∧ matchDigit r.2.1 r.2.2 Y v}

abbrev Sol {p S : ℕ} (P Q : Fin p → Fin p → Prop) (T : Word p S) (c d : Bit) :=
  {w : Word p S × Word p S //
     P w.1.1 w.1.2.2.1 ∧ Q w.2.1 w.2.2.2.1 ∧
     wordVal w.1+wordVal w.2+c.val=wordVal T+wordBase p S*d.val}

abbrev Pieces {p S : ℕ} (P Q : Fin p → Fin p → Prop) (T : Word p S) (c d : Bit) :=
  (v : Bit) × (r : Root P Q T.1 T.2.2.1 c v) ×
    GuardSol T.2.1 (outCarry r.val.1.1 r.val.1.2 c) v ×
    GuardSol T.2.2.2 (outCarry r.val.2.1 r.val.2.2 v) d

private def splitSol {p S : ℕ} {P Q : Fin p → Fin p → Prop} {T : Word p S} {c d : Bit}
    (w : Sol P Q T c d) : Pieces P Q T c d := by
  let a := w.val.1
  let b := w.val.2
  have hw := (wordEq_iff a b T c d).1 w.property.2.2
  have hx := hw.1; have hg := hw.2.1; have hy := hw.2.2.1; have hh := hw.2.2.2
  let e := outCarry a.1 b.1 c
  let v := outCarry a.2.1 b.2.1 e
  exact ⟨v, ⟨((a.1,b.1),(a.2.2.1,b.2.2.1)), w.property.1,w.property.2.1,hx,hy⟩,
        ⟨(a.2.1,b.2.1), (matchDigit_iff ..).1 hg⟩,
        ⟨(a.2.2.2,b.2.2.2),hh⟩⟩

private def joinPieces {p S : ℕ} {P Q : Fin p → Fin p → Prop} {T : Word p S} {c d : Bit}
    (w : Pieces P Q T c d) : Sol P Q T c d := by
  rcases w with ⟨v, ⟨⟨⟨x,x'⟩,⟨y,y'⟩⟩,hxy⟩, ⟨⟨g,g'⟩,hg0⟩, ⟨⟨h,h'⟩,hh⟩⟩
  have h1 := hxy.1; have h2 := hxy.2.1; have hx := hxy.2.2.1; have hy := hxy.2.2.2
  have hG := (exact_iff g g' T.2.1 (outCarry x x' c) v).1 hg0
  have hg := hG.1; have hv := hG.2
  refine ⟨((x,g,y,h),(x',g',y',h')), h1,h2,(wordEq_iff ..).2 ⟨hx,hg,?_,?_⟩⟩
  · simpa only [hv] using hy
  · simpa only [hv] using hh

/-- Separate all roots of the two congruences before counting the guards. -/
def slotEquiv {p S : ℕ} (P Q : Fin p → Fin p → Prop) (T : Word p S) (c d : Bit) :
    Sol P Q T c d ≃ Pieces P Q T c d where
  toFun := splitSol
  invFun := joinPieces
  left_inv := by intro z; rfl
  right_inv := by
    rintro ⟨v, ⟨⟨⟨x,x'⟩,⟨y,y'⟩⟩,h1,h2,hx,hy⟩, ⟨⟨g,g'⟩,hg⟩, ⟨⟨h,h'⟩,hh⟩⟩
    have hv := ((exact_iff g g' T.2.1 (outCarry x x' c) v).1 hg).2
    subst v; rfl
/-- Exact count of graph-compatible representations of the encoded target,
with fixed input and terminal carries. -/
theorem slot_card_eq {p S : ℕ} (P Q : Fin p → Fin p → Prop) (T : Word p S) (c d : Bit) :
    Fintype.card (Sol P Q T c d) =
      ∑ v : Bit, ∑ r : Root P Q T.1 T.2.2.1 c v,
        guardWeight T.2.1 (outCarry r.val.1.1 r.val.1.2 c) v *
        guardWeight T.2.2.2 (outCarry r.val.2.1 r.val.2.2 v) d := by
  rw [Fintype.card_congr (slotEquiv P Q T c d)]
  simp only [Pieces,Fintype.card_sigma,Fintype.card_prod,card_guard]

/-- Bounds with the ordinary modular root count of the data digits and guard
weights independent of those roots. All quantities are **unnormalized**; the
lower/upper guard weights sum to `S-1`, respectively `S+1`. -/
theorem slot_card_bounds {p S : ℕ} (P Q : Fin p → Fin p → Prop) (T : Word p S) (c d : Bit) :
    (∑ v : Bit, Fintype.card (Root P Q T.1 T.2.2.1 c v) * lo T.2.1 v * lo T.2.2.2 d)
      ≤ Fintype.card (Sol P Q T c d) ∧
    Fintype.card (Sol P Q T c d)
      ≤ ∑ v : Bit, Fintype.card (Root P Q T.1 T.2.2.1 c v) * hi T.2.1 v * hi T.2.2.2 d := by
  rw [slot_card_eq]
  constructor
  · apply Finset.sum_le_sum; intro v _
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Root P Q T.1 T.2.2.1 c v)))
      (fun r _ => Nat.mul_le_mul (guardWeight_bounds T.2.1 (outCarry r.val.1.1 r.val.1.2 c) v).1
        (guardWeight_bounds T.2.2.2 (outCarry r.val.2.1 r.val.2.2 v) d).1)
    simpa [Nat.mul_assoc] using h
  · apply Finset.sum_le_sum; intro v _
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Root P Q T.1 T.2.2.1 c v)))
      (fun r _ => Nat.mul_le_mul (guardWeight_bounds T.2.1 (outCarry r.val.1.1 r.val.1.2 c) v).2
        (guardWeight_bounds T.2.2.2 (outCarry r.val.2.1 r.val.2.2 v) d).2)
    simpa [Nat.mul_assoc] using h

end
end Erdos66.SlotGuard
