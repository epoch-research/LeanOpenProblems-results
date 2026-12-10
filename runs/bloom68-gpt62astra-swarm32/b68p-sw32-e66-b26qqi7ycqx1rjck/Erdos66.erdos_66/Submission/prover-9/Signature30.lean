import Mathlib

/-! # Finite signatures for a pair of guarded payload digits -/

namespace Erdos66.Signature

open Finset
noncomputable section

/-- Store the records of a bounded cardinality finite set, retaining repetitions. -/
def pack {α β : Type*} (s : Finset α) {r : ℕ} (_h : s.card ≤ r) (f : α → β) : Fin r → Option β :=
  fun k ↦ if hk : k.val < s.card then
    some (f ((s.equivFin.symm ⟨k.val, hk⟩).val)) else none

lemma sum_pack {α β M : Type*} [AddCommMonoid M] (s : Finset α) {r : ℕ} (h : s.card ≤ r)
    (f : α → β) (w : β → M) : ∑ k, (pack s h f k).elim 0 w = ∑ a ∈ s, w (f a) := by
  classical
  let g (j : ℕ) := if hj : j<s.card then w (f ((s.equivFin.symm ⟨j,hj⟩).val)) else 0
  calc
    _ = ∑ j ∈ range r, g j := by
      rw [← Fin.sum_univ_eq_sum_range g r]
      apply Fintype.sum_congr; intro j
      dsimp [pack, g]; split <;> rfl
    _ = ∑ j ∈ range s.card, g j := by
      symm; apply sum_subset (range_subset_range.mpr h)
      intro j _ hj
      simp only [g, dif_neg (show ¬j<s.card from fun H ↦ hj (mem_range.mpr H))]
    _ = ∑ j : Fin s.card, w (f ((s.equivFin.symm j).val)) := by
      rw [← Fin.sum_univ_eq_sum_range g s.card]
      simp [g]
    _ = ∑ a : s, w (f a) := Equiv.sum_comp s.equivFin.symm (fun a : s => w (f a.val))
    _ = ∑ a ∈ s, w (f a) := by simpa using Finset.sum_attach s (fun a => w (f a))

/-- A two-payload slot carries one guard digit after each payload. The integer
for the slot has the radix expansion `x + p*g + p*s*(y + p*h)`. -/
abbrev Word (p s : ℕ) := (Fin p × Fin s) × (Fin p × Fin s)
abbrev PairKey (α β : Type*) := α × β
abbrev Guard (s : ℕ) := Fin s × Fin s
abbrev Bits := Fin 2 × Fin 2

/-- Values and the ordinary tags attached to local supported points. -/
structure Codec (P U H : Type*) (p : ℕ) where
  payload : P → Fin p × Fin p
  palette : P → U
  hash : P → H

def asWord {P U H : Type*} {p s : ℕ} (C : Codec P U H p) (a : P) (g : Guard s) : Word p s :=
  (((C.payload a).1,g.1),((C.payload a).2,g.2))

def val {p s : ℕ} (w : Word p s) : ℕ :=
  w.1.1.val + p * (w.1.2.val + s * (w.2.1.val + p * w.2.2.val))

def base (p s : ℕ) := p*s*(p*s)

def pairRel {P U H Q V J : Type*} {p s : ℕ}
    (A : Codec P U H p) (B : Codec Q V J p)
    (n : Word p s) (u : PairKey U V) (h : PairKey H J) (v : Guard s × Guard s)
    (c c' : Fin 2) (ab : P×Q) : Prop :=
  (A.palette ab.1,B.palette ab.2)=u ∧ (A.hash ab.1,B.hash ab.2)=h ∧
  val (asWord A ab.1 v.1) + val (asWord B ab.2 v.2) + c.val = val n + base p s * c'.val

open scoped Classical in
def pairCount {P U H Q V J : Type*} {p s : ℕ} [Fintype P] [Fintype Q]
    (A : Codec P U H p) (B : Codec Q V J p)
    (n : Word p s) (u : PairKey U V) (h : PairKey H J) (v : Guard s × Guard s)
    (c c' : Fin 2) : ℕ := (univ.filter (pairRel A B n u h v c c')).card

open scoped Classical in
def raw {P U H Q V J : Type*} {p : ℕ} [Fintype P] [Fintype Q]
    (A : Codec P U H p) (B : Codec Q V J p) (u : PairKey U V)
    (n : Fin p × Fin p) (b : Bits) : Finset (P×Q) :=
  univ.filter fun ab ↦ (A.palette ab.1,B.palette ab.2)=u ∧
    ((A.payload ab.1).1.val + (B.payload ab.2).1.val + b.1.val) % p = n.1.val ∧
    ((A.payload ab.1).2.val + (B.payload ab.2).2.val + b.2.val) % p = n.2.val


/-- Carry from a single digit and an incoming bit. This also works for radix one. -/
def carry {p : ℕ} (x y : Fin p) (cin : Fin 2) : Fin 2 :=
  ⟨(x.val+y.val+cin.val)/p, (Nat.div_lt_iff_lt_mul (show 0<p by have := x.isLt; omega)).mpr
    (by have := x.isLt; have := y.isLt; have := cin.isLt; omega)⟩

def record {P U H Q V J : Type*} {p : ℕ} (A : Codec P U H p) (B : Codec Q V J p)
    (b : Bits) (ab : P×Q) : PairKey H J × Bits :=
  ((A.hash ab.1,B.hash ab.2),
    carry (A.payload ab.1).1 (B.payload ab.2).1 b.1,
    carry (A.payload ab.1).2 (B.payload ab.2).2 b.2)

/-- A single digit equation split into its little digit and the remaining equation. -/
private lemma peel {p : ℕ} (x y : ℕ) (t : Fin p) (z : ℕ) :
    x+p*y=t.val+p*z ↔ x%p=t.val ∧ x/p + y = z := by
  have hp : 0<p := (Nat.zero_le _).trans_lt t.isLt
  constructor
  · intro h
    constructor
    · simpa [Nat.mod_eq_of_lt t.isLt] using congrArg (· % p) h
    · simpa [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt t.isLt] using congrArg (· / p) h
  · rintro ⟨ht, hz⟩
    rw [← hz, Nat.mul_add, ← ht, ← Nat.add_assoc, Nat.mod_add_div]

variable {P U H Q V J : Type*} {p s r : ℕ}
variable (A : Codec P U H p) (B : Codec Q V J p)

/-- Conditions on the guard digits after conditioning the incoming carries for both payload digits. -/
def gate (n : Guard s) (h : PairKey H J) (v : Guard s × Guard s) (next cout : Fin 2)
    (t : PairKey H J × Bits) : Prop :=
  t.1 = h ∧
  t.2.1.val + v.1.1.val + v.2.1.val = n.1.val + s * next.val ∧
  t.2.2.val + v.1.2.val + v.2.2.val = n.2.val + s * cout.val

private lemma val_eq_iff (a b t : Word p s) (cin cout : Fin 2) :
    val a + val b + cin.val = val t + base p s * cout.val ↔
      (a.1.1.val+b.1.1.val+cin.val)%p = t.1.1.val ∧
      let cx := carry a.1.1 b.1.1 cin
      (a.1.2.val+b.1.2.val+cx.val)%s = t.1.2.val ∧
      let cy := carry a.1.2 b.1.2 cx
      (a.2.1.val+b.2.1.val+cy.val)%p = t.2.1.val ∧
      (carry a.2.1 b.2.1 cy).val + a.2.2.val + b.2.2.val = t.2.2.val + s*cout.val := by
  dsimp only [val, base]
  rw [show a.1.1.val+p*(a.1.2.val+s*(a.2.1.val+p*a.2.2.val)) +
            (b.1.1.val+p*(b.1.2.val+s*(b.2.1.val+p*b.2.2.val))) + cin.val =
          a.1.1.val+b.1.1.val+cin.val + p*((a.1.2.val+b.1.2.val)+s*((a.2.1.val+b.2.1.val)+p*(a.2.2.val+b.2.2.val))) by ring,
      show t.1.1.val+p*(t.1.2.val+s*(t.2.1.val+p*t.2.2.val)) + p*s*(p*s)*cout.val =
          t.1.1.val+p*(t.1.2.val+s*(t.2.1.val+p*(t.2.2.val+s*cout.val))) by ring,
      peel]
  dsimp [carry]
  rw [show (a.1.1.val+b.1.1.val+cin.val)/p + ((a.1.2.val+b.1.2.val)+s*((a.2.1.val+b.2.1.val)+p*(a.2.2.val+b.2.2.val))) =
      (a.1.2.val+b.1.2.val+(a.1.1.val+b.1.1.val+cin.val)/p)+s*((a.2.1.val+b.2.1.val)+p*(a.2.2.val+b.2.2.val)) by ring,
      peel]
  rw [show (a.1.2.val+b.1.2.val+(a.1.1.val+b.1.1.val+cin.val)/p)/s + (a.2.1.val+b.2.1.val+p*(a.2.2.val+b.2.2.val)) =
      (a.2.1.val+b.2.1.val+(a.1.2.val+b.1.2.val+(a.1.1.val+b.1.1.val+cin.val)/p)/s)+p*(a.2.2.val+b.2.2.val) by ring,
      peel]
  simp [Nat.add_assoc]

variable [Fintype P] [Fintype Q]

lemma raw_and_gate_iff (n : Word p s) (u : PairKey U V) (h : PairKey H J)
    (v : Guard s × Guard s) (cin next cout : Fin 2) (ab : P×Q) :
    ab ∈ raw A B u (n.1.1,n.2.1) (cin,next) ∧
      gate (n.1.2,n.2.2) h v next cout (record A B (cin,next) ab) ↔
    pairRel A B n u h v cin cout ab ∧
      next = carry v.1.1 v.2.1 (carry (A.payload ab.1).1 (B.payload ab.2).1 cin) := by
  classical
  simp only [raw, mem_filter, mem_univ, true_and, gate, record, pairRel, val_eq_iff, asWord]
  generalize hcx : carry (A.payload ab.1).1 (B.payload ab.2).1 cin = cx
  have hmid : cx.val + v.1.1.val + v.2.1.val = n.1.2.val + s * next.val ↔
      (v.1.1.val + v.2.1.val + cx.val) % s = n.1.2.val ∧
        next = carry v.1.1 v.2.1 cx := by
    rw [← add_zero (cx.val+v.1.1.val+v.2.1.val), show (cx.val+v.1.1.val+v.2.1.val)+0 =
        (v.1.1.val+v.2.1.val+cx.val)+s*0 by ring, peel]
    simp only [Nat.add_zero, Fin.ext_iff, carry, eq_comm]
  rw [hmid]
  constructor
  · rintro ⟨⟨hu,hx,hy⟩,hh,⟨hc,rfl⟩,hz⟩
    exact ⟨⟨hu,hh,hx,hc,hy,hz⟩,rfl⟩
  · rintro ⟨⟨hu,hh,hx,hc,hy,hz⟩,rfl⟩
    exact ⟨⟨hu,hx,hy⟩,hh,⟨hc,rfl⟩,hz⟩

/-- The finite data retained about a local target. It has no dependence on `p` or
on the population sizes `#P, #Q`, beyond the externally provided palettes. -/
abbrev Compressed (s r : ℕ) (U V H J : Type*) :=
    Guard s × ((PairKey U V × Bits) → Fin r → Option (PairKey H J × Bits))

def shape (bound : ∀ u n b, (raw A B u n b).card ≤ r) (n : Word p s) :
    Compressed s r U V H J :=
  ((n.1.2,n.2.2), fun (idx : PairKey U V × Bits) ↦
     pack (raw A B idx.1 (n.1.1,n.2.1) idx.2) (bound ..) (record A B idx.2))

open scoped Classical in
def reply (m : Compressed s r U V H J) (u : PairKey U V) (h : PairKey H J)
    (v : Guard s × Guard s) (cin cout : Fin 2) : ℕ :=
  ∑ next : Fin 2, ∑ i : Fin r, (m.2 (u,cin,next) i).elim 0 (fun t ↦ if gate m.1 h v next cout t then 1 else 0)

theorem reply_shape (bound : ∀ u n b, (raw A B u n b).card ≤ r)
    (n : Word p s) (u : PairKey U V) (h : PairKey H J) (v : Guard s × Guard s) (cin cout : Fin 2) :
    reply (shape A B bound n) u h v cin cout = pairCount A B n u h v cin cout := by
  classical
  let nc : P×Q → Fin 2 := fun ab ↦ carry v.1.1 v.2.1 (carry (A.payload ab.1).1 (B.payload ab.2).1 cin)
  calc
    _ = ∑ next : Fin 2, ∑ ab ∈ raw A B u (n.1.1,n.2.1) (cin,next),
          if gate (n.1.2,n.2.2) h v next cout (record A B (cin,next) ab) then 1 else 0 := by
        unfold reply shape; simp only [sum_pack]
    _ = ∑ next : Fin 2, ∑ ab : P×Q, if pairRel A B n u h v cin cout ab ∧ next = nc ab then (1:ℕ) else 0 := by
        apply Fintype.sum_congr; intro next
        let E := raw A B u (n.1.1,n.2.1) (cin,next)
        let g (ab : P×Q) := gate (n.1.2,n.2.2) h v next cout (record A B (cin,next) ab)
        calc
          _ = ∑ ab : P×Q, if ab∈E then (if g ab then 1 else 0) else 0 := by
              rw [← Finset.sum_filter]; simp [E, g]
          _ = _ := by
              apply Fintype.sum_congr; intro ab
              have he : (ab∈E ∧ g ab) ↔ pairRel A B n u h v cin cout ab ∧ next = nc ab := raw_and_gate_iff A B n u h v cin next cout ab
              simp only [← ite_and, he]

    _ = _ := by
        rw [Finset.sum_comm]
        unfold pairCount
        rw [Finset.card_filter]
        apply Fintype.sum_congr; intro ab
        by_cases hrel : pairRel A B n u h v cin cout ab <;> simp [hrel]

theorem shape_card [DecidableEq U] [DecidableEq V] [Fintype U] [Fintype V] [Fintype H] [Fintype J] :
    Fintype.card (Compressed s r U V H J) = s^2 *
      ((Fintype.card H * Fintype.card J * 4 + 1) ^ r) ^ (Fintype.card U * Fintype.card V * 4) := by
  classical
  simp [Compressed, Guard, PairKey, Bits, Fintype.card_prod, pow_two]


/-- The payload-only part of the packed value. -/
def payloadVal {p : ℕ} (s : ℕ) (v : Fin p × Fin p) : ℕ := v.1.val + p*s*v.2.val

def guardVal (p : ℕ) {s : ℕ} (v : Guard s) : ℕ := p*(v.1.val+p*s*v.2.val)

omit [Fintype P] in
lemma val_asWord (a : P) (v : Guard s) : val (asWord A a v) = payloadVal s (A.payload a) + guardVal p v := by
  dsimp [val, asWord, payloadVal, guardVal]; ring

private lemma add_payloadVal (a b : Fin p × Fin p) : payloadVal s a + payloadVal s b =
    a.1.val+b.1.val + p*s*(a.2.val+b.2.val) := by dsimp [payloadVal]; ring

lemma add_payloadVal_lt_base (hs : 2 ≤ s) (a b : Fin p × Fin p) : payloadVal s a + payloadVal s b < base p s := by
  have h2 : 2*p ≤ p*s := mul_comm p 2 ▸ Nat.mul_le_mul_left p hs
  have hx : a.1.val+b.1.val < p*s := by have := a.1.isLt; have := b.1.isLt; omega
  have hy : a.2.val+b.2.val < p*s := by have := a.2.isLt; have := b.2.isLt; omega
  have hh := Nat.mul_le_mul_left (p*s) hy
  rw [Nat.mul_succ] at hh
  rw [add_payloadVal,base]; omega

omit [Fintype P] [Fintype Q] in
/-- With both vectors of guard digits fixed, all admitted local representations
have exactly the same unweighted sums in their two payload digits. -/
theorem pairRel_rigid (hs : 2 ≤ s) {n : Word p s} {u : PairKey U V} {h : PairKey H J}
    {v : Guard s × Guard s} {cin o o' : Fin 2} {ab ab' : P × Q}
    (hg : pairRel A B n u h v cin o ab) (hg' : pairRel A B n u h v cin o' ab') :
    (A.payload ab.1).1.val+(B.payload ab.2).1.val=(A.payload ab'.1).1.val+(B.payload ab'.2).1.val ∧
    (A.payload ab.1).2.val+(B.payload ab.2).2.val=(A.payload ab'.1).2.val+(B.payload ab'.2).2.val ∧ o=o' := by
  have hrec {z : P×Q} {c : Fin 2} (hh : pairRel A B n u h v cin c z) :
      payloadVal s (A.payload z.1)+payloadVal s (B.payload z.2)+(guardVal p v.1+guardVal p v.2+cin.val) = val n + base p s*c.val := by
    have H := hh.2.2
    rw [val_asWord, val_asWord] at H
    omega
  have HE : payloadVal s (A.payload ab.1)+payloadVal s (B.payload ab.2) ≡
      payloadVal s (A.payload ab'.1)+payloadVal s (B.payload ab'.2) [MOD base p s] := by
    apply Nat.ModEq.add_right_cancel' (guardVal p v.1+guardVal p v.2+cin.val)
    simp only [hrec hg,hrec hg',Nat.ModEq, Nat.add_mul_mod_self_left]
  have H := HE.eq_of_lt_of_lt (add_payloadVal_lt_base hs _ _) (add_payloadVal_lt_base hs _ _)
  have ho : o = o' := by
    have h := hrec hg
    rw [H,hrec hg'] at h
    have hB : 0<base p s := by unfold base; have _ : 0<p := (Nat.zero_le _).trans_lt n.1.1.isLt; have _ : 0<s := (Nat.zero_le _).trans_lt n.1.2.isLt; positivity
    exact Fin.ext ((Nat.eq_of_mul_eq_mul_left hB (Nat.add_left_cancel h)).symm)
  rw [add_payloadVal, add_payloadVal] at H
  have sum_lt (a b : Fin p) : a.val+b.val < p*s := by
    have h2 := Nat.mul_le_mul_left p hs; have := a.isLt; have := b.isLt; omega
  have hx := congrArg (· % (p*s)) H
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (sum_lt _ _)] at hx
  exact ⟨hx,Nat.eq_of_mul_eq_mul_left (show 0<p*s by have _ : 0<p := (Nat.zero_le _).trans_lt n.1.1.isLt; have _ : 0<s := (Nat.zero_le _).trans_lt n.1.2.isLt; positivity)
    (Nat.add_left_cancel (hx ▸ H)),ho⟩

open scoped Classical in
/-- Uniform bound after summing over BOTH outgoing carries, for each incoming carry.
Only the no-incoming-carry coarse field table needs to be bounded for the fixed hash pair. -/
theorem row_sum_le (hs : 2 ≤ s) (n : Word p s) (u : PairKey U V) (h : PairKey H J)
    (v : Guard s × Guard s) (cin : Fin 2) (m : ℕ)
    (bound : ∀ n', ((raw A B u n' (0,0)).filter (fun (ab : P×Q) ↦ (A.hash ab.1, B.hash ab.2)=h)).card ≤ m) :
    ∑ o, pairCount A B n u h v cin o ≤ m := by
  classical
  by_cases has : ∃ o ab, pairRel A B n u h v cin o ab
  · obtain ⟨o0,ab0,h0⟩ := has
    rw [Finset.sum_eq_single o0]
    · let s1 := (A.payload ab0.1).1.val + (B.payload ab0.2).1.val
      let s2 := (A.payload ab0.1).2.val + (B.payload ab0.2).2.val
      have hp : 0<p := (Nat.zero_le _).trans_lt n.1.1.isLt
      apply le_trans _ (bound (⟨s1%p,Nat.mod_lt _ hp⟩,⟨s2%p,Nat.mod_lt _ hp⟩))
      unfold pairCount
      apply card_le_card
      intro ab hab
      have H := (mem_filter.mp hab).2
      have ⟨h1,h2,_⟩ := pairRel_rigid A B hs H h0
      simpa only [raw, mem_filter, mem_univ, true_and, Fin.val_zero, Nat.add_zero, s1, s2] using
        And.intro (And.intro H.1 (And.intro (congrArg (·%p) h1) (congrArg (·%p) h2))) H.2.1
    · intro o _ ho
      rw [pairCount,card_eq_zero,Finset.filter_eq_empty_iff]
      intro ab _ h
      exact ho (pairRel_rigid A B hs h h0).2.2
    · simp
  · push Not at has
    simp [pairCount,has]


private lemma enc_lt {q Q a b : ℕ} (ha : a < q) (hb : b<Q) : a+q*b < q*Q := by
  have h := Nat.mul_le_mul_left q hb; rw [Nat.mul_succ] at h; omega

lemma val_lt_base (w : Word p s) : val w < base p s := by
  have hh := enc_lt w.1.1.isLt (enc_lt w.1.2.isLt (enc_lt w.2.1.isLt w.2.2.isLt))
  simpa [val,base,Nat.mul_assoc] using hh

def packed (a : P) (v : Guard s) : Fin (base p s) :=
  ⟨val (asWord A a v), val_lt_base _⟩

omit [Fintype P] in
lemma payload_inj_of_packed_eq (hs : 0<s) {a a' : P} (v : Guard s) (he : packed A a v = packed A a' v) :
    A.payload a = A.payload a' := by
  have h := congrArg Fin.val he
  change val _ = val _ at h
  rw [val_asWord,val_asWord] at h
  have H := Nat.add_right_cancel h
  let q := p*s
  have hq : p≤q := by simpa [q] using Nat.mul_le_mul_left p hs
  have hx (z : Fin p) : z.val < q := z.isLt.trans_le hq
  change (A.payload a).1.val + q*(A.payload a).2.val = (A.payload a').1.val + q*(A.payload a').2.val at H
  have Hx := congrArg (·%q) H
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hx _)] at Hx
  have hpq : 0<q := (Nat.zero_le _).trans_lt (hx (A.payload a).1)
  rw [Hx] at H
  exact Prod.ext (Fin.ext Hx) (Fin.ext (Nat.eq_of_mul_eq_mul_left hpq (Nat.add_left_cancel H)))

open scoped Classical in
def labels (u : U) (h : H) : Finset P := Finset.univ.filter fun a ↦ A.palette a=u ∧ A.hash a=h

open scoped Classical in
def digits (u : U) (h : H) (v : Guard s) : Finset (Fin (base p s)) :=
  (labels A u h).image (fun a ↦ packed A a v)

/-- To use a `Codec` as an ordinary digit set, parametric points need to be
injective only inside a fixed palette class; sharing points ACROSS classes is fine. -/
def FiberInj (A : Codec P U H p) : Prop :=
  ∀ ⦃a a'⦄, A.palette a=A.palette a' → A.payload a=A.payload a' → a=a'

/-- Adapter to the physical finite set of digits of radix `(p s)^2`. -/
theorem pairCount_eq_digits (hA : FiberInj A) (hB : FiberInj B) (n : Word p s)
    (u : PairKey U V) (h : PairKey H J) (v : Guard s × Guard s) (cin cout : Fin 2) :
    pairCount A B n u h v cin cout =
    (((digits A u.1 h.1 v.1 ×ˢ digits B u.2 h.2 v.2)).filter
      (fun d : Fin (base p s) × Fin (base p s) ↦ d.1.val+d.2.val+cin.val=val n+base p s*cout.val)).card := by
  classical
  unfold pairCount
  refine card_bij (fun z _ ↦ (packed A z.1 v.1,packed B z.2 v.2)) ?_ ?_ ?_
  · intro z hz
    rcases (mem_filter.mp hz).2 with ⟨hu, hh, eq⟩
    apply mem_filter.mpr; constructor
    · exact mem_product.mpr ⟨mem_image.mpr ⟨z.1, mem_filter.mpr ⟨mem_univ _,congrArg Prod.fst hu,congrArg Prod.fst hh⟩,rfl⟩,
        mem_image.mpr ⟨z.2, mem_filter.mpr ⟨mem_univ _,congrArg Prod.snd hu,congrArg Prod.snd hh⟩,rfl⟩⟩
    · exact eq
  · intro z hz z' hz' he
    have hpm := (mem_filter.mp hz).2.1.trans (mem_filter.mp hz').2.1.symm
    have hs : 0<s := (Nat.zero_le _).trans_lt n.1.2.isLt
    exact Prod.ext (hA (congrArg Prod.fst hpm) (payload_inj_of_packed_eq A hs _ (congrArg Prod.fst he)))
      (hB (congrArg Prod.snd hpm) (payload_inj_of_packed_eq B hs _ (congrArg Prod.snd he)))
  · intro z hz
    obtain ⟨hz',eq⟩ := mem_filter.mp hz
    obtain ⟨d1,d2⟩ := mem_product.mp hz'
    obtain ⟨a,ha,ha'⟩ := mem_image.mp d1
    obtain ⟨b,hb,hb'⟩ := mem_image.mp d2
    refine ⟨(a,b),?_,Prod.ext ha' hb'⟩
    obtain ⟨_,hau,hah⟩ := mem_filter.mp ha
    obtain ⟨_,hbu,hbh⟩ := mem_filter.mp hb
    apply mem_filter.mpr
    refine ⟨mem_univ _,Prod.ext hau hbu,Prod.ext hah hbh,?_⟩
    change (packed A a v.1).val + (packed B b v.2).val + cin.val = _
    simpa only [ha',hb'] using eq

end
end Erdos66.Signature
