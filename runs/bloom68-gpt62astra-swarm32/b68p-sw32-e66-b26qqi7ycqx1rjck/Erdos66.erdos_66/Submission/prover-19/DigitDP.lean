import FormalConjecturesUtil

/-! # Integer representation kernels on products of mixed-radix digit charts

`κ` indexes pairs of chart keys. Each digit position restricts the possible left
and right digits for each such pair to arbitrary finite subsets of its alphabet.
The exact integer sum counts are given by the product of the local 2-state carry
transfer matrices. In particular, targets inducing identical local matrices give
identical global weights, for *all* key pairs. Row-sum bounds multiply, with no
loss for the number of possible carries. -/

namespace Erdos66.DigitDP
open Finset

variable {κ : Type*}

/-- Paired digit alphabets indexed by a common set of (macro) key pairs. -/
structure Slot (κ : Type*) where
  r : ℕ
  hr : 0 < r
  left : κ → Finset (Fin r)
  right : κ → Finset (Fin r)

private def alphabet (s : Slot κ) (b : Bool) : κ → Finset (Fin s.r) :=
  if b then s.right else s.left

/-- Period of a string of slots (least significant digit first). -/
def period : List (Slot κ) → ℕ
  | [] => 1
  | s :: l => s.r * period l

theorem period_pos (l : List (Slot κ)) : 0 < period l := by
  induction l with
  | nil => exact Nat.one_pos
  | cons s l ih => exact Nat.mul_pos s.hr ih

/-- Digits `x ∈ low`, with high quotient in `high`. -/
def glue {r : ℕ} (low : Finset (Fin r)) (high : Finset ℕ) : Finset ℕ :=
  (low ×ˢ high).image fun a => a.1.val + r * a.2

private theorem injective_digit {r : ℕ} (hr : 0 < r) :
    Function.Injective (fun a : Fin r × ℕ => a.1.val + r * a.2) := by
  rintro ⟨x,a⟩ ⟨y,b⟩ h
  have h₁ := congrArg (· % r) h
  have h₂ := congrArg (· / r) h
  dsimp at h₁ h₂
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] at h₁
  simp only [Nat.add_mul_div_left _ _ hr, Nat.div_eq_of_lt x.isLt, Nat.div_eq_of_lt y.isLt,
    Nat.zero_add] at h₂
  exact Prod.ext (Fin.ext h₁) h₂

/-- The points of a key as a concrete set of integers in a full period. -/
def values : (l : List (Slot κ)) → Bool → κ → Finset ℕ
  | [], _, _ => {0}
  | s :: l, b, k => glue (alphabet s b k) (values l b k)

theorem mem_glue_iff {r : ℕ} (hr : 0 < r) {low : Finset (Fin r)} {high : Finset ℕ} {a : ℕ} :
    a ∈ glue low high ↔ (⟨a % r, Nat.mod_lt a hr⟩ : Fin r) ∈ low ∧ a/r ∈ high := by
  constructor
  · rintro ha
    obtain ⟨⟨x,y⟩, hc, rfl⟩ := mem_image.mp ha
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.isLt, Nat.add_mul_div_left _ _ hr,
      Nat.div_eq_of_lt x.isLt] using mem_product.mp hc
  · rintro ⟨h₁,h₂⟩
    exact mem_image.mpr ⟨(⟨a % r, Nat.mod_lt a hr⟩, a/r), mem_product.mpr ⟨h₁,h₂⟩,
      Nat.mod_add_div a r⟩

theorem lt_period_of_mem_values {l : List (Slot κ)} {b k a} (ha : a ∈ values l b k) :
    a < period l := by
  induction l generalizing a with
  | nil => simp_all [values, period]
  | cons s l ih =>
    obtain ⟨⟨z,w⟩,hw,rfl⟩ := mem_image.mp ha
    dsimp
    have := ih (mem_product.mp hw).2
    have hi := Nat.mul_le_mul_left s.r this
    rw [Nat.mul_succ] at hi
    exact lt_of_lt_of_le (Nat.add_lt_add_right z.isLt _) ((add_comm _ _).le.trans hi)

private theorem sum_glue {r : ℕ} (hr : 0 < r) (A : Finset (Fin r)) (T : Finset ℕ)
    (f : ℕ → ℕ) :
    (∑ a ∈ glue A T, f a) = ∑ x ∈ A, ∑ t ∈ T, f (x.val+r*t) := by
  rw [glue, sum_image (fun a _ b _ h => injective_digit hr h)]
  exact sum_product _ _ _

private def jump (a b : ℕ) : ℕ := if a = b then 1 else 0

/-- Noncyclic integer weight; target's incoming/outgoing carry is part of the key lookup. -/
def ways (l : List (Slot κ)) (n : ℕ) (k : κ) (c o : Fin 2) : ℕ :=
  ∑ a ∈ values l false k, ∑ b ∈ values l true k,
    jump (a+b+c.val) (n%(period l) + period l*o.val)

/-- Carry-resolved local count. Often one has a small code for the function of
`k,c,o` at a given local target. The code need not reveal the target residue. -/
def localWays (s : Slot κ) (n : ℕ) (k : κ) (c o : Fin 2) : ℕ :=
  ∑ a ∈ s.left k, ∑ b ∈ s.right k,
    jump (a.val+b.val+c.val) (n%s.r + s.r*o.val)

private theorem digit_eq_iff {r : ℕ} (hr : 0 < r) (l t z u : ℕ) (hz : z < r) :
    l + r * t = z + r * u ↔ l % r = z ∧ l / r + t = u := by
  constructor
  · intro h
    exact ⟨by simpa [Nat.mod_eq_of_lt hz] using congrArg (· % r) h,
      by simpa [Nat.add_mul_div_left _ _ hr, Nat.div_eq_of_lt hz] using congrArg (· / r) h⟩
  · rintro ⟨hL,hH⟩
    rw [← hL, ← hH, Nat.mul_add _ _ t, ← Nat.add_assoc, Nat.mod_add_div]

private theorem splitOne (s : Slot κ) (a b : Fin s.r) (u v n p : ℕ) (c o : Fin 2) :
    jump ((a.val+s.r*u)+(b.val+s.r*v)+c.val) (n%(s.r*p) + (s.r*p)*o.val) =
      ∑ m : Fin 2, jump (a.val+b.val+c.val) (n%s.r+s.r*m.val) *
        jump (u+v+m.val) ((n/s.r)%p+p*o.val) := by
  let low := a.val+b.val+c.val
  let high := (n / s.r) % p + p * o.val
  have hLow : low / s.r < 2 := (Nat.div_lt_iff_lt_mul s.hr).mpr (by
    have := a.isLt; have := b.isLt; have := c.isLt; dsimp [low]; omega)
  let m : Fin 2 := ⟨low / s.r, hLow⟩
  have h1 : (a.val+s.r*u)+(b.val+s.r*v)+c.val = low+s.r*(u+v) := by dsimp [low]; ring
  have h2 : n%(s.r*p) + (s.r*p)*o.val = n%s.r + s.r*high := by dsimp [high]; rw [Nat.mod_mul]; ring
  have hc (i : Fin 2) : low = n%s.r+s.r*i.val ↔ low%s.r=n%s.r ∧ i=m := by
    change low+s.r*0 = n%s.r+s.r*i.val ↔ _
    rw [digit_eq_iff s.hr _ _ _ _ (Nat.mod_lt _ s.hr)]
    simp only [Nat.add_zero, Fin.ext_iff, m]; exact and_congr_right (fun _ ↦ eq_comm)
  change _ = ∑ i : Fin 2, jump low (n%s.r+s.r*i.val) * _
  rw [h1, h2]
  simp only [jump, digit_eq_iff s.hr low (u+v) (n%s.r) high (Nat.mod_lt _ s.hr), hc]
  by_cases h : low%s.r=n%s.r
  · simp only [h, true_and, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true, high, m,
      Nat.add_comm (low/s.r) (u+v)]
  · simp [h]

private theorem sum_swap_middle {α β γ : Type*} (A : Finset α) (B : Finset β) (C : Finset γ)
    (f : α → β → γ → ℕ) :
    (∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, f a b c) = ∑ a ∈ A, ∑ c ∈ C, ∑ b ∈ B, f a b c := by
  exact sum_congr rfl (fun _ _ => sum_comm)

@[simp] theorem ways_nil (n : ℕ) (k : κ) (c o : Fin 2) :
    ways [] n k c o = if c = o then 1 else 0 := by
  simp only [ways, values, period, sum_singleton, Nat.zero_add, Nat.mod_one, Nat.one_mul, jump, Fin.ext_iff]

/-- Exact stitching, including the single carry at the interface. -/
theorem ways_cons (s : Slot κ) (l : List (Slot κ)) (n : ℕ) (k : κ) (c o : Fin 2) :
    ways (s::l) n k c o = ∑ m : Fin 2, localWays s n k c m * ways l (n/s.r) k m o := by
  unfold ways localWays
  simp only [values, alphabet, Bool.false_eq_true, ↓reduceIte, period]
  simp_rw [sum_glue s.hr, splitOne s _ _ _ _ _ (period l) c o]
  rw [sum_swap_middle (s.left k) (values l false k) (s.right k)]
  simp_rw [← sum_comm (s := (univ : Finset (Fin 2)))]
  apply sum_congr rfl
  intro m _
  rw [sum_mul]
  apply sum_congr rfl
  intro a _
  rw [sum_mul]
  apply sum_congr rfl
  intro b _
  simp_rw [mul_sum]

/-- How many representations survive at either possible output carry. -/
def row (l : List (Slot κ)) (n : ℕ) (k : κ) (c : Fin 2) : ℕ := ∑ o, ways l n k c o

/-- This is a product of max *row sums*, not a product of max entries times `2^slots`. -/
theorem row_bound (l : List (Slot κ)) (w : Slot κ → κ → ℕ) (k : κ)
    (h : ∀ s ∈ l, ∀ n c, (∑ o : Fin 2, localWays s n k c o) ≤ w s k) (n : ℕ) (c : Fin 2) :
    row l n k c ≤ (l.map (fun s => w s k)).prod := by
  induction l generalizing n c with
  | nil => simp [row]
  | cons s l ih =>
    have h₁ := h s List.mem_cons_self n c
    have h₂ := ih (fun t ht => h t (List.mem_cons_of_mem s ht))
    simp only [row, ways_cons, List.map_cons, List.prod_cons]
    rw [sum_comm]
    simp_rw [← mul_sum]
    calc
      _ ≤ ∑ m : Fin 2, localWays s n k c m * (l.map fun t => w t k).prod :=
        sum_le_sum (fun m _ => Nat.mul_le_mul_left _ (h₂ (n/s.r) m))
      _ ≤ _ := by rw [← sum_mul]; gcongr

/-- Cyclic lower bounds multiply across fully chosen slots, independently of carries. -/
theorem row_lower (l : List (Slot κ)) (w : Slot κ → κ → ℕ) (k : κ)
    (h : ∀ s ∈ l, ∀ n c, w s k ≤ (∑ o : Fin 2, localWays s n k c o)) (n : ℕ) (c : Fin 2) :
    (l.map (fun s => w s k)).prod ≤ row l n k c := by
  induction l generalizing n c with
  | nil => simp [row]
  | cons s l ih =>
    have h₁ := h s List.mem_cons_self n c
    have h₂ := ih (fun t ht => h t (List.mem_cons_of_mem s ht))
    simp only [row, ways_cons, List.map_cons, List.prod_cons]
    rw [sum_comm]
    simp_rw [← mul_sum]
    calc
      _ ≤ (∑ m, localWays s n k c m) * (l.map fun t => w t k).prod := Nat.mul_le_mul_right _ h₁
      _ = ∑ m, localWays s n k c m * (l.map fun t => w t k).prod := sum_mul ..
      _ ≤ _ := sum_le_sum (fun m _ => Nat.mul_le_mul_left _ (h₂ (n/s.r) m))

private theorem twoCarry (r : ℕ) (hr : 0 < r) (a t : ℕ) (ha : a < 2*r) :
    (∑ o : Fin 2, jump a (t%r+r*o.val)) = jump (a%r) (t%r) := by
  let i : Fin 2 := ⟨a / r, (Nat.div_lt_iff_lt_mul hr).mpr ha⟩
  have hz (j : Fin 2) : a = t%r+r*j.val ↔ a%r=t%r ∧ j=i := by
    change a+r*0 = _ ↔ _
    rw [digit_eq_iff hr a 0 _ _ (Nat.mod_lt _ hr)]
    simp only [Nat.add_zero, Fin.ext_iff, i]; exact and_congr_right (fun _ ↦ eq_comm)
  simp only [jump,hz]
  by_cases eq : a%r=t%r <;> simp only [eq, true_and, false_and, if_true, if_false, sum_const_zero,
    sum_ite_eq', mem_univ]

/-- The row sum of the transfer matrix is exactly the modular count. -/
theorem row_eq_card (l : List (Slot κ)) (n : ℕ) (k : κ) (c : Fin 2) :
    row l n k c = #((values l false k ×ˢ values l true k).filter fun ab =>
        ab.1+ab.2+c.val ≡ n [MOD period l]) := by
  rw [row, card_filter, sum_product]; unfold ways
  rw [sum_comm]
  apply sum_congr rfl; intro a ha
  rw [sum_comm]
  apply sum_congr rfl; intro b hb
  exact twoCarry _ (period_pos l) _ _ (by
    have := lt_period_of_mem_values ha; have := lt_period_of_mem_values hb; have := c.isLt; omega)

theorem localWays_eq_card (s : Slot κ) (n : ℕ) (k : κ) (c o : Fin 2) :
    localWays s n k c o = #((s.left k ×ˢ s.right k).filter fun ab =>
      ab.1.val + ab.2.val + c.val = n%s.r + s.r*o.val) := by
  rw [card_filter, sum_product]; rfl

theorem localRow_eq_card (s : Slot κ) (n : ℕ) (k : κ) (c : Fin 2) :
    (∑ o : Fin 2, localWays s n k c o) = #((s.left k ×ˢ s.right k).filter fun ab =>
      ab.1.val+ab.2.val+c.val ≡ n [MOD s.r]) := by
  rw [card_filter, sum_product]; unfold localWays
  rw [sum_comm]
  apply sum_congr rfl; intro a _
  rw [sum_comm]
  apply sum_congr rfl; intro b _
  exact twoCarry _ s.hr _ _ (by have := a.isLt; have := b.isLt; have := c.isLt; omega)

/-- A fixed digit on one side always gives at most one partner, without algebraic hypotheses. -/
theorem localRow_le_min (s : Slot κ) (n : ℕ) (k : κ) (c : Fin 2) :
    (∑ o : Fin 2, localWays s n k c o) ≤ min #(s.left k) #(s.right k) := by
  rw [localRow_eq_card]
  set E := (s.left k ×ˢ s.right k).filter fun ab => ab.1.val+ab.2.val+c.val ≡ n [MOD s.r]
  apply le_min
  · refine card_le_card_of_injOn Prod.fst (fun ab hab => (mem_product.mp (mem_filter.mp hab).1).1) ?_
    rintro ⟨a,b⟩ h₁ ⟨a',b'⟩ h₂ (h : a=a')
    subst a'
    have ht := Nat.ModEq.add_right_cancel' c.val ((mem_filter.mp h₁).2.trans (mem_filter.mp h₂).2.symm)
    exact Prod.ext rfl (Fin.ext ((Nat.ModEq.add_left_cancel' a.val ht).eq_of_lt_of_lt b.isLt b'.isLt))
  · refine card_le_card_of_injOn Prod.snd (fun ab hab => (mem_product.mp (mem_filter.mp hab).1).2) ?_
    rintro ⟨a,b⟩ h₁ ⟨a',b'⟩ h₂ (h : b=b')
    subst b'
    have ht := Nat.ModEq.add_right_cancel' c.val ((mem_filter.mp h₁).2.trans (mem_filter.mp h₂).2.symm)
    exact Prod.ext (Fin.ext ((Nat.ModEq.add_right_cancel' b.val ht).eq_of_lt_of_lt a.isLt a'.isLt)) rfl

section Signature

/-- Small, integer-indexed code for each possible *local target profile*.
All key pairs use the same encoder, so the size does not grow with the number
of (outside-context) keys. -/
structure Code (s : Slot κ) where
  size : ℕ
  encode : ℕ → Fin size
  complete : ∀ {n m}, encode n = encode m → ∀ k c o, localWays s n k c o = localWays s m k c o

/-- Uncompressed option for an unshared slot: recording its digit costs its radix. -/
def fullCode (s : Slot κ) : Code s where
  size := s.r
  encode n := ⟨n%s.r, Nat.mod_lt _ s.hr⟩
  complete := by intro n m h k c o; have e := congrArg Fin.val h; dsimp at e; simp only [localWays,e]

variable (D : (s : Slot κ) → Code s)

/-- Total cardinality budget for all profiles (without enumerating target integers). -/
def budget (l : List (Slot κ)) : ℕ := (l.map fun s => (D s).size).prod

/-- The global lookup code of a target integer. -/
def signature : List (Slot κ) → ℕ → ℕ
  | [], _ => 0
  | s :: l, n => ((D s).encode n).val + (D s).size * signature l (n/s.r)

theorem signature_lt (l : List (Slot κ)) (n : ℕ) : signature D l n < budget D l := by
  induction l generalizing n with
  | nil => simp [signature, budget]
  | cons s l ih =>
    have he := ((D s).encode n).isLt
    have hi := Nat.mul_le_mul_left (D s).size (ih (n/s.r))
    rw [Nat.mul_succ] at hi
    exact lt_of_lt_of_le (Nat.add_lt_add_right he _) ((add_comm _ _).le.trans hi)

theorem ways_eq_of_signature {l : List (Slot κ)} {n m : ℕ} (h : signature D l n = signature D l m) :
    ways l n = ways l m := by
  induction l generalizing n m with
  | nil => funext k c o; simp
  | cons s l ih =>
    have hpair := injective_digit (r := (D s).size) (by have := ((D s).encode n).isLt; omega)
        (a₁ := ((D s).encode n,signature D l (n/s.r))) (a₂ := ((D s).encode m,signature D l (m/s.r))) h
    have hl := (D s).complete (Prod.mk.inj hpair).1
    have ht := ih (Prod.mk.inj hpair).2
    funext k c o
    simp only [ways_cons, hl k c,ht]

/-- Only `budget D l` entire key-pair weight matrices need be tested. -/
theorem profile_exists (l : List (Slot κ)) :
    ∃ W : Fin (budget D l) → κ → Fin 2 → Fin 2 → ℕ,
      ∀ n, ways l n = W ⟨signature D l n, signature_lt D l n⟩ := by
  classical
  let W (s : Fin (budget D l)) (k : κ) (c o : Fin 2) :=
    if hs : ∃ m, signature D l m = s.val then ways l hs.choose k c o else 0
  refine ⟨W,?_⟩
  intro n
  have h : ∃ m, signature D l m = signature D l n := ⟨n, rfl⟩
  funext k c o
  change _ = if hs : ∃ m, signature D l m = signature D l n then _ else _
  simp only [dif_pos h, ways_eq_of_signature D h.choose_spec]

end Signature

/-- Integer count from two prescribed high cells, not merely residues. -/
def topCell (l : List (Slot κ)) (n : ℕ) (k : κ) (i j : ℕ) : ℕ :=
  ∑ a ∈ values l false k, ∑ b ∈ values l true k, jump ((a+i*period l)+(b+j*period l)) n

theorem topCell_eq (l : List (Slot κ)) (n : ℕ) (k : κ) (i j : ℕ) :
    topCell l n k i j = ∑ o : Fin 2, jump (i+j+o.val) (n/period l) * ways l n k 0 o := by
  unfold topCell ways
  simp_rw [mul_sum]
  rw [sum_comm (s := (univ : Finset (Fin 2)))]
  apply sum_congr rfl; intro a ha
  rw [sum_comm (s := (univ : Finset (Fin 2)))]
  apply sum_congr rfl; intro b hb
  set p := period l
  have hp := period_pos l
  let z := a+b
  have hzo : z / p < 2 := (Nat.div_lt_iff_lt_mul hp).mpr (by
    have := lt_period_of_mem_values ha; have := lt_period_of_mem_values hb; dsimp [z]; omega)
  let o₀ : Fin 2 := ⟨z/p,hzo⟩
  have h1 : (a+i*p)+(b+j*p) = z + p*(i+j) := by dsimp [z]; ring
  have hz : z+p*(i+j)=n ↔ z%p=n%p ∧ z/p+(i+j)=n/p := by
    conv_lhs => rhs; rw [← Nat.mod_add_div n p]
    exact digit_eq_iff hp _ _ _ _ (Nat.mod_lt n hp)
  have h2 (o : Fin 2) : z = n%p + p*o.val ↔ z%p=n%p ∧ o=o₀ := by
    change z + p*0 = _ ↔ _
    rw [digit_eq_iff hp z 0 _ _ (Nat.mod_lt n hp)]
    simp only [Nat.add_zero, Fin.ext_iff,o₀]; exact and_congr_right (fun _ ↦ eq_comm)
  change jump ((a+i*p)+(b+j*p)) n = ∑ o : Fin 2, jump (i+j+o.val) (n/p) * jump (z+0) (n%p+p*o.val)
  rw [h1]
  simp only [jump, Nat.add_zero, hz, h2]
  by_cases eq : z%p=n%p
  · simp only [eq, true_and, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true,
      Nat.add_comm (z/p) (i+j),o₀]
  · simp [eq]

theorem topCell_congr {D : (s : Slot κ) → Code s} (l : List (Slot κ)) {n m : ℕ}
    (hs : signature D l n = signature D l m) (hh : n / period l = m / period l) :
    topCell l n = topCell l m := by
  funext k i j
  simp only [topCell_eq, hh, ways_eq_of_signature D hs]

theorem topCell_le_row (l : List (Slot κ)) (n : ℕ) (k : κ) (i j : ℕ) :
    topCell l n k i j ≤ row l n k 0 := by
  rw [topCell_eq, row]
  refine sum_le_sum (fun o _ => ?_)
  simp only [jump, ite_mul, one_mul, zero_mul]; split <;> omega

end Erdos66.DigitDP
