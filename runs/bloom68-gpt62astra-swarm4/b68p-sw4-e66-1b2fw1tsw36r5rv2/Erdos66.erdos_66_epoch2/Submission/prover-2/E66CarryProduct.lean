import Submission.E66LayoutBase
import Submission.E66Slot
import Submission.E66LayoutRound

/-!
# Physical carry products on a tiled bit interval

A slot can have any positive width; there is no uniform-grid or native-divisibility
hypothesis. We use `Layout.IsTiling` for the literal bit interval `[0,T)`.
`E66LayoutRound` supplies `Regular.slots_tiling` for the layout specializations.

* `layoutDigitEquiv` and `layoutCarryEquiv` implement extraction and reconstruction.
* `sum_prod_card` gives the ordinary low count `V`; `sum_filter_labels` expands any
  joint native-label acceptance test as a sum of products of local weighted fibers.
* `layout_macro_sum_filter_labels` counts original first summands in full macro blocks;
  `sum_clipped_sources` handles arbitrary endpoint cuts, strict order, or mixed block sizes.
-/
namespace E66CarryProduct

open E66Layout Finset

variable {S : Finset Slot} {T : ℕ}

/-- Only physical boundaries are indexed. In particular, there is no independent bit
at a position strictly inside a slot. Zero and the top coincide for an empty word. -/
def boundaries (S : Finset Slot) (T : ℕ) : Finset ℕ :=
  insert 0 (insert T (S.image Slot.start ∪ S.image Slot.stop))

abbrev Boundary (S : Finset Slot) (T : ℕ) := ↥(boundaries S T)

def bottom (S : Finset Slot) (T : ℕ) : Boundary S T := ⟨0, by simp [boundaries]⟩
def top (S : Finset Slot) (T : ℕ) : Boundary S T := ⟨T, by simp [boundaries]⟩
def startAt (T : ℕ) (s : S) : Boundary S T := ⟨s.val.start, by
  simp only [boundaries, mem_insert, mem_union]; exact .inr (.inr (.inl (mem_image_of_mem _ s.property)))⟩
def stopAt (T : ℕ) (s : S) : Boundary S T := ⟨s.val.stop, by
  simp only [boundaries, mem_insert, mem_union]; exact .inr (.inr (.inr (mem_image_of_mem _ s.property)))⟩

private theorem ordered (h : Layout.IsTiling S 0 T) {s t : Slot} (hs : s ∈ S) (ht : t ∈ S)
    (hne : s ≠ t) : s.stop ≤ t.start ∨ t.stop ≤ s.start := by
  by_contra! hov
  let b := max s.start t.start
  have hsb : s.contains b := ⟨le_max_left .., max_lt (by have := (h.1 s hs).1; unfold Slot.stop; omega) hov.1⟩
  have htb : t.contains b := ⟨le_max_right .., max_lt hov.2 (by have := (h.1 t ht).1; unfold Slot.stop; omega)⟩
  exact hne ((h.2 b (Nat.zero_le _) (hsb.2.trans_le (h.1 s hs).2.2)).unique ⟨hs, hsb⟩ ⟨ht, htb⟩)

private theorem ends_at (h : Layout.IsTiling S 0 T) {j : ℕ} (hj : j ∈ boundaries S T)
    (hp : 0 < j) : ∃ s ∈ S, s.stop = j := by
  simp only [boundaries, mem_insert, mem_union, mem_image] at hj
  rcases hj with rfl | rfl | ⟨u,hu,rfl⟩ | hex
  · omega
  · obtain ⟨s, ⟨hs, _, hb⟩, _⟩ := h.2 (j-1) (Nat.zero_le _) (by omega)
    exact ⟨s, hs, by have := (h.1 s hs).2.2; omega⟩
  · have hub := (h.1 u hu).2.2
    obtain ⟨s, ⟨hs, hlo, hhi⟩, _⟩ := h.2 (u.start-1) (Nat.zero_le _) (by unfold Slot.stop at hub; omega)
    have hn : s ≠ u := by rintro rfl; omega
    rcases ordered h hs hu hn with hle | hle
    · exact ⟨s, hs, by omega⟩
    · unfold Slot.stop at hle; omega
  · exact hex

/-- Induction from the bottom to any actual boundary; the step traverses one whole slot. -/
theorem boundary_induction (h : Layout.IsTiling S 0 T) (P : Boundary S T → Prop)
    (h0 : P (bottom S T)) (hs : ∀ s : S, P (startAt T s) → P (stopAt T s))
    (j : Boundary S T) : P j := by
  obtain ⟨j,hj⟩ := j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hp
    · exact h0
    · obtain ⟨s, hm, rfl⟩ := ends_at h hj hp
      apply hs ⟨s,hm⟩
      exact ih s.start (by have := (h.1 s hm).1; unfold Slot.stop; omega) (startAt T ⟨s,hm⟩).property

private def below (f : S → ℕ) (j : ℕ) : ℕ := ∑ s : S, if s.val.stop ≤ j then f s else 0

private theorem below_step (h : Layout.IsTiling S 0 T) (f : S → ℕ) (s : S) :
    below f s.val.stop = below f s.val.start + f s := by
  classical
  have hb := (h.1 s.val s.property).1
  calc
    _ = ∑ t : S, ((if t.val.stop ≤ s.val.start then f t else 0) + if t = s then f t else 0) := by
      apply sum_congr rfl; intro t _
      by_cases he : t = s
      · subst t; simp [show ¬ s.val.stop ≤ s.val.start by unfold Slot.stop; omega]
      · rcases ordered h t.property s.property (fun eq => he (Subtype.ext eq)) with hle | hle
        · simp [hle, he, show t.val.stop ≤ s.val.stop from hle.trans (Nat.le_add_right ..)]
        · have ht := (h.1 t.val t.property).1
          have h₁ : ¬ t.val.stop ≤ s.val.stop := by unfold Slot.stop at *; omega
          have h₂ : ¬ t.val.stop ≤ s.val.start := by unfold Slot.stop at *; omega
          simp [he, h₁, h₂]
    _ = _ := by simp [sum_add_distrib, below]

/-- Discrete telescoping for the *actual* tiled interval. -/
theorem sum_steps (h : Layout.IsTiling S 0 T) (g : ℕ → ℕ) (f : S → ℕ)
    (step : ∀ s : S, g s.val.stop = g s.val.start + f s) : g T = g 0 + ∑ s : S, f s := by
  have h0 : below f 0 = 0 := by
    apply sum_eq_zero; intro s _
    have := (h.1 s.val s.property).1
    simp [show ¬ s.val.stop ≤ 0 by unfold Slot.stop; omega]
  have hT : below f T = ∑ s : S, f s := by
    apply sum_congr rfl; intro s _; simp [(h.1 s.val s.property).2.2]
  have H := boundary_induction h (fun j => g j.val = g 0 + below f j.val)
    (by change g 0 = _; simp [bottom, h0]) (fun s ih => by
      change g s.val.start = g 0 + below f s.val.start at ih
      change g s.val.stop = g 0 + below f s.val.stop
      rw [step, ih, below_step h, Nat.add_assoc]) (top S T)
  simpa only [top, hT] using H

theorem sum_widths (h : Layout.IsTiling S 0 T) : ∑ s : S, s.val.bits = T := by
  simpa using (sum_steps h id (fun s => s.val.bits) (fun _ => rfl)).symm

theorem prod_radices (h : Layout.IsTiling S 0 T) : ∏ s : S, s.val.radix = 2^T := by
  rw [show (∏ s : S, s.val.radix) = _ from prod_pow_eq_pow_sum univ (fun s : S => s.val.bits) (2:ℕ),
    sum_widths h]

/-- Euclidean prefix at the end of a slot = prefix at its start plus that shifted digit. -/
theorem prefix_step (s : Slot) (n : ℕ) :
    n % 2^s.stop = n % 2^s.start + 2^s.start * s.value n := by
  rw [Slot.stop, pow_add, Nat.mod_mul]; rfl

abbrev Digits (S : Finset Slot) := (s : S) → Fin s.val.radix

def digits (S : Finset Slot) (n : ℕ) : Digits S := fun s => ⟨s.val.value n, s.val.value_lt _⟩

/-- Numeric reconstruction, not an abstract numbering of the digit tuples. -/
def assemble {S : Finset Slot} (d : Digits S) : ℕ := ∑ s : S, 2^s.val.start * (d s).val

@[simp] theorem assemble_digits (h : Layout.IsTiling S 0 T) (n : ℕ) :
    assemble (digits S n) = n % 2^T := by
  simpa only [assemble, digits, pow_zero, Nat.mod_one, Nat.zero_add] using (sum_steps h (fun j => n % 2^j)
    (fun s => 2^s.val.start * s.val.value n) (fun s => prefix_step s.val n)).symm

private theorem digits_bijective (h : Layout.IsTiling S 0 T) :
    Function.Bijective (fun n : Fin (2^T) => digits S n.val) := by
  classical
  apply (Fintype.bijective_iff_injective_and_card _).2
  constructor
  · intro a b he; apply Fin.ext
    simpa [assemble_digits h, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] using congrArg assemble he
  · simp only [Digits, Fintype.card_pi, Fintype.card_fin]; exact (prod_radices h).symm

@[simp] theorem digits_assemble (h : Layout.IsTiling S 0 T) (d : Digits S) :
    digits S (assemble d) = d := by
  obtain ⟨a,rfl⟩ := (digits_bijective h).2 d
  rw [assemble_digits h, Nat.mod_eq_of_lt a.isLt]

theorem assemble_lt (h : Layout.IsTiling S 0 T) (d : Digits S) : assemble d < 2^T := by
  obtain ⟨a,rfl⟩ := (digits_bijective h).2 d
  rw [assemble_digits h, Nat.mod_eq_of_lt a.isLt]; exact a.isLt

/-- Both directions compute: get is literal `Slot.value`; the inverse sums shifted digits. -/
def digitEquiv (h : Layout.IsTiling S 0 T) : Fin (2^T) ≃ Digits S where
  toFun n := digits S n.val
  invFun d := ⟨assemble d, assemble_lt h d⟩
  left_inv a := Fin.ext ((assemble_digits h a.val).trans (Nat.mod_eq_of_lt a.isLt))
  right_inv := digits_assemble h

@[simp] theorem digitEquiv_get (h : Layout.IsTiling S 0 T) (a : Fin (2^T)) (s : S) :
    (digitEquiv h a s).val = s.val.value a.val := rfl

@[simp] theorem digitEquiv_symm_val (h : Layout.IsTiling S 0 T) (d : Digits S) :
    ((digitEquiv h).symm d).val = assemble d := rfl

/-- Regular-layout specialization. -/
abbrev layoutDigitEquiv {L : Layout} (hR : L.Regular) :
    Fin L.period ≃ ((s : L.slots) → Fin s.val.radix) := digitEquiv hR.slots_tiling

/-- Bits on shared boundaries, including the specified incoming and outgoing bits.
Using a natural `κ` is convenient for macro arithmetic; `κ > 1` yields no chains. -/
abbrev Chain (S : Finset Slot) (T κ : ℕ) :=
  {c : Boundary S T → Fin 2 // c (bottom S T) = 0 ∧ (c (top S T)).val = κ}

/-- Actual ordered antidiagonal, with both values strictly below `Q`. -/
abbrev LowPairs (Q D κ : ℕ) := ↥(E66Slot.pairs Q (D + Q*κ))

/-- Note the argument order of `E66Slot.carryPairs`: outgoing carry, then incoming carry. -/
def localPairs {κ : ℕ} (D : ℕ) (c : Chain S T κ) (s : S) : Finset (ℕ × ℕ) :=
  E66Slot.carryPairs s.val.radix (s.val.value D) (c.val (stopAt T s)).val (c.val (startAt T s)).val

@[simp] theorem mem_localPairs {κ D : ℕ} {c : Chain S T κ} {s : S} {v w : ℕ} :
    (v,w) ∈ localPairs D c s ↔ v < s.val.radix ∧ w < s.val.radix ∧
      v + w + (c.val (startAt T s)).val = s.val.value D + s.val.radix * (c.val (stopAt T s)).val := by
  simp only [localPairs, E66Slot.carryPairs, mem_filter, mem_product, mem_range, and_assoc]

abbrev Choices {κ : ℕ} (D : ℕ) (c : Chain S T κ) := (s : S) → ↥(localPairs D c s)

/-- Euclidean carry across bit boundary `j`, computed from the two true low prefixes. -/
def trueBit (a b j : ℕ) : Fin 2 := ⟨(a % 2^j + b % 2^j) / 2^j, by
  have hp : 0 < (2:ℕ)^j := by positivity
  apply (Nat.div_lt_iff_lt_mul hp).2
  have := Nat.mod_lt a hp; have := Nat.mod_lt b hp; omega⟩

/-- Prefix invariant, in addition-only form (never a truncated subtraction). -/
def Balanced (a b D j c : ℕ) : Prop := a % 2^j + b % 2^j = D % 2^j + 2^j * c

private theorem trueBit_balance {a b D T κ j : ℕ} (hab : a+b = D+2^T*κ) (hj : j ≤ T) :
    Balanced a b D j (trueBit a b j).val := by
  have hm : (a % 2^j + b % 2^j) % 2^j = D % 2^j := by
    rw [← Nat.add_mod, hab]
    obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le hj
    simp only [pow_add, Nat.mul_assoc, Nat.add_mul_mod_self_left]
  unfold Balanced trueBit
  rw [← hm, Nat.mod_add_div]

private theorem trueBit_unique {a b D j c : ℕ} (hc : Balanced a b D j c) :
    (trueBit a b j).val = c := by
  have hp : 0 < (2:ℕ)^j := by positivity
  change (a % 2^j + b % 2^j) / 2^j = c
  rw [hc, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (Nat.mod_lt _ hp), Nat.zero_add]

private theorem boundary_le (h : Layout.IsTiling S 0 T) (j : Boundary S T) : j.val ≤ T :=
  boundary_induction h (fun i => i.val ≤ T) (Nat.zero_le _) (fun s _ => (h.1 s.val s.property).2.2) j

/-- Given the incoming invariant, the outgoing invariant is *equivalent* to ordinary
addition in this physical slot with the prescribed two carries. -/
theorem balance_step {a b D cin cout : ℕ} (s : Slot) (hin : Balanced a b D s.start cin) :
    Balanced a b D s.stop cout ↔ s.value a + s.value b + cin = s.value D + s.radix * cout := by
  have hp : 0 < (2:ℕ)^s.start := by positivity
  unfold Balanced at hin ⊢
  rw [prefix_step s a, prefix_step s b, prefix_step s D,
    show (2:ℕ)^s.stop = 2^s.start*s.radix from pow_add ..]
  have Hl : a % 2^s.start + 2^s.start * s.value a + (b % 2^s.start + 2^s.start * s.value b) =
      D % 2^s.start + 2^s.start * (s.value a + s.value b + cin) := by
    calc
      _ = (a % 2^s.start + b % 2^s.start) + 2^s.start * (s.value a + s.value b) := by ring
      _ = _ := by rw [hin]; ring
  rw [Hl, Nat.add_assoc (D % 2^s.start), Nat.mul_assoc, ← Nat.mul_add, Nat.add_left_cancel_iff, Nat.mul_left_cancel_iff hp]

private theorem low_spec {Q D κ : ℕ} (z : LowPairs Q D κ) :
    z.val.1 < Q ∧ z.val.2 < Q ∧ z.val.1 + z.val.2 = D + Q*κ := E66Slot.mem_pairs.mp z.property

def chainOf {D κ : ℕ} (S : Finset Slot) (hD : D < 2^T) (z : LowPairs (2^T) D κ) : Chain S T κ :=
  ⟨fun j => trueBit z.val.1 z.val.2 j.val, by
    constructor
    · apply Fin.ext; simp [bottom, trueBit, Nat.mod_one]
    · apply trueBit_unique (D := D)
      obtain ⟨ha,hb,he⟩ := low_spec z
      simpa only [Balanced, top, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hD] using he⟩

/-- The forward map records the *actual* carries and pair of physical readings at every slot. -/
def split {D κ : ℕ} (h : Layout.IsTiling S 0 T) (hD : D < 2^T) (z : LowPairs (2^T) D κ) :
    Σ c : Chain S T κ, Choices D c :=
  ⟨chainOf S hD z, fun s => ⟨(s.val.value z.val.1, s.val.value z.val.2), by
    apply mem_localPairs.2
    exact ⟨s.val.value_lt _, s.val.value_lt _, (balance_step s.val
      (trueBit_balance (low_spec z).2.2 (boundary_le h (startAt T s)))).1
      (trueBit_balance (low_spec z).2.2 (boundary_le h (stopAt T s)))⟩⟩⟩

variable {D κ : ℕ}

section
variable {c : Chain S T κ}

/-- The two words dictated by an assignment. -/
def leftDigits (u : Choices D c) : Digits S :=
  fun s => ⟨(u s).val.1, (mem_localPairs.mp (u s).property).1⟩
def rightDigits (u : Choices D c) : Digits S :=
  fun s => ⟨(u s).val.2, (mem_localPairs.mp (u s).property).2.1⟩

private theorem value_assemble (h : Layout.IsTiling S 0 T) (d : Digits S) (s : S) :
    s.val.value (assemble d) = (d s).val := congrArg Fin.val (congrFun (digits_assemble h d) s)

/-- Integrate all the local equations: the reconstructed low prefixes have the prescribed
carry at *every* boundary, not just at the top. -/
theorem choices_balance (h : Layout.IsTiling S 0 T) (u : Choices D c) (j : Boundary S T) :
    Balanced (assemble (leftDigits u)) (assemble (rightDigits u)) D j.val (c.val j).val := by
  apply boundary_induction h (fun j => Balanced _ _ D j.val (c.val j).val) _ _ j
  · rw [c.property.1]; simp [Balanced, bottom, Nat.mod_one]
  · intro s hin
    apply (balance_step s.val hin).2
    simpa only [value_assemble h, leftDigits, rightDigits] using (mem_localPairs.mp (u s).property).2.2

end

/-- Assemble both full low integers; the top invariant certifies their ordinary sum. -/
def join (h : Layout.IsTiling S 0 T) (hD : D < 2^T) (r : Σ c : Chain S T κ, Choices D c) :
    LowPairs (2^T) D κ :=
  ⟨(assemble (leftDigits r.2), assemble (rightDigits r.2)), E66Slot.mem_pairs.2 ⟨assemble_lt h _,
    assemble_lt h _, by
      have H := choices_balance h r.2 (top S T)
      rw [r.1.property.2] at H
      simpa only [Balanced, top, Nat.mod_eq_of_lt (assemble_lt h _), Nat.mod_eq_of_lt hD] using H⟩⟩

private theorem record_ext {x y : Σ c : Chain S T κ, Choices D c} (hc : x.1 = y.1)
    (hu : ∀ s, (x.2 s).val = (y.2 s).val) : x = y := by
  obtain ⟨c,u⟩ := x; obtain ⟨c',u'⟩ := y
  dsimp only at hc; subst c'
  exact congrArg (Sigma.mk c) (funext fun s => Subtype.ext (hu s))

/-- The carry-chain disjoint union of Cartesian products is exactly the true ordered
low antidiagonal. The product for a chain can be empty (infeasible carries cost zero). -/
def carryEquiv (h : Layout.IsTiling S 0 T) (hD : D < 2^T) (κ : ℕ) :
    LowPairs (2^T) D κ ≃ Σ c : Chain S T κ, Choices D c where
  toFun := split h hD
  invFun := join h hD
  left_inv z := by
    apply Subtype.ext; apply Prod.ext
    · exact (assemble_digits h z.val.1).trans (Nat.mod_eq_of_lt (low_spec z).1)
    · exact (assemble_digits h z.val.2).trans (Nat.mod_eq_of_lt (low_spec z).2.1)
  right_inv r := by
    apply record_ext
    · apply Subtype.ext; funext j; apply Fin.ext
      exact trueBit_unique (choices_balance h r.2 j)
    · intro s; apply Prod.ext
      · exact value_assemble h (leftDigits r.2) s
      · exact value_assemble h (rightDigits r.2) s

@[simp] theorem carryEquiv_get (h : Layout.IsTiling S 0 T) (hD : D < 2^T)
    (z : LowPairs (2^T) D κ) (s : S) :
    (((carryEquiv h hD κ z).2) s).val = (s.val.value z.val.1, s.val.value z.val.2) := rfl

/-- Concrete layout version, with the same start/stop index at every shared boundary. -/
abbrev layoutCarryEquiv {L : Layout} (hR : L.Regular) (hD : D < L.period) (κ : ℕ) :
    LowPairs L.period D κ ≃ Σ c : Chain L.slots (2*L.half) κ, Choices D c :=
  carryEquiv hR.slots_tiling hD κ



/-- Observe both actual physical digits, retaining which endpoint is which. -/
def readings (S : Finset Slot) (z : ℕ × ℕ) (s : S) : ℕ × ℕ :=
  (s.val.value z.1, s.val.value z.2)

/-- Reindex any joint score, before making any factorization assumption on the score. -/
theorem sum_carry {M : Type*} [AddCommMonoid M] (h : Layout.IsTiling S 0 T)
    (hD : D < 2^T) (κ : ℕ) (F : (S → ℕ × ℕ) → M) :
    ∑ z ∈ E66Slot.pairs (2^T) (D + 2^T*κ), F (readings S z) =
      ∑ c : Chain S T κ, ∑ u : Choices D c, F (fun s => (u s).val) := by
  calc
    _ = ∑ z : LowPairs (2^T) D κ, F (readings S z.val) := (sum_coe_sort _ _).symm
    _ = ∑ r : Σ c : Chain S T κ, Choices D c, F (fun s => (r.2 s).val) :=
      Fintype.sum_equiv (carryEquiv h hD κ) _ _ (fun _ => rfl)
    _ = _ := Fintype.sum_sigma _

/-- Product weights (over any commutative semiring, in particular `ℝ`) factor only
*after* fixing a carry chain. Weights may use the full physical pair at their slot. -/
theorem sum_prod_weights {R : Type*} [CommSemiring R] (h : Layout.IsTiling S 0 T)
    (hD : D < 2^T) (κ : ℕ) (w : S → ℕ × ℕ → R) :
    ∑ z ∈ E66Slot.pairs (2^T) (D + 2^T*κ), ∏ s, w s (readings S z s) =
      ∑ c : Chain S T κ, ∏ s : S, ∑ v ∈ localPairs D c s, w s v := by
  rw [sum_carry h hD κ (fun x => ∏ s, w s (x s))]
  apply sum_congr rfl; intro c _
  rw [← Fintype.prod_sum (fun s (v : ↥(localPairs D c s)) => w s v.val)]
  exact prod_congr rfl (fun s _ => sum_coe_sort _ _)

/-- `V` counts genuine first summands on a clipped ordinary antidiagonal, not residues
in a cyclic group. -/
def V (Q D κ : ℕ) : ℕ := (E66Slot.sources Q (D + Q*κ)).card

theorem sum_prod_card (h : Layout.IsTiling S 0 T) (hD : D < 2^T) (κ : ℕ) :
    ∑ c : Chain S T κ, ∏ s : S, (localPairs D c s).card = V (2^T) D κ := by
  simpa only [Choices, LowPairs, Fintype.card_sigma, Fintype.card_pi, Fintype.card_coe,
    E66Slot.card_pairs, V] using (Fintype.card_congr (carryEquiv h hD κ)).symm

theorem V_eq {Q : ℕ} (hD : D < Q) (hκ : κ ≤ 1) :
    V Q D κ = if κ = 0 then D + 1 else Q - (D + 1) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hκ with rfl | rfl <;>
    simp [V, E66Slot.card_sources] <;> omega

/-- In particular, exactly the two macro carries together account for `Q` sources. -/
theorem V_add (Q : ℕ) (hD : D < Q) : V Q D 0 + V Q D 1 = Q := by
  simp [V_eq hD (by decide : 0 ≤ 1), V_eq hD (le_refl 1)]; omega

/-- Concrete regular layout: all factors are cards of the literal slot finsets. -/
theorem layout_sum_prod_card {L : Layout} (hR : L.Regular) (hD : D < L.period) (κ : ℕ) :
    ∑ c : Chain L.slots (2*L.half) κ, ∏ s : L.slots,
      (E66Slot.carryPairs s.val.radix (s.val.value D) (c.val (stopAt _ s)).val
        (c.val (startAt _ s)).val).card = V L.period D κ := sum_prod_card hR.slots_tiling hD κ

/-- Example of real product weights: one factor of `√3` for each local unit of cost. -/
theorem layout_sum_sqrt_three {L : Layout} (hR : L.Regular) (hD : D < L.period) (κ : ℕ)
    (cost : L.slots → ℕ × ℕ → ℕ) :
    ∑ z ∈ E66Slot.pairs L.period (D + L.period*κ), (Real.sqrt 3)^(∑ s, cost s (readings L.slots z s)) =
      ∑ c : Chain L.slots (2*L.half) κ, ∏ s, ∑ v ∈ localPairs D c s, (Real.sqrt 3)^cost s v := by
  simpa only [Layout.period, prod_pow_eq_pow_sum] using
    sum_prod_weights hR.slots_tiling hD κ (fun s v => (Real.sqrt 3)^cost s v)

/-- All joint tuples of local labels that can be read in the indicated Cartesian product.
Labels need decidable equality, but need not form a finite ambient type (e.g., tuples of `ℕ`). -/
def menus {ι : Type*} [Fintype ι] [DecidableEq ι] {B A : ι → Type*} [∀ i, DecidableEq (A i)]
    (U : (i : ι) → Finset (B i)) (obs : (i : ι) → B i → A i) :=
  Fintype.piFinset (fun i => (U i).image (obs i))

/-- Fiber expansion for a finite Cartesian product. `P` can couple *all* labels. -/
theorem sum_accepted_pi {ι : Type*} [Fintype ι] [DecidableEq ι] {B A : ι → Type*}
    [∀ i, DecidableEq (A i)] {R : Type*} [CommSemiring R] (U : (i : ι) → Finset (B i))
    (obs : (i : ι) → B i → A i) (P : ((i : ι) → A i) → Prop) [DecidablePred P]
    (w : (i : ι) → B i → R) :
    (∑ u : (i : ι) → ↥(U i), if P (fun i => obs i (u i).val) then ∏ i, w i (u i).val else 0) =
      ∑ d ∈ menus U obs with P d, ∏ i, ∑ v ∈ U i with obs i v = d i, w i v := by
  classical
  let read (u : (i : ι) → ↥(U i)) (i : ι) := obs i (u i).val
  have H (u : (i : ι) → ↥(U i)) : read u ∈ menus U obs :=
    Fintype.mem_piFinset.2 (fun i => mem_image_of_mem _ (u i).property)
  symm
  calc
    _ = ∑ d ∈ menus U obs with P d,
        ∑ u : (i : ι) → ↥(U i) with read u = d, ∏ i, w i (u i).val := by
      apply sum_congr rfl; intro d _
      calc
        _ = ∏ i, ∑ v : ↥(U i), if obs i v.val = d i then w i v.val else 0 := by
          apply prod_congr rfl; intro i _
          rw [sum_filter]; exact (sum_coe_sort _ _).symm
        _ = _ := by
          rw [Fintype.prod_sum, sum_filter]
          apply sum_congr rfl; intro u _
          simp only [Fintype.prod_ite_zero, funext_iff, read]
    _ = ∑ u : (i : ι) → ↥(U i) with read u ∈ (menus U obs).filter P, ∏ i, w i (u i).val :=
      sum_fiberwise_eq_sum_filter _ _ _ _
    _ = _ := by
      rw [sum_filter]; apply sum_congr rfl; intro u _; simp [H u, read]

/-- Exact filtered sum. For example `obs s (v,v')` can retain any data, pad, or coarse
indices of both endpoints. Curves or other tests across slots go in ONE predicate `P`;
the product is of local *fiber sums*, not of probabilities for those tests. -/
theorem sum_filter_labels {A : S → Type*} [∀ s, DecidableEq (A s)] {R : Type*} [CommSemiring R]
    (h : Layout.IsTiling S 0 T) (hD : D < 2^T) (κ : ℕ) (obs : (s : S) → ℕ × ℕ → A s)
    (P : ((s : S) → A s) → Prop) [DecidablePred P] (w : S → ℕ × ℕ → R) :
    (∑ z ∈ E66Slot.pairs (2^T) (D + 2^T*κ) with P (fun s => obs s (readings S z s)),
      ∏ s, w s (readings S z s)) =
      ∑ c : Chain S T κ, ∑ d ∈ menus (localPairs D c) obs with P d,
        ∏ s, ∑ v ∈ localPairs D c s with obs s v = d s, w s v := by
  rw [sum_filter, sum_carry h hD κ (fun x => if P (fun s => obs s (x s)) then ∏ s, w s (x s) else 0)]
  exact sum_congr rfl fun c _ => sum_accepted_pi _ _ _ _

/-- Unweighted version counting **first summands** with the forced partner rather than
counting pairs. `sources` includes the guard that the first summand is at most the total. -/
theorem card_filter_sources {A : S → Type*} [∀ s, DecidableEq (A s)]
    (h : Layout.IsTiling S 0 T) (hD : D < 2^T) (κ : ℕ) (obs : (s : S) → ℕ × ℕ → A s)
    (P : ((s : S) → A s) → Prop) [DecidablePred P] :
    ((E66Slot.sources (2^T) (D + 2^T*κ)).filter (fun a =>
      P (fun s => obs s (readings S (a, D + 2^T*κ - a) s)))).card =
      ∑ c : Chain S T κ, ∑ d ∈ menus (localPairs D c) obs with P d,
        ∏ s, ((localPairs D c s).filter (fun v => obs s v = d s)).card := by
  rw [← E66Slot.card_filter_pairs _ _ (fun z => P (fun s => obs s (readings S z s)))]
  simpa only [prod_const_one, sum_const, nsmul_eq_mul, mul_one, Nat.cast_id] using
    sum_filter_labels h hD κ obs P (fun _ _ => (1:ℕ))

variable {Q i j n : ℕ}


/-- Bits of a slot below the macro boundary are unchanged by adjoining a high word. -/
theorem value_mod (s : Slot) (h : s.stop ≤ T) (a : ℕ) : s.value (a % 2^T) = s.value a := by
  have h' : s.start ≤ T := (Nat.le_add_right ..).trans h
  have H := prefix_step s (a % 2^T)
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 h), Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 h')] at H
  exact Nat.mul_left_cancel (by positivity) (Nat.add_left_cancel (H.symm.trans (prefix_step s a)))

theorem value_macro (s : Slot) (h : s.stop ≤ T) (i a : ℕ) : s.value (2^T*i + a) = s.value a := by
  rw [← value_mod s h, Nat.mul_add_mod, value_mod s h]

/-- Half-open macro interval, with an actual (not modular) high index. -/
def macroBlock (Q i : ℕ) := Ico (Q*i) (Q*(i+1))

/-- One first summand per feasible ordered pair in two arbitrary finite site sets. The
`a ≤ n` filter is essential: `n-a` must be an ordinary partner, not a saturated zero. -/
def sourcesIn (A B : Finset ℕ) (n : ℕ) := (A.filter (· ≤ n)).filter (fun a => n-a ∈ B)

@[simp] theorem mem_sourcesIn {A B : Finset ℕ} {a : ℕ} :
    a ∈ sourcesIn A B n ↔ a ∈ A ∧ a ≤ n ∧ n-a ∈ B := by simp [sourcesIn, and_assoc]

abbrev macroSources (Q n i j : ℕ) := sourcesIn (macroBlock Q i) (macroBlock Q j) n

/-- Relate the subtraction-free macro condition to the Euclidean target pose. -/
theorem macro_target_iff (hD : D < Q) :
    n = D + Q*(i+j+κ) ↔ n % Q = D ∧ n / Q = i+j+κ := by
  constructor
  · rintro rfl
    simp [Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt hD), Nat.mod_eq_of_lt hD, Nat.div_eq_of_lt hD]
  · rintro ⟨ha,hb⟩; rw [← ha, ← hb, Nat.mod_add_div]

private theorem macro_total (hn : n = D + Q*(i+j+κ)) : Q*i + Q*j + (D+Q*κ) = n := by rw [hn]; ring

/-- Embed a low pair in the two fixed macro blocks. The codomain is a finset of first
*sites*, with exactly one site per pair; the low parts need not be in increasing order. -/
def macroEquiv (hn : n = D + Q*(i+j+κ)) : LowPairs Q D κ ≃ ↥(macroSources Q n i j) where
  toFun z := ⟨Q*i + z.val.1, by
    have ⟨ha,hb,he⟩ := low_spec z
    have H := macro_total hn
    simp only [macroSources, mem_sourcesIn, macroBlock, mem_Ico, Nat.mul_succ]; omega⟩
  invFun a := ⟨(a.val - Q*i, n-a.val - Q*j), by
    have ha := a.property
    simp only [macroSources, mem_sourcesIn, macroBlock, mem_Ico, Nat.mul_succ] at ha
    have H := macro_total hn
    apply E66Slot.mem_pairs.mpr; omega⟩
  left_inv z := by
    apply Subtype.ext; apply Prod.ext
    · exact Nat.add_sub_cancel_left ..
    · change n - (Q*i+z.val.1) - Q*j = z.val.2
      have ⟨_,_,he⟩ := low_spec z
      have H := macro_total hn; omega
  right_inv a := by
    apply Subtype.ext
    exact Nat.add_sub_of_le (mem_Ico.mp (mem_sourcesIn.mp a.property).1).1

@[simp] theorem macroEquiv_val (hn : n = D + Q*(i+j+κ)) (z : LowPairs Q D κ) :
    (macroEquiv hn z).val = Q*i+z.val.1 := rfl

theorem macro_partner (hn : n = D + Q*(i+j+κ)) (z : LowPairs Q D κ) :
    n - (macroEquiv hn z).val = Q*j+z.val.2 := by
  rw [macroEquiv_val]; have H := macro_total hn; have he := (low_spec z).2.2; omega

/-- A mixed-width macro block lies inside the indicated block on a common coarser grid.
This is containment, not an independent choice of a smaller macro index. -/
theorem macroBlock_refines (q r j : ℕ) (hr : 0 < r) :
    macroBlock q j ⊆ macroBlock (q*r) (j/r) := by
  intro a ha
  obtain ⟨hlo,hhi⟩ := mem_Ico.mp ha
  have Hl : r*(j/r) ≤ j := Nat.mul_div_le j r
  have Hu : j+1 ≤ r*(j/r+1) := Nat.lt_mul_div_succ j hr
  apply mem_Ico.mpr
  simp only [Nat.mul_assoc]
  exact ⟨(Nat.mul_le_mul_left q Hl).trans hlo, hhi.trans_le (Nat.mul_le_mul_left q Hu)⟩

/-- Weighted sums can equally well enumerate ordinary `a` in the two reflected blocks. -/
theorem sum_macro_low {M : Type*} [AddCommMonoid M] (hn : n = D + Q*(i+j+κ)) (F : ℕ → ℕ → M) :
    ∑ a ∈ macroSources Q n i j, F a (n-a) =
      ∑ z ∈ E66Slot.pairs Q (D+Q*κ), F (Q*i+z.1) (Q*j+z.2) := by
  symm
  calc
    _ = ∑ z : LowPairs Q D κ, F (Q*i+z.val.1) (Q*j+z.val.2) := (sum_coe_sort _ _).symm
    _ = ∑ a : ↥(macroSources Q n i j), F a.val (n-a.val) :=
      Fintype.sum_equiv (macroEquiv hn) _ _ (fun z => by rw [macro_partner hn]; rfl)
    _ = _ := sum_coe_sort (macroSources Q n i j) (fun a => F a (n-a))

/-- Reindex even a non-product weight on the *original sites*, e.g. distinct macro biases. -/
theorem sum_macro_choices {M : Type*} [AddCommMonoid M] (h : Layout.IsTiling S 0 T)
    (hD : D < 2^T) (hn : n = D + 2^T*(i+j+κ)) (F : ℕ → ℕ → M) :
    ∑ a ∈ macroSources (2^T) n i j, F a (n-a) =
      ∑ c : Chain S T κ, ∑ u : Choices D c,
        F (2^T*i + assemble (leftDigits u)) (2^T*j + assemble (rightDigits u)) := by
  rw [sum_macro_low hn]
  calc
    _ = ∑ z : LowPairs (2^T) D κ, F (2^T*i+z.val.1) (2^T*j+z.val.2) := (sum_coe_sort _ _).symm
    _ = ∑ r : Σ c : Chain S T κ, Choices D c,
        F (2^T*i+assemble (leftDigits r.2)) (2^T*j+assemble (rightDigits r.2)) := by
      apply Fintype.sum_equiv (carryEquiv h hD κ); intro z
      change _ = F (2^T*i + assemble (digits S z.val.1)) (2^T*j + assemble (digits S z.val.2))
      obtain ⟨ha,hb,_⟩ := low_spec z
      rw [assemble_digits h, assemble_digits h, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
    _ = _ := Fintype.sum_sigma _

/-- Exact clipped, oriented sum. `A` and `B` may, for instance, be two full macro blocks
of *different* periods inside common-grid blocks (use `macroBlock_refines`), or arbitrary
era/near clips. For strict orientation use `P a b := a < b`, on the original integers. -/
theorem sum_clipped_sources {M : Type*} [AddCommMonoid M] (h : Layout.IsTiling S 0 T)
    (hD : D < 2^T) (hn : n = D + 2^T*(i+j+κ)) (A B : Finset ℕ)
    (hA : A ⊆ macroBlock (2^T) i) (hB : B ⊆ macroBlock (2^T) j)
    (P : ℕ → ℕ → Prop) [DecidableRel P] (F : ℕ → ℕ → M) :
    (∑ a ∈ sourcesIn A B n with P a (n-a), F a (n-a)) =
      ∑ c : Chain S T κ, ∑ u : Choices D c,
        let a := 2^T*i + assemble (leftDigits u)
        let b := 2^T*j + assemble (rightDigits u)
        if a ∈ A ∧ b ∈ B ∧ P a b then F a b else 0 := by
  rw [← sum_macro_choices h hD hn (fun a b => if a ∈ A ∧ b ∈ B ∧ P a b then F a b else 0), ← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext a
  simp only [mem_filter, mem_sourcesIn]
  constructor
  · rintro ⟨⟨ha,hg,hb⟩,hp⟩; exact ⟨⟨hA ha,hg,hB hb⟩,ha,hb,hp⟩
  · rintro ⟨⟨_,hg,_⟩,ha,hb,hp⟩; exact ⟨⟨ha,hg,hb⟩,hp⟩



/-- A populated pair of macro blocks admits one of the two true top carry poses.
In particular, if there is no such pose the macro source set is empty. -/
theorem exists_macro_pose {a : ℕ} (ha : a ∈ macroSources Q n i j) (hQ : 0 < Q) :
    ∃ k : Fin 2, n = n % Q + Q*(i+j+k.val) := by
  simp only [macroSources, mem_sourcesIn, macroBlock, mem_Ico, Nat.mul_succ] at ha
  let x := a-Q*i
  let y := n-a-Q*j
  have hx : x < Q := by dsimp [x]; omega
  have hy : y < Q := by dsimp [y]; omega
  have he : n = x+y+Q*(i+j) := by rw [Nat.mul_add]; dsimp [x,y]; omega
  refine ⟨⟨(x+y)/Q, (Nat.div_lt_iff_lt_mul hQ).2 (by omega)⟩, ?_⟩
  have hm : n % Q = (x+y) % Q := by rw [he, Nat.add_mul_mod_self_left]
  change n = n % Q + Q*(i+j+(x+y)/Q)
  rw [hm, Nat.mul_add]; have := Nat.mod_add_div (x+y) Q; omega

/-- Check the common-grid `V` against the cardinal of the literal set of sites. -/
theorem card_macroSources (hn : n = D + Q*(i+j+κ)) : (macroSources Q n i j).card = V Q D κ := by
  simpa only [LowPairs, Fintype.card_coe, E66Slot.card_pairs, V] using
    (Fintype.card_congr (macroEquiv hn)).symm

theorem readings_macro (h : Layout.IsTiling S 0 T) (i j : ℕ) (z : ℕ × ℕ) :
    readings S (2^T*i+z.1, 2^T*j+z.2) = readings S z := by
  funext s; simp only [readings, value_macro s.val (h.1 s.val s.property).2.2]

/-- Regular-layout formula on *original* sites and native observations, in one call.
`obs` need not separate physical values: the inner sum counts all physical preimages. -/
theorem layout_macro_sum_filter_labels {L : Layout} (hR : L.Regular) (hD : D < L.period)
    (hn : n = D + L.period*(i+j+κ)) {A : L.slots → Type*} [∀ s, DecidableEq (A s)]
    {R : Type*} [CommSemiring R] (obs : (s : L.slots) → ℕ × ℕ → A s)
    (P : ((s : L.slots) → A s) → Prop) [DecidablePred P] (w : L.slots → ℕ × ℕ → R) :
    (∑ a ∈ macroSources L.period n i j with P (fun s => obs s (readings L.slots (a,n-a) s)),
      ∏ s, w s (readings L.slots (a,n-a) s)) =
      ∑ c : Chain L.slots (2*L.half) κ, ∑ d ∈ menus (localPairs D c) obs with P d,
        ∏ s, ∑ v ∈ localPairs D c s with obs s v = d s, w s v := by
  rw [sum_filter, sum_macro_low hn (fun a b => if P (fun s => obs s (readings L.slots (a,b) s))
    then ∏ s, w s (readings L.slots (a,b) s) else 0)]
  simp_rw [Layout.period, readings_macro hR.slots_tiling]
  rw [← sum_filter, sum_filter_labels hR.slots_tiling hD κ obs P w]

end E66CarryProduct
