import FormalConjecturesUtil

/-! Full-period sums for independently constrained mixed-radix digit pairs. -/

namespace Erdos66.DigitMean
open Finset

/-- `total` is a digit-pair multiplicity and `marked` its exceptional part. Entries outside
`[0,base)` are irrelevant (but we assume nonnegativity there too). -/
structure Slot where
  base : ℕ
  positive : 0 < base
  total : ℕ → ℕ → ℝ
  marked : ℕ → ℕ → ℝ
  total_nonneg : ∀ i j, 0 ≤ total i j
  marked_nonneg : ∀ i j, 0 ≤ marked i j

def period : List Slot → ℕ
  | [] => 1
  | h::t => h.base * period t

def digit (q : ℕ) (a : ℤ) : ℕ := (a % (q : ℤ)).toNat

/-- All local data are multiplied; slots listed low to high. -/
def wt : List Slot → ℤ → ℤ → ℝ
  | [], _, _ => 1
  | h::t, a, b => h.total (digit h.base a) (digit h.base b) * wt t (a/h.base) (b/h.base)

/-- Counts each word-pair with the sum of its indicators of marked positions; dominates
counting it only once if any position is marked. -/
def bad : List Slot → ℤ → ℤ → ℝ
  | [], _, _ => 0
  | h::t, a, b =>
    h.marked (digit h.base a) (digit h.base b) * wt t (a/h.base) (b/h.base) +
    h.total (digit h.base a) (digit h.base b) * bad t (a/h.base) (b/h.base)

def row (L : List Slot) (n : ℤ) : ℝ := ∑ a ∈ range (period L), wt L a (n-a)
def markedRow (L : List Slot) (n : ℤ) : ℝ := ∑ a ∈ range (period L), bad L a (n-a)

def localRow (q : ℕ) (w : ℕ → ℕ → ℝ) (n : ℤ) : ℝ :=
  ∑ i ∈ range q, w i (digit q (n-i))

@[simp] theorem period_pos (L : List Slot) : 0 < period L := by
  induction L with
  | nil => decide
  | cons h t ih => exact Nat.mul_pos h.positive ih

section
variable {M : Type*} [AddCommMonoid M]

private theorem sum_rectangle (f : ℕ → M) (q Q : ℕ) :
    (∑ a ∈ range (q*Q), f a) = ∑ i ∈ range q, ∑ j ∈ range Q, f (i+q*j) := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    simp_rw [sum_range_succ]
    rw [sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro i _
    simp only [add_comm]

end

private theorem digit_low (q i j : ℕ) (hi : i < q) :
    digit q ((i+q*j : ℕ):ℤ) = i := by
  have h : (i:ℤ) < q := by exact_mod_cast hi
  simp [digit, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by positivity) h]

private theorem digit_compl (q i j : ℕ) (n : ℤ) :
    digit q (n-(i+q*j : ℕ)) = digit q (n-i) := by
  dsimp [digit]
  rw [← sub_sub, Int.sub_mul_emod_self_left]

private theorem quo_low (q i j : ℕ) (hi : i < q) :
    ((i+q*j : ℕ):ℤ) / q = j := by
  have h : (i:ℤ) < q := by exact_mod_cast hi
  have hq : (q:ℤ) ≠ 0 := by omega
  simp [Int.add_mul_ediv_left _ _ hq, Int.ediv_eq_zero_of_lt (by positivity) h]

private theorem quo_compl (q i j : ℕ) (hq : 0 < q) (n : ℤ) :
    (n-(i+q*j : ℕ)) / q = (n-i)/(q:ℤ) - j := by
  have h : (q:ℤ) ≠ 0 := by omega
  push_cast
  rw [←sub_sub, Int.mul_comm (q:ℤ), Int.sub_mul_ediv_right _ _ h]

/-- Low choices determine the carry into the upper problem. -/
theorem row_cons (h : Slot) (t : List Slot) (n : ℤ) :
    row (h::t) n = ∑ i ∈ range h.base,
      h.total i (digit h.base (n-i)) * row t ((n-i)/h.base) := by
  unfold row
  simp only [period, sum_rectangle, mul_sum]
  apply sum_congr rfl
  intro i hi
  have hlt := mem_range.mp hi
  exact sum_congr rfl fun j _ => by rw [wt, digit_low _ _ _ hlt, digit_compl, quo_low _ _ _ hlt,
    quo_compl _ _ _ h.positive]

theorem markedRow_cons (h : Slot) (t : List Slot) (n : ℤ) :
    markedRow (h::t) n = ∑ i ∈ range h.base,
      (h.marked i (digit h.base (n-i)) * row t ((n-i)/h.base) +
       h.total i (digit h.base (n-i)) * markedRow t ((n-i)/h.base)) := by
  unfold markedRow row
  simp only [period, sum_rectangle, mul_sum, ←sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have hlt := mem_range.mp hi
  exact sum_congr rfl fun j _ => by rw [bad, digit_low _ _ _ hlt, digit_compl, quo_low _ _ _ hlt,
    quo_compl _ _ _ h.positive]

@[simp] lemma row_nil (n : ℤ) : row [] n = 1 := by simp [row, period, wt]
@[simp] lemma markedRow_nil (n : ℤ) : markedRow [] n = 0 := by simp [markedRow, period, bad]

/-- Uniform low and high estimates on the cyclic sums in each slot multiply,
including for non-identical choices of allowed left/right digits. No regularity
of the split according to outgoing carry is needed. -/
theorem row_bounds (L : List Slot) (lo hi : Slot → ℝ)
    (hnn : ∀ h ∈ L, 0 ≤ lo h)
    (hlocal : ∀ h ∈ L, ∀ z : ℤ, lo h ≤ localRow h.base h.total z ∧
      localRow h.base h.total z ≤ hi h) (n : ℤ) :
    (L.map lo).prod ≤ row L n ∧ row L n ≤ (L.map hi).prod := by
  induction L generalizing n with
  | nil => simp
  | cons h t ih =>
    have hnt : ∀ g ∈ t, 0 ≤ lo g := fun g hg => hnn g (List.mem_cons_of_mem h hg)
    have htt : ∀ g ∈ t, ∀ z : ℤ, lo g ≤ localRow g.base g.total z ∧
        localRow g.base g.total z ≤ hi g :=
      fun g hg => hlocal g (List.mem_cons_of_mem h hg)
    have hlo : 0 ≤ (t.map lo).prod := List.prod_nonneg fun a ha => by
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp ha
      exact hnt _ hg
    have hhi : 0 ≤ (t.map hi).prod := List.prod_nonneg fun a ha => by
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp ha
      exact ((hnt g hg).trans (htt g hg 0).1).trans (htt g hg 0).2
    have hh := hlocal h (List.mem_cons_self) n
    simp only [List.map_cons, List.prod_cons, row_cons]
    constructor
    · calc
        _ ≤ localRow h.base h.total n * (t.map lo).prod := mul_le_mul_of_nonneg_right hh.1 hlo
        _ = ∑ i ∈ range h.base, h.total i (digit h.base (n-i)) * (t.map lo).prod := sum_mul ..
        _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih hnt htt _).1 (h.total_nonneg ..)
    · calc
        _ ≤ ∑ i ∈ range h.base, h.total i (digit h.base (n-i)) * (t.map hi).prod :=
          sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih hnt htt _).2 (h.total_nonneg ..)
        _ = localRow h.base h.total n * (t.map hi).prod := (sum_mul ..).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right hh.2 hhi

/-- Domination by expressions obtained by marking one slot. Uniformly in the entire
target, the ratio of the weight with any mark to the product of local total bounds
is at most the sum of the ratios of the local marked-row bounds. -/
theorem markedRow_bound (L : List Slot) (hi eps : Slot → ℝ)
    (hlocal : ∀ h ∈ L, ∀ z : ℤ, localRow h.base h.total z ≤ hi h ∧
      localRow h.base h.marked z ≤ eps h * hi h)
    (heps : ∀ h ∈ L, 0 ≤ eps h) (n : ℤ) :
    markedRow L n ≤ (L.map eps).sum * (L.map hi).prod := by
  induction L generalizing n with
  | nil => simp
  | cons h t ih =>
    have ht : ∀ g ∈ t, ∀ z : ℤ, localRow g.base g.total z ≤ hi g ∧
      localRow g.base g.marked z ≤ eps g * hi g :=
      fun g hg => hlocal g (List.mem_cons_of_mem h hg)
    have he : ∀ g ∈ t, 0 ≤ eps g := fun g hg => heps g (List.mem_cons_of_mem h hg)
    have hnon (g : Slot) (n' : ℤ) : 0 ≤ localRow g.base g.total n' := sum_nonneg fun i _ =>
      g.total_nonneg ..
    have hsum (z : ℤ) := (row_bounds t (fun _ => 0) hi (by simp)
      (fun g hg i => ⟨hnon g i, (ht g hg i).1⟩) z).2
    let u := (t.map hi).prod
    let d := (t.map eps).sum
    have hu : 0 ≤ u := List.prod_nonneg fun a ha => by
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp ha
      exact (hnon g 0).trans (ht g hg 0).1
    have hd : 0 ≤ d := List.sum_nonneg fun a ha => by
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp ha
      exact he g hg
    have hh := hlocal h List.mem_cons_self n
    simp only [markedRow_cons, List.map_cons, List.sum_cons, List.prod_cons]
    calc
      _ ≤ ∑ i ∈ range h.base, (h.marked i (digit h.base (n-i)) * u +
          h.total i (digit h.base (n-i)) * (d*u)) := sum_le_sum fun i _ =>
              add_le_add (mul_le_mul_of_nonneg_left (hsum _) (h.marked_nonneg ..))
                (mul_le_mul_of_nonneg_left (ih ht he _) (h.total_nonneg ..))
      _ = localRow h.base h.marked n * u + localRow h.base h.total n * (d*u) := by
        simp [localRow, sum_add_distrib, sum_mul]
      _ ≤ (eps h * hi h)*u + hi h*(d*u) := add_le_add
        (mul_le_mul_of_nonneg_right hh.2 hu) (mul_le_mul_of_nonneg_right hh.1 (mul_nonneg hd hu))
      _ = _ := by dsimp [u, d]; ring


/-- Simultaneous independent shifts of both summands by periods, for total and
exceptional multiplicity. -/
theorem add_periods (L : List Slot) (a b k j : ℤ) :
    wt L (a+period L*k) (b+period L*j) = wt L a b ∧
    bad L (a+period L*k) (b+period L*j) = bad L a b := by
  induction L generalizing a b k j with
  | nil => exact ⟨rfl,rfl⟩
  | cons h t ih =>
    have hq : (h.base : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr h.positive.ne'
    have hd (x : ℤ) (m : ℤ) : digit h.base (x+period (h::t)*m) = digit h.base x := by
      simp [digit, period, mul_assoc, Int.add_mul_emod_self_left]
    have hdiv (x : ℤ) (m : ℤ) : (x+period (h::t)*m)/h.base=x/h.base+period t*m := by
      simp [period, mul_assoc, Int.add_mul_ediv_left _ _ hq]
    have hh := ih (a/h.base) (b/h.base) k j
    simp only [wt, bad, hd, hdiv, hh.1, hh.2, and_self]

/-- Periodicity in the first index of the row weight (the second summand is `n-a`). -/
theorem periodic_summand (L : List Slot) (n : ℤ) :
    Function.Periodic (fun a : ℤ => wt L a (n-a)) (period L) ∧
    Function.Periodic (fun a : ℤ => bad L a (n-a)) (period L) := by
  have h (x : ℤ) := add_periods L x (n-x) 1 (-1)
  simp only [mul_one, mul_neg, ←sub_eq_add_neg, sub_sub] at h
  exact ⟨fun x => (h x).1, fun x => (h x).2⟩


/-- The local row is precisely convolution on the cyclic group of a single
slot; this connects bounds phrased in `ZMod` to `row_bounds`. -/
theorem localRow_eq_zmod (q : ℕ) [NeZero q] (w : ℕ → ℕ → ℝ) (n : ℤ) :
    localRow q w n = ∑ i : ZMod q, w i.val (((n : ZMod q)-i).val) := by
  rw [← Equiv.sum_comp (ZMod.finEquiv q).toEquiv]
  unfold localRow
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  have he : (ZMod.finEquiv q i).val = i.val := by
    cases q with
    | zero => exact False.elim ((NeZero.ne (0 : ℕ)) rfl)
    | succ q => rfl
  have hd : digit q (n-i.val) = (((n:ZMod q) - ZMod.finEquiv q i).val) := by
    dsimp [digit]; rw [← ZMod.val_intCast (n-(i.val:ℤ)), Int.toNat_natCast]
    push_cast
    have he' : (i.val:ZMod q) = ZMod.finEquiv q i := by
      rw [←he, ZMod.natCast_zmod_val]
    rw [he']
  exact congrArg₂ w he.symm hd

@[simp] theorem localRow_left (q : ℕ) (f : ℕ → ℝ) (n : ℤ) :
    localRow q (fun a _ => f a) n = ∑ a ∈ range q, f a := rfl

theorem localRow_right (q : ℕ) [NeZero q] (f : ℕ → ℝ) (n : ℤ) :
    localRow q (fun _ b => f b) n = ∑ a ∈ range q, f a := by
  rw [localRow_eq_zmod]
  have h := localRow_eq_zmod q (fun a _ => f a) n
  rw [localRow_left] at h
  refine (?_ : _ = ∑ a : ZMod q, f a.val).trans h.symm
  exact Equiv.sum_comp (Equiv.subLeft (n : ZMod q)) (fun a : ZMod q => f a.val)


/-- Mass obtained by disallowing every locally marked choice. -/
def clean : List Slot → ℤ → ℤ → ℝ
  | [], _, _ => 1
  | h::t, a, b =>
    (h.total (digit h.base a) (digit h.base b) - h.marked (digit h.base a) (digit h.base b)) *
      clean t (a/h.base) (b/h.base)

lemma wt_nonneg (L : List Slot) (a b : ℤ) : 0 ≤ wt L a b := by
  induction L generalizing a b with
  | nil => exact zero_le_one
  | cons h t ih => exact mul_nonneg (h.total_nonneg ..) (ih ..)

/-- The union bound holds before summing over words, even when the local weights
are real-valued (e.g. probabilities for categorical choices). -/
theorem marked_weight_bounds (L : List Slot)
    (hle : ∀ s ∈ L, ∀ i j, s.marked i j ≤ s.total i j) (a b : ℤ) :
    0 ≤ clean L a b ∧ clean L a b ≤ wt L a b ∧ wt L a b - clean L a b ≤ bad L a b := by
  induction L generalizing a b with
  | nil => simp [wt, bad, clean]
  | cons h t ih =>
    have he := hle h List.mem_cons_self (digit h.base a) (digit h.base b)
    obtain ⟨hc,hcw,hb⟩ := ih (fun s hs => hle s (List.mem_cons_of_mem h hs)) (a/h.base) (b/h.base)
    dsimp only [wt, bad, clean]
    refine ⟨mul_nonneg (sub_nonneg.mpr he) hc,
      mul_le_mul (sub_le_self _ (h.marked_nonneg ..)) hcw hc (h.total_nonneg ..), ?_⟩
    linarith [mul_le_mul_of_nonneg_left hcw (h.marked_nonneg (digit h.base a) (digit h.base b)),
      mul_le_mul_of_nonneg_left hb (h.total_nonneg (digit h.base a) (digit h.base b))]

theorem any_mark_row_bound (L : List Slot) (hi eps : Slot → ℝ)
    (hlocal : ∀ h ∈ L, ∀ z : ℤ, localRow h.base h.total z ≤ hi h ∧
      localRow h.base h.marked z ≤ eps h * hi h)
    (heps : ∀ h ∈ L, 0 ≤ eps h)
    (hle : ∀ s ∈ L, ∀ i j, s.marked i j ≤ s.total i j) (n : ℤ) :
    row L n - (∑ a ∈ range (period L), clean L a (n-a)) ≤ (L.map eps).sum * (L.map hi).prod := by
  rw [row, ←sum_sub_distrib]
  refine (?_ : _ ≤ markedRow L n).trans (markedRow_bound L hi eps hlocal heps n)
  exact sum_le_sum (fun a _ => (marked_weight_bounds L hle a (n-a)).2.2)

end Erdos66.DigitMean
