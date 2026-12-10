import FormalConjecturesUtil

/-!
# Dyadic endpoint slab inequalities for products of digit weights

The weights may be arbitrary nonnegative reals (for the categorical chart); indicators
of a fixed refined class or a singleton passive digit are special cases. All integer
shifts and incoming carries are allowed in the local bounds. Division on the right is
*integer* Euclidean division, even if `n - a` is negative: the upper bounds may discard
the condition `a ≤ n` at no cost.
-/
namespace Erdos66.FarDigits
open Finset

/-- Split a natural summation range into low and high digits. -/
lemma sum_range_split {M : Type*} [AddCommMonoid M] (r t : ℕ) (f : ℕ → M) :
    ∑ a ∈ range (t*r), f a = ∑ j ∈ range r, ∑ i ∈ range t, f (j+i*r) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih]
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib]
    simp [Nat.add_comm]

/-- A physical radix slot with a left and a right (nonnegative) weight on each residue.
Non-residue indices are ignored. -/
structure Slot where
  r : ℕ
  pos : 0 < r
  wt : Bool → ℤ → ℝ
  nn : ∀ s x, 0 ≤ wt s x

namespace Slot
/-- A full-period endpoint mass for just one slot, allowing any right offset. -/
noncomputable def row (s : Slot) (n : ℤ) : ℝ :=
  ∑ a ∈ range s.r, s.wt false a * s.wt true ((n-a) % s.r)
end Slot

/-- Total radix of a list, ordered low digit first. -/
def period : List Slot → ℕ
  | [] => 1
  | s::l => s.r * period l

@[simp] lemma period_nil : period [] = 1 := rfl
@[simp] lemma period_cons (s l) : period (s :: l) = s.r * period l := rfl
@[simp] lemma period_pos (l : List Slot) : 0 < period l := by
  induction l with
  | nil => decide
  | cons s l h => exact Nat.mul_pos s.pos h

/-- Product of weights of physical digits. -/
noncomputable def eval : List Slot → Bool → ℤ → ℝ
  | [], _, _ => 1
  | s::l, b, x => s.wt b (x % s.r) * eval l b (x / s.r)

@[simp] lemma eval_nil (b x) : eval [] b x = 1 := rfl
@[simp] lemma eval_cons (s l b x) :
    eval (s::l) b x = s.wt b (x % s.r) * eval l b (x / s.r) := rfl
lemma eval_nonneg (l b x) : 0 ≤ eval l b x := by
  induction l generalizing x with
  | nil => simp
  | cons s l h => exact mul_nonneg (s.nn _ _) (h _)

/-- One entire period shift leaves all low digit weights exactly unchanged. -/
lemma eval_add_mul (l : List Slot) (b : Bool) (x u : ℤ) :
    eval l b (x + u * period l) = eval l b x := by
  induction l generalizing x with
  | nil => simp
  | cons s l h =>
    have hne : (s.r : ℤ) ≠ 0 := by exact_mod_cast s.pos.ne'
    rw [period_cons, Nat.cast_mul, show u * ((s.r : ℤ) * period l) = (u * period l) * s.r by ring]
    simp [Int.add_mul_ediv_right _ _ hne, h]

/-- Full low contribution, at arbitrary integer offset. -/
noncomputable def row (l : List Slot) (n : ℤ) :=
  ∑ a ∈ range (period l), eval l false a * eval l true (n-a)

/-- Low-to-high factorization without spurious carry factors: after fixing the low left
 digit `a`, the next right target is exactly `(n-a)/r`, which is allowed to vary. -/
lemma row_cons (s : Slot) (l : List Slot) (n : ℤ) :
    row (s::l) n = ∑ a ∈ range s.r,
      s.wt false a * s.wt true ((n-a)%s.r) * row l ((n-a)/s.r) := by
  have hne : (s.r : ℤ) ≠ 0 := by exact_mod_cast s.pos.ne'
  rw [row, period_cons, Nat.mul_comm, sum_range_split]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha' : (a:ℤ) < s.r := by exact_mod_cast Finset.mem_range.mp ha
  have hamod : (a:ℤ) % s.r = a := Int.emod_eq_of_lt (by positivity) ha'
  have hadiv : (a:ℤ) / s.r = 0 := Int.ediv_eq_zero_of_lt (by positivity) ha'
  rw [row, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [eval_cons, Nat.cast_add, Nat.cast_mul]
  rw [show n - (↑a + (↑i : ℤ) * ↑s.r) = (n-a) + (- (i:ℤ)) * s.r by ring]
  simp only [Int.add_mul_emod_self_right, Int.add_mul_ediv_right _ _ hne, hamod, hadiv,
    zero_add, sub_eq_add_neg]
  ring

/-- Product of any per-slot cyclic mass bounds. No factor is paid for passive singleton
 carries: a local bound is used only once per slot. -/
lemma row_le_prod (l : List Slot) (U : Slot → ℝ)
    (hu : ∀ s ∈ l, ∀ t, s.row t ≤ U s) (n : ℤ) :
    row l n ≤ (l.map U).prod := by
  induction l generalizing n with
  | nil => simp [row]
  | cons s l ih =>
    have hn : 0 ≤ (l.map U).prod := by
      apply List.prod_nonneg
      intro z hz
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
      exact le_trans (Finset.sum_nonneg fun _ _ => mul_nonneg (j.nn _ _) (j.nn _ _))
        (hu j (List.mem_cons_of_mem s hj) 0)
    rw [row_cons]
    calc
      _ ≤ ∑ a ∈ range s.r, s.wt false a * s.wt true ((n-a)%s.r) * (l.map U).prod :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
          (ih (fun j hj => hu j (List.mem_cons_of_mem s hj)) _) (mul_nonneg (s.nn _ _) (s.nn _ _))
      _ = s.row n * (l.map U).prod := by rw [Slot.row, Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hu s (by simp) n) hn

/-- Exact endpoint slab disintegration. The arbitrary weights `f`, `g` start at the
 next slot; they may encode a partial interval, fixed-key digit, or further stages. -/
lemma row_slab (l : List Slot) (t : ℕ) (n : ℤ) (f g : ℤ → ℝ) :
    ∑ a ∈ range (t * period l),
        (eval l false a * eval l true (n-a)) * (f ((a:ℤ)/period l) * g ((n-a)/period l)) =
      ∑ j ∈ range (period l),
        (eval l false j * eval l true (n-j)) * (∑ i ∈ range t, f i * g ((n-j)/period l-i)) := by
  have hne : (period l : ℤ) ≠ 0 := by exact_mod_cast (period_pos l).ne'
  rw [sum_range_split]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : (j:ℤ) < period l := by exact_mod_cast (Finset.mem_range.mp hj)
  have hjdiv : (j:ℤ) / period l = 0 := Int.ediv_eq_zero_of_lt (by positivity) hj'
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  push_cast
  rw [show n - (↑j + (↑i:ℤ)*period l) = (n-j)+(-(i:ℤ))*period l by ring]
  simp only [eval_add_mul, Int.add_mul_ediv_right _ _ hne, hjdiv, zero_add, sub_eq_add_neg]

/-- Generic far slab bound. On the partial top slot `f,g` one needs an interval bound,
 not a bound at a full period or pointwise after dividing by its density. -/
lemma sum_slab_le (l : List Slot) (t : ℕ) (n : ℤ) (U : Slot → ℝ) (B : ℝ)
    (f g : ℤ → ℝ) (fnn : ∀ i, 0 ≤ f i) (gnn : ∀ i, 0 ≤ g i)
    (hu : ∀ s ∈ l, ∀ t, s.row t ≤ U s)
    (hpart : ∀ q : ℤ, ∑ i ∈ range t, f i * g (q-i) ≤ B)
    (S : Finset ℕ) (hs : S ⊆ range (t * period l)) (actual : ℕ → ℝ)
    (hactual : ∀ a ∈ S, actual a ≤ (eval l false a * eval l true (n-a)) *
      (f ((a:ℤ)/period l) * g ((n-a)/period l))) :
    ∑ a ∈ S, actual a ≤ (l.map U).prod * B := by
  have hB : 0 ≤ B := (Finset.sum_nonneg fun i _ => mul_nonneg (fnn _) (gnn _)).trans (hpart 0)
  calc
    _ ≤ _ := Finset.sum_le_sum hactual
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hs fun a _ _ =>
      mul_nonneg (mul_nonneg (eval_nonneg ..) (eval_nonneg ..)) (mul_nonneg (fnn _) (gnn _))
    _ = _ := row_slab ..
    _ ≤ ∑ j ∈ range (period l), eval l false j * eval l true (n-j) * B :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hpart _)
        (mul_nonneg (eval_nonneg ..) (eval_nonneg ..))
    _ = row l n * B := by rw [row, Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (row_le_prod l U hu n) hB

end Erdos66.FarDigits
