import FormalConjecturesForMathlib.Combinatorics.Additive.Convolution

import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

/-! # Carry transfer for finite sums of mixed-radix Cartesian-product digit sets -/

namespace Erdos66.Carry
open Finset
noncomputable section

/-- Positional concatenation, with the low digits in `L` and high parts in `H`. -/
def join (r : ℕ) (L H : Finset ℕ) : Finset ℕ :=
  (L ×ˢ H).image fun p => p.1 + r * p.2

theorem mem_join {r x : ℕ} {L H : Finset ℕ} (hr : 0 < r) (hL : ∀ l∈L, l<r) :
    x ∈ join r L H ↔ x%r ∈ L ∧ x/r ∈ H := by
  constructor
  · intro hx
    obtain ⟨⟨l,h⟩,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨hl,hh⟩ := mem_product.mp hp
    dsimp at *
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hL _ hl), Nat.add_mul_div_left _ _ hr,
      Nat.div_eq_of_lt (hL _ hl)] using And.intro hl hh
  · rintro ⟨hl,hh⟩
    exact mem_image.mpr ⟨(x%r,x/r), mem_product.mpr ⟨hl,hh⟩, Nat.mod_add_div _ _⟩

theorem sum_join {R : Type*} [AddCommMonoid R] (f : ℕ → R) {r : ℕ} (L H : Finset ℕ)
    (hr : 0 < r) (hL : ∀ l∈L, l<r) :
    ∑ x ∈ join r L H, f x = ∑ l ∈ L, ∑ h ∈ H, f (l+r*h) := by
  rw [join, sum_image, sum_product]
  rintro ⟨l,h⟩ hl ⟨l',h'⟩ hl' e
  obtain ⟨hl,_⟩ := mem_product.mp hl
  obtain ⟨hl',_⟩ := mem_product.mp hl'
  dsimp at *
  have e' := congrArg (·%r) e
  simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hL _ hl), Nat.mod_eq_of_lt (hL _ hl')] at e'
  obtain rfl := e'
  simpa [hr.ne'] using e

/-- Transfer matrix: `x + y + incoming = target + radix * outgoing`. -/
def kernel (r : ℕ) (A B : Finset ℕ) (n : ℕ) : Matrix (Fin 2) (Fin 2) ℕ :=
  fun c e => ∑ a ∈ A, ∑ b ∈ B, if a+b+(c:ℕ)=n+r*(e:ℕ) then 1 else 0

@[simp] theorem kernel_eq_card (r : ℕ) (A B : Finset ℕ) (n : ℕ) (c e : Fin 2) :
    kernel r A B n c e = ((A ×ˢ B).filter (fun p => p.1+p.2+(c:ℕ)=n+r*(e:ℕ))).card := by
  rw [Finset.card_filter, sum_product]
  rfl

private theorem ind_join {r l l' n : ℕ} (hl : l<r) (hl' : l'<r) (hn : n<r)
    (b b' T : ℕ) (c : Fin 2) :
    (if l+l'+(c:ℕ)+r*(b+b')=n+r*T then 1 else 0 : ℕ) =
     (if l+l'+(c:ℕ)=n ∧ b+b'=T then 1 else 0) +
     (if l+l'+(c:ℕ)=n+r ∧ b+b'+1=T then 1 else 0) := by
  have hr : 0 < r := by omega
  have hc := c.isLt
  let P := (l+l'+(c:ℕ)=n ∧ b+b'=T)
  let Q := (l+l'+(c:ℕ)=n+r ∧ b+b'+1=T)
  let E := l+l'+(c:ℕ)+r*(b+b')=n+r*T
  change (if E then 1 else 0 : ℕ) = (if P then 1 else 0) + (if Q then 1 else 0)
  have hor : E ↔ P ∨ Q := by
    constructor
    · intro h
      change l+l'+(c:ℕ)+r*(b+b')=n+r*T at h
      have hmod := congrArg (·%r) h
      change (l+l'+(c:ℕ)+r*(b+b'))%r=(n+r*T)%r at hmod
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hn] at hmod
      by_cases hsmall : l+l'+(c:ℕ)<r
      · rw [Nat.mod_eq_of_lt hsmall] at hmod
        left; refine ⟨hmod, Nat.eq_of_mul_eq_mul_left hr ?_⟩; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
        right; refine ⟨by omega, Nat.eq_of_mul_eq_mul_left hr ?_⟩
        rw [Nat.mul_succ]; omega
    · rintro (⟨h0,h1⟩|⟨h0,h1⟩) <;> dsimp [E]
      · rw [h0,h1]
      · rw [h0,←h1,Nat.mul_succ]; omega
  by_cases h0 : P
  · have h1 : ¬Q := by dsimp [P] at h0; dsimp [Q]; omega
    simp [hor,h0,h1]
  · simp [hor,h0]

/-- A Cartesian product of two consecutive digit blocks composes their carry kernels. -/
theorem kernel_join {r : ℕ} (s : ℕ) (A B C D : Finset ℕ) {n : ℕ} (m : ℕ)
    (hA : ∀ a∈A, a<r) (hB : ∀ b∈B, b<r) (hn : n<r) :
    kernel (r*s) (join r A C) (join r B D) (n+r*m) =
      kernel r A B n * kernel s C D m := by
  classical
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, kernel]
  rw [sum_join _ A C (by omega) hA]
  simp only [sum_join _ B D (show 0<r by omega) hB]
  simp only [sum_mul, mul_sum, ← sum_add_distrib]
  rw [sum_comm (s := A) (t := C)]
  apply sum_congr rfl; intro x hx
  rw [sum_comm (s := D) (t := A)]
  apply sum_congr rfl; intro a ha
  rw [sum_comm (s := B) (t := D)]
  apply sum_congr rfl; intro y hy
  apply sum_congr rfl; intro b hb
  simp only [Fin.val_zero, Fin.val_one, Nat.mul_zero, Nat.add_zero, Nat.mul_one, ite_mul, one_mul,
    zero_mul, ← ite_and]
  convert ind_join (hA _ ha) (hB _ hb) hn x y (m+s*(j:ℕ)) i using 1 ; ring_nf


/-- One digit block, including both sets of allowed summand digits and the target digit. -/
structure Cell where
  radix : ℕ
  left : Finset ℕ
  right : Finset ℕ
  target : ℕ
  left_lt : ∀ a ∈ left, a<radix
  right_lt : ∀ b ∈ right, b<radix
  target_lt : target<radix

namespace Cell

def width (cells : List Cell) : ℕ := (cells.map Cell.radix).prod

def targetSum (cells : List Cell) : ℕ := cells.foldr (fun d n => d.target + d.radix*n) 0

def leftSet (cells : List Cell) : Finset ℕ := cells.foldr (fun d A => join d.radix d.left A) {0}

def rightSet (cells : List Cell) : Finset ℕ := cells.foldr (fun d A => join d.radix d.right A) {0}

def mat (d : Cell) := kernel d.radix d.left d.right d.target

theorem targetSum_lt_width (cells : List Cell) : targetSum cells < width cells := by
  induction cells with
  | nil => decide
  | cons d ds ih =>
    simp only [targetSum, width, List.foldr_cons, List.map_cons, List.prod_cons] at *
    have := Nat.mul_le_mul_left d.radix ih
    rw [Nat.mul_succ] at this
    exact (Nat.add_lt_add_right d.target_lt _).trans_le (by omega)

private theorem mem_join_lt {r s x : ℕ} {A B : Finset ℕ} (hA : ∀ a ∈ A, a < r) (hB : ∀ b ∈ B, b < s)
    (hx : x ∈ join r A B) : x < r*s := by
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
  dsimp at *
  have hmul := Nat.mul_le_mul_left r (hB b hb)
  rw [Nat.mul_succ] at hmul
  exact (Nat.add_lt_add_right (hA a ha) _).trans_le (by omega)

theorem left_lt_width (cells : List Cell) : ∀ a ∈ leftSet cells, a < width cells := by
  induction cells with
  | nil => simp [leftSet,width]
  | cons d ds ih =>
    exact fun _ h => mem_join_lt d.left_lt ih h

theorem right_lt_width (cells : List Cell) : ∀ b ∈ rightSet cells, b < width cells := by
  induction cells with
  | nil => simp [rightSet,width]
  | cons d ds ih =>
    exact fun _ h => mem_join_lt d.right_lt ih h

/-- The complete ordinary carry transfer, least significant digit first. -/
theorem kernel_blocks (cells : List Cell) :
    kernel (width cells) (leftSet cells) (rightSet cells) (targetSum cells) = (cells.map mat).prod := by
  induction cells with
  | nil =>
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  | cons d ds ih =>
    change kernel (d.radix * width ds) (join d.radix d.left (leftSet ds))
      (join d.radix d.right (rightSet ds)) (d.target+d.radix*targetSum ds) = _
    rw [kernel_join _ _ _ _ _ _ d.left_lt d.right_lt d.target_lt, ih]
    rfl

/-- Join raw low-prefix and top-quotient fibers around a common central digit window.
There need not be any bound on the high parts. At entries `(c,0)` this counts exact
representations of the full target, including any incoming carry `c`. -/
theorem kernel_window (cells : List Cell) {r n : ℕ} (u : ℕ) (A B X Y : Finset ℕ)
    (hA : ∀ a∈A, a<r) (hB : ∀ b∈B, b<r) (hn : n<r) :
    kernel (r*width cells)
      (join r A (join (width cells) (leftSet cells) X))
      (join r B (join (width cells) (rightSet cells) Y))
      (n+r*(targetSum cells + width cells*u)) =
    kernel r A B n * ((cells.map mat).prod * kernel 1 X Y u) := by
  rw [kernel_join _ _ _ _ _ _ hA hB hn]
  congr 1
  conv_lhs => enter [1]; rw [← Nat.mul_one (width cells)]
  rw [kernel_join _ _ _ _ _ _ (left_lt_width _) (right_lt_width _) (targetSum_lt_width _), kernel_blocks]

end Cell

open AdditiveCombinatorics

theorem sumRep_eq_kernel {S : Set ℕ} (A : Finset ℕ) {n : ℕ}
    (hS : ∀ x ≤ n, x ∈ S ↔ x ∈ A) :
    sumRep S n = kernel 1 A A n 0 0 := by
  classical
  rw [sumRep_def,kernel_eq_card]
  congr 1
  ext ⟨x,y⟩
  simp only [Finset.mem_filter, Finset.mem_product, Fin.val_zero, Nat.add_zero, Nat.mul_zero,
    Finset.HasAntidiagonal.mem_antidiagonal]
  constructor
  · rintro ⟨h,hx,hy⟩; exact ⟨⟨(hS x (by omega)).mp hx,(hS y (by omega)).mp hy⟩,h⟩
  · rintro ⟨⟨hx,hy⟩,h⟩; exact ⟨h,(hS x (by omega)).mpr hx,(hS y (by omega)).mpr hy⟩

/-- Break the representation count into counts on disjoint raw contexts, which may
depend on the upper cutoff (and may include arbitrary points above the target). -/
theorem sumRep_split {I : Type*} {S : Set ℕ} (F : Finset I) (A : I → Finset ℕ) {n : ℕ}
    (disj : (↑F : Set I).PairwiseDisjoint A)
    (hS : ∀ x ≤ n, x ∈ S ↔ ∃ i ∈ F, x ∈ A i) :
    sumRep S n = ∑ i ∈ F, ∑ j ∈ F, kernel 1 (A i) (A j) n 0 0 := by
  classical
  rw [sumRep_eq_kernel (F.biUnion A) (fun x hx => by simpa using hS x hx)]
  simp only [kernel, sum_biUnion disj]
  refine sum_congr rfl (fun i hi => ?_)
  rw [sum_comm]

end
end Erdos66.Carry
