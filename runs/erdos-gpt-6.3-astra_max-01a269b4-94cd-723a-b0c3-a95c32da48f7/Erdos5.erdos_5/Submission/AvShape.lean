import Submission.AvMarks
import Submission.AvLevels
import Submission.AvTime

/-!
# A multidimensional weight with disjoint local marks

At each prime, one can either omit it or assign it to one of `k` sites. The
thresholds on the prime sizes are subsequently averaged independently over the
sites. The cutoff on the *product* of the assigned primes is separate.
-/

open Finset Real
noncomputable section
namespace Erdos5.Av

abbrev Label (k : ℕ) := Option (Fin k)
abbrev Pick (k : ℕ) := ℕ → Label k
abbrev Levels (k l : ℕ) := Fin k → Fin l
abbrev Chart (k : ℕ) := ℕ → Fin k → ℕ → ℝ

variable {k l : ℕ}

def extend (P : Finset ℕ) (a : P → Label k) : Pick k :=
  fun p => if h : p ∈ P then a ⟨p,h⟩ else none

open Classical in
def box (P : Finset ℕ) (k : ℕ) : Finset (Pick k) := univ.image (extend P)

theorem box_sum (P : Finset ℕ) (f : ℕ → Label k → ℝ) :
    ∑ a ∈ box P k, ∏ p ∈ P, f p (a p) = ∏ p ∈ P, ∑ i, f p i := by
  classical
  have h : Function.Injective (extend (k := k) P) := by
    intro a b he
    funext p
    simpa only [extend, dif_pos p.property] using congrFun he p.val
  rw [box, sum_image h.injOn, ← prod_attach P (fun p => ∑ i, f p i)]
  change _ = ∏ p : P, ∑ i, f p i
  rw [Fintype.prod_sum (fun p : P => f p.val)]
  refine sum_congr rfl fun a _ => ?_
  rw [← prod_attach P (fun p => f p (extend P a p))]
  exact prod_congr rfl fun p _ => by simp [extend]

theorem box_pair (P : Finset ℕ) (f : ℕ → Label k → Label k → ℝ) :
    ∑ a ∈ box P k, ∑ b ∈ box P k, ∏ p ∈ P, f p (a p) (b p) =
      ∏ p ∈ P, ∑ i, ∑ j, f p i j := by
  simp_rw [show ∀ a : Pick k, (∑ b ∈ box P k, ∏ p ∈ P, f p (a p) (b p)) =
    ∏ p ∈ P, ∑ j, f p (a p) j from fun a => box_sum P fun p => f p (a p)]
  exact box_sum P fun p i => ∑ j, f p i j

def used (P : Finset ℕ) (a : Pick k) := P.filter fun p => a p ≠ none

def cut (P : Finset ℕ) (k R : ℕ) := (box P k).filter fun a => md (used P a) ≤ R

def both (P : Finset ℕ) (a b : Pick k) := used P a ∪ used P b

theorem mem_both {P : Finset ℕ} {a b : Pick k} {p : ℕ} :
    p ∈ both P a b ↔ p ∈ P ∧ ¬(a p = none ∧ b p = none) := by
  simp [both, used]; tauto

theorem sub_both (P : Finset ℕ) (a b : Pick k) : both P a b ⊆ P :=
  fun _ h => (mem_both.mp h).1

theorem md_both {P : Finset ℕ} (hp : Primes P) {R : ℕ} {a b : Pick k}
    (ha : a ∈ cut P k R) (hb : b ∈ cut P k R) : md (both P a b) ≤ R^2 := by
  have hi : Primes (used P a ∩ used P b) := fun p h => hp p (mem_filter.mp (mem_inter.mp h).1).1
  refine (Nat.le_mul_of_pos_right _ hi.pos).trans ?_
  rw [both, md, md, prod_union_inter, sq]
  exact Nat.mul_le_mul (mem_filter.mp ha).2 (mem_filter.mp hb).2

def price (r : Levels k l) := ∏ i, coin (r i)

def inc (z : ℕ) (r : Levels k l) (i : Fin k) (p : ℕ) : ℝ :=
  if p ≤ z^(2^(r i).val) then 1 else 0

def active (z : ℕ) (r s : Levels k l) (p : ℕ) : ℝ :=
  ∑ i, inc z r i p * inc z s i p

def gain (z : ℕ) (r s : Levels k l) (j : Fin k) (p : ℕ) : ℝ :=
  inc z r j p + inc z s j p + ∑ i ∈ univ.erase j, inc z r i p * inc z s i p

def common (w z : ℕ) (r s : Levels k l) (i : Fin k) : ℝ :=
  load w z (min (r i).val (s i).val)

def extra (w z : ℕ) (r s : Levels k l) (j : Fin k) : ℝ :=
  load w z (r j).val * load w z (s j).val * ∏ i ∈ univ.erase j, common w z r s i

def work (r s : Levels k l) (j : Fin k) : ℝ :=
  (2:ℝ)^(r j).val + (2:ℝ)^(s j).val + ∑ i ∈ univ.erase j, (2:ℝ)^(min (r i).val (s i).val)

def atMark (x : Chart k) (z : ℕ) (r : Levels k l) (p : ℕ) (a : Label k) (n : ℕ) : ℝ :=
  match a with
  | none => 1
  | some i => inc z r i p * x p i n

def place (x : Chart k) (z : ℕ) (r : Levels k l) (p : ℕ) (a : Label k) (n t : ℕ) : ℝ :=
  if p ∣ t then (if a = none then 1 else 0) else atMark x z r p a (ratio p t n)

def scale (x : Chart k) (P : Finset ℕ) (z R : ℕ) (r : Levels k l) (n t : ℕ) : ℝ :=
  ∑ a ∈ cut P k R, ∏ p ∈ P, place x z r p (a p) n t

def total (x : Chart k) (P : Finset ℕ) (z R l n t : ℕ) : ℝ :=
  ∑ r : Levels k l, price r * scale x P z R r n t

def rho (x : Chart k) (z : ℕ) (r s : Levels k l) (p : ℕ) (a b : Label k) : ℝ :=
  (∑ n ∈ range p, atMark x z r p a n * atMark x z s p b n) / p

def back (p h u : ℕ) := u + (p - h % p)

def Y (x : Chart k) (z : ℕ) (W : ℕ → ℕ) (r s : Levels k l) (j : Fin k) (p : ℕ) (a b : Label k) (u : ℕ) : ℝ :=
  if p ∣ u then 0 else atMark x z r p a (back p (W j.val) u) * atMark x z s p b (back p (W j.val) u)

def condM (x : Chart k) (z : ℕ) (W : ℕ → ℕ) (r s : Levels k l) (j : Fin k) (p : ℕ) (a b : Label k) : ℝ :=
  (∑ u ∈ range p, Y x z W r s j p a b u) / ((p:ℝ)-1)

def difM (x : Chart k) (z : ℕ) (W : ℕ → ℕ) (r s : Levels k l) (j : Fin k) (p : ℕ) (a b : Label k) (u : ℕ) : ℝ :=
  if p ∣ u then 0 else Y x z W r s j p a b u - condM x z W r s j p a b

def lowM (z : ℕ) (r s : Levels k l) (j : Fin k) (p : ℕ) (a b : Label k) : ℝ :=
  match a,b with
  | none,none => 1
  | some i,none => if i = j then inc z r j p / p else 0
  | none,some i => if i = j then inc z s j p / p else 0
  | some i,some d => if i = d ∧ i ≠ j then inc z r i p * inc z s i p / p else 0

end Erdos5.Av
