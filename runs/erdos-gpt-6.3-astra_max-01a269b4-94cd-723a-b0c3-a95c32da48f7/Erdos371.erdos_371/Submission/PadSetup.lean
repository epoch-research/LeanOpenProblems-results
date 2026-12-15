import Submission.Averages
import Submission.LadderSetup

/-!
# A random auxiliary divisor

Let `Q` be an auxiliary prime set. An auxiliary divisor `r` is the product
`period S` of a subset `S` of `Q`. Include each prime q independently with
probability A/(q+A); this gives the law `prior`. Having drawn S, choose x
uniformly among multiples of r modulo `period Q`. The density of x relative
to uniform is `den`, and `post` is the conditional law of S given x. The two
estimates needed later are on the size and the residue of r, **conditionally**
on x, not merely under its original law.
-/
noncomputable section
namespace ET.Pad
open Finset Real

def A := exp 1000
lemma A_large : 1000 ≤ A := by unfold A; linarith [add_one_le_exp 1000]
lemma A_pos : 0 < A := exp_pos _

def Safe (Q : Finset ℕ) := ∀ q ∈ Q, Nat.Prime q ∧ 10 * A < q

lemma Safe.prime {Q : Finset ℕ} (h : Safe Q) : ∀ q ∈ Q, Nat.Prime q := fun q hq ↦ (h q hq).1

lemma Safe.sub {Q T : Finset ℕ} (h : Safe Q) (hs : T ⊆ Q) : Safe T :=
  fun q hq ↦ h q (hs hq)

lemma Safe.pos {Q : Finset ℕ} (h : Safe Q) : 0 < period Q := period_pos h.prime

/-- Independent probability of exactly the selected set S inside Q. -/
def coins (Q : Finset ℕ) (w : ℕ → ℝ) (S : Finset ℕ) :=
  ∏ q ∈ Q, if q ∈ S then w q else 1 - w q

def prob (q : ℕ) := A / (q + A)

def prior (Q : Finset ℕ) := coins Q prob

def factor (q x : ℕ) : ℝ := q / (q + A) * (if q ∣ x then 1 + A else 1)

def den (Q : Finset ℕ) (x : ℕ) := ∏ q ∈ Q, factor q x

def bias (x q : ℕ) : ℝ := if q ∣ x then A / (1 + A) else 0

def post (Q : Finset ℕ) (x : ℕ) := coins Q (bias x)

def size (S : Finset ℕ) := log (period S)

/-- Mean in the joint law of x and S. -/
def mean (Q : Finset ℕ) (F : ℕ → Finset ℕ → ℝ) : ℝ :=
  avg (period Q) fun x ↦ den Q x * ∑ S ∈ Q.powerset, post Q x S * F x S

/-- Mean over two conditionally independent copies of S, testing the
logarithm of the ratio of their products. -/
def pair (Q : Finset ℕ) (F : ℝ → ℝ) : ℝ :=
  mean Q fun x S ↦ ∑ T ∈ Q.powerset, post Q x T * F (size S - size T)

/-- Each of the two nonzero signs in the log-ratio walk has probability b. -/
def b (q : ℕ) : ℝ := A / ((1+A)*(q+A))

def close (x : ℝ) : ℝ := if |x| ≤ 1 then 1 else 0

def crowd (Q : Finset ℕ) (x : ℕ) (S : Finset ℕ) :=
  ∑ T ∈ Q.powerset, post Q x T * close (size S - size T)

def small (v : ℝ) := primes (10*A) (exp v)

def large (v : ℝ) := primes (exp (v^4)) (exp (v^12))

def pool (v : ℝ) := small v ∪ large v

/-- A condition on the small part of S which keeps any single small part
from having too much conditional probability. -/
def light (v : ℝ) (x : ℕ) (S : Finset ℕ) : Prop :=
  size S < v^2 ∧ post (small v) x S ≤ 1 / v^50

open scoped Classical in
def heavy (v : ℝ) (x : ℕ) (S : Finset ℕ) : ℝ :=
  if light v x (S ∩ small v) then 0 else 1

open scoped Classical in
/-- Which edges to retain. This depends on the **auxiliary** prime residues only. -/
def keep (v K : ℝ) (x : ℕ) (S : Finset ℕ) : ℝ :=
  if size S ≤ K*v^12 ∧ crowd (pool v) x S ≤ K / v^12 ∧ light v x (S ∩ small v)
  then 1 else 0

def slot (p : ℕ) (S : Finset ℕ) := Nat.log 2 (p * period S)

/-- Parameters for applying the walk bound. `u` is a cutoff valued in [0,1].
`L` is the walk length, `J` the number of slots. -/
structure Trim (P Q : Finset ℕ) (u : ℕ → Finset ℕ → ℝ) (J L : ℕ) (B δ : ℝ) : Prop where
  safe : Safe Q
  cop : Nat.Coprime (period Q) (period P)
  range : ∀ x S, 0 ≤ u x S ∧ u x S ≤ 1
  per : Function.Periodic u (period Q)
  loss : mean Q (fun x S ↦ 1 - u x S) ≤ δ
  slots : ∀ p ∈ P, ∀ x, ∀ S ∈ Q.powerset, u x S ≠ 0 → slot p S < J
  thin : ∀ p ∈ P, ∀ x j, (∑ S ∈ Q.powerset with slot p S = j, post Q x S * u x S) ≤ B
  sparse : ∀ s ∈ P, ∀ x a, (L:ℝ) *
    (∑ S ∈ Q.powerset with period S % s = a, post Q x S * u x S) ≤ B

end ET.Pad
