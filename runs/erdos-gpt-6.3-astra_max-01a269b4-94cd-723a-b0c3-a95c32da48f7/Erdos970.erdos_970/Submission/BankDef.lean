import Submission.TDef
import Submission.Col

/-!
# Comparing the interval to the parity model

At even vertices take the difference (actual minus reference); at odd
vertices reverse the sign. The unnormalised differences propagate by plain
summation up the tree. The charge for omitted children is paid one generation
earlier, where it admits an extra prime-counting factor.
-/

set_option autoImplicit false
noncomputable section
namespace E970.Tree
open Real Finset Filter

abbrev Rough (d z : ℕ) : Prop := ∀ p ∈ Nat.primesBelow z, ¬ p ∣ d

lemma rough_one (z : ℕ) : Rough 1 z := fun _ hp ↦ (Nat.mem_primesBelow.mp hp).2.not_dvd_one

lemma Rough.mul {d z p : ℕ} (h : Rough d z) (hp : p < z) (hp' : p.Prime) :
    Rough (d*p) p := by
  intro q hq
  obtain ⟨hqp, hq'⟩ := Nat.mem_primesBelow.mp hq
  rw [hq'.dvd_mul]
  exact not_or.mpr ⟨h q (Nat.mem_primesBelow.mpr ⟨hqp.trans hp,hq'⟩),
    fun h ↦ hqp.ne ((Nat.prime_dvd_prime_iff_eq hq' hp').mp h)⟩

/-- A vertex of the restricted (live) tree, for initial length `X`. -/
structure Node (X : ℝ) (b : Bool) (d z : ℕ) : Prop where
  pos : 0 < d
  rough : Rough d z
  live : Live b (log (X/d)) z

lemma log_child {X : ℝ} {d p : ℕ} (hx : 0 < X) (hd : 0 < d) (hp : 0 < p) :
    log (X / ((d*p:ℕ):ℝ)) = log (X/d) - log p := by
  rw [Nat.cast_mul, ← div_div, log_div (by positivity) (by positivity)]

namespace Node
variable {X : ℝ} {b : Bool} {d z p : ℕ}

lemma child (h : Node X b d z) (hx : 0 < X) (hp : p ∈ kids b (log (X/d)) z) :
    Node X (!b) (d*p) p := by
  obtain ⟨hpz,hp',_⟩ := mem_kids.mp hp
  refine ⟨Nat.mul_pos h.pos hp'.pos, h.rough.mul hpz hp', ?_⟩
  rw [log_child hx h.pos hp'.pos]
  exact h.live.child hp

lemma half (h : Node X b d z) (hx : 0 < X) (hp : p ∈ kids b (log (X/d)) z) :
    log (X/d) / 2 ≤ log (X / ((d*p:ℕ):ℝ)) := by
  rw [log_child hx h.pos (mem_kids.mp hp).2.1.pos]
  exact h.live.child_half hp
end Node

abbrev Fund := Bool → ℕ → ℕ → ℝ

def signed (X : ℝ) (a : ℤ) : Fund := fun b d z ↦
  if b then col X a d z - ref (X/d) b z else ref (X/d) b z - col X a d z

def fine (b : Bool) (t : ℝ) (z : ℕ) :=
  2 * (((Nat.primesBelow z \ kids b t z).card):ℝ)

@[simp] lemma fine_true (t : ℝ) (z : ℕ) : fine true t z = 0 := by simp [fine,kids]

lemma fine_nonneg (b : Bool) (t : ℝ) (z : ℕ) : 0 ≤ fine b t z := by unfold fine; positivity

def balance (X : ℝ) (a : ℤ) : Fund := fun b d z ↦ signed X a b d z + fine b (log (X/d)) z

/-- Cost of the omitted even grandchildren of an even vertex. -/
def Drop : Prop := ∀ k : ℕ, ∃ C : ℝ, 10 ≤ C ∧ ∀ t z, Live true t z → C ≤ t →
  ∑ p ∈ kids true t z, fine false (t-log p) p ≤ C * exp t * powW k true t z

/-- Cost of interval endpoints and parity error at a node. -/
def Remainder : Prop := ∀ k : ℕ, ∃ C : ℝ, 10 ≤ C ∧ ∀ (b : Bool) (y : ℝ) (z : ℕ),
  0 < y → Live b (log y) z → C ≤ log y →
  2 + |∑ n ∈ seg y, (ArithmeticFunction.liouville n : ℝ)| ≤ C * y * powW k b (log y) z

/-- Approximate superharmonicity of the signed count plus omission charge. -/
def Recurrence : Prop := ∀ k : ℕ, ∃ C : ℝ, 10 ≤ C ∧
  ∀ (X : ℝ) (a : ℤ) (b : Bool) (d z : ℕ), 0 < X → Node X b d z → C ≤ log (X/d) →
    ∑ p ∈ kids b (log (X/d)) z, balance X a (!b) (d*p) p ≤
      balance X a b d z + C * (X/d) * powW k b (log (X/d)) z

/-- The corrected signed count. Its root cost is of the same order as the
logarithmic gain needed in the application. -/
structure Bank (X : ℝ) (a : ℤ) (K : ℝ) (G : Fund) : Prop where
  nonneg : ∀ b d z, 0 ≤ G b d z
  odd : ∀ d z, Node X false d z → K ≤ log (X/d) → ref (X/d) false z - col X a d z ≤ G false d z
  step : ∀ b d z, Node X b d z → 2*K ≤ log (X/d) →
    ∑ p ∈ kids b (log (X/d)) z, G (!b) (d*p) p ≤ G b d z
  root : ∀ z, Live true (log X) z → K ≤ log X →
    G true 1 z ≤ col X a 1 z + K * X * log (log X) / (log X)^2

def BankBound : Prop := ∃ K : ℝ, 10 ≤ K ∧ ∀ X : ℝ, 0 < X →
  ∀ a : ℤ, ∃ G : Fund, Bank X a K G

end E970.Tree
