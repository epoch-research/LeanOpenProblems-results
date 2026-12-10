import Submission.Proof.W18.Charge18

/-!
# Two-marker decomposition of the ordinary passed tree

Indices are ordered paths, not unordered pairs of primes in a path. A marked
subtree consists precisely of the paths `p :: q :: tail` with `p ∈ P`, `q ∈ Q`.
The path sign at such a prefix is positive. The hit mask is an arbitrary set of
primes at a *single* site; no stochastic independence of hits is assumed.
-/
noncomputable section
open Finset Pass31
namespace PairTree1

/-- Strict prime endpoint (in particular `p < ⌈sqrt X⌉₊` iff `↑p < sqrt X`). -/
def below (w : ℕ) : Finset ℕ := (range w).filter Nat.Prime
@[simp] theorem mem_below {w p : ℕ} : p ∈ below w ↔ p < w ∧ p.Prime := by simp [below]

def hit (H : ℕ → Prop) (p : ℕ) : ℝ := by classical exact if H p then 1 else 0

def hits (H : ℕ → Prop) (l : List ℕ) : ℝ := by
  classical exact if ∀ r ∈ l, H r then 1 else 0

def survive (H : ℕ → Prop) (w : ℕ) : ℝ := by
  classical exact if ∀ p ∈ below w, ¬ H p then 1 else 0

@[simp] theorem hits_nil (H : ℕ → Prop) : hits H [] = 1 := by simp [hits]
@[simp] theorem hits_cons (H : ℕ → Prop) (p : ℕ) (l : List ℕ) :
    hits H (p :: l) = hit H p * hits H l := by
  classical
  by_cases h : H p <;> simp [hits, hit, h]

theorem hit_nonneg (H : ℕ → Prop) (p : ℕ) : 0 ≤ hit H p := by
  classical unfold hit; split <;> norm_num

theorem survive_nonneg (H : ℕ → Prop) (w : ℕ) : 0 ≤ survive H w := by
  classical unfold survive; split <;> norm_num

/-- Signed Boolean evaluator of the old ordinary tree. -/
def eval (s : State) (H : ℕ → Prop) : ℝ :=
  ∑ l ∈ s.paths, (-1 : ℝ)^l.length * hits H l

/-- State after the two markers; retains a real (not floored) residual energy. -/
def old (s : State) (p q : ℕ) : State := (s.child p).child q

theorem old_eq (X : ℝ) (w p q : ℕ) :
    old ⟨X,w,false⟩ p q = ⟨X / ((p : ℝ)*q), q, false⟩ := by
  simp [old, State.child, div_div]

/-- The square test of a lower state is redundant under exactly `Budget18.Safe`. -/
theorem kids_eq_below {s : State} (hs : Budget18.Safe s) (hσ : s.σ = false) :
    s.kids = below s.w := by
  ext p
  rw [mem_kids, mem_below]
  exact ⟨fun h => ⟨h.1,h.2.1⟩,fun ⟨hw,hp⟩ =>
    ⟨hw,hp,by simpa [hσ,beta] using hs hσ p hw hp⟩⟩

/-- At every reached even state of a safe lower root, *all* singleton primes
below its integer endpoint are available (no extra safety input on suffixes). -/
theorem passed_lower_kids {s : State} (hs : Budget18.Safe s) {l : List ℕ} (hl : Passes s l)
    (hσ : (endState s l).σ = false) : (endState s l).kids = below (endState s l).w :=
  kids_eq_below (Budget18.safe_end hs l hl) hσ

theorem lower_kids_of_square {D : ℝ} {Z : ℕ} (hD : (Z : ℝ)^2 ≤ D) :
    (State.mk D Z false).kids = below Z := by
  apply kids_eq_below _ rfl
  exact fun _ p hp _ => (pow_le_pow_left₀ (Nat.cast_nonneg p) (Nat.cast_le.mpr hp.le) 2).trans hD

theorem eval_step (s : State) (H : ℕ → Prop) :
    eval s H = 1 - ∑ p ∈ s.kids, hit H p * eval (s.child p) H := by
  rw [eval, sum_paths]
  simp only [List.length_nil, pow_zero, hits_nil, one_mul, List.length_cons, pow_succ,
    mul_neg_one, hits_cons, neg_mul, sum_neg_distrib, sub_eq_add_neg, eval, mul_sum]
  simp only [mul_left_comm (hit H _)]

private theorem two_step_alg (A : Finset ℕ) (B : ℕ → Finset ℕ) (a : ℕ → ℝ)
    (f : ℕ → ℕ → ℝ) :
    1 - ∑ p ∈ A, a p * (1 - ∑ q ∈ B p, a q * f p q) =
    1 - ∑ p ∈ A, a p + ∑ p ∈ A, ∑ q ∈ B p, a p * a q * f p q := by
  simp only [mul_sub, mul_one, mul_sum, sum_sub_distrib, mul_assoc]
  ring

/-- The exact old signed expansion at two hits; the passed-pair sign is `+`. -/
theorem eval_two (s : State) (H : ℕ → Prop) : eval s H =
    1 - ∑ p ∈ s.kids, hit H p + ∑ p ∈ s.kids, ∑ q ∈ (s.child p).kids,
      hit H p * hit H q * eval (old s p q) H := by
  rw [eval_step s]
  simp_rw [eval_step (s.child _) H]
  exact two_step_alg ..

/-- Boolean first-hit identity. -/
theorem survive_step (H : ℕ → Prop) (w : ℕ) :
    survive H w = 1 - ∑ p ∈ below w, hit H p * survive H p := by
  classical
  have step (k : ℕ) : survive H (k+1) = survive H k -
      (if k.Prime then hit H k * survive H k else 0) := by
    have iff' : (∀ p ∈ below (k+1), ¬ H p) ↔
        (∀ p ∈ below k, ¬ H p) ∧ (k.Prime → ¬ H k) := by
      simp only [mem_below, and_imp, Nat.forall_lt_succ_right]
    unfold survive
    simp only [iff']
    by_cases hk : k.Prime <;> by_cases hh : H k <;> simp [hit, hk, hh]
  induction w with
  | zero => simp [survive, below]
  | succ w ih =>
    rw [step]
    nth_rw 1 [ih]
    simp only [below, sum_filter, sum_range_succ]
    ring

/-- Exact Boolean expansion on *all* pairs, prior to dropping any stopped pair. -/
theorem survive_two (H : ℕ → Prop) (w : ℕ) : survive H w =
    1 - ∑ p ∈ below w, hit H p + ∑ p ∈ below w, ∑ q ∈ below p,
      hit H p * hit H q * survive H q := by
  conv_lhs => rw [survive_step]
  conv_lhs => enter [2, 2, p, 2]; rw [survive_step]
  exact two_step_alg ..

/-- Only nonnegative true-survival terms are lost at failed pairs. -/
theorem passed_two_le {s : State} (hs : Budget18.Safe s) (hσ : s.σ = false) (H : ℕ → Prop) :
    1 - ∑ p ∈ s.kids, hit H p + ∑ p ∈ s.kids, ∑ q ∈ (s.child p).kids,
      hit H p * hit H q * survive H q ≤ survive H s.w := by
  rw [survive_two H s.w, kids_eq_below hs hσ]
  apply add_le_add_right
  apply sum_le_sum
  intro p _
  apply sum_le_sum_of_subset_of_nonneg
  · intro q hq
    rcases mem_kids.mp hq with ⟨hw,hq,_⟩
    exact mem_below.mpr ⟨hw,hq⟩
  · intro q _ _
    exact mul_nonneg (mul_nonneg (hit_nonneg ..) (hit_nonneg ..)) (survive_nonneg ..)

end PairTree1
