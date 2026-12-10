import Submission.Proof.Work1.PairTree

/-! Finite partition by the first **two** entries. Any additive summand may be
used, so the independent main and the actual Boolean monomials use the same
untouched indices. -/
noncomputable section
open scoped Classical
open Finset Pass31
namespace PairTree1

/-- Mark only by the ordered *initial* pair. Empty and singleton paths are untouched. -/
def marked (P Q : Finset ℕ) : List ℕ → Prop
  | p :: q :: _ => p ∈ P ∧ q ∈ Q
  | _ => False

def untouched (s : State) (P Q : Finset ℕ) : Finset (List ℕ) := by
  classical exact s.paths.filter fun l => ¬ marked P Q l

theorem untouched_subset (s : State) (P Q : Finset ℕ) : untouched s P Q ⊆ s.paths := filter_subset ..

theorem prod_injOn_untouched (s : State) (P Q : Finset ℕ) :
    Set.InjOn List.prod (untouched s P Q : Set (List ℕ)) :=
  (prod_injOn_paths s).mono (untouched_subset s P Q)

/-- Apart from membership of the two markers in the passed tree, no range
or phase assumption is needed. Empty marker bands are allowed. -/
def PassedPairs (s : State) (P Q : Finset ℕ) : Prop :=
  ∀ p ∈ P, ∀ q ∈ Q, [p,q] ∈ s.paths

theorem PassedPairs.mk' {s : State} {P Q : Finset ℕ} (hP : P ⊆ s.kids)
    (hQ : ∀ p ∈ P, Q ⊆ (s.child p).kids) : PassedPairs s P Q :=
  fun p hp _ hq => mem_paths.mpr ⟨hP hp, hQ p hp hq, trivial⟩

theorem PassedPairs.edges {s : State} {P Q : Finset ℕ} (h : PassedPairs s P Q)
    {p q : ℕ} (hp : p ∈ P) (hq : q ∈ Q) : p ∈ s.kids ∧ q ∈ (s.child p).kids :=
  ⟨(cons_mem_paths.mp (h p hp q hq)).1,(cons_mem_paths.mp (cons_mem_paths.mp (h p hp q hq)).2).1⟩

private theorem sum_marked {M : Type*} [AddCommMonoid M] {s : State} {P Q : Finset ℕ}
    (h : PassedPairs s P Q) (f : List ℕ → M) :
    (∑ l ∈ s.paths, if marked P Q l then f l else 0) =
    ∑ p ∈ P, ∑ q ∈ Q, ∑ l ∈ (old s p q).paths, f (p :: q :: l) := by
  classical
  by_cases hne : Q.Nonempty
  · obtain ⟨q₀, hq₀⟩ := hne
    have hP : P ⊆ s.kids := fun _ hp => (h.edges hp hq₀).1
    rw [sum_paths]
    simp only [if_neg (show ¬ marked P Q [] from id), zero_add]
    conv_rhs => rw [← inter_eq_right.mpr hP, ← sum_ite_mem]
    apply sum_congr rfl
    intro p _
    rw [sum_paths]
    simp only [if_neg (show ¬ marked P Q [p] from id), zero_add]
    simp only [marked]
    by_cases hp : p ∈ P
    · have hQ : Q ⊆ (s.child p).kids := fun _ hq => (h.edges hp hq).2
      simp only [hp, true_and, if_true, sum_ite_irrel, sum_const_zero, sum_ite_mem, inter_eq_right.mpr hQ, old]
    · simp [hp]
  · have : Q = ∅ := not_nonempty_iff_eq_empty.mp hne
    subst Q
    simp only [sum_empty, sum_const_zero]
    apply sum_eq_zero
    intro l _
    cases l with
    | nil => simp [marked]
    | cons p l => cases l <;> simp [marked]

/-- Exact disjoint path partition, valid even without inhabitedness of either band. -/
theorem split_paths {M : Type*} [AddCommMonoid M] {s : State} {P Q : Finset ℕ}
    (h : PassedPairs s P Q) (f : List ℕ → M) :
    (∑ l ∈ s.paths, f l) = (∑ l ∈ untouched s P Q, f l) +
      ∑ p ∈ P, ∑ q ∈ Q, ∑ l ∈ (old s p q).paths, f (p :: q :: l) := by
  classical
  rw [← sum_marked h, untouched, ← sum_filter, add_comm]
  exact (sum_filter_add_sum_filter_not ..).symm

@[simp] theorem sign_pair (p q : ℕ) (l : List ℕ) :
    (-1 : ℝ)^(p :: q :: l).length = (-1 : ℝ)^l.length := by simp [pow_succ]

theorem split_eval {s : State} {P Q : Finset ℕ} (h : PassedPairs s P Q) (H : ℕ → Prop) :
    eval s H = (∑ l ∈ untouched s P Q, (-1 : ℝ)^l.length * hits H l) +
      ∑ p ∈ P, ∑ q ∈ Q, hit H p * hit H q * eval (old s p q) H := by
  rw [eval, split_paths h]
  simp only [sign_pair, hits_cons, eval, mul_sum, mul_assoc]
  congr 1
  apply sum_congr rfl; intro p _
  apply sum_congr rfl; intro q _
  apply sum_congr rfl; intro l _
  ring

/-- All-main identity: each removed old subtree contributes *positively*
`m⁻(X/(pq),q)/(pq)` at a lower root, with `m = Budget18.main`. -/
theorem split_main {s : State} {P Q : Finset ℕ} (h : PassedPairs s P Q) :
    Budget18.main s = (∑ l ∈ untouched s P Q, (-1 : ℝ)^l.length / l.prod) +
      ∑ p ∈ P, ∑ q ∈ Q, (1 / ((p : ℝ)*q)) * Budget18.main (old s p q) := by
  rw [Budget18.main, split_paths h]
  simp only [sign_pair, List.prod_cons, Nat.cast_mul, Budget18.main, mul_sum]
  congr 1
  apply sum_congr rfl; intro p _
  apply sum_congr rfl; intro q _
  apply sum_congr rfl; intro l _
  ring

end PairTree1
