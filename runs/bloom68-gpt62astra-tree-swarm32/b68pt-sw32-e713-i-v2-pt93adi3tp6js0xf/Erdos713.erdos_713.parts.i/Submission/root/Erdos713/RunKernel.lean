import FormalConjecturesUtil

/-! Finite path integrals in which each step carries a local record. -/

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace E713.RunKernel

variable {V U I : Type*} [Fintype V] [DecidableEq V] [Fintype U]

abbrev K (V U : Type*) := V → V → U → ℝ
abbrev Mat (V : Type*) := Matrix V V ℝ
abbrev Run (k : ℕ) (V U : Type*) := Fin k → (V × U)

/-- The state before each step, with the final state as its last entry. -/
def states {k : ℕ} (a : V) (r : Run k V U) : Fin (k+1) → V :=
  Fin.cons a fun j => (r j).1

def weight {k : ℕ} (P : Fin k → K V U) (S : Mat V) (a b : V) (r : Run k V U) : ℝ :=
  (∏ j : Fin k, P j (states a r j.castSucc) (r j).1 (r j).2) * S (states a r (Fin.last k)) b

def mass (P : K V U) : Mat V := fun a b => ∑ w, P a b w

/-- Matrix product in chronological order. -/
def mprod {k : ℕ} (P : Fin k → Mat V) := (List.ofFn P).prod

@[simp] theorem weight_zero (P : Fin 0 → K V U) (S : Mat V) (a b : V) (r : Run 0 V U) :
    weight P S a b r = S a b := by simp [weight, states]

@[simp] theorem states_cons_castSucc {k : ℕ} (a : V) (z : V × U) (r : Run k V U) (i : Fin k) :
    states a (Fin.cons z r) i.succ.castSucc = states z.1 r i.castSucc := by
  rw [Fin.castSucc_succ]
  simp [states]
  generalize i.castSucc = j
  cases j using Fin.cases <;> simp

@[simp] theorem states_cons_last {k : ℕ} (a : V) (z : V × U) (r : Run k V U) :
    states a (Fin.cons z r) (Fin.last (k+1)) = states z.1 r (Fin.last k) := by
  change states a (Fin.cons z r) (Fin.last k).succ = _
  simp [states]; cases k <;> rfl

@[simp] theorem weight_cons {k : ℕ} (P : Fin (k+1) → K V U) (S : Mat V)
    (a b : V) (z : V × U) (r : Run k V U) :
    weight P S a b (Fin.cons z r) = P 0 a z.1 z.2 * weight (fun i => P i.succ) S z.1 b r := by
  rw [weight, Fin.prod_univ_succ]
  simp only [Fin.castSucc_zero, states, Fin.cons_zero, Fin.cons_succ]
  change (_ * ∏ i : Fin k, P i.succ (states a (Fin.cons z r) i.succ.castSucc) _ _) *
    S (states a (Fin.cons z r) (Fin.last (k+1))) b = _
  simp only [states_cons_castSucc, states_cons_last]
  rw [weight, mul_assoc]

@[simp] theorem mass_const {P : K V U} (k : ℕ) : mprod (fun _ : Fin k => mass P) = mass P ^ k := by
  simp [mprod, List.ofFn_const]

theorem weight_nonneg {k : ℕ} {P : Fin k → K V U} {S : Mat V}
    (hp : ∀ j a b r, 0 ≤ P j a b r) (hs : ∀ a b, 0 ≤ S a b) (a b : V) (r : Run k V U) :
    0 ≤ weight P S a b r := mul_nonneg (Finset.prod_nonneg fun j _ => hp j _ _ _) (hs _ _)

theorem weight_pos_iff {k : ℕ} {P : Fin k → K V U} {S : Mat V}
    (hp : ∀ j a b r, 0 ≤ P j a b r) (hs : ∀ a b, 0 ≤ S a b) (a b : V) (r : Run k V U) :
    0 < weight P S a b r ↔ (∀ j, 0 < P j (states a r j.castSucc) (r j).1 (r j).2) ∧
      0 < S (states a r (Fin.last k)) b := by
  unfold weight
  have hw (j : Fin k) := hp j (states a r j.castSucc) (r j).1 (r j).2
  constructor
  · intro hh
    have hprod : 0 < ∏ j, P j (states a r j.castSucc) (r j).1 (r j).2 :=
      pos_of_mul_pos_left hh (hs _ _)
    refine ⟨?_, pos_of_mul_pos_right hh hprod.le⟩
    intro j
    rcases (hw j).eq_or_lt with ha|ha
    · exact (hprod.ne' <| Finset.prod_eq_zero (Finset.mem_univ j) ha.symm).elim
    · exact ha
  · rintro ⟨h,h'⟩
    exact mul_pos (Finset.prod_pos fun j _ => h j) h'


/-- Finite integration of all local records leaves a product of ordinary kernels. -/
theorem sum_weight {k : ℕ} (P : Fin k → K V U) (S : Mat V) (a b : V) :
    ∑ r : Run k V U, weight P S a b r = (mprod (fun j => mass (P j)) * S) a b := by
  induction k generalizing a with
  | zero => simp [mprod]
  | succ k ih =>
    rw [←(Fin.consEquiv (fun _ : Fin (k+1) => V × U)).sum_comp]
    simp only [Fintype.sum_prod_type]
    rw [mprod, List.ofFn_succ, List.prod_cons, mul_assoc, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro z _
    change (∑ w, ∑ tail : Run k V U, weight P S a b (Fin.cons (z,w) tail)) = _
    simp only [weight_cons, ← Finset.mul_sum, ih]
    rw [← Finset.sum_mul]; rfl

/-- The record at position `j` can be filtered before or after multiplying path weights. -/
theorem weight_mark {k : ℕ} (P : Fin k → K V U) (S : Mat V) (a b : V) (r : Run k V U)
    (f : Fin k → V → V → U → ℝ) :
    weight (fun j u v x => P j u v x * f j u v x) S a b r =
      weight P S a b r * ∏ j, f j (states a r j.castSucc) (r j).1 (r j).2 := by
  unfold weight
  rw [Finset.prod_mul_distrib]; ring

/-- The joint density after imposing cylinder conditions on the step records. -/
theorem sum_weight_mark {k : ℕ} (P : Fin k → K V U) (S : Mat V) (a b : V)
    (f : Fin k → V → V → U → ℝ) :
    (∑ r : Run k V U, weight P S a b r * ∏ j, f j (states a r j.castSucc) (r j).1 (r j).2) =
      (mprod (fun j => mass (fun u v x => P j u v x * f j u v x)) * S) a b := by
  simp_rw [← weight_mark]
  exact sum_weight _ _ _ _

end E713.RunKernel
