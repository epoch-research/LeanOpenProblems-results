import Mathlib

/-! A signed mixed-radix functional and its integral carries. -/

namespace E1.Scalar

open Matrix
open scoped BigOperators

/-- Horner evaluation, with `s` the final (most significant) digit. -/
def horner {A : Type*} [Add A] [SMul ℤ A] (t : ℤ) :
    {m : ℕ} → (Fin m → ℤ) → (Fin m → A) → A → A
  | 0, _, _, s => s
  | _+1, d, y, s =>
    y 0 + (t * d 0) • horner t (fun i => d i.succ) (fun i => y i.succ) s

lemma horner_apply {m : ℕ} {V : Type*} [AddCommGroup V] [Module ℤ V]
    (t : ℤ) (d : Fin m → ℤ) (y : Fin m → (V →ₗ[ℤ] ℤ)) (s : V →ₗ[ℤ] ℤ) (x : V) :
    (horner t d y s) x = horner t d (fun i => y i x) (s x) := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [horner, LinearMap.add_apply, LinearMap.smul_apply, ih]

/-- The intermediate Horner values run from the scalar output to the final digit. -/
lemma horner_carries {m : ℕ} (t : ℤ) (d y : Fin m → ℤ) (s : ℤ) :
    ∃ c : Fin (m+1) → ℤ, c 0 = horner t d y s ∧ c (Fin.last m) = s ∧
      ∀ i : Fin m, c i.castSucc = y i + t * d i * c i.succ := by
  induction m with
  | zero => exact ⟨fun _ => s, rfl, rfl, fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨c, hc, hl, hrec⟩ := ih (fun i => d i.succ) (fun i => y i.succ)
    refine ⟨Fin.cons (horner t d y s) c, Fin.cons_zero .., ?_, ?_⟩
    · rw [show Fin.last (m+1) = (Fin.last m).succ by rfl, Fin.cons_succ]; exact hl
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, hc, horner, smul_eq_mul]
      · simpa only [Fin.castSucc_succ, Fin.cons_succ] using hrec j

/-- Coefficients of a scalar linear functional in the coordinate basis. -/
def row {n : ℕ} (f : (Fin n → ℤ) →ₗ[ℤ] ℤ) (i : Fin n) : ℤ := f (Pi.single i 1)

lemma row_dot {n : ℕ} (f : (Fin n → ℤ) →ₗ[ℤ] ℤ) (x : Fin n → ℤ) : row f ⬝ᵥ x = f x := by
  have hx : (∑ j, x j • Pi.single j (1 : ℤ)) = x := by
    simpa only [← Pi.single_smul, smul_eq_mul, mul_one] using (Finset.univ_sum_single x)
  calc row f ⬝ᵥ x = ∑ j, f (x j • Pi.single j (1 : ℤ)) := by
         simp only [dotProduct, row, map_smul, smul_eq_mul, mul_comm]
       _ = f x := by rw [← map_sum, hx]

/-- A uniform integral sup-bound, also for zero-dimensional domain or codomain. -/
lemma map_bound {a b : ℕ} (f : (Fin a → ℤ) →ₗ[ℤ] (Fin b → ℤ)) :
    ∃ C : ℤ, 0 ≤ C ∧ ∀ (x : Fin a → ℤ) (P : ℤ), 0 ≤ P →
      (∀ j, |x j| ≤ P) → ∀ i, |f x i| ≤ C * P := by
  let r (i : Fin b) := row ((LinearMap.proj i).comp f)
  let H (i : Fin b) := ∑ j, |r i j|
  have hH (i : Fin b) : 0 ≤ H i := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨∑ i, H i, Finset.sum_nonneg (fun i _ => hH i), ?_⟩
  intro x P hP hx i
  calc |f x i| = |∑ j, r i j * x j| := congrArg abs (row_dot ((LinearMap.proj i).comp f) x).symm
       _ ≤ ∑ j, |r i j * x j| := Finset.abs_sum_le_sum_abs ..
       _ ≤ ∑ j, |r i j| * P := by
         apply Finset.sum_le_sum; intro j _; rw [abs_mul]; gcongr; exact hx j
       _ = H i * P := (Finset.sum_mul ..).symm
       _ ≤ (∑ j, H j) * P := by
         apply mul_le_mul_of_nonneg_right _ hP
         exact Finset.single_le_sum (fun j _ => hH j) (Finset.mem_univ i)

/-- Drop the last (balancing) coordinate. -/
def cut {m : ℕ} : (Fin (m+1) → ℤ) →ₗ[ℤ] (Fin m → ℤ) :=
  LinearMap.pi fun i => LinearMap.proj i.castSucc

def total {n : ℕ} : (Fin n → ℤ) →ₗ[ℤ] ℤ := ∑ i, LinearMap.proj i

@[simp] lemma total_apply {n : ℕ} (x : Fin n → ℤ) : total x = ∑ i, x i := by
  simp [total, LinearMap.sum_apply]

variable {m : ℕ} (U : (Fin m → ℤ) ≃ₗ[ℤ] (Fin m → ℤ))

def digits : (Fin (m+1) → ℤ) →ₗ[ℤ] (Fin m → ℤ) := U.symm.toLinearMap.comp cut

/-- Undo the change from physical coordinates to Smith coordinates and the total. -/
def restore : (Fin (m+1) → ℤ) →ₗ[ℤ] (Fin (m+1) → ℤ) :=
  let p := U.toLinearMap.comp cut
  LinearMap.pi (Fin.snoc (fun i => (LinearMap.proj i).comp p)
    (LinearMap.proj (Fin.last m) - total.comp p))

@[simp] lemma restore_castSucc (v : Fin (m+1) → ℤ) (i : Fin m) :
    restore U v i.castSucc = U (cut v) i := by simp [restore, Fin.snoc_castSucc]

@[simp] lemma restore_last (v : Fin (m+1) → ℤ) :
    restore U v (Fin.last m) = v (Fin.last m) - ∑ i, U (cut v) i := by simp [restore]

lemma restore_eq {v x : Fin (m+1) → ℤ} (hp : cut v = digits U x)
    (hs : v (Fin.last m) = ∑ i, x i) : restore U v = x := by
  have h : U (cut v) = cut x := by simp [hp, digits]
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [restore_last, h, hs, Fin.sum_univ_castSucc x]
    change (∑ j : Fin m, x j.castSucc) + _ - (∑ j : Fin m, x j.castSucc) = _
    abel
  · rw [restore_castSucc, h]; rfl

def functional (d : Fin m → ℤ) (t : ℤ) : (Fin (m+1) → ℤ) →ₗ[ℤ] ℤ :=
  horner t d (fun i => (LinearMap.proj i).comp (digits U)) total

lemma functional_apply (d : Fin m → ℤ) (t : ℤ) (x : Fin (m+1) → ℤ) :
    functional U d t x = horner t d (digits U x) (∑ i, x i) := by
  simp [functional, horner_apply]

end E1.Scalar
