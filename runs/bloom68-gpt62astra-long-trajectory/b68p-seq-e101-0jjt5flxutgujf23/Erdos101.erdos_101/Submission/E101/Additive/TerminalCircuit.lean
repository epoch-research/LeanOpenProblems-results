import Mathlib

/-!
# Finite separability circuit for a terminal additive defect

The functions need only obey the linear tests *on the specified finite list*.
In `notes/terminal-circuit.md` the defect is a three-vector; apply this scalar
lemma to its coordinates. No extension of a Freiman map to a derivation is used.
-/

namespace E101.Terminal

noncomputable section
open Polynomial
open scoped Classical

/-- Add, negate, and dilate on this finite list of signals. -/
structure CircuitTests (t : ℝ) (S : Finset ℝ) (F : ℝ → ℝ) (b : ℝ) : Prop where
  zero : F 0 = 0
  add : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S → F (x+y) = F x + F y
  neg : ∀ x ∈ S, -x ∈ S → F (-x) = -F x
  dil : ∀ x ∈ S, t*x ∈ S → F (t*x) = t*F x + x*b

private theorem CircuitTests.restrict {t b : ℝ} {S T : Finset ℝ} {F : ℝ → ℝ}
    (h : CircuitTests t T F b) (sub : S ⊆ T) : CircuitTests t S F b :=
  ⟨h.zero, fun _ hx _ hy hz => h.add _ (sub hx) _ (sub hy) (sub hz),
    fun _ hx hy => h.neg _ (sub hx) (sub hy), fun _ hx hy => h.dil _ (sub hx) (sub hy)⟩

private abbrev coeff (t : ℝ) := Subfield.closure ({t} : Set ℝ)

private def Certified (t x dx : ℝ) : Prop :=
  ∃ S : Finset ℝ, (∀ y ∈ S, y ∈ coeff t) ∧ x ∈ S ∧ ∀ F b, CircuitTests t S F b → F x = x * F 1 + dx*b

private theorem cert_zero (t : ℝ) : Certified t 0 0 :=
  ⟨{0}, by simp, by simp, fun _ _ h => by simpa using h.zero⟩

private theorem cert_one (t : ℝ) : Certified t 1 0 :=
  ⟨{1}, by simp, by simp, fun _ _ _ => by simp⟩

private theorem cert_add {t x y dx dy : ℝ} (hx : Certified t x dx) (hy : Certified t y dy) :
    Certified t (x+y) (dx+dy) := by
  obtain ⟨S, hs, hx, ex⟩ := hx
  obtain ⟨T, ht, hy, ey⟩ := hy
  refine ⟨insert (x+y) (S ∪ T), ?_, by simp, ?_⟩
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl | h
    · exact (coeff t).add_mem (hs _ hx) (ht _ hy)
    · exact (Finset.mem_union.mp h).elim (hs z) (ht z)
  intro F b H
  have s : S ⊆ insert (x+y) (S ∪ T) := Finset.Subset.trans Finset.subset_union_left (Finset.subset_insert ..)
  have u : T ⊆ insert (x+y) (S ∪ T) := Finset.Subset.trans Finset.subset_union_right (Finset.subset_insert ..)
  rw [H.add x (s hx) y (u hy) (by simp), ex F b (H.restrict s), ey F b (H.restrict u)]
  ring

private theorem cert_neg {t x dx : ℝ} (h : Certified t x dx) : Certified t (-x) (-dx) := by
  obtain ⟨S, hs, hx, ex⟩ := h
  refine ⟨insert (-x) S, ?_, by simp, ?_⟩
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl | h
    · exact (coeff t).neg_mem (hs _ hx)
    · exact hs _ h
  intro F b H
  have s := Finset.subset_insert (-x) S
  rw [H.neg x (s hx) (by simp), ex F b (H.restrict s)]
  ring

private theorem cert_dil {t x dx : ℝ} (h : Certified t x dx) : Certified t (t*x) (x+t*dx) := by
  obtain ⟨S, hs, hx, ex⟩ := h
  refine ⟨insert (t*x) S, ?_, by simp, ?_⟩
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl | h
    · exact (coeff t).mul_mem (Subfield.subset_closure (by simp)) (hs _ hx)
    · exact hs _ h
  intro F b H
  have s := Finset.subset_insert (t*x) S
  rw [H.dil x (s hx) (by simp), ex F b (H.restrict s)]
  ring

private theorem cert_nat (t : ℝ) (n : ℕ) : Certified t (n : ℝ) 0 := by
  induction n with
  | zero => simpa using cert_zero t
  | succ n ih => simpa using cert_add ih (cert_one t)

private theorem cert_int (t : ℝ) (n : ℤ) : Certified t (n : ℝ) 0 := by
  cases n with
  | ofNat n => simpa using cert_nat t n
  | negSucc n => simpa using cert_neg (cert_nat t (n+1))

private abbrev val (t : ℝ) (p : ℤ[X]) := p.eval₂ (Int.castRingHom ℝ) t

private theorem cert_poly (t : ℝ) (p : ℤ[X]) : Certified t (val t p) (val t p.derivative) := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg => simpa [val, derivative_add, eval₂_add] using cert_add hf hg
  | monomial n a =>
    induction n with
    | zero =>
      change Certified t (val t (C a)) (val t (C a).derivative)
      simpa only [val, eval₂_C, derivative_C, eval₂_zero, Int.coe_castRingHom] using cert_int t a
    | succ n ih =>
      rw [← Polynomial.X_mul_monomial]
      simpa only [val, derivative_mul, eval₂_mul, eval₂_add, derivative_X, eval₂_one,
        one_mul, eval₂_X] using cert_dil ih

/-- A simple algebraic root admits a *finite* list of tests killing the defect.
The certificate is independent of the trial function and its defect value. -/
theorem finite_separability_circuit (t : ℝ) (p : ℤ[X])
    (hp : p.eval₂ (Int.castRingHom ℝ) t = 0)
    (hs : p.derivative.eval₂ (Int.castRingHom ℝ) t ≠ 0) :
    ∃ S : Finset ℝ, (∀ x ∈ S, x ∈ Subfield.closure ({t} : Set ℝ)) ∧
      ∀ (F : ℝ → ℝ) (b : ℝ), CircuitTests t S F b → b = 0 := by
  obtain ⟨S, hS, _, e⟩ := cert_poly t p
  refine ⟨S, hS, fun F b H => ?_⟩
  have he := e F b H
  change F (p.eval₂ _ t) = p.eval₂ _ t * F 1 + p.derivative.eval₂ _ t * b at he
  rw [hp, H.zero, zero_mul, zero_add] at he
  exact (mul_eq_zero.mp he.symm).resolve_left hs

end
end E101.Terminal
