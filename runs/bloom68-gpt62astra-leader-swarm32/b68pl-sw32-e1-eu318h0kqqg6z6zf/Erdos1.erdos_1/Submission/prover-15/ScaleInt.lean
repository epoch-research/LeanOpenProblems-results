import FormalConjecturesUtil

/-! Clearing the denominators of a rational matrix, compatibly with rank. -/
namespace Erdos1Construction

/-- A rational matrix can be positively rescaled to an integral one. -/
theorem exists_scale_int_matrix {ι κ : Type*} [Fintype ι] [Fintype κ] (T : Matrix ι κ ℚ) :
    ∃ (c : ℕ) (_ : 0 < c) (A : Matrix ι κ ℤ),
      ∀ i j, (A i j : ℚ) = (c : ℚ) * T i j := by
  classical
  let f : ι × κ → ℕ := fun p => (T p.1 p.2).den
  let c : ℕ := ∏ p, f p
  have hc : 0 < c := Finset.prod_pos fun p _ => (T p.1 p.2).den_pos
  have h (i : ι) (j : κ) : ∃ a : ℤ, (a : ℚ) = c * T i j := by
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem f (Finset.mem_univ (i,j))
    refine ⟨k * (T i j).num, ?_⟩
    have h' : c = (T i j).den * k := hk
    push_cast
    rw [← Rat.mul_den_eq_num, h', Nat.cast_mul]
    ring
  choose A hA using h
  exact ⟨c, hc, A, hA⟩

/-- Clearing denominators preserves independence of the columns. -/
theorem injective_int_mulVec_of_scale {ι κ : Type*} [Fintype κ] {T : Matrix ι κ ℚ}
    (hT : Function.Injective T.mulVec) {A : Matrix ι κ ℤ} {c : ℚ} (hc : c ≠ 0)
    (h : ∀ i j, (A i j : ℚ) = c * T i j) : Function.Injective A.mulVec := by
  intro z w hz
  have hh (x : κ → ℤ) (i : ι) : (A.mulVec x i : ℚ) = c * T.mulVec (fun j => (x j : ℚ)) i := by
    simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, h, Finset.mul_sum, mul_assoc]
  have h' : T.mulVec (fun j => (z j : ℚ)) = T.mulVec (fun j => (w j : ℚ)) := by
    ext i
    apply mul_left_cancel₀ hc
    simpa only [← hh] using congrArg (fun f : ι → ℤ => (f i : ℚ)) hz
  funext j
  exact_mod_cast congrFun (hT h') j
end Erdos1Construction
