import Mathlib

/-!
# Normalization of three Laurent monomials

A common Laurent monomial can be factored from three products of four
nonzero elements, leaving natural exponents with at least one zero at every
factor.  The total exponent class modulo three is unchanged.  This algebraic
lemma supports, but does not by itself prove, the polynomial-identity
obstruction in `Erdos672FourCubicSUnitBarrier`.  In particular it asserts no
nonexistence of points on the surviving mixed-profile curve.
-/

namespace Erdos672FourCubicLaurentNormalize

set_option maxHeartbeats 1000000

/-- Three Laurent monomials have a common monomial factor such that the
remaining exponents are natural and at least one is zero at each place.
The total exponent is unchanged modulo 3. -/
theorem normalize_three_laurent_monomials {α : Type*} [CommGroup α]
    (b : Fin 4 → α) (e f g : Fin 4 → ℤ) :
    ∃ (m : Fin 4 → ℤ) (E F G : Fin 4 → ℕ) (c : α),
      (∀ i, e i=m i+(E i:ℤ) ∧ f i=m i+(F i:ℤ) ∧ g i=m i+(G i:ℤ) ∧
        (E i=0 ∨ F i=0 ∨ G i=0)) ∧
      ((3:ℤ) ∣ (∑ i : Fin 4, e i)+(∑ i : Fin 4, f i)+(∑ i : Fin 4, g i) ↔
        (3:ℤ) ∣ (((∑ i : Fin 4, E i)+(∑ i : Fin 4, F i)+
          (∑ i : Fin 4, G i):ℕ):ℤ)) ∧
      (∏ i : Fin 4, (b i)^(e i))=c*(∏ i : Fin 4, (b i)^(E i)) ∧
      (∏ i : Fin 4, (b i)^(f i))=c*(∏ i : Fin 4, (b i)^(F i)) ∧
      (∏ i : Fin 4, (b i)^(g i))=c*(∏ i : Fin 4, (b i)^(G i)) := by
  let m : Fin 4 → ℤ := fun i => min (e i) (min (f i) (g i))
  let E : Fin 4 → ℕ := fun i => (e i-m i).toNat
  let F : Fin 4 → ℕ := fun i => (f i-m i).toNat
  let G : Fin 4 → ℕ := fun i => (g i-m i).toNat
  have hmE (i : Fin 4) : m i ≤ e i := min_le_left _ _
  have hmF (i : Fin 4) : m i ≤ f i := (min_le_right _ _).trans (min_le_left _ _)
  have hmG (i : Fin 4) : m i ≤ g i := (min_le_right _ _).trans (min_le_right _ _)
  have hE (i : Fin 4) : e i=m i+(E i:ℤ) := by
    have hh := Int.toNat_of_nonneg (sub_nonneg.mpr (hmE i))
    dsimp [E]
    omega
  have hF (i : Fin 4) : f i=m i+(F i:ℤ) := by
    have hh := Int.toNat_of_nonneg (sub_nonneg.mpr (hmF i))
    dsimp [F]
    omega
  have hG (i : Fin 4) : g i=m i+(G i:ℤ) := by
    have hh := Int.toNat_of_nonneg (sub_nonneg.mpr (hmG i))
    dsimp [G]
    omega
  have hzero (i : Fin 4) : E i=0 ∨ F i=0 ∨ G i=0 := by
    rcases min_choice (e i) (min (f i) (g i)) with h | h
    · left
      have h' : m i=e i := h
      dsimp [E]
      rw [h']
      simp
    · have h' : m i=min (f i) (g i) := h
      rcases min_choice (f i) (g i) with h2 | h2
      · right; left
        dsimp [F]
        rw [h',h2]
        simp
      · right; right
        dsimp [G]
        rw [h',h2]
        simp
  have hsume : (∑ i : Fin 4, e i)=(∑ i : Fin 4, m i)+(∑ i : Fin 4, (E i:ℤ)) := by
    calc
      _ = ∑ i : Fin 4, (m i+(E i:ℤ)) := by apply Finset.sum_congr rfl; intro i hi; exact hE i
      _ = _ := Finset.sum_add_distrib
  have hsumf : (∑ i : Fin 4, f i)=(∑ i : Fin 4, m i)+(∑ i : Fin 4, (F i:ℤ)) := by
    calc
      _ = ∑ i : Fin 4, (m i+(F i:ℤ)) := by apply Finset.sum_congr rfl; intro i hi; exact hF i
      _ = _ := Finset.sum_add_distrib
  have hsumg : (∑ i : Fin 4, g i)=(∑ i : Fin 4, m i)+(∑ i : Fin 4, (G i:ℤ)) := by
    calc
      _ = ∑ i : Fin 4, (m i+(G i:ℤ)) := by apply Finset.sum_congr rfl; intro i hi; exact hG i
      _ = _ := Finset.sum_add_distrib
  have hsum : (∑ i : Fin 4, e i)+(∑ i : Fin 4, f i)+(∑ i : Fin 4, g i) =
      3*(∑ i : Fin 4, m i)+(((∑ i : Fin 4, E i)+(∑ i : Fin 4, F i)+
        (∑ i : Fin 4, G i):ℕ):ℤ) := by
    rw [hsume,hsumf,hsumg]
    simp only [Nat.cast_add, Nat.cast_sum]
    ring
  have hmod : (3:ℤ) ∣ (∑ i : Fin 4, e i)+(∑ i : Fin 4, f i)+(∑ i : Fin 4, g i) ↔
      (3:ℤ) ∣ (((∑ i : Fin 4, E i)+(∑ i : Fin 4, F i)+(∑ i : Fin 4, G i):ℕ):ℤ) := by
    rw [hsum]
    have hm : (3:ℤ) ∣ 3*(∑ i : Fin 4, m i) := dvd_mul_right 3 _
    constructor
    · intro hh
      have hz := dvd_sub hh hm
      simpa using hz
    · intro hh
      exact dvd_add hm hh
  have hfactor (a : Fin 4 → ℤ) (A : Fin 4 → ℕ)
      (ha : ∀ i, a i=m i+(A i:ℤ)) :
      (∏ i : Fin 4, (b i)^(a i)) =
        (∏ i : Fin 4, (b i)^(m i))*(∏ i : Fin 4, (b i)^(A i)) := by
    calc
      _ = ∏ i : Fin 4, (b i)^(m i+(A i:ℤ)) := by
        apply Finset.prod_congr rfl
        intro i hi
        rw [ha i]
      _ = ∏ i : Fin 4, ((b i)^(m i))*((b i)^(A i)) := by
        apply Finset.prod_congr rfl
        intro i hi
        rw [zpow_add,zpow_natCast]
      _ = _ := Finset.prod_mul_distrib
  exact ⟨m,E,F,G,∏ i : Fin 4, (b i)^(m i),
    fun i => ⟨hE i,hF i,hG i,hzero i⟩,hmod,hfactor e E hE,hfactor f F hF,hfactor g G hG⟩

#print axioms normalize_three_laurent_monomials

end Erdos672FourCubicLaurentNormalize
