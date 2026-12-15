import Submission.Erdos30ProductBarrier

/-!
# Modular product obstruction across several wraps

The codegree count below applies to arbitrary ordinary Sidon selections, not
only cyclic Sidon sets.  Every selected grid position has one integer lift,
but distinct positions may have the same cyclic residue.  The residue-only
count across an arbitrary number of periods is bounded by the number of
possible integer lifts of a signed difference.
-/

namespace Erdos30ProductWrap

/-- Two rows with a fixed modular difference have at most one common column
    per possible lift of that difference into `[-L,L]`. -/
theorem common_columns_le_wraps {κ : Type*} [DecidableEq κ] {v L : ℕ}
    (_hv : 0 < v) (A : Finset ℕ) (hs : IsSidon (A : Set ℕ)) (T : Finset κ)
    (f g : κ → ℕ)
    (hf : ∀ j ∈ T, f j ∈ A ∧ f j ≤ L)
    (hg : ∀ j ∈ T, g j ∈ A ∧ g j ≤ L)
    (hne : ∀ j ∈ T, f j ≠ g j)
    (hinj : Set.InjOn f (T : Set κ))
    (hrect : ∀ j ∈ T, ∀ k ∈ T,
      (f j : ZMod v) - (g j : ZMod v) = (f k : ZMod v) - (g k : ZMod v)) :
    T.card ≤ 2 * L / v + 1 := by
  classical
  let code : κ → ℕ := fun j => (f j + L - g j) / v
  have h : T.card ≤ (Finset.range (2 * L / v + 1)).card := by
    apply Finset.card_le_card_of_injOn code
    · intro j hj
      apply Finset.mem_range.mpr
      dsimp only [code]
      have hfj := (hf j hj).2
      have hh := Nat.div_le_div_right (c := v) (show f j + L - g j ≤ 2 * L by omega)
      omega
    · intro j hj k hk heq
      have hfj := (hf j hj).2
      have hgj := (hg j hj).2
      have hfk := (hf k hk).2
      have hgk := (hg k hk).2
      have hshift (t : κ) (ht : t ∈ T) :
          ((f t + L - g t : ℕ) : ZMod v) =
            ((f t : ZMod v) - (g t : ZMod v)) + (L : ZMod v) := by
        have hgt := (hg t ht).2
        rw [Nat.cast_sub (by omega : g t ≤ f t + L), Nat.cast_add]
        abel
      have hcast : ((f j + L - g j : ℕ) : ZMod v) =
          ((f k + L - g k : ℕ) : ZMod v) := by
        rw [hshift j hj, hshift k hk, hrect j hj k hk]
      have hmod := congrArg ZMod.val hcast
      simp only [ZMod.val_natCast] at hmod
      dsimp only [code] at heq
      have hdiff : f j + L - g j = f k + L - g k := by
        have h1 := Nat.mod_add_div (f j + L - g j) v
        have h2 := Nat.mod_add_div (f k + L - g k) v
        rw [hmod, heq] at h1
        omega
      have hadd : f j + g k = f k + g j := by omega
      have hsid := Erdos30Upper.sidon_difference_unique hs (hf j hj).1 (hg j hj).1
        (hf k hk).1 (hg k hk).1 (hne j hj) hadd
      exact hinj hj hk hsid.1
  simpa using h

/-- The complete arbitrary-wrap product codegree bound for one integer lift
    per selected grid position. -/
theorem modular_product_sidon_multiperiod_bound
    {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {v L : ℕ}
    (hv : 0 < v) (A : Finset ℕ) (hs : IsSidon (A : Set ℕ))
    (R : Finset ι) (S : Finset κ) (rows : ι → Finset κ)
    (hsub : ∀ i ∈ R, rows i ⊆ S) (f : ι → κ → ℕ)
    (hf : ∀ i ∈ R, ∀ j ∈ rows i, f i j ∈ A ∧ f i j ≤ L)
    (hinj : ∀ i ∈ R, ∀ j ∈ rows i, ∀ k ∈ R, ∀ l ∈ rows k,
      f i j = f k l → i = k ∧ j = l)
    (hrect : ∀ i ∈ R, ∀ k ∈ R, ∀ j ∈ rows i ∩ rows k, ∀ l ∈ rows i ∩ rows k,
      (f i j : ZMod v) - (f k j : ZMod v) =
      (f i l : ZMod v) - (f k l : ZMod v)) :
    (∑ i ∈ R, (rows i).card) ^ 2 ≤
      S.card * ((∑ i ∈ R, (rows i).card) +
        (2 * L / v + 1) * R.card * (R.card - 1)) := by
  apply Erdos30ProductBarrier.codegree_square_bound R S rows hsub (2 * L / v + 1)
  intro i hi k hk hik
  apply common_columns_le_wraps hv A hs (rows i ∩ rows k) (f i) (f k)
  · intro j hj
    exact hf i hi j (Finset.mem_inter.mp hj).1
  · intro j hj
    exact hf k hk j (Finset.mem_inter.mp hj).2
  · intro j hj heq
    have he := hinj i hi j (Finset.mem_inter.mp hj).1 k hk j
      (Finset.mem_inter.mp hj).2 heq
    exact hik he.1
  · intro j hj l hl heq
    exact (hinj i hi j (Finset.mem_inter.mp hj).1 i hi l
      (Finset.mem_inter.mp hl).1 heq).2
  · exact hrect i hi k hk

#print axioms common_columns_le_wraps
#print axioms modular_product_sidon_multiperiod_bound

end Erdos30ProductWrap
