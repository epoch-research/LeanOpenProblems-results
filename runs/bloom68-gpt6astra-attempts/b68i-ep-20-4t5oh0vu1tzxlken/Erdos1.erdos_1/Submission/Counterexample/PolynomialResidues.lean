import FormalConjecturesUtil

/-!
# Polynomial identities and distinct residues

An identity `(1 - X^N) * ∑ x, X^(e x) = (1 - X^R) * B`, with `N` coprime
to `R`, forces the multiplicities of all residues of `e` modulo `R` to be equal.
If the indexing type has cardinality `R`, the residues are therefore distinct.
-/

namespace Erdos1Counterexample

/-- A function on `ZMod R` with a period coprime to `R` is constant. -/
theorem eq_of_coprime_periodic {α : Type*} {N R : ℕ} [NeZero R]
    {f : ZMod R → α} (hcop : Nat.Coprime N R)
    (hperiod : Function.Periodic f (N : ZMod R)) (a b : ZMod R) : f a = f b := by
  have hone : Function.Periodic f 1 := by
    simpa only [ZMod.val_inv_mul hcop] using
      hperiod.nat_mul (N⁻¹ : ZMod R).val
  have hzero (z : ZMod R) : f z = f 0 := by
    simpa only [mul_one, ZMod.natCast_zmod_val] using hone.nat_mul_eq z.val
  exact (hzero a).trans (hzero b).symm

/-- If the indicated polynomial identity holds and the indexing type has
cardinality `R`, its exponents give distinct residues modulo `R`. -/
theorem polynomial_residues_injective {X : Type*} [Fintype X]
    (e : X → ℕ) (N R : ℕ) (hR : 0 < R) (hcop : Nat.Coprime N R)
    (hcard : Fintype.card X = R) (B : Polynomial ℤ)
    (hpoly : (1 - Polynomial.X ^ N) * (∑ x, Polynomial.X ^ (e x)) =
      (1 - Polynomial.X ^ R) * B) :
    Function.Injective (fun x => (e x : ZMod R)) := by
  classical
  let : NeZero R := ⟨Nat.ne_of_gt hR⟩
  let S : AddMonoidAlgebra ℤ (ZMod R) :=
    ∑ x, AddMonoidAlgebra.single (e x : ZMod R) 1
  let φ : Polynomial ℤ →+* AddMonoidAlgebra ℤ (ZMod R) :=
    Polynomial.eval₂RingHom (Int.castRingHom _)
      (AddMonoidAlgebra.single (1 : ZMod R) 1)
  have hpow (n : ℕ) : φ (Polynomial.X ^ n) =
      AddMonoidAlgebra.single (n : ZMod R) 1 := by
    simp [φ, AddMonoidAlgebra.single_pow, nsmul_eq_mul]
  have hvanish : (1 - AddMonoidAlgebra.single (N : ZMod R) 1) * S = 0 := by
    have h := congrArg φ hpoly
    simpa only [map_mul, map_sub, map_one, map_sum, hpow, ZMod.natCast_self,
      ← AddMonoidAlgebra.one_def, sub_self, zero_mul, S] using h
  have hshift : AddMonoidAlgebra.single (N : ZMod R) 1 * S = S := by
    rw [sub_mul, one_mul, sub_eq_zero] at hvanish
    exact hvanish.symm
  have hperiod : Function.Periodic (fun z => S.coeff z) (N : ZMod R) := by
    intro z
    have h := congrArg (fun t : AddMonoidAlgebra ℤ (ZMod R) =>
      t.coeff ((N : ZMod R) + z)) hshift
    rw [AddMonoidAlgebra.coeff_single_mul_add, one_mul] at h
    simpa only [add_comm] using h.symm
  have hcoeff (z : ZMod R) : S.coeff z =
      ((Finset.univ.filter (fun x => (e x : ZMod R) = z)).card : ℤ) := by
    simp [S, Finsupp.single_apply, Finset.sum_boole]
  have hnonempty : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x₀⟩ := hnonempty
  have hpos : 0 < S.coeff (e x₀ : ZMod R) := by
    rw [hcoeff]
    exact_mod_cast (Finset.card_pos.mpr ⟨x₀, by simp⟩ :
      0 < (Finset.univ.filter (fun x => (e x : ZMod R) = (e x₀ : ZMod R))).card)
  have hsurj : Function.Surjective (fun x => (e x : ZMod R)) := by
    intro z
    have hposz : 0 < S.coeff z := by
      rw [eq_of_coprime_periodic hcop hperiod z (e x₀ : ZMod R)]
      exact hpos
    rw [hcoeff] at hposz
    have hc : 0 < (Finset.univ.filter (fun x => (e x : ZMod R) = z)).card := by
      exact_mod_cast hposz
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hc
    exact ⟨x, (Finset.mem_filter.mp hx).2⟩
  exact ((Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨hsurj, by simpa only [ZMod.card] using hcard⟩).1

end Erdos1Counterexample
