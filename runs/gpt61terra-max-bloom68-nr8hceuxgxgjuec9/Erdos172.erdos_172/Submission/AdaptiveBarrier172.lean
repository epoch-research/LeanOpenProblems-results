import Submission.AdaptiveMonoid172

/-! A precise obstruction to removing the group-size bound from the adaptive
support theorem. It is a counterexample to a strengthening, not to 172. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

namespace AdaptiveBarrier172

/-- The full vector of prime exponents modulo 3 on a finite prime set. -/
def cubeLabel (S : Finset ℕ) (n : ℕ) : Multiplicative (S → ZMod 3) :=
  Multiplicative.ofAdd (fun p => (padicValNat p n : ZMod 3))

theorem cubeLabel_one (S : Finset ℕ) : cubeLabel S 1 = 1 := by
  apply Multiplicative.toAdd.injective
  funext p
  simp [cubeLabel]

theorem cubeLabel_mul (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (x y : ℕ) (hx : 0 < x) (hy : 0 < y) :
    cubeLabel S (x*y) = cubeLabel S x * cubeLabel S y := by
  apply Multiplicative.toAdd.injective
  funext p
  let : Fact (Nat.Prime p.val) := ⟨hS p.val p.property⟩
  change (padicValNat p.val (x*y) : ZMod 3) =
    (padicValNat p.val x : ZMod 3) + (padicValNat p.val y : ZMod 3)
  rw [padicValNat.mul hx.ne' hy.ne', Nat.cast_add]

/-- If all primes dividing a positive number are in `S`, vanishing of this
vector makes that number a perfect cube. -/
theorem cube_of_label_one (S : Finset ℕ) (_hS : ∀ p ∈ S, Nat.Prime p)
    (n : ℕ) (hn : 0 < n) (hsub : n.primeFactors ⊆ S)
    (hlabel : cubeLabel S n = 1) : ∃ k : ℕ, 0 < k ∧ k^3 = n := by
  have hval : ∀ p ∈ n.primeFactors, 3 ∣ n.factorization p := by
    intro p hp
    have hpS := hsub hp
    have hz := congrFun (congrArg Multiplicative.toAdd hlabel) ⟨p, hpS⟩
    have hz' : (padicValNat p n : ZMod 3) = 0 := by simpa [cubeLabel] using hz
    rw [Nat.factorization_def n (Nat.prime_of_mem_primeFactors hp)]
    exact (ZMod.natCast_eq_zero_iff _ _).mp hz'
  let k := ∏ p ∈ n.primeFactors, p^(n.factorization p / 3)
  have hk : k^3 = n := by
    calc
      k^3 = ∏ p ∈ n.primeFactors, (p^(n.factorization p / 3))^3 := by
        exact (Finset.prod_pow _ _ _).symm
      _ = ∏ p ∈ n.primeFactors, p^(n.factorization p) := by
        apply Finset.prod_congr rfl
        intro p hp
        rw [← pow_mul, Nat.div_mul_cancel (hval p hp)]
      _ = n := (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  have hkpos : 0 < k := by
    by_contra h
    have hk0 : k = 0 := by omega
    simp [hk0] at hk
    omega
  exact ⟨k, hkpos, hk⟩

/-- For every finite support there is a finite group-valued multiplicative
invariant whose identity fiber contains no positive solution `x+y=z` on
that support. Hence an adaptive theorem cannot quantify over groups of
unbounded cardinality after fixing the support. -/
theorem cubeLabel_blocks_sum (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    ∀ x y : ℕ, 0 < x → 0 < y →
      x.primeFactors ⊆ S → y.primeFactors ⊆ S → (x+y).primeFactors ⊆ S →
      cubeLabel S x = 1 → cubeLabel S y = 1 → cubeLabel S (x+y) = 1 → False := by
  intro x y hx hy hsx hsy hss hlx hly hls
  obtain ⟨a, ha, hax⟩ := cube_of_label_one S hS x hx hsx hlx
  obtain ⟨b, hb, hby⟩ := cube_of_label_one S hS y hy hsy hly
  obtain ⟨c, hc, hcs⟩ := cube_of_label_one S hS (x+y) (by omega) hss hls
  apply fermatLastTheoremThree a b c ha.ne' hb.ne' hc.ne'
  rw [hax, hby, hcs]

/-- The cardinality bound cannot be dropped, even if the target idempotent
is allowed to depend on the monoid and homomorphism, and even if one asks
only for a two-term sum rather than a full sum-product diagram. -/
theorem no_unbounded_monoid_support (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p) :
    ¬ (∀ (M : Type) [CommMonoid M] [Fintype M],
      ∀ (psi : ℕ → M), psi 1 = 1 →
        (∀ x y, 0 < x → 0 < y → psi (x*y) = psi x * psi y) →
      ∃ k : M, k*k = k ∧ ∃ x y : ℕ, 0 < x ∧ 0 < y ∧
        x.primeFactors ⊆ S ∧ y.primeFactors ⊆ S ∧ (x+y).primeFactors ⊆ S ∧
        psi x = k ∧ psi y = k ∧ psi (x+y) = k) := by
  intro h
  obtain ⟨k, hk, x, y, hx, hy, hsx, hsy, hss, hpx, hpy, hps⟩ :=
    h (Multiplicative (S → ZMod 3)) (cubeLabel S) (cubeLabel_one S)
      (cubeLabel_mul S hS)
  have hkone : k = 1 := by
    apply mul_left_cancel (a := k)
    simpa using hk
  rw [hkone] at hpx hpy hps
  exact cubeLabel_blocks_sum S hS x y hx hy hsx hsy hss hpx hpy hps

#print axioms no_unbounded_monoid_support
#print axioms cubeLabel_one
#print axioms cubeLabel_mul
#print axioms cube_of_label_one
#print axioms cubeLabel_blocks_sum
end AdaptiveBarrier172
