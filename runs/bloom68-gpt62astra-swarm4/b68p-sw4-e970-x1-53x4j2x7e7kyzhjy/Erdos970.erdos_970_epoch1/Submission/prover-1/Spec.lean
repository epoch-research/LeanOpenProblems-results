import FormalConjecturesUtil
import Submission.CoverCost

/-!
# Erdős Problem 970

*References:*
- [erdosproblems.com/970](https://www.erdosproblems.com/970)
- [FGKMT18] Ford, Kevin and Green, Ben and Konyagin, Sergei and Maynard, James and Tao, Terence,
  *Long gaps between primes*. J. Amer. Math. Soc. (2018), 65-105.
- [Iw78] Iwaniec, Henryk, *On the problem of {J}acobsthal*. Demonstratio Math. (1978), 225--231.
-/

namespace Erdos970

/--
`IsJacobsthalBound k m` says that every interval of `m` consecutive integers contains an
integer coprime to every positive natural number having at most `k` distinct prime factors.
-/
def IsJacobsthalBound (k m : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → n.primeFactors.card ≤ k →
    ∀ a : ℤ, ∃ i : ℕ, i < m ∧ (a + i).natAbs.Coprime n

/--
Jacobsthal's function, uniformly parametrized by the maximum number of distinct prime factors.
-/
noncomputable def jacobsthalFunction (k : ℕ) : ℕ :=
  sInf {m : ℕ | IsJacobsthalBound k m}

/-- The finite covering formulation: we may choose an arbitrary forbidden class
for each of at most `k` primes. -/
def AvoidsCovers (k m : ℕ) : Prop :=
  ∀ S : Finset ℕ, S.card ≤ k → (∀ p ∈ S, Nat.Prime p) →
    ∀ r : (p : ℕ) → ZMod p, ∃ i : ℕ, i < m ∧ ∀ p ∈ S, (i : ZMod p) ≠ r p

private theorem coprime_iff_avoids {a : ℤ} {n i : ℕ} (hn : 0 < n) :
    (a + i).natAbs.Coprime n ↔ ∀ p ∈ n.primeFactors, (i : ZMod p) ≠ -(a : ZMod p) := by
  rw [← not_iff_not]
  simp only [not_forall, not_not, Nat.Prime.not_coprime_iff_dvd]
  constructor
  · rintro ⟨p, hp, hpa, hpn⟩
    refine ⟨p, ⟨(Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.ne'⟩), ?_⟩⟩
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2
      (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hpa))
    simpa [eq_neg_iff_add_eq_zero, add_comm] using h
  · rintro ⟨p, hpn, hpa⟩
    obtain ⟨hp, hpn, -⟩ := Nat.mem_primeFactors.mp hpn
    refine ⟨p, hp, Int.natCast_dvd_natCast.mp <| Int.dvd_natAbs.mpr ?_, hpn⟩
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
    simp [hpa]

theorem isJacobsthalBound_iff_avoidsCovers (k m : ℕ) :
    IsJacobsthalBound k m ↔ AvoidsCovers k m := by
  constructor
  · intro h S hc hp r
    classical
    let n := ∏ p ∈ S, p
    have hn : 0 < n := Finset.prod_pos fun p h ↦ (hp p h).pos
    have hn' : n.primeFactors = S := Nat.primeFactors_prod hp
    obtain ⟨b, hb⟩ := Nat.chineseRemainderOfFinset (fun p ↦ (r p).val) id S
      (fun p h ↦ (hp p h).ne_zero) (fun p h q h' hne ↦
        (Nat.coprime_primes (hp _ h) (hp _ h')).mpr hne)
    obtain ⟨i, hi, hi'⟩ := h n hn (hn' ▸ hc) (-(b : ℤ))
    refine ⟨i, hi, fun p hpi heq ↦ (coprime_iff_avoids hn).mp hi' p (hn' ▸ hpi) ?_⟩
    have : NeZero p := ⟨(hp p hpi).ne_zero⟩
    have hb' := (ZMod.natCast_eq_natCast_iff _ _ _).2 (hb p hpi)
    simpa using heq.trans ((ZMod.natCast_zmod_val _).symm.trans hb'.symm)
  · intro h n hn hc a
    obtain ⟨i, hi, hi'⟩ := h n.primeFactors hc (fun _ h ↦ Nat.prime_of_mem_primeFactors h)
      (fun p ↦ -(a : ZMod p))
    exact ⟨i, hi, (coprime_iff_avoids hn).2 hi'⟩

/-- If every modulus is at least `k+1`, each forbidden class covers at most
one candidate among the first `k+1` indices. -/
theorem avoids_large_classes {k : ℕ} {S : Finset ℕ} (hc : S.card ≤ k)
    (hlarge : ∀ p ∈ S, k < p) (r : (p : ℕ) → ZMod p) :
    ∃ i ≤ k, ∀ p ∈ S, (i : ZMod p) ≠ r p := by
  classical
  by_contra! h
  choose f hf using (fun i : Fin (k+1) ↦ h i (by omega))
  have hcard : Fintype.card (Fin (k+1)) ≤ Fintype.card (↥S) :=
    Fintype.card_le_of_injective (fun i ↦ (⟨f i, (hf i).1⟩ : ↥S)) (by
      intro i j heq
      have e : f i = f j := congrArg Subtype.val heq
      have he : ((i : ℕ) : ZMod (f j)) = ((j : ℕ) : ZMod (f j)) := by
        have hs := (hf i).2
        rw [e] at hs
        exact hs.trans (hf j).2.symm
      have hbound := hlarge (f j) (hf j).1
      exact Fin.ext (((ZMod.natCast_eq_natCast_iff _ _ _).mp he).eq_of_lt_of_lt (by omega) (by omega)))
  simpa using hcard.trans (by simpa using hc : Fintype.card (↥S) ≤ k)

/-- A qualitative uniform bound (enough to justify that the defining infimum
is a minimum). Restrict to one of the two progressions `pj`, `1+pj` to remove
a small prime. -/
theorem avoidsCovers_factorial : ∀ k, AvoidsCovers k ((k+1).factorial) := by
  classical
  intro k
  induction k with
  | zero => intro S hc hp r; exact ⟨0, by decide, by simp_all⟩
  | succ k ih =>
    intro S hc hp r
    by_cases hex : ∃ p ∈ S, p ≤ k+1
    · obtain ⟨p, hps, hpk⟩ := hex
      have hp' := hp p hps
      let t : ℕ := if r p = 0 then 1 else 0
      have : Fact p.Prime := ⟨hp'⟩
      have ht : (t : ZMod p) ≠ r p := by dsimp [t]; split_ifs <;> simp_all [eq_comm]
      have hl : t < p := by dsimp [t]; split_ifs <;> have := hp'.two_le <;> omega
      let r' : (q : ℕ) → ZMod q := fun q ↦ (r q - t) * (p : ZMod q)⁻¹
      obtain ⟨j, hj, hj'⟩ := ih (S.erase p) (by rw [Finset.card_erase_of_mem hps]; omega)
        (fun q hq ↦ hp q (Finset.mem_of_mem_erase hq)) r'
      refine ⟨p * j + t, ?_, fun q hq ↦ ?_⟩
      · rw [Nat.factorial_succ]
        calc
          _ < p * (j+1) := by rw [Nat.mul_add_one]; omega
          _ ≤ _ := Nat.mul_le_mul (by omega) hj
      · by_cases he : q = p
        · subst q; simpa using ht
        · have hcop : Nat.Coprime p q := (Nat.coprime_primes hp' (hp q hq)).mpr (Ne.symm he)
          intro hx
          apply hj' q (Finset.mem_erase.mpr ⟨he, hq⟩)
          simp only [Nat.cast_add, Nat.cast_mul] at hx
          dsimp [r']
          rw [← hx, add_sub_cancel_right, mul_comm (p : ZMod q) _, mul_assoc,
            ZMod.coe_mul_inv_eq_one _ hcop, mul_one]
    · have hh : ∀ p ∈ S, k+1 < p := by simpa only [not_exists, not_and, not_le] using hex
      obtain ⟨i, hi, hi'⟩ := avoids_large_classes hc hh r
      exact ⟨i, lt_of_lt_of_le (by omega : i < k+1+1) (Nat.self_le_factorial _), hi'⟩

theorem jacobsthalFunction_le_iff {k m : ℕ} :
    jacobsthalFunction k ≤ m ↔ AvoidsCovers k m := by
  have ne : {j | IsJacobsthalBound k j}.Nonempty :=
    ⟨(k+1).factorial, (isJacobsthalBound_iff_avoidsCovers _ _).2 (avoidsCovers_factorial k)⟩
  constructor
  · intro hm
    have h : IsJacobsthalBound k (jacobsthalFunction k) := Nat.sInf_mem ne
    intro S hcard hprime r
    obtain ⟨i, hi, hi'⟩ := (isJacobsthalBound_iff_avoidsCovers _ _).1 h S hcard hprime r
    exact ⟨i, hi.trans_le hm, hi'⟩
  · exact fun hm ↦ Nat.sInf_le ((isJacobsthalBound_iff_avoidsCovers _ _).2 hm)

/-- In particular, there is no issue from the infimum of a possibly empty set. -/
theorem jacobsthalFunction_le_factorial (k : ℕ) :
    jacobsthalFunction k ≤ (k+1).factorial :=
  jacobsthalFunction_le_iff.mpr (avoidsCovers_factorial k)

/-- The missing quadratic bound, stated entirely in terms of integer-length
finite covering tests. -/
theorem quadratic_iff_uniform_avoidance :
    (∃ C > (0 : ℝ), ∀ k : ℕ, 0 < k → (jacobsthalFunction k : ℝ) ≤ C * k ^ 2) ↔
      ∃ B : ℕ, 0 < B ∧ ∀ k : ℕ, 0 < k → AvoidsCovers k (B * k ^ 2) := by
  constructor
  · rintro ⟨C, hC, h⟩
    obtain ⟨B, hB⟩ := exists_nat_gt C
    refine ⟨B, by exact_mod_cast lt_trans hC hB, fun k hk ↦ jacobsthalFunction_le_iff.mp ?_⟩
    have hh := (h k hk).trans (mul_le_mul_of_nonneg_right hB.le (sq_nonneg (k : ℝ)))
    exact_mod_cast hh
  · rintro ⟨B, hB, h⟩
    refine ⟨B, by exact_mod_cast hB, ?_⟩
    intro k hk
    exact_mod_cast jacobsthalFunction_le_iff.mpr (h k hk)

/-- The rank/threshold relation between the two functions, including when an
arbitrary number of large primes was allowed in the Jacobsthal definition. -/
theorem avoidsCovers_iff_lt_coverCost (k m : ℕ) :
    AvoidsCovers k m ↔ k < coverCost m := by
  classical
  rw [← not_le, coverCost_le_iff]
  simp [AvoidsCovers, not_exists]

theorem coverCost_le_iff_lt_jacobsthalFunction (k m : ℕ) :
    coverCost m ≤ k ↔ m < jacobsthalFunction k := by
  rw [← not_le, jacobsthalFunction_le_iff, avoidsCovers_iff_lt_coverCost, not_lt]

/-- A quadratic upper bound on gap length is equivalently a square-root
lower bound on optimal covering cost, purely on finite inputs. -/
theorem quadratic_iff_finite_cost_lower :
    (∃ C > (0 : ℝ), ∀ k : ℕ, 0 < k → (jacobsthalFunction k : ℝ) ≤ C * k ^ 2) ↔
      ∃ B : ℕ, 0 < B ∧ ∀ m : ℕ, 0 < m → m < B * coverCost m ^ 2 := by
  rw [quadratic_iff_uniform_avoidance]
  constructor
  · rintro ⟨B,hB,h⟩
    refine ⟨B,hB,fun m hm ↦ ?_⟩
    have hc : 0 < coverCost m := (avoidsCovers_iff_lt_coverCost _ _).mp (by
      intro S hs hp r
      have : S = ∅ := Finset.card_eq_zero.mp (by omega)
      exact ⟨0,hm,by simp [this]⟩)
    have hh := (avoidsCovers_iff_lt_coverCost _ _).mp (h _ hc)
    by_contra! hle
    have := coverCost_mono hle
    omega
  · rintro ⟨B,hB,h⟩
    refine ⟨B,hB,fun k hk ↦ (avoidsCovers_iff_lt_coverCost _ _).2 ?_⟩
    by_contra! hle
    have hm : 0 < B * k ^ 2 := by positivity
    have hlt := h _ hm
    exact hlt.not_ge (Nat.mul_le_mul_left B (Nat.pow_le_pow_left hle 2))

/--
Let $h(k)$ be Jacobsthal's function, defined to as the minimal $m$ such that, if $n$ has at most $k$ prime factors, then in any set of $m$ consecutive integers there exists an integer coprime to $n$. Determine the order of magnitude of $h(k)$. In particular, is it true that $$h(k) \ll k^2?$$
-/
theorem erdos_970 : 
    ∃ C > (0 : ℝ), ∀ k : ℕ, 0 < k → (jacobsthalFunction k : ℝ) ≤ C * k ^ 2 := by
  sorry

end Erdos970

theorem Erdos970.erdos_970.disproof : ¬ (type_of% @Erdos970.erdos_970) := sorry
