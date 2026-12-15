import Submission.Spec
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Nat.ChineseRemainder

/-!
# Pairwise coprime values in intervals (Erdős 970)

This file proves only reductions and small examples.  In particular, it does not
assert the unproved uniform square-root packing hypothesis.  It does not use
either of the `sorry`-backed assertions in `Submission.Spec`.
-/

namespace Erdos970Packing

open Erdos970

/-- `s` consists of distinct offsets, not just a list in which `1` may repeat. -/
def IntPacking (N : ℕ) (a : ℤ) (s : Finset ℕ) : Prop :=
  (∀ i ∈ s, i < N) ∧
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (a + i).natAbs.Coprime (a + j).natAbs

/-- The proposed uniform square-root packing assertion, stated explicitly as a
hypothesis, with integer starts and cardinality counting distinct offsets. -/
def UniformSquareRootPacking : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, ∀ a : ℤ, ∃ s : Finset ℕ,
    IntPacking N a s ∧ c * Real.sqrt N ≤ s.card

/-- Among pairwise-coprime values, every bad value consumes a distinct prime
factor of the positive modulus. This is the quantitative form of pigeonhole. -/
theorem card_noncoprime_le_primeFactors (n : ℕ) (hn : n ≠ 0)
    (s : Finset ℕ) (v : ℕ → ℕ)
    (hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (v i).Coprime (v j)) :
    (s.filter fun i => ¬ (v i).Coprime n).card ≤ n.primeFactors.card := by
  classical
  let bad := s.filter fun i => ¬ (v i).Coprime n
  have each_prime (i : ↥bad) : ∃ p ∈ n.primeFactors, p ∣ v i.1 := by
    have hi : ¬ (v i.1).Coprime n := (Finset.mem_filter.mp i.2).2
    obtain ⟨p, hp, hpv, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hi
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpn, hn⟩, hpv⟩
  choose p hp_mem hp_div using each_prime
  have pinj : Function.Injective p := by
    intro i j heq
    by_contra hne
    have hvalne : i.1 ≠ j.1 := by
      intro hv
      exact hne (Subtype.ext hv)
    have hprime := Nat.prime_of_mem_primeFactors (hp_mem i)
    have hpj : p i ∣ v j.1 := by simpa [heq] using hp_div j
    exact (Nat.not_coprime_of_dvd_of_dvd hprime.one_lt (hp_div i) hpj)
      (hpair i.1 (Finset.mem_filter.mp i.2).1 j.1 (Finset.mem_filter.mp j.2).1 hvalne)
  have hc := Fintype.card_le_of_injective
    (fun i : ↥bad => (⟨p i, hp_mem i⟩ : ↥n.primeFactors))
    (by
      intro i j heq
      exact pinj (congrArg Subtype.val heq))
  simpa [bad] using hc

/-- A coprime packing of size `s.card` supplies at least
`s.card - n.primeFactors.card` values coprime to the modulus. -/
theorem card_packing_le_good_add_primeFactors (n : ℕ) (hn : n ≠ 0)
    (s : Finset ℕ) (v : ℕ → ℕ)
    (hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (v i).Coprime (v j)) :
    s.card ≤ (s.filter fun i => (v i).Coprime n).card + n.primeFactors.card := by
  classical
  have hbad := card_noncoprime_le_primeFactors n hn s v hpair
  have hsplit := Finset.card_filter_add_card_filter_not (s := s) (fun i => (v i).Coprime n)
  omega


/-- A prime covering of the values bounds every pairwise-coprime packing.
This is useful for turning long Jacobsthal coverings into genuine packing
obstructions, even though the known coverings are not long enough to refute
the square-root hypothesis. -/
theorem packing_card_le_prime_cover (n : ℕ) (hn : n ≠ 0)
    (s : Finset ℕ) (v : ℕ → ℕ)
    (hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (v i).Coprime (v j))
    (hcover : ∀ i ∈ s, ¬ (v i).Coprime n) :
    s.card ≤ n.primeFactors.card := by
  classical
  have hbad := card_noncoprime_le_primeFactors n hn s v hpair
  have heq : (s.filter fun i => ¬ (v i).Coprime n) = s :=
    Finset.filter_true_of_mem hcover
  rwa [heq] at hbad

/-- Pigeonhole for a genuine finite packing; the member `0` and signed values
are handled by `natAbs` just as in the supplied specification. -/
theorem bound_of_intPacking {k N : ℕ}
    (h : ∀ a : ℤ, ∃ s : Finset ℕ, IntPacking N a s ∧ k + 1 ≤ s.card) :
    IsJacobsthalBound k N := by
  classical
  intro n hn hncard a
  obtain ⟨s, ⟨hslt, hspair⟩, hscard⟩ := h a
  have hcount := card_packing_le_good_add_primeFactors n (ne_of_gt hn) s
    (fun i : ℕ => (a + (i : ℤ)).natAbs) hspair
  have hpositive : 0 < (s.filter fun i : ℕ => (a + (i : ℤ)).natAbs.Coprime n).card := by
    omega
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hpositive
  have hmem := Finset.mem_filter.mp hi
  exact ⟨i, hslt i hmem.1, hmem.2⟩

/-- The requested implication is verified, conditional on the packing theorem.
No assumption is made here that `UniformSquareRootPacking` is true. -/
theorem spec_of_uniformSquareRootPacking (h : UniformSquareRootPacking) :
    (type_of% @Erdos970.erdos_970) := by
  obtain ⟨c, hc, hp⟩ := h
  obtain ⟨B, hB⟩ := exists_nat_gt (1 / c)
  have hBc : 1 < c * (B : ℝ) := by
    have h' : 1 < (B : ℝ) * c := (div_lt_iff₀ hc).mp hB
    linarith
  have hBpos : 0 < B := by
    by_contra hneg
    have hzero : B = 0 := by omega
    norm_num [hzero] at hBc
  let C : ℝ := 4 * (B : ℝ) ^ 2
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro k hk
  let N : ℕ := (B * (2 * k)) ^ 2
  have hroot : Real.sqrt (N : ℝ) = (B : ℝ) * (2 * (k : ℝ)) := by
    dsimp [N]
    push_cast
    rw [Real.sqrt_sq (by positivity)]
  have hNk : (k + 1 : ℝ) ≤ c * Real.sqrt (N : ℝ) := by
    rw [hroot]
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  have hbound : IsJacobsthalBound k N := by
    apply bound_of_intPacking
    intro a
    obtain ⟨s, hs, hsbound⟩ := hp N a
    refine ⟨s, hs, ?_⟩
    have hreal : (k + 1 : ℝ) ≤ (s.card : ℝ) := le_trans hNk hsbound
    exact_mod_cast hreal
  have hN : jacobsthalFunction k ≤ N := Nat.sInf_le hbound
  calc
    (jacobsthalFunction k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    _ = C * (k : ℝ) ^ 2 := by dsimp [N, C]; push_cast; ring

/-- Pairwise-coprime *differences* say nothing like pairwise-coprime
*values*: offsets `0,2,5` have pairwise-coprime positive differences,
while translating by 10 makes all three values pairwise non-coprime. -/
theorem difference_triangle_counterexample :
    (Nat.Coprime 2 3 ∧ Nat.Coprime 2 5 ∧ Nat.Coprime 3 5) ∧
    (¬ Nat.Coprime 10 12 ∧ ¬ Nat.Coprime 10 15 ∧ ¬ Nat.Coprime 12 15) := by
  norm_num [Nat.Coprime]

/-- For distinct offsets in a length-`N` interval, a common prime is
strictly smaller than `N`: it divides their positive difference. -/
theorem conflict_iff_small_prime (a N i j : ℕ) (hi : i < N) (hj : j < N)
    (hij : i ≠ j) :
    ¬ (a + i).Coprime (a + j) ↔
      ∃ p : ℕ, p < N ∧ p.Prime ∧ p ∣ a + i ∧ p ∣ a + j := by
  constructor
  · intro h
    obtain ⟨p, hp, hpi, hpj⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hpN : p < N := by
      rcases lt_or_gt_of_ne hij with hij' | hji'
      · have hdvd : p ∣ j - i := by
          have hsub := Nat.dvd_sub hpj hpi
          have heq : (a + j) - (a + i) = j - i := by omega
          rwa [heq] at hsub
        have hp_le := Nat.le_of_dvd (by omega : 0 < j - i) hdvd
        omega
      · have hdvd : p ∣ i - j := by
          have hsub := Nat.dvd_sub hpi hpj
          have heq : (a + i) - (a + j) = i - j := by omega
          rwa [heq] at hsub
        have hp_le := Nat.le_of_dvd (by omega : 0 < i - j) hdvd
        omega
    exact ⟨p, hpN, hp, hpi, hpj⟩
  · rintro ⟨p, _, hp, hpi, hpj⟩
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpi hpj

/-- The same finite-prime criterion holds even when an interval contains
negative values or zero. -/
theorem int_conflict_iff_small_prime (a : ℤ) (N i j : ℕ) (hi : i < N) (hj : j < N)
    (hij : i ≠ j) :
    ¬ (a + i).natAbs.Coprime (a + j).natAbs ↔
      ∃ p : ℕ, p < N ∧ p.Prime ∧ p ∣ (a + i).natAbs ∧ p ∣ (a + j).natAbs := by
  constructor
  · intro h
    obtain ⟨p, hp, hpi, hpj⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hpiI : (p : ℤ) ∣ a + (i : ℤ) := Int.natCast_dvd.mpr hpi
    have hpjI : (p : ℤ) ∣ a + (j : ℤ) := Int.natCast_dvd.mpr hpj
    have hdiffI : (p : ℤ) ∣ (j : ℤ) - (i : ℤ) := by
      have hsub := dvd_sub hpjI hpiI
      have heq : (a + (j : ℤ)) - (a + (i : ℤ)) = (j : ℤ) - (i : ℤ) := by ring
      rwa [heq] at hsub
    have hdiff : p ∣ ((j : ℤ) - (i : ℤ)).natAbs := Int.natCast_dvd.mp hdiffI
    have hdiffpos : 0 < ((j : ℤ) - (i : ℤ)).natAbs := by
      apply Int.natAbs_pos.mpr
      intro heq
      have : (j : ℤ) = (i : ℤ) := by linarith
      have : j = i := by exact_mod_cast this
      exact hij this.symm
    have hpN : p < N := lt_of_le_of_lt (Nat.le_of_dvd hdiffpos hdiff)
      (Int.natAbs_coe_sub_coe_lt_of_lt hj hi)
    exact ⟨p, hpN, hp, hpi, hpj⟩
  · rintro ⟨p, _, hp, hpi, hpj⟩
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpi hpj

/-- Every assignment of one residue to every prime `< N` is realizable by
one natural start. The proof is the finite Chinese remainder theorem. -/
theorem residue_assignment_realized (N : ℕ) (r : ℕ → ℕ) :
    ∃ a : ℕ, ∀ p : ℕ, p < N → p.Prime → ∀ i : ℕ,
      (p ∣ a + i ↔ p ∣ r p + i) := by
  classical
  let s := Nat.primesBelow N
  have hs : ∀ p ∈ s, p.Prime := fun _ hp => Nat.prime_of_mem_primesBelow hp
  have hne : ∀ p ∈ s, id p ≠ 0 := fun p hp => (hs p hp).ne_zero
  have hpw : (s : Set ℕ).Pairwise (Function.onFun Nat.Coprime id) := by
    intro p hp q hq hpq
    exact (Nat.coprime_primes (hs p hp) (hs q hq)).mpr hpq
  let a := Nat.chineseRemainderOfFinset r id s hne hpw
  refine ⟨a, ?_⟩
  intro p hpN hp i
  have hps : p ∈ s := Nat.mem_primesBelow.mpr ⟨hpN, hp⟩
  have hmod : ((a : ℕ) + i) ≡ (r p + i) [MOD p] := (a.property p hps).add_right i
  exact hmod.dvd_iff dvd_rfl

/-- The conflict graph of every integer-start interval is realized by a
nonnegative-start interval of the same length, even across zero. -/
theorem int_graph_realized_as_nat (N : ℕ) (a : ℤ) :
    ∃ b : ℕ, ∀ i : ℕ, i < N → ∀ j : ℕ, j < N → i ≠ j →
      ((a + i).natAbs.Coprime (a + j).natAbs ↔ (b + i).Coprime (b + j)) := by
  classical
  let r : ℕ → ℕ := fun p => (a % (p : ℤ)).toNat
  obtain ⟨b, hb⟩ := residue_assignment_realized N r
  have hdvd (p : ℕ) (hpN : p < N) (hp : p.Prime) (i : ℕ) :
      p ∣ (a + i).natAbs ↔ p ∣ b + i := by
    have hpz : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hr : ((r p : ℕ) : ℤ) = a % (p : ℤ) := by
      dsimp [r]
      exact Int.toNat_of_nonneg (Int.emod_nonneg a hpz)
    have hmod : a ≡ (r p : ℤ) [ZMOD (p : ℤ)] := by
      rw [hr]
      exact (Int.mod_modEq a (p : ℤ)).symm
    calc
      p ∣ (a + i).natAbs ↔ (p : ℤ) ∣ a + (i : ℤ) := Int.natCast_dvd.symm
      _ ↔ (p : ℤ) ∣ (r p : ℤ) + (i : ℤ) := (hmod.add_right (i : ℤ)).dvd_iff
      _ ↔ p ∣ r p + i := by simp only [← Int.natCast_add, Int.natCast_dvd_natCast]
      _ ↔ p ∣ b + i := (hb p hpN hp i).symm
  refine ⟨b, ?_⟩
  intro i hi j hj hij
  apply not_iff_not.mp
  rw [int_conflict_iff_small_prime a N i j hi hj hij,
    conflict_iff_small_prime b N i j hi hj hij]
  constructor
  · rintro ⟨p, hpN, hp, hpi, hpj⟩
    exact ⟨p, hpN, hp, (hdvd p hpN hp i).mp hpi, (hdvd p hpN hp j).mp hpj⟩
  · rintro ⟨p, hpN, hp, hpi, hpj⟩
    exact ⟨p, hpN, hp, (hdvd p hpN hp i).mpr hpi, (hdvd p hpN hp j).mpr hpj⟩

/-- Thus the proposed natural-start and all-integer-start packing theorems
are equivalent, without losing a constant. -/
theorem natural_uniformPacking_iff :
    (∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, ∀ a : ℕ, ∃ s : Finset ℕ,
      (∀ i ∈ s, i < N) ∧
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → (a + i).Coprime (a + j)) ∧
      c * Real.sqrt N ≤ s.card) ↔ UniformSquareRootPacking := by
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, ?_⟩
    intro N a
    obtain ⟨b, hb⟩ := int_graph_realized_as_nat N a
    obtain ⟨s, hslt, hsp, hsc⟩ := h N b
    refine ⟨s, ⟨hslt, ?_⟩, hsc⟩
    intro i his j hjs hij
    exact (hb i (hslt i his) j (hslt j hjs) hij).mpr (hsp i his j hjs hij)
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, ?_⟩
    intro N a
    obtain ⟨s, ⟨hslt, hsp⟩, hsc⟩ := h N (a : ℤ)
    refine ⟨s, hslt, ?_, hsc⟩
    intro i his j hjs hij
    simpa only [← Int.natCast_add, Int.natAbs_natCast] using hsp i his j hjs hij

/-- A residue-level packing is an independent set in the graph whose
`p`-cliques are the offsets satisfying `p ∣ r p + i`. -/
def ResiduePacking (N : ℕ) (r : ℕ → ℕ) (s : Finset ℕ) : Prop :=
  (∀ i ∈ s, i < N) ∧ ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ p : ℕ,
    p < N → p.Prime → ¬ (p ∣ r p + i ∧ p ∣ r p + j)

/-- Exact finite reduction. In one direction CRT realizes arbitrary residues;
in the other, the conflict graph of an integer interval has a natural start. -/
theorem residuePacking_iff_intPacking (N t : ℕ) :
    (∀ r : ℕ → ℕ, ∃ s : Finset ℕ, ResiduePacking N r s ∧ t ≤ s.card) ↔
    (∀ a : ℤ, ∃ s : Finset ℕ, IntPacking N a s ∧ t ≤ s.card) := by
  constructor
  · intro h a
    obtain ⟨b, hb⟩ := int_graph_realized_as_nat N a
    obtain ⟨s, ⟨hslt, hsres⟩, hscard⟩ := h (fun _ => b)
    refine ⟨s, ⟨hslt, ?_⟩, hscard⟩
    intro i his j hjs hij
    apply (hb i (hslt i his) j (hslt j hjs) hij).mpr
    by_contra hnot
    obtain ⟨p, hpN, hp, hpi, hpj⟩ :=
      (conflict_iff_small_prime b N i j (hslt i his) (hslt j hjs) hij).mp hnot
    exact hsres i his j hjs hij p hpN hp ⟨hpi, hpj⟩
  · intro h r
    obtain ⟨b, hb⟩ := residue_assignment_realized N r
    obtain ⟨s, ⟨hslt, hspair⟩, hscard⟩ := h (b : ℤ)
    refine ⟨s, ⟨hslt, ?_⟩, hscard⟩
    intro i his j hjs hij p hpN hp hdiv
    have hnon : ¬ (b + i).Coprime (b + j) :=
      Nat.not_coprime_of_dvd_of_dvd hp.one_lt
        ((hb p hpN hp i).mpr hdiv.1) ((hb p hpN hp j).mpr hdiv.2)
    apply hnon
    simpa only [← Int.natCast_add, Int.natAbs_natCast] using hspair i his j hjs hij


/-- An unconditional elementary packing: if `D` is the product of primes at
most `k`, then every interval of length `(k+1)D` contains `k+1` *distinct*
pairwise-coprime integer values. This is much weaker than square root. -/
theorem primorial_length_packing (k : ℕ) (a : ℤ) :
    ∃ s : Finset ℕ, IntPacking ((k + 1) * primorial k) a s ∧ k + 1 = s.card := by
  classical
  let D := primorial k
  have hDposN : 0 < D := primorial_pos k
  have hDpos : 0 < (D : ℤ) := by exact_mod_cast hDposN
  let b : ℕ := ((1 - a) % (D : ℤ)).toNat
  have hbcast : (b : ℤ) = (1 - a) % (D : ℤ) := by
    dsimp [b]
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hDpos))
  have hblt : b < D := by
    have hh : (b : ℤ) < (D : ℤ) := by
      rw [hbcast]
      exact Int.emod_lt_of_pos _ hDpos
    exact_mod_cast hh
  let f : ℕ → ℕ := fun t => b + t * D
  let x : ℕ → ℤ := fun t => a + (f t : ℤ)
  have hf_inj : Function.Injective f := by
    intro t u htu
    have hm : t * D = u * D := by dsimp [f] at htu; omega
    exact Nat.eq_of_mul_eq_mul_right hDposN hm
  have hf_lt (t : ℕ) (ht : t < k + 1) : f t < (k + 1) * D := by
    dsimp [f]
    have hmul : t * D ≤ k * D := Nat.mul_le_mul_right D (by omega)
    nlinarith
  have hxmod (t : ℕ) : x t ≡ 1 [ZMOD (D : ℤ)] := by
    have hbase : a + (b : ℤ) ≡ 1 [ZMOD (D : ℤ)] := by
      have hh := (Int.mod_modEq (1 - a) (D : ℤ)).add_left a
      simpa [hbcast] using hh
    have hmul : ((t : ℕ) : ℤ) * (D : ℤ) ≡ 0 [ZMOD (D : ℤ)] := by
      apply Int.modEq_zero_iff_dvd.mpr
      exact ⟨(t : ℤ), by ring⟩
    have hh := hbase.add hmul
    simpa [x, f, Int.natCast_add, Int.natCast_mul, add_assoc] using hh
  have hxpair (t u : ℕ) (ht : t < k + 1) (hu : u < k + 1) (htu : t ≠ u) :
      (x t).natAbs.Coprime (x u).natAbs := by
    by_contra hc
    obtain ⟨p, hp, hpt, hpu⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hp_gt : k < p := by
      by_contra h
      have hp_le : p ≤ k := Nat.le_of_not_gt h
      have hpD : (p : ℤ) ∣ (D : ℤ) := by
        exact_mod_cast (hp.dvd_primorial_iff.mpr hp_le)
      have hx1 : x t ≡ 1 [ZMOD (p : ℤ)] := (hxmod t).of_dvd hpD
      have hx0 : x t ≡ 0 [ZMOD (p : ℤ)] :=
        Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd.mpr hpt)
      have hp1 : (p : ℤ) ∣ (1 : ℤ) := by
        have hh := (hx0.symm.trans hx1).dvd
        simpa using hh
      have hp1N : p ∣ 1 := by exact_mod_cast hp1
      exact hp.not_dvd_one hp1N
    have hpnotD : ¬ p ∣ D := by
      intro hpD
      exact (not_le_of_gt hp_gt) (hp.dvd_primorial_iff.mp hpD)
    have hpcop : p.Coprime D := hp.coprime_iff_not_dvd.mpr hpnotD
    have ht0 : x t ≡ 0 [ZMOD (p : ℤ)] :=
      Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd.mpr hpt)
    have hu0 : x u ≡ 0 [ZMOD (p : ℤ)] :=
      Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd.mpr hpu)
    have hmulI : ((t : ℕ) : ℤ) * (D : ℤ) ≡ ((u : ℕ) : ℤ) * (D : ℤ)
        [ZMOD (p : ℤ)] := by
      apply Int.ModEq.add_left_cancel' (a + (b : ℤ))
      simpa [x, f, Int.natCast_add, Int.natCast_mul, add_assoc] using ht0.trans hu0.symm
    have hmulN : t * D ≡ u * D [MOD p] := by
      apply Int.natCast_modEq_iff.mp
      simpa only [Int.natCast_mul] using hmulI
    have htuN : t ≡ u [MOD p] := Nat.ModEq.cancel_right_of_coprime hpcop hmulN
    apply htu
    exact htuN.eq_of_lt_of_lt (by omega) (by omega)
  let s : Finset ℕ := (Finset.range (k + 1)).image f
  refine ⟨s, ⟨?_, ?_⟩, ?_⟩
  · intro i hi
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hi
    exact hf_lt t (Finset.mem_range.mp ht)
  · intro i hi j hj hij
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hj
    have htu : t ≠ u := fun heq => hij (congrArg f heq)
    exact hxpair t u (Finset.mem_range.mp ht) (Finset.mem_range.mp hu) htu
  · simp only [s, Finset.card_image_of_injective _ hf_inj, Finset.card_range]

/-- `D = primorial k ≤ 4^k` and `k+1 ≤ 2^k`. -/
theorem primorial_length_le_eight_pow (k : ℕ) :
    (k + 1) * primorial k ≤ 8 ^ k := by
  have htwo : k + 1 ≤ 2 ^ k := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      have hpos : 0 < (2 : ℕ) ^ k := by positivity
      simp only [pow_succ]
      nlinarith
  calc
    (k + 1) * primorial k ≤ 2 ^ k * 4 ^ k :=
      Nat.mul_le_mul htwo (primorial_le_four_pow k)
    _ = 8 ^ k := by rw [← mul_pow]; norm_num

/-- Explicit elementary all-integer packing of size `floor(log_8 N)+1`.
This theorem is unconditional and is not the square-root assertion. -/
theorem logarithmic_packing (N : ℕ) (hN : N ≠ 0) (a : ℤ) :
    ∃ s : Finset ℕ, IntPacking N a s ∧ Nat.log 8 N + 1 = s.card := by
  let k := Nat.log 8 N
  have hle : (k + 1) * primorial k ≤ N :=
    (primorial_length_le_eight_pow k).trans (Nat.pow_log_le_self 8 hN)
  obtain ⟨s, ⟨hslt, hspair⟩, hcard⟩ := primorial_length_packing k a
  exact ⟨s, ⟨fun i hi => lt_of_lt_of_le (hslt i hi) hle, hspair⟩, hcard⟩

/-- A purely numerical target for removing McNew's logarithmic loss.  If `R` is
`√N`, `L` is `log N`, `v` counts rough vertices, and `e` counts conflict edges,
then the stated lower bound for `v` and *relative* upper bound for `e`, together
with Turán's independence bound, would give a constant times `√N`.  The relative
edge bound is a hypothesis here; this lemma does not prove it. -/
theorem turan_ratio_if_relative_edge_bound
    (A B R L v e : ℝ)
    (hB : 0 ≤ B) (hR : 0 < R) (hv : 0 < v) (he : 0 ≤ e)
    (hV : A * R ^ 2 ≤ v * L ^ 2)
    (hE : e * L ^ 2 ≤ B * v * R)
    (hscale : L ^ 2 ≤ R) :
    A * R / (1 + 2 * B) ≤ v ^ 2 / (v + 2 * e) := by
  have h1 : 0 < 1 + 2 * B := by positivity
  have h2 : 0 < v + 2 * e := by positivity
  apply (div_le_div_iff₀ h1 h2).mpr
  have hV' := mul_le_mul_of_nonneg_right hV (le_of_lt h2)
  have hE' := mul_le_mul_of_nonneg_left hE (show 0 ≤ 2 * v by positivity)
  have hscale' := mul_le_mul_of_nonneg_left hscale (sq_nonneg v)
  have hb : A * R ^ 2 * (v + 2 * e) ≤ (1 + 2 * B) * v ^ 2 * R := by
    nlinarith [hV', hE', hscale']
  apply (mul_le_mul_iff_left₀ hR).mp
  nlinarith [hb]

#print axioms turan_ratio_if_relative_edge_bound
#print axioms primorial_length_packing
#print axioms primorial_length_le_eight_pow
#print axioms logarithmic_packing
#print axioms card_noncoprime_le_primeFactors
#print axioms card_packing_le_good_add_primeFactors
#print axioms packing_card_le_prime_cover
#print axioms bound_of_intPacking
#print axioms spec_of_uniformSquareRootPacking
#print axioms difference_triangle_counterexample
#print axioms conflict_iff_small_prime
#print axioms int_conflict_iff_small_prime
#print axioms residue_assignment_realized
#print axioms int_graph_realized_as_nat
#print axioms natural_uniformPacking_iff
#print axioms residuePacking_iff_intPacking

end Erdos970Packing
