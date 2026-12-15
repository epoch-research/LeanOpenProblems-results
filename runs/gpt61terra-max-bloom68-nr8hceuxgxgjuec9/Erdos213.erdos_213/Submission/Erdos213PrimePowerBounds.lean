import Submission.Erdos213ModulusColoring
import Submission.Erdos213GaussianTriangle
import Submission.Erdos213OneSplitSharpness

/-!
# Prime-power and Gaussian split-free restrictions

The first bound follows from the scale-free modulus-6 colouring and needs no
position hypotheses.  The second is sharp in general position but applies only
in characteristic one.  Neither proves an absolute bound for Erdős 213.
-/
namespace Erdos213PrimePowerBounds
open EuclideanGeometry Erdos213ParityResearch Erdos213ParityGap
  Erdos213CharacteristicGap Erdos213ModelHierarchy Erdos213ModulusColoring
  Erdos213GaussianSplit Erdos213GaussianTriangle Erdos213OneSplitSharpness
  Erdos213PrimeRichFamily Erdos213SplitRichFamily
open scoped EuclideanGeometry

/-- We include 1 as a zeroth power, strengthening the stated upper bound. -/
def PrimePowerOrOne (d : ℤ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ ∃ k : ℕ, d = (p : ℤ)^k

lemma six_not_dvd_prime_power (d : ℤ) (h : PrimePowerOrOne d) : ¬ (6 : ℤ) ∣ d := by
  obtain ⟨p,hp,k,rfl⟩ := h
  intro hd
  have h2 : (2 : ℤ) ∣ (p : ℤ)^k := dvd_trans (by norm_num : (2 : ℤ) ∣ 6) hd
  have h3 : (3 : ℤ) ∣ (p : ℤ)^k := dvd_trans (by norm_num : (3 : ℤ) ∣ 6) hd
  have h2p : 2 ∣ p := by exact_mod_cast (Int.prime_two.dvd_of_dvd_pow h2)
  have h3p : 3 ∣ p := by exact_mod_cast (Int.prime_three.dvd_of_dvd_pow h3)
  have hp2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p
  have hp3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3p
  omega

/-- If every nonzero distance is a prime power (or 1), at most nine points
exist. No collinearity or concyclicity hypothesis is needed. -/
theorem prime_power_card_le_nine {S : Set ℝ²} (h : DistanceIntegral S)
    (hpow : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → PrimePowerOrOne (intDist a b)) :
    S.ncard ≤ 9 := by
  have hno : S.Pairwise (fun a b => ¬ (6 : ℤ) ∣ intDist a b) := by
    intro a ha b hb hab
    exact six_not_dvd_prime_power _ (hpow a ha b hb hab)
  have hh := planar_no_multiple_card_bound 6 (by decide) h hno
  simpa [modulusCost] using hh

/-- Characteristic one rules out a triangle all of whose distances are odd. -/
theorem characteristic_one_no_odd_triangle {S : Set ℝ²} (h : DistanceIntegral S)
    (hchar : CharacteristicOne S) : ¬ OddTriangle S intDist := by
  rintro ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩
  obtain ⟨w,hw⟩ := characteristic_one_all_triangles h hchar ha hb hc
  have h8 := congrArg (fun z : ℤ => (z : ZMod 8)) hw
  rw [heron_three_odd _ _ _ hab hac hbc] at h8
  simp only [Int.cast_pow] at h8
  rcases square_mod8_cases (w : ZMod 8) with h0 | h1 | h4
  · rw [h0] at h8
    exact (by decide : (3 : ZMod 8) ≠ 0) h8
  · rw [h1] at h8
    exact (by decide : (3 : ZMod 8) ≠ 1) h8
  · rw [h4] at h8
    exact (by decide : (3 : ZMod 8) ≠ 4) h8

/-- In characteristic one, the odd-distance graph is bipartite. -/
theorem characteristic_one_even_two_coloring {S : Set ℝ²} (h : DistanceIntegral S)
    (hchar : CharacteristicOne S) :
    ∃ color : ℝ² → Fin 2, ∀ a ∈ S, ∀ b ∈ S,
      color a = color b → Even (intDist a b) :=
  gram_two_color_triangle_free S intDist (planar_model h).gram
    (characteristic_one_no_odd_triangle h hchar)

/-- In characteristic one, if every even edge avoids primes 1 mod 4,
there are at most four points in semi-general position. -/
theorem characteristic_one_even_splitfree_card_le_four {S : Set ℝ²} (hf : S.Finite)
    (h : DistanceIntegral S) (hchar : CharacteristicOne S) (htri : NonTrilinear S)
    (hfree : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Even (intDist a b) →
      GaussianSplitFree (intDist a b)) : S.ncard ≤ 4 := by
  classical
  obtain ⟨color,hcolor⟩ := characteristic_one_even_two_coloring h hchar
  let A := hf.toFinset
  let fibers : Fin 2 → Finset ℝ² := fun c => A.filter (fun a => color a = c)
  have hbound (j : Fin 2) : (fibers j).card ≤ 2 := by
    let T : Set ℝ² := {x | x ∈ S ∧ color x = j}
    have hTf : T.Finite := hf.subset (fun _ hx => hx.1)
    have hT : T.ncard ≤ 2 := by
      by_contra hn
      obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ :=
        (Set.two_lt_ncard_iff hTf).mp (by omega)
      have heab : Even (intDist a b) := hcolor a ha.1 b hb.1 (ha.2.trans hb.2.symm)
      have heac : Even (intDist a c) := hcolor a ha.1 c hc.1 (ha.2.trans hc.2.symm)
      have hebc : Even (intDist b c) := hcolor b hb.1 c hc.1 (hb.2.trans hc.2.symm)
      exact no_splitfree_triangle h hchar ha.1 hb.1 hc.1 hab hac hbc
        (htri ha.1 hb.1 hc.1 hab hbc hac)
        (hfree a ha.1 b hb.1 hab heab) (hfree a ha.1 c hc.1 hac heac)
        (hfree b hb.1 c hc.1 hbc hebc)
    have hset : (fibers j : Set ℝ²) = T := by
      ext x
      simp [fibers,A,T]
    have hh : (fibers j : Set ℝ²).ncard ≤ 2 := by rw [hset]; exact hT
    simpa using hh
  have hsum : A.card = ∑ j : Fin 2, (fibers j).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro x hx
    exact Finset.mem_univ _
  have hh : A.card ≤ 4 := by
    rw [hsum]
    calc
      _ ≤ ∑ _j : Fin 2, 2 := by
        apply Finset.sum_le_sum
        intro j _
        exact hbound j
      _ = 4 := by norm_num
  simpa [A, Set.ncard_eq_toFinset_card S hf] using hh

lemma even_prime_power_splitfree (d : ℤ) (h : PrimePowerOrOne d) (heven : Even d) :
    GaussianSplitFree d := by
  obtain ⟨p,hp,k,rfl⟩ := h
  have h2 : (2 : ℤ) ∣ (p : ℤ)^k := even_iff_two_dvd.mp heven
  have h2p : 2 ∣ p := by exact_mod_cast (Int.prime_two.dvd_of_dvd_pow h2)
  have hp2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p
  have hp2' : p = 2 := hp2.symm
  subst p
  intro q hq hq4 hdiv
  have hq2 : (q : ℤ) ∣ 2 := (Nat.prime_iff_prime_int.mp hq).dvd_of_dvd_pow hdiv
  have hq2' : q ∣ 2 := by exact_mod_cast hq2
  have heq := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2'
  omega

/-- In characteristic one, prime-power distances force at most four points
in semi-general position. -/
theorem characteristic_one_prime_power_card_le_four {S : Set ℝ²} (hf : S.Finite)
    (h : DistanceIntegral S) (hchar : CharacteristicOne S) (htri : NonTrilinear S)
    (hpow : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → PrimePowerOrOne (intDist a b)) :
    S.ncard ≤ 4 := by
  apply characteristic_one_even_splitfree_card_le_four hf h hchar htri
  intro a ha b hb hab he
  exact even_prime_power_splitfree _ (hpow a ha b hb hab) he

/-- The previously certified primitive characteristic-one four-point example
attains the even-split-free bound, including no four concyclic. -/
theorem even_splitfree_four_sharp :
    let S := Set.range (point (11 : ℝ))
    S.Finite ∧ S.ncard = 4 ∧ NonTrilinear S ∧
    (∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
    DistanceIntegral S ∧ CharacteristicOne S ∧
    (∀ a ∈ S, ∀ b ∈ S, a ≠ b → Even (intDist a b) → GaussianSplitFree (intDist a b)) := by
  have ht : (4 : ℤ) < 11 := by norm_num
  have hc := genuine_four_with_one_split_prime
  refine ⟨hc.1,hc.2.1,hc.2.2.1,hc.2.2.2.1,hc.2.2.2.2.1,hc.2.2.2.2.2.1,?_⟩
  intro a ha b hb hab he p hp hp4 hdiv
  have hp5 := hc.2.2.2.2.2.2.2.1 a ha b hb hab p hp hp4 hdiv
  obtain ⟨i,rfl⟩ := ha
  obtain ⟨j,rfl⟩ := hb
  have hij : i ≠ j := fun hh => hab (congrArg (point 11) hh)
  have hi : intDist (point (11 : ℝ) i) (point (11 : ℝ) j) = lenInt 11 i j := by
    simpa only [Int.cast_ofNat] using intDist_points 11 ht i j
  rw [hi] at he hdiv
  subst p
  rcases eleven_len_choices i j hij with h88 | h55 | h125 | h84
  · rw [h88] at hdiv
    norm_num at hdiv
  · rw [h55] at he
    norm_num at he
  · rw [h125] at he
    norm_num at he
  · rw [h84] at hdiv
    norm_num at hdiv

#print axioms six_not_dvd_prime_power
#print axioms prime_power_card_le_nine
#print axioms characteristic_one_no_odd_triangle
#print axioms characteristic_one_even_two_coloring
#print axioms characteristic_one_even_splitfree_card_le_four
#print axioms characteristic_one_prime_power_card_le_four
#print axioms even_splitfree_four_sharp
end Erdos213PrimePowerBounds
