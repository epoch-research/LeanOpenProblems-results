import Submission.Erdos213OddPrime
import Submission.Erdos213TwoColoring

/-! Modulus-independent hierarchical colouring of integral distance sets. -/
namespace Erdos213ModulusColoring
open Erdos213ParityResearch Erdos213ModelHierarchy Erdos213OddPrime Erdos213TwoColoring
open scoped EuclideanGeometry

/-- First colour by the odd part and then by the 2-adic part. -/
theorem matrix_mixed_colorable {α : Type*} (m k : ℕ) (hm : Odd m)
    (S : Set α) (d : α → α → ℤ) (M : Model S d) (N : MatrixModel S d) :
    ∃ color : α → Fin (m*coveringCost k), ∀ a ∈ S, ∀ b ∈ S,
      color a = color b → ((m : ℤ)*(2 : ℤ)^k) ∣ d a b := by
  classical
  obtain ⟨c,hc⟩ := matrix_odd_modulus_colorable m hm S d N
  let fiber : Fin m → Set α := fun j => {x | x ∈ S ∧ c x = j}
  let q : α → α → ℤ := fun a b => d a b/(m : ℤ)
  have hmz : (m : ℤ) ≠ 0 := by exact_mod_cast (ne_of_gt hm.pos)
  have exNext (j : Fin m) :
      ∃ color : α → Fin (coveringCost k), ∀ a ∈ fiber j, ∀ b ∈ fiber j,
        color a = color b → (2 : ℤ)^k ∣ q a b := by
    have hfiber : fiber j ⊆ S := fun _ hx => hx.1
    have hdiv : ∀ a ∈ fiber j, ∀ b ∈ fiber j, (m : ℤ) ∣ d a b := by
      intro a ha b hb
      exact hc a ha.1 b hb.1 (ha.2.trans hb.2.symm)
    have hq : Model (fiber j) q := (M.restrict hfiber).divide (m : ℤ) hmz hdiv
    exact (two_power_coloring_pair k).1 (fiber j) q hq
  choose next hnext using exNext
  refine ⟨fun a => finProdFinEquiv (c a,next (c a) a), ?_⟩
  intro a ha b hb he
  have hpairs := finProdFinEquiv.injective he
  have heHead : c a = c b := congrArg Prod.fst hpairs
  have heTail : next (c a) a = next (c b) b := congrArg Prod.snd hpairs
  have haF : a ∈ fiber (c a) := ⟨ha,rfl⟩
  have hbF : b ∈ fiber (c a) := ⟨hb,heHead.symm⟩
  have heTail' : next (c a) a = next (c a) b := by simpa [heHead] using heTail
  obtain ⟨v,hv⟩ := hnext (c a) a haF b hbF heTail'
  refine ⟨v, ?_⟩
  calc
    d a b = (d a b/(m : ℤ))*(m : ℤ) := (Int.ediv_mul_cancel (hc a ha b hb heHead)).symm
    _ = ((m : ℤ)*(2 : ℤ)^k)*v := by change q a b*(m : ℤ) = _; rw [hv]; ring

/-- If the 2-adic exponent is not one, the number of colours equals the modulus. -/
theorem matrix_regular_modulus_colorable {α : Type*} (m k : ℕ) (hm : Odd m)
    (hk : k ≠ 1) (S : Set α) (d : α → α → ℤ) (M : Model S d) (N : MatrixModel S d) :
    ∃ color : α → Fin (2^k*m), ∀ a ∈ S, ∀ b ∈ S,
      color a = color b → ((2^k*m : ℕ) : ℤ) ∣ d a b := by
  have hcost : coveringCost k = 2^k := by
    cases k with
    | zero => rfl
    | succ k =>
      cases k with
      | zero => exact False.elim (hk rfl)
      | succ k => rfl
  have hh := matrix_mixed_colorable m k hm S d M N
  rw [hcost, Nat.mul_comm m (2^k)] at hh
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm] using hh

/-- The only exceptional residue class has a factor-three colouring for its
2-adic first level, hence cost 3m for modulus 2m. -/
theorem matrix_twice_odd_colorable {α : Type*} (m : ℕ) (hm : Odd m)
    (S : Set α) (d : α → α → ℤ) (M : Model S d) (N : MatrixModel S d) :
    ∃ color : α → Fin (3*m), ∀ a ∈ S, ∀ b ∈ S,
      color a = color b → ((2*m : ℕ) : ℤ) ∣ d a b := by
  have hh := matrix_mixed_colorable m 1 hm S d M N
  have hcost : m*coveringCost 1 = 3*m := by simp [coveringCost, mul_comm]
  rw [hcost] at hh
  simpa [mul_comm] using hh

def modulusCost (n : ℕ) : ℕ := if n % 4 = 2 then 3*(n/2) else n

/-- A clean modulus-only form, including the necessary exception at 2 mod 4. -/
theorem matrix_modulus_colorable {α : Type*} (n : ℕ) (hn : n ≠ 0)
    (S : Set α) (d : α → α → ℤ) (M : Model S d) (N : MatrixModel S d) :
    ∃ color : α → Fin (modulusCost n), ∀ a ∈ S, ∀ b ∈ S,
      color a = color b → (n : ℤ) ∣ d a b := by
  obtain ⟨k,m,hm,heq⟩ := Nat.exists_eq_two_pow_mul_odd hn
  by_cases hk : k = 1
  · subst k
    have hn2 : n = 2*m := by simpa using heq
    have hm2 : m % 2 = 1 := Nat.odd_iff.mp hm
    have hnmod : n % 4 = 2 := by rw [hn2]; omega
    have hndiv : n / 2 = m := by rw [hn2]; omega
    have hh := matrix_twice_odd_colorable m hm S d M N
    rw [modulusCost, if_pos hnmod, hndiv, hn2]
    exact hh
  · have hnmod : n % 4 ≠ 2 := by
      cases k with
      | zero =>
        have hm2 : m % 2 = 1 := Nat.odd_iff.mp hm
        have hne : n = m := by simpa using heq
        have hn2 : n % 2 = 1 := by simpa [hne] using hm2
        omega
      | succ k =>
        cases k with
        | zero => exact False.elim (hk rfl)
        | succ k =>
          have hfour : 4 ∣ n := by
            rw [heq]
            have hp : (2 : ℕ)^2 ∣ 2^(k+2) := Nat.pow_dvd_pow 2 (by omega)
            exact dvd_mul_of_dvd_left (by simpa using hp) m
          have hmod := Nat.dvd_iff_mod_eq_zero.mp hfour
          omega
    have hh := matrix_regular_modulus_colorable m k hm hk S d M N
    rw [modulusCost, if_neg hnmod, heq]
    exact hh

/-- Scale-free colour bound for arbitrary planar integral-distance sets. -/
theorem planar_modulus_colorable (n : ℕ) (hn : n ≠ 0) {S : Set ℝ²}
    (h : DistanceIntegral S) :
    ∃ color : ℝ² → Fin (modulusCost n), ∀ a ∈ S, ∀ b ∈ S,
      color a = color b → (n : ℤ) ∣ intDist a b :=
  matrix_modulus_colorable n hn S intDist (planar_model h) (planar_matrix_model h)

/-- If no nonzero distance is divisible by n, at most modulusCost(n) points
can occur.  This is unconditional but grows with n. -/
theorem planar_no_multiple_card_bound (n : ℕ) (hn : n ≠ 0) {S : Set ℝ²}
    (h : DistanceIntegral S)
    (hdiv : S.Pairwise (fun a b => ¬ (n : ℤ) ∣ intDist a b)) :
    S.ncard ≤ modulusCost n := by
  obtain ⟨color,hc⟩ := planar_modulus_colorable n hn h
  have hinj : Set.InjOn color S := by
    intro a ha b hb he
    by_contra hab
    exact (hdiv ha hb hab) (hc a ha b hb he)
  have hh := Set.ncard_le_ncard_of_injOn color (t := Set.univ) (by simp) hinj
  simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using hh


/-- Every sufficiently large set has a nonzero edge divisible by n. -/
theorem divisible_edge_of_card_gt (n : ℕ) (hn : n ≠ 0) {S : Set ℝ²}
    (h : DistanceIntegral S) (hbig : modulusCost n < S.ncard) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ (n : ℤ) ∣ intDist a b := by
  classical
  by_contra hnedge
  have hpair : S.Pairwise (fun a b => ¬ (n : ℤ) ∣ intDist a b) := by
    intro a ha b hb hab hdiv
    exact hnedge ⟨a,ha,b,hb,hab,hdiv⟩
  have hbound := planar_no_multiple_card_bound n hn h hpair
  omega

/-- In every integral-distance set with at least four points, every prime
below the point count divides at least one (possibly different) distance. -/
theorem each_small_prime_divides_an_edge {S : Set ℝ²} (h : DistanceIntegral S)
    (hfour : 4 ≤ S.ncard) (p : ℕ) (hp : p.Prime) (hsmall : p < S.ncard) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ (p : ℤ) ∣ intDist a b := by
  have hcost : modulusCost p < S.ncard := by
    by_cases htwo : p = 2
    · subst p
      simp [modulusCost]
      omega
    · have hodd : p % 2 = 1 := by
        rcases hp.eq_two_or_odd with he | he
        · exact False.elim (htwo he)
        · exact he
      have hmod : p % 4 ≠ 2 := by omega
      simpa [modulusCost, hmod] using hsmall
  exact divisible_edge_of_card_gt p hp.ne_zero h hcost

/-- Pigeonhole consequence of the full colouring, with the loss made explicit. -/
theorem planar_large_modulus_subset (n : ℕ) (hn : n ≠ 0) {S : Set ℝ²}
    (hf : S.Finite) (h : DistanceIntegral S) :
    ∃ T : Set ℝ², T ⊆ S ∧ T.Finite ∧ S.ncard ≤ modulusCost n*T.ncard ∧
      ∀ a ∈ T, ∀ b ∈ T, (n : ℤ) ∣ intDist a b := by
  classical
  have hpos : 0 < modulusCost n := by
    by_cases hm : n % 4 = 2
    · have hdiv : 0 < n/2 := by omega
      simp [modulusCost,hm]
      omega
    · simpa [modulusCost,hm] using Nat.pos_of_ne_zero hn
  obtain ⟨color,hcolor⟩ := planar_modulus_colorable n hn h
  let A := hf.toFinset
  let fibers : Fin (modulusCost n) → Finset ℝ² := fun c => A.filter (fun a => color a = c)
  have hnonempty : (Finset.univ : Finset (Fin (modulusCost n))).Nonempty :=
    ⟨⟨0,hpos⟩,Finset.mem_univ _⟩
  obtain ⟨c, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (modulusCost n)))
    (fun c => (fibers c).card) hnonempty
  let T : Finset ℝ² := fibers c
  have hsum : A.card = ∑ b : Fin (modulusCost n), (fibers b).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro x hx
    exact Finset.mem_univ _
  have hbound : A.card ≤ modulusCost n*T.card := by
    rw [hsum]
    calc
      _ ≤ ∑ _b : Fin (modulusCost n), T.card := by
        apply Finset.sum_le_sum
        intro b hb
        exact hmax b hb
      _ = modulusCost n*T.card := by simp
  refine ⟨(T : Set ℝ²), ?_, T.finite_toSet, ?_, ?_⟩
  · intro x hx
    exact hf.mem_toFinset.mp (Finset.mem_filter.mp hx).1
  · simpa [A, Set.ncard_eq_toFinset_card S hf] using hbound
  · intro a ha b hb
    obtain ⟨haA, hac⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbA, hbc⟩ := Finset.mem_filter.mp hb
    exact hcolor a (hf.mem_toFinset.mp haA) b (hf.mem_toFinset.mp hbA) (hac.trans hbc.symm)

#print axioms matrix_mixed_colorable
#print axioms matrix_modulus_colorable
#print axioms planar_modulus_colorable
#print axioms planar_no_multiple_card_bound
#print axioms divisible_edge_of_card_gt
#print axioms each_small_prime_divides_an_edge
#print axioms planar_large_modulus_subset
end Erdos213ModulusColoring
