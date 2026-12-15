import Submission.PrimeObstruction
import Submission.Incidence

/-!
An unconditional first-valuation part of Bruck--Ryser for an arbitrary
finite Configuration.ProjectivePlane; independent of the conjecture.
-/
open Matrix Finset Module LinearMap Configuration
set_option maxRecDepth 512
set_option maxHeartbeats 1000000
namespace JointLattice
open Local

/-- If n is 1 or 2 mod 4, the zero-sum lattice has twice an odd rank. -/
lemma half_dimension_arithmetic (n p : ℕ) (hp : p.Prime) (hp4 : p % 4 = 3)
    (hn4 : n % 4 = 1 ∨ n % 4 = 2) (hpn : p ∣ n) :
    ∃ m, p ∣ m ∧ Odd m ∧ n ^ 2 + n + 1 = (m + m) + 1 := by
  rcases hn4 with hn4 | hn4
  · let m := n * ((n + 1) / 2)
    have hnodd : Odd n := by rw [Nat.odd_iff]; omega
    have hhalfodd : Odd ((n + 1) / 2) := by rw [Nat.odd_iff]; omega
    have hn : ((n + 1) / 2) * 2 = n + 1 := by omega
    refine ⟨m, dvd_mul_of_dvd_left hpn _, hnodd.mul hhalfodd, ?_⟩
    dsimp only [m]
    have hh := congrArg (fun x : ℕ => n * x) hn
    nlinarith
  · let m := (n / 2) * (n + 1)
    have hnodd : Odd (n + 1) := by rw [Nat.odd_iff]; omega
    have hhalfodd : Odd (n / 2) := by rw [Nat.odd_iff]; omega
    have hn : (n / 2) * 2 = n := by omega
    have hp2 : ¬ p ∣ 2 := by
      intro h
      have hl := Nat.le_of_dvd (by decide : 0 < 2) h
      have hg := hp.two_le
      have he : p = 2 := by omega
      subst p
      norm_num at hp4
    have hphalf : p ∣ n / 2 := by
      have hh : p ∣ (n / 2) * 2 := by rw [hn]; exact hpn
      exact (hp.dvd_mul.mp hh).resolve_right hp2
    refine ⟨m, dvd_mul_of_dvd_left hphalf _, hhalfodd.mul hnodd, ?_⟩
    dsimp only [m]
    have hh := congrArg (fun x : ℕ => x * (n + 1)) hn
    nlinarith

lemma scalar_valuation_one (p n : ℕ) [Fact p.Prime]
    (hpn : p ∣ n) (hp2n : ¬ p ^ 2 ∣ n) :
    Local.red p (n : R p) = 0 ∧ (n : R p) ≠ 0 := by
  constructor
  · rw [Local.red_nat]
    exact (ZMod.natCast_eq_zero_iff n p).mpr hpn
  · intro hn
    exact hp2n ((ZMod.natCast_eq_zero_iff n (p ^ 2)).mp hn)

section Plane
variable {P L : Type} [Membership P L] [Fintype P] [Fintype L]
variable [ProjectivePlane P L]

/-- If n ≡ 1 or 2 mod 4, an odd prime p ≡ 3 mod 4 cannot divide n exactly once.
    No group, field or coordinate structure is assumed on the plane. -/
theorem no_plane_valuation_one (p : ℕ) (hp : p.Prime) (hp4 : p % 4 = 3)
    (hn4 : ProjectivePlane.order P L % 4 = 1 ∨ ProjectivePlane.order P L % 4 = 2)
    (hpn : p ∣ ProjectivePlane.order P L) (hp2n : ¬ p ^ 2 ∣ ProjectivePlane.order P L) : False := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let n : ℕ := ProjectivePlane.order P L
  obtain ⟨m, hpm, hm, hcard⟩ := half_dimension_arithmetic n p hp hp4 hn4 hpn
  obtain ⟨hred, hnon⟩ := scalar_valuation_one p n hpn hp2n
  have hcP : Fintype.card P = Fintype.card (O m) := by
    rw [ProjectivePlane.card_points P L]
    change n ^ 2 + n + 1 = Fintype.card (O m)
    simp only [O, T, I, Fintype.card_option, Fintype.card_sum, Fintype.card_fin]
    exact hcard
  have hcL : Fintype.card L = Fintype.card (O m) := by
    rw [ProjectivePlane.card_lines P L]
    change n ^ 2 + n + 1 = Fintype.card (O m)
    simp only [O, T, I, Fintype.card_option, Fintype.card_sum, Fintype.card_fin]
    exact hcard
  let ep : O m ≃ P := Fintype.equivOfCardEq hcP.symm
  let el : O m ≃ L := Fintype.equivOfCardEq hcL.symm
  let inc := Erdos723IncidenceResearch.incidence (P := P) (L := L) (R p)
  let N : Matrix (O m) (O m) (R p) := inc.submatrix ep el
  have hcol : ∀ j : O m, ∑ i : O m, N i j = (n : R p) + 1 := by
    intro j
    have hs : (∑ i : O m, N i j) = ∑ q : P, inc q (el j) := by
      simpa [N, Matrix.submatrix_apply] using ep.sum_comp (fun q : P => inc q (el j))
    rw [hs]
    exact Erdos723IncidenceResearch.incidence_col_sum (P := P) (L := L) (R := R p) (el j)
  have hgram : Nᵀ * N = (n : R p) • (1 : Matrix (O m) (O m) (R p)) + allones p m := by
    ext i j
    have hsum : (Nᵀ * N) i j = ∑ q : P, inc q (el i) * inc q (el j) := by
      rw [Matrix.mul_apply]
      simp only [Matrix.transpose_apply]
      simpa [N, Matrix.submatrix_apply] using ep.sum_comp (fun q : P => inc q (el i) * inc q (el j))
    rw [hsum]
    have hh := Erdos723IncidenceResearch.dual_gram_entry (P := P) (L := L) (R := R p) (el i) (el j)
    rw [Matrix.mul_apply] at hh
    simp only [Matrix.transpose_apply] at hh
    change (∑ q : P, inc q (el i) * inc q (el j)) = _ at hh
    rw [hh]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, allones, Matrix.of_apply]
    by_cases h : i = j
    · subst j
      simp [n]
    · have hel : el i ≠ el j := fun he => h (el.injective he)
      simp [h, hel]
  exact no_plane_matrix p hp4 hpm hm (n : R p) hred hnon N ((n : R p) + 1) hcol hgram
end Plane

/-- The same explicit structures interface as the prime-power specification. -/
theorem obstruction_spec_interface :
    ∀ {P L : Type} (_ : Membership P L) (_ : Fintype P) (_ : Fintype L),
      ∀ pp : ProjectivePlane P L, ∀ p : ℕ,
      p.Prime → p % 4 = 3 → (pp.order % 4 = 1 ∨ pp.order % 4 = 2) →
      p ∣ pp.order → ¬ p ^ 2 ∣ pp.order → False := by
  intro P L mem fp fl pp p hp hp4 hn4 hpn hp2n
  let : Membership P L := mem
  let : Fintype P := fp
  let : Fintype L := fl
  let : ProjectivePlane P L := pp
  exact no_plane_valuation_one p hp hp4 hn4 hpn hp2n

/-- The previous theorem in the standard p-adic-valuation notation. -/
theorem valuation_not_one {P L : Type} [Membership P L] [Fintype P] [Fintype L]
    (pp : ProjectivePlane P L) (p : ℕ) (hp : p.Prime) (hp4 : p % 4 = 3)
    (hn4 : pp.order % 4 = 1 ∨ pp.order % 4 = 2) : padicValNat p pp.order ≠ 1 := by
  intro hv
  let : ProjectivePlane P L := pp
  let : Fact p.Prime := ⟨hp⟩
  have hn0 : pp.order ≠ 0 := by
    have hh := ProjectivePlane.one_lt_order P L
    omega
  have hpn : p ∣ pp.order := dvd_of_one_le_padicValNat (by rw [hv])
  have hp2 : ¬ p ^ 2 ∣ pp.order := by
    intro hh
    have he := (padicValNat_dvd_iff_le hn0).mp hh
    omega
  exact no_plane_valuation_one (P := P) (L := L) p hp hp4 hn4 hpn hp2

end JointLattice
