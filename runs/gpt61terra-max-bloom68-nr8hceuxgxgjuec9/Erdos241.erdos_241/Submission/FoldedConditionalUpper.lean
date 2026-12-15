import Submission.FoldedSpecFolded

/-!
A completely explicit conditional upper-bound theorem. The hypotheses
`ExistsGoodExtremizerTail` and `UniformExtremizerTail` remain OPEN; this file
does not claim to prove either. From either hypothesis, the checked finite
reduction implies the coefficient-one upper bound for the specification's f.
-/

open Finset
namespace IndependentUpperConditional

open IndependentUpperBridge IndependentUpperFolded IndependentUpperTail
  IndependentUpperSpecFolded

/-- Uniform one-sided tail estimate for maximizing sets.  This proposition is
    deliberately a hypothesis of the theorem, not an established result. -/
def UniformExtremizerTail : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
    ∀ A : Finset ℕ, A ⊆ Icc 1 N → IsNatB3 A → A.card = Erdos241.f N 3 →
      tail (nu (intImage A) N) (exceptional (intImage A) N) (A.card : ℝ) ≤
        ε * (A.card : ℝ) * (N : ℝ)

/-- Still weaker sufficient hypothesis: for each error and large N there is
    at least one maximizing set with a small tail.  Also unproved. -/
def ExistsGoodExtremizerTail : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
    ∃ A : Finset ℕ, A ⊆ Icc 1 N ∧ IsNatB3 A ∧ A.card = Erdos241.f N 3 ∧
      tail (nu (intImage A) N) (exceptional (intImage A) N) (A.card : ℝ) ≤
        ε * (A.card : ℝ) * (N : ℝ)

theorem some_tail_of_uniform (h : UniformExtremizerTail) : ExistsGoodExtremizerTail := by
  intro ε hε
  obtain ⟨N₀,hN₀⟩ := h ε hε
  refine ⟨N₀,?_⟩
  intro N _ hN
  obtain ⟨A,hbox,hA,_hne,hcard⟩ := exists_extremizer N
  exact ⟨A,hbox,hA,hcard,hN₀ N hN A hbox hA hcard⟩

/-- A harmless small constant used to absorb the lower-order k² term. -/
noncomputable def delta (ε : ℝ) : ℝ := ε / (2*(3+ε))

theorem delta_pos {ε : ℝ} (hε : 0<ε) : 0<delta ε := by
  unfold delta
  apply div_pos hε
  positivity

theorem delta_lt_one {ε : ℝ} (hε : 0<ε) : delta ε < 1 := by
  unfold delta
  apply (div_lt_one (by positivity : 0<2*(3+ε))).2
  linarith

theorem delta_coeff {ε : ℝ} (hε : 0<ε) :
    1+2*delta ε ≤ (1+ε)*(1-delta ε) := by
  have hne : 3+ε ≠ 0 := by linarith
  have heq : delta ε * (3+ε) = ε/2 := by
    unfold delta
    field_simp
  nlinarith [heq]

/-- Once the tail contributes at most delta*N, the explicit finite inequality
    alone forces the cubic upper bound.  No additional asymptotic estimate is
    assumed: small k are handled by the N threshold, and large k by absorption. -/
theorem absorb_quadratic {ε : ℝ} (hε : 0<ε) :
    ∃ L : ℝ, ∀ k n : ℝ, 0 ≤ k → L ≤ n →
      k^3 ≤ (1+delta ε)*n + 10*k^2 + 3 → k^3 ≤ (1+ε)*n := by
  let d := delta ε
  have hd : 0<d := delta_pos hε
  have hd1 : d<1 := delta_lt_one hε
  let L := max (3/d) ((10/d)^3)
  refine ⟨L,?_⟩
  intro k n hk hn hbound
  have hN3 : 3/d ≤ n := (le_max_left _ _).trans hn
  have hNK : (10/d)^3 ≤ n := (le_max_right _ _).trans hn
  have hNpos : 0<n := lt_of_lt_of_le (by positivity : 0<3/d) hN3
  have hthree : 3 ≤ d*n := by
    have h := (div_le_iff₀ hd).mp hN3
    nlinarith [h]
  by_cases hlarge : 10/d ≤ k
  · have hten : 10 ≤ d*k := by
      have h := (div_le_iff₀ hd).mp hlarge
      nlinarith [h]
    have hprod : 0 ≤ (d*k-10)*k^2 := mul_nonneg (by linarith) (sq_nonneg k)
    have hquad : 10*k^2 ≤ d*k^3 := by nlinarith [hprod]
    have hbase : (1-d)*k^3 ≤ (1+2*d)*n := by nlinarith [hbound,hquad,hthree]
    have hcoef : (1+2*d)*n ≤ ((1+ε)*(1-d))*n :=
      mul_le_mul_of_nonneg_right (delta_coeff hε) (le_of_lt hNpos)
    have hfinal : (1-d)*k^3 ≤ (1-d)*((1+ε)*n) := by nlinarith [hbase,hcoef]
    exact le_of_mul_le_mul_left hfinal (by linarith)
  · have hsmall : k ≤ 10/d := le_of_lt (lt_of_not_ge hlarge)
    have hpow : k^3 ≤ (10/d)^3 := pow_le_pow_left₀ hk hsmall 3
    have hkN : k^3 ≤ n := hpow.trans hNK
    have hp : 0 ≤ ε*n := mul_nonneg (le_of_lt hε) (le_of_lt hNpos)
    nlinarith [hkN,hp]

/-- Conditional cubic coefficient-one upper bound for the exact specification. -/
theorem upper_cube_of_tail (htail : ExistsGoodExtremizerTail) :
    ∀ ε : ℝ, 0<ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (Erdos241.f N 3 : ℝ)^3 ≤ (1+ε)*(N : ℝ) := by
  intro ε hε
  have hd : 0<delta ε := delta_pos hε
  obtain ⟨T,hT⟩ := htail (delta ε) hd
  obtain ⟨L,hL⟩ := absorb_quadratic hε
  obtain ⟨J,hJ⟩ := exists_nat_gt L
  refine ⟨max (max T J) 1, ?_⟩
  intro N hN
  have hNT : T ≤ N := (le_trans (le_max_left T J) (le_max_left (max T J) 1)).trans hN
  have hNJ : J ≤ N := (le_trans (le_max_right T J) (le_max_left (max T J) 1)).trans hN
  have hN1 : 1 ≤ N := (le_max_right (max T J) 1).trans hN
  letI : NeZero N := ⟨by omega⟩
  have hLN : L ≤ (N : ℝ) := by
    have hh : (J : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNJ
    linarith
  obtain ⟨A,hbox,hA,hcard,htail'⟩ := hT N hNT
  have hkN : 0 < Erdos241.f N 3 := by
    obtain ⟨B,_hboxB,_hB,hneB,hcardB⟩ := exists_extremizer N
    rw [←hcardB]
    exact Finset.card_pos.mpr hneB
  have hk : 0 < (Erdos241.f N 3 : ℝ) := by exact_mod_cast hkN
  have hne : A.Nonempty := Finset.card_pos.mp (by rw [hcard]; exact hkN)
  have hred := nat_folded_tail_cubic hA hbox hne
  rw [hcard] at hred htail'
  have hdiv :
      tail (nu (intImage A) N) (exceptional (intImage A) N) (Erdos241.f N 3 : ℝ)/
          (Erdos241.f N 3 : ℝ) ≤ delta ε * (N : ℝ) := by
    apply (div_le_iff₀ hk).2
    nlinarith [htail']
  have hbasic : (Erdos241.f N 3 : ℝ)^3 ≤
      (1+delta ε)*(N : ℝ)+10*(Erdos241.f N 3 : ℝ)^2+3 := by
    nlinarith [hred,hdiv]
  exact hL _ _ (le_of_lt hk) hLN hbasic

/-- Conditional form of the desired upper coefficient, with no claim that the
    tail hypothesis is known. -/
theorem upper_coefficient_of_tail (htail : ExistsGoodExtremizerTail) :
    ∀ ε : ℝ, 0<ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (Erdos241.f N 3 : ℝ) ≤
        (1+ε)*((N : ℝ)^((1 : ℝ)/3)) := by
  intro ε hε
  obtain ⟨N₀,hN₀⟩ := upper_cube_of_tail htail ε hε
  refine ⟨N₀,?_⟩
  intro N hN
  have hnonneg : 0 ≤ (N : ℝ) := by positivity
  have hr : 0 ≤ (N : ℝ)^((1 : ℝ)/3) := Real.rpow_nonneg hnonneg _
  have hroot : ((N : ℝ)^((1 : ℝ)/3))^3 = (N : ℝ) := by
    convert (Real.rpow_mul_natCast hnonneg ((1 : ℝ)/3) 3).symm using 1 <;> norm_num
  have hc : 1+ε ≤ (1+ε)^3 := by
    have hp : 0 ≤ ε*(ε^2) := mul_nonneg (le_of_lt hε) (sq_nonneg ε)
    nlinarith [sq_nonneg ε,hp]
  have hmul := mul_le_mul_of_nonneg_right hc hnonneg
  have hcube : (Erdos241.f N 3 : ℝ)^3 ≤
      ((1+ε)*((N : ℝ)^((1 : ℝ)/3)))^3 := by
    calc
      _ ≤ (1+ε)*(N : ℝ) := hN₀ N hN
      _ ≤ (1+ε)^3*(N : ℝ) := hmul
      _ = _ := by rw [mul_pow,hroot]
  have hleft : 0 ≤ (Erdos241.f N 3 : ℝ) := by positivity
  have hright : 0 ≤ (1+ε)*((N : ℝ)^((1 : ℝ)/3)) := by positivity
  exact (pow_le_pow_iff_left₀ hleft hright (by norm_num : (3:ℕ) ≠ 0)).mp hcube

theorem upper_coefficient_of_uniform_tail (htail : UniformExtremizerTail) :
    ∀ ε : ℝ, 0<ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (Erdos241.f N 3 : ℝ) ≤ (1+ε)*((N : ℝ)^((1 : ℝ)/3)) :=
  upper_coefficient_of_tail (some_tail_of_uniform htail)

#print axioms some_tail_of_uniform
#print axioms delta_coeff
#print axioms absorb_quadratic
#print axioms upper_cube_of_tail
#print axioms upper_coefficient_of_tail
#print axioms upper_coefficient_of_uniform_tail
end IndependentUpperConditional
