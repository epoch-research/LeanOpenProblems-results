import Submission.EG.CoresAffiliation

/-! # Iterate the threshold test until the high-contact set is small

The geometric iteration is independent of the analytic choice of scales.
`Schedule` gives the local numerical conditions. The returned stage records
both geometric growth and containment of the original core union, so sparse
exterior edges can still be charged at the *initial* scale.
-/

namespace EG.Cores

/-- Numerical contract for one enlargement at each possible stage. -/
structure Schedule (s : ℝ) (g d : ℕ → ℝ) : Prop where
  g_nonneg : ∀ j, 0 ≤ g j
  g_le : ∀ j, g j ≤ s/2
  d_nonneg : ∀ j, 0 ≤ d j
  d_le : ∀ j, d j ≤ s
  next_le : ∀ j, g (j+1) ≤ g j * d j / (2*s)

/-- Certificate at the stopping test. `j` counts actual promotions, not tests. -/
structure Stopped (S : VSet) (E : Edges) (C₀ : Finset VSet) (g d : ℕ → ℝ) (M : ℝ)
    (j : ℕ) (C : Finset VSet) : Prop where
  family : Family S E (g j) C
  count : C.card = C₀.card
  contains : support C₀ ⊆ support C
  growth : (1+M)^j * ((support C₀).card : ℝ) ≤ (support C).card
  test : ((high S E C (d j)).card : ℝ) ≤ M * (support C).card

/-- In addition to the stopping bound, all low vertices are below threshold
in every individual core, and there are saved choices for *all* high vertices. -/
theorem Stopped.contacts {S E C₀ g d M j C} (_st : Stopped S E C₀ g d M j C) :
    (∀ x ∈ low S E C (d j), ∀ A ∈ C, ((nbr E x A).card : ℝ) < d j) ∧
    ∃ f, Affiliation S E C (high S E C (d j)) (d j) f :=
  ⟨fun _ hx _ hA => low_degree hx hA, high_affiliation ..⟩

private theorem reach {S : VSet} {E : Edges} {C₀ : Finset VSet} {g d : ℕ → ℝ} {M s : ℝ}
    (hs : 0 < s) (hS : (S.card : ℝ) ≤ s) (hM : 0 ≤ M) (sc : Schedule s g d)
    (j : ℕ) (C : Finset VSet) (hc : Family S E (g j) C) (hc₀ : C.card = C₀.card)
    (hin : support C₀ ⊆ support C) (hg : (1+M)^j * ((support C₀).card : ℝ) ≤ (support C).card) :
    ∃ k D, Stopped S E C₀ g d M k D := by
  let H := high S E C (d j)
  by_cases stop : (H.card : ℝ) ≤ M * (support C).card
  · exact ⟨j, C, hc, hc₀, hin, hg, stop⟩
  · obtain ⟨f, hf⟩ := high_affiliation S E C (d j)
    let D := promoted C H f
    have hD : Family S E (g (j+1)) D := (hf.promoted_family hc hs hS
      (sc.g_nonneg j) (sc.g_le j) (sc.d_nonneg j) (sc.d_le j)).weaken (sc.next_le j)
    have hDcard : (support D).card = (support C).card + H.card := hf.card_support_promoted
    have hDord : ((support D).card : ℝ) = (support C).card + H.card := by exact_mod_cast hDcard
    have hH : 0 < H.card := by
      exact_mod_cast (show (0 : ℝ) < H.card from (mul_nonneg hM (Nat.cast_nonneg _)).trans_lt (lt_of_not_ge stop))
    have hp : (support C).card < (support D).card := by omega
    have hp' := Finset.card_le_card hD.support_subset
    refine reach hs hS hM sc (j+1) D hD ((hf.card_promoted hc).trans hc₀) ?_ ?_
    · change support C₀ ⊆ support (promoted C (high S E C (d j)) f)
      rw [hf.support_promoted]
      exact hin.trans Finset.subset_union_left
    · calc
        _ = (1+M) * ((1+M)^j * ((support C₀).card : ℝ)) := by rw [pow_succ]; ring
        _ ≤ (1+M) * (support C).card := mul_le_mul_of_nonneg_left hg (by positivity)
        _ ≤ _ := by linarith only [lt_of_not_ge stop, hDord]
termination_by S.card - (support C).card
decreasing_by
  change S.card - (support D).card < S.card - (support C).card
  exact Nat.sub_lt_sub_left (hp.trans_le hp') hp

/-- Performing promotions while the strict growth test holds terminates, with
no change to the graph or the number of cores. The bound on growth also holds
at the returned test (including the case of zero promotions). -/
theorem threshold_stop {S : VSet} {E : Edges} {C₀ : Finset VSet} {g d : ℕ → ℝ} {M s : ℝ}
    (hs : 0 < s) (hS : (S.card : ℝ) ≤ s) (hM : 0 ≤ M) (sc : Schedule s g d)
    (hc₀ : Family S E (g 0) C₀) : ∃ j C, Stopped S E C₀ g d M j C :=
  reach hs hS hM sc 0 C₀ hc₀ rfl (Finset.Subset.refl _) (by simp)

/-- `r_j = r₀^(P^j)`, using only natural powers. -/
def scale (r₀ : ℝ) (P j : ℕ) : ℝ := r₀ ^ (P^j)

@[simp] theorem scale_zero (r₀ : ℝ) (P : ℕ) : scale r₀ P 0 = r₀ := by simp [scale]

theorem scale_succ (r₀ : ℝ) (P j : ℕ) : scale r₀ P (j+1) = (scale r₀ P j)^P := by
  simp only [scale, pow_succ P j, pow_mul]

/-- Bridge to the real-exponent convention `e_j = P^j * e₀`. -/
theorem scale_rpow {s : ℝ} (hs : 0 ≤ s) (e₀ : ℝ) (P j : ℕ) :
    scale (s^e₀) P j = s ^ ((P : ℝ)^j * e₀) := by
  simpa [scale, mul_comm e₀] using (Real.rpow_mul_natCast hs e₀ (P^j)).symm

/-- Transfer the union growth certificate directly to a bound on `(P^j)^b`.
For example one can use `P=104`, `b=8`, `M=104^8`. -/
theorem Stopped.power_growth {S E C₀ g d M j C} (st : Stopped S E C₀ g d M j C)
    {P : ℝ} {b : ℕ} (hP : 0 ≤ P) (hM : P^b ≤ 1+M) :
    (P^j)^b * ((support C₀).card : ℝ) ≤ (S.card : ℝ) := by
  calc
    _ = (P^b)^j * ((support C₀).card : ℝ) := by rw [← pow_mul, Nat.mul_comm, pow_mul]
    _ ≤ (1+M)^j * ((support C₀).card : ℝ) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (pow_nonneg hP b) hM j) (Nat.cast_nonneg _)
    _ ≤ _ := st.growth.trans (by exact_mod_cast Finset.card_le_card st.family.support_subset)

/-- Schedules `g_j = s/r_j`, `d_j = s/r_j^K` satisfy the one-step numerical
contract for **any** `K+2 ≤ P`; in particular `K=100` works with `P=102` or `104`. -/
theorem power_schedule {s r₀ : ℝ} {K P : ℕ} (hs : 0 < s) (hr : 2 ≤ r₀) (hP : K+2 ≤ P) :
    Schedule s (fun j => s / scale r₀ P j) (fun j => s / (scale r₀ P j)^K) := by
  have htwo (j) : 2 ≤ scale r₀ P j := by
    change 2 ≤ r₀ ^ (P^j)
    calc
      2 ≤ r₀^1 := by simpa
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (Nat.one_le_pow _ _ (by omega : 0 < P))
  have hpos (j) : 0 < scale r₀ P j := by linarith [htwo j]
  refine ⟨fun j => div_nonneg hs.le (hpos j).le, fun j => div_le_div_of_nonneg_left hs.le (by norm_num) (htwo j),
    fun j => div_nonneg hs.le (pow_nonneg (hpos j).le _), ?_, ?_⟩
  · intro j
    exact div_le_self hs.le (one_le_pow₀ (by linarith [htwo j]) (n := K))
  · intro j
    let r := scale r₀ P j
    have hr2 : 2 ≤ r := htwo j
    have hrp : 0 < r := hpos j
    have hden : 2 * r^(K+1) ≤ r^P := calc
      _ ≤ r * r^(K+1) := mul_le_mul_of_nonneg_right hr2 (by positivity)
      _ = r^(K+2) := by rw [pow_succ r (K+1), mul_comm]
      _ ≤ r^P := pow_le_pow_right₀ (by linarith) hP
    change s / scale r₀ P (j+1) ≤ s/r * (s/r^K) / (2*s)
    rw [scale_succ]
    calc
      s/r^P ≤ s/(2*r^(K+1)) := div_le_div_of_nonneg_left hs.le (by positivity) hden
      _ = _ := by rw [pow_succ]; field_simp

/-- The `P=104, K=100` stopping theorem, ready for external real-parameter
bookkeeping. `M` is arbitrary nonnegative (e.g. `104^8`). -/
theorem stop104 {S : VSet} {E : Edges} {C₀ : Finset VSet} {M s r₀ : ℝ}
    (hs : 0 < s) (hS : (S.card : ℝ) ≤ s) (hM : 0 ≤ M) (hr : 2 ≤ r₀)
    (hc₀ : Family S E (s/r₀) C₀) :
    ∃ j C, Stopped S E C₀ (fun k => s / scale r₀ 104 k) (fun k => s / (scale r₀ 104 k)^100) M j C :=
  threshold_stop hs hS hM (power_schedule hs hr (by decide : 100+2 ≤ 104)) (by simpa using hc₀)

end EG.Cores
