import Submission.RootedConstruction
import Submission.RootedLowerBound
import Submission.UpperTransfer
import Submission.AlmostRegular

/-!
# Realization of every rational Turán exponent in `[1, 2)`

The recursion uses the integral invariant `q * a + p * b = q * b` for
`α = 1 + p / q`. It preserves balance, admissibility, and upper bounds for
every positive rooted power. The lower-bound theorem then chooses one power
with matching growth, which is finally relabelled onto a finite ordinal.
-/

set_option maxHeartbeats 2000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Turan

open SimpleGraph Filter

/-- Compose the all-length transfer with almost-regularization. -/
theorem universalApexSubdivision_upperBound {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) (c : V → Bool) (hc : ProperBoolColor B c)
    (hconn : B.Connected) (α : ℝ) (hα₁ : 1 ≤ α) (hα₂ : α < 2)
    (k : ℕ) (hk : 1 ≤ k) (hB : UpperBound B α) :
    UpperBound (UniversalApexSubdivision B c k) (1 + 1 / ((k : ℝ) + 2 - α)) := by
  have h := universalApexSubdivision_almostRegular_upper B c hc hconn α hα₁ hα₂ k hk hB
  have hr := apex_transfer_exponent_range k hk α hα₂
  exact upperBound_of_almostRegular _ _ hr.1 hr.2 h.maxDegree_bound

namespace RootedGraph

/-- The rooted construction inherits the global transfer estimate. -/
theorem Mk_power_upper (F : RootedGraph) (hF : F.Admissible)
    (k t : ℕ) (hk : 1 ≤ k) (ht : 0 < t)
    (α : ℝ) (hα₁ : 1 ≤ α) (hα₂ : α < 2)
    (hB : UpperBound (F.power t) α) :
    UpperBound ((F.Mk k).power t) (1 + 1 / ((k : ℝ) + 2 - α)) := by
  apply F.Mk_power_upperBound
  exact universalApexSubdivision_upperBound (F.power t) (F.powerColor t)
    (F.powerColor_proper t) (F.power_connected ht hF.1 hF.2.1) α hα₁ hα₂ k hk hB

/-- All admissible rooted densities give exponents in the required interval. -/
theorem exponent_range (F : RootedGraph) (hF : F.Admissible) :
    1 ≤ 2 - (F.a : ℝ) / F.b ∧ 2 - (F.a : ℝ) / F.b < 2 := by
  have ha : (0 : ℝ) < F.a := by exact_mod_cast hF.a_pos
  have hb : (0 : ℝ) < F.b := by exact_mod_cast hF.b_pos
  have hab : (F.a : ℝ) ≤ F.b := by exact_mod_cast hF.a_le_b
  have hlo := div_pos ha hb
  have hhi : (F.a : ℝ) / F.b ≤ 1 := (div_le_iff₀ hb).mpr (by simpa using hab)
  constructor <;> linarith

/-- The density update agrees with the analytic transfer exponent. -/
theorem Mk_exponent (F : RootedGraph) (hF : F.Admissible)
    (k : ℕ) (hk : 0 < k) :
    2 - ((F.Mk k).a : ℝ) / (F.Mk k).b =
      1 + 1 / ((k : ℝ) + 2 - (2 - (F.a : ℝ) / F.b)) := by
  have hb : (F.b : ℝ) ≠ 0 := by exact_mod_cast hF.b_pos.ne'
  have hbp : (0 : ℝ) < F.b := by exact_mod_cast hF.b_pos
  have hap : (0 : ℝ) < F.a := by exact_mod_cast hF.a_pos
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hsum : (F.a : ℝ) + (k : ℝ) * F.b ≠ 0 := by positivity
  have hden : (k : ℝ) + 2 - (2 - (F.a : ℝ) / F.b) =
      ((F.a : ℝ) + (k : ℝ) * F.b) / F.b := by
    field_simp [hb]
    ring
  rw [hden, one_div_div, F.Mk_a k, F.Mk_b hk]
  push_cast [Nat.cast_sub (show 1 ≤ k by omega)]
  rw [show (F.a : ℝ) + ((k : ℝ) - 1) * F.b =
      ((F.a : ℝ) + (k : ℝ) * F.b) - F.b by ring,
    sub_div, div_self hsum]
  ring

/-- A vertex with at least `t` neighbours contains the `t`-power of the rooted edge. -/
theorem rootedEdge_power_isContained_of_degree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (t : ℕ)
    (ht : t ≤ G.degree v) : rootedEdge.power t ⊑ G := by
  classical
  obtain ⟨e⟩ : Nonempty (Fin t ↪ G.neighborSet v) :=
    Function.Embedding.nonempty_of_card_le (by
      simpa only [Fintype.card_fin, G.card_neighborSet_eq_degree] using ht)
  have hr (r : rootedEdge.Roots) : r.val = false := by
    simpa only [rootedEdge, Finset.mem_singleton] using r.property
  have hn (r : rootedEdge.Nonroots) : r.val = true := by
    have h : r.val ≠ false := by
      simpa only [rootedEdge, Finset.mem_singleton] using r.property
    cases hval : r.val <;> simp_all
  let f : rootedEdge.PowerVertex t → V :=
    Sum.elim (fun _ => v) (fun p => (e p.1).val)
  refine ⟨{ toHom := { toFun := f, map_rel' := ?_ }, injective' := ?_ }⟩
  · intro x y h
    rcases x with x | ⟨i, x⟩ <;> rcases y with y | ⟨j, y⟩
    · have hne : x.val ≠ y.val := h.1
      exact False.elim (hne ((hr x).trans (hr y).symm))
    · exact (e j).property
    · exact (e i).property.symm
    · have hne : x.val ≠ y.val := h.1
      exact False.elim (hne ((hn x).trans (hn y).symm))
  · intro x y h
    rcases x with x | ⟨i, x⟩ <;> rcases y with y | ⟨j, y⟩
    · exact congrArg Sum.inl (Subtype.ext ((hr x).trans (hr y).symm))
    · exact False.elim ((e j).property.ne h)
    · exact False.elim ((e i).property.ne h.symm)
    · have hij : i = j := e.injective (Subtype.ext h)
      exact congrArg Sum.inr (Prod.ext hij (Subtype.ext ((hn x).trans (hn y).symm)))

/-- Every positive rooted-edge power has a uniform linear extremal bound. -/
theorem rootedEdge_power_upperBound (t : ℕ) (ht : 0 < t) :
    UpperBound (rootedEdge.power t) 1 := by
  classical
  refine ⟨(t : ℝ), by exact_mod_cast ht, fun n => ?_⟩
  have hbound : extremalNumber n (rootedEdge.power t) ≤ n * t := by
    rw [← Fintype.card_fin n, extremalNumber_le_iff]
    intro G _ hfree
    have hdeg (v : Fin n) : G.degree v ≤ t := by
      have hlt : G.degree v < t := by
        by_contra h
        exact hfree (rootedEdge_power_isContained_of_degree G v t (by omega))
      exact hlt.le
    have hsum : ∑ v, G.degree v ≤ n * t := by
      calc
        ∑ v, G.degree v ≤ ∑ _v : Fin n, t := Finset.sum_le_sum (fun v _ => hdeg v)
        _ = n * t := by simp
    rw [G.sum_degrees_eq_twice_card_edges] at hsum
    simp only [Fintype.card_fin]
    omega
  simpa only [Real.rpow_one, Nat.cast_mul, mul_comm] using
    (show (extremalNumber n (rootedEdge.power t) : ℝ) ≤ (n * t : ℕ) by
      exact_mod_cast hbound)

/-- Integral rational recursion: no reduced-fraction or coprimality assumptions are needed. -/
theorem exists_balanced_with_upper (q p : ℕ) (hq : 0 < q) (hpq : p < q) :
    ∃ F : RootedGraph, F.Balanced ∧ F.Admissible ∧
      q * F.a + p * F.b = q * F.b ∧
      ∀ t : ℕ, 0 < t → UpperBound (F.power t) (2 - (F.a : ℝ) / F.b) := by
  induction q using Nat.strong_induction_on generalizing p with
  | h q ih =>
    by_cases hp : p = 0
    · subst p
      refine ⟨rootedEdge, rootedEdge_balanced, rootedEdge_admissible, by simp, ?_⟩
      intro t ht
      simpa only [rootedEdge_a, rootedEdge_b, Nat.cast_one, div_one,
        show (2 : ℝ) - 1 = 1 by norm_num] using rootedEdge_power_upperBound t ht
    · have hp : 0 < p := Nat.pos_of_ne_zero hp
      let k := (q - 1) / p
      let r := p - 1 - ((q - 1) % p)
      have hk : 0 < k := by
        dsimp [k]
        exact Nat.div_pos (by omega) hp
      have hr : r < p := by dsimp [r]; omega
      have hqr : q + r = (k + 1) * p := by
        have hmod := Nat.mod_lt (q - 1) hp
        have hdiv := Nat.mod_add_div (q - 1) p
        dsimp [k, r]
        rw [Nat.add_mul, one_mul, Nat.mul_comm ((q - 1) / p) p]
        omega
      obtain ⟨F, hbal, hF, hpar, hu⟩ := ih p hpq r hp hr
      refine ⟨F.Mk k, F.Mk_balanced hk hbal, F.Mk_admissible hk hF, ?_, ?_⟩
      · have hnew : p * (F.Mk k).b = q * F.b := by
          rw [F.Mk_b hk]
          have he := congrArg (fun n : ℕ => n * F.b) hqr
          nlinarith
        calc
          q * (F.Mk k).a + p * (F.Mk k).b = q * (F.Mk k).a + q * F.b := by rw [hnew]
          _ = q * ((F.Mk k).a + F.b) := by ring
          _ = q * (F.Mk k).b := by rw [F.Mk_b_eq_a_add_b hk]
      · intro t ht
        rw [F.Mk_exponent hF k hk]
        exact F.Mk_power_upper hF k t (by omega) ht _
          (F.exponent_range hF).1 (F.exponent_range hF).2 (hu t ht)

/-- Balance supplies one fixed positive power with both bounds at `1 + p / q`. -/
theorem exists_power_with_bounds (q p : ℕ) (hq : 0 < q) (hpq : p < q) :
    ∃ (F : RootedGraph) (t : ℕ), 0 < t ∧
      UpperBound (F.power t) (1 + (p : ℝ) / q) ∧
      LowerBound (F.power t) (1 + (p : ℝ) / q) := by
  obtain ⟨F, hbal, hF, hpar, hu⟩ := exists_balanced_with_upper q p hq hpq
  have hb : (F.b : ℝ) ≠ 0 := by exact_mod_cast hF.b_pos.ne'
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hparR : (q : ℝ) * F.a + (p : ℝ) * F.b = (q : ℝ) * F.b := by
    exact_mod_cast hpar
  have hexp : 2 - (F.a : ℝ) / F.b = 1 + (p : ℝ) / q := by
    field_simp [hb, hqR]
    nlinarith
  obtain ⟨t, ht, hl⟩ := F.exists_power_lowerBound hbal hF
  exact ⟨F, t, ht, hexp ▸ hu t ht, hexp ▸ hl⟩

end RootedGraph

/-- Positive upper and eventual lower constants give the usual asymptotic `Θ` relation. -/
theorem isTheta_of_upperBound_lowerBound {V : Type*} (H : SimpleGraph V) (α : ℝ)
    (hu : UpperBound H α) (hl : LowerBound H α) :
    Asymptotics.IsTheta atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n => (n : ℝ) ^ α) := by
  obtain ⟨C, _hC, hu⟩ := hu
  obtain ⟨c, hc, N, hl⟩ := hl
  constructor
  · refine Asymptotics.IsBigO.of_bound C (Filter.Eventually.of_forall ?_)
    intro n
    simpa only [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) α)] using hu n
  · refine Asymptotics.IsBigO.of_bound (1 / c) ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) α),
      Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have h : (n : ℝ) ^ α ≤ (extremalNumber n H : ℝ) / c :=
      (le_div_iff₀ hc).mpr (by simpa only [mul_comm] using hl n hn)
    simpa only [one_div, div_eq_inv_mul, mul_one] using h

/-- Every rational number in `[1, 2)` is the extremal exponent of a finite bipartite graph. -/
theorem rational_realization :
    ∀ α : ℚ, 1 ≤ α → α < 2 →
      ∃ (q : ℕ) (G : SimpleGraph (Fin q)), G.IsBipartite ∧
        Asymptotics.IsTheta atTop (fun n => (extremalNumber n G : ℝ))
          (fun n => (n : ℝ) ^ (α : ℝ)) := by
  classical
  intro α hα₁ hα₂
  let x : ℚ := α - 1
  let p : ℕ := x.num.natAbs
  let q : ℕ := x.den
  have hx₀ : 0 ≤ x := by dsimp [x]; linarith
  have hx₁ : x < 1 := by dsimp [x]; linarith
  have hq : 0 < q := x.pos
  have hpnum : (p : ℤ) = x.num := by
    dsimp [p]
    rw [Int.natCast_natAbs, abs_of_nonneg (Rat.num_nonneg.mpr hx₀)]
  have hrepr : (p : ℚ) / q = x := by
    have hpQ : (p : ℚ) = (x.num : ℚ) := by exact_mod_cast hpnum
    rw [hpQ]
    exact x.num_div_den
  have hpq : p < q := by
    have hqQ : (0 : ℚ) < q := by exact_mod_cast hq
    have h : (p : ℚ) < q := by
      have hdiv : (p : ℚ) / q < 1 := hrepr ▸ hx₁
      simpa only [one_mul] using (div_lt_iff₀ hqQ).mp hdiv
    exact_mod_cast h
  have hexp : 1 + (p : ℝ) / q = (α : ℝ) := by
    have h : (p : ℝ) / q = (x : ℝ) := by
      simpa only [Rat.cast_div, Rat.cast_natCast] using
        congrArg (fun z : ℚ => (z : ℝ)) hrepr
    rw [h]
    dsimp [x]
    push_cast
    ring
  obtain ⟨F, t, _ht, hu, hl⟩ := RootedGraph.exists_power_with_bounds q p hq hpq
  have htheta := isTheta_of_upperBound_lowerBound (F.power t) _ hu hl
  refine ⟨Fintype.card (F.PowerVertex t), (F.power t).overFin rfl, ?_, ?_⟩
  · exact (colorable_congr ((F.power t).overFinIso rfl)).mp (F.power_isBipartite t)
  · simpa only [← extremalNumber_congr_right ((F.power t).overFinIso rfl), hexp] using htheta

end Turan
