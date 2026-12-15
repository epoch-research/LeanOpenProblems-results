import Submission.DensificationPower
import Submission.LowerDensityCanonical

/-!
# Conditional exact exponents from balanced rooted powers

The general finite-field construction gives a lower bound for one fixed
large power.  Actual rooted-power containment extends it to every larger
power.  If the original balanced connected rooted graph has matching upper
bounds for all sufficiently large powers, the upper transfer and the
root-reduced lower construction combine to give matching bounds after
` t ` densifications.  The rooted hypotheses are explicit; this does *not*
assert that densification preserves an arbitrary `Attains` witness.
-/

open Finset SimpleGraph Filter Asymptotics
open scoped Classical

namespace E571Densification

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The existing lower construction, the balance calculation, and the
actual containment of smaller rooted powers give a lower bound for *all*
sufficiently large copy counts. -/
theorem reduced_power_lower_all_large
    (F : SimpleGraph W) (c : W → Bool) (U : Finset W) (t a b : ℕ)
    (hc : ∀ ⦃x y⦄, F.Adj x y → c x ≠ c y)
    (hcover : RootCover F U) (hbalanced : E571Greedy.BalancedDensity F U)
    (hUcard : U.card = a) (hFcard : F.edgeFinset.card = b)
    (ha : 0 < a) (hab : a ≤ b)
    (hno : ∀ w, ∃ w', F.Adj w w')
    (hsides : ∀ z : Bool, ∃ w ∈ U, c w ≠ z) :
    ∃ P : ℕ, 0 < P ∧ ∀ p ≥ P,
      (fun n : ℕ => (n : ℝ)^(2-(a : ℝ)/(b+t*a))) =O[atTop]
        (fun n : ℕ => (SimpleGraph.extremalNumber n
          (E571RootedPower.graph (reduced F c U t) (oldSet U t) p) : ℝ)) := by
  classical
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hFpos : 0 < F.edgeFinset.card := by rw [hFcard]; exact hb
  have hsize : U.card < 2*F.edgeFinset.card := by rw [hUcard, hFcard]; omega
  have hU : U.Nonempty := Finset.card_pos.mp (by rw [hUcard]; exact ha)
  obtain ⟨p₀, N, hp₀, _, hpoly⟩ :=
    reduced_power_extremal_lower F c U t hc hcover hbalanced hFpos hsize hU hno hsides
  let B := b+t*a
  let E := 2*B-a
  let K := 2^B * (2^(B+1))^E
  have hB : 0 < B := by dsimp [B]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have hEa : a ≤ 2*B := by dsimp [B]; omega
  have hexp : (E : ℝ)/(B : ℝ) = 2-(a : ℝ)/(b+t*a) := by
    have hBne : (B : ℝ) ≠ 0 := by exact_mod_cast (show B ≠ 0 by omega)
    dsimp [E]
    rw [Nat.cast_sub hEa, Nat.cast_mul]
    push_cast
    dsimp [B] at *
    push_cast at *
    field_simp
  refine ⟨p₀, hp₀, ?_⟩
  intro p hpp
  apply Asymptotics.IsBigO.of_bound (K : ℝ)
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  have hlower := hpoly n hn
  rw [hUcard, hFcard] at hlower
  have hlower' : n^E ≤ K * (SimpleGraph.extremalNumber n
      (E571RootedPower.graph (reduced F c U t) (oldSet U t) p₀))^B := by
    simpa only [E, K, B] using hlower
  have hmono := power_extremal_mono (reduced F c U t) (oldSet U t) hpp n
  have hpowlower : n^E ≤ K * (SimpleGraph.extremalNumber n
      (E571RootedPower.graph (reduced F c U t) (oldSet U t) p))^B :=
    hlower'.trans (Nat.mul_le_mul_left K (Nat.pow_le_pow_left hmono B))
  have hreal := E571LowerDensity.rpow_le_of_integral_power_bound n
    (SimpleGraph.extremalNumber n
      (E571RootedPower.graph (reduced F c U t) (oldSet U t) p)) B E K hB hK hpowlower
  rw [hexp] at hreal
  have hn0 : (0 : ℝ) ≤ (n : ℝ)^(2-(a : ℝ)/(b+t*a)) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  have he0 : (0 : ℝ) ≤ (SimpleGraph.extremalNumber n
      (E571RootedPower.graph (reduced F c U t) (oldSet U t) p) : ℝ) := Nat.cast_nonneg _
  simpa only [Real.norm_eq_abs, abs_of_nonneg hn0, abs_of_nonneg he0] using hreal

/-- **Balancedly realized exponents densify.**  This is the meaningful
lower-and-upper transfer: it assumes a connected balanced rooted graph,
independent roots, a nonroot on each side, no isolated vertices, a shared
root, and upper bounds for every sufficiently large *old rooted power*.
For every `t`, every sufficiently large power of the root-reduced `F(t)`
is a single bipartite graph with exponent `2-a/(b+t*a)`. -/
theorem balanced_rootedPower_transfer
    (F : SimpleGraph W) (c : W → Bool) (U : Finset W) (t a b : ℕ)
    (hconn : F.Connected) (hc : ∀ ⦃x y⦄, F.Adj x y → c x ≠ c y)
    (hcover : RootCover F U) (hbalanced : E571Greedy.BalancedDensity F U)
    (hUcard : U.card = a) (hFcard : F.edgeFinset.card = b)
    (ha : 0 < a) (hab : a ≤ b) (hroot : ∃ w, w ∉ U)
    (hno : ∀ w, ∃ w', F.Adj w w')
    (hsides : ∀ z : Bool, ∃ w ∈ U, c w ≠ z)
    (hupper : ∃ P : ℕ, ∀ p ≥ P,
      (fun n : ℕ => (SimpleGraph.extremalNumber n (E571RootedPower.graph F U p) : ℝ))
        =O[atTop] (fun n : ℕ => (n : ℝ)^(2-(a : ℝ)/b))) :
    ∃ P : ℕ, 0 < P ∧ ∀ p ≥ P,
      (E571RootedPower.graph (reduced F c U t) (oldSet U t) p).IsBipartite ∧
      Asymptotics.IsTheta atTop
        (fun n : ℕ => (SimpleGraph.extremalNumber n
          (E571RootedPower.graph (reduced F c U t) (oldSet U t) p) : ℝ))
        (fun n : ℕ => (n : ℝ)^(2-(a : ℝ)/(b+t*a))) := by
  obtain ⟨P₁, hP₁, hlower⟩ := reduced_power_lower_all_large F c U t a b hc
    hcover hbalanced hUcard hFcard ha hab hno hsides
  obtain ⟨P₂, hupper⟩ := hupper
  refine ⟨max P₁ P₂, by omega, ?_⟩
  intro p hp
  have hp₁ : P₁ ≤ p := (le_max_left _ _).trans hp
  have hp₂ : P₂ ≤ p := (le_max_right _ _).trans hp
  have hpos : 0 < p := lt_of_lt_of_le hP₁ hp₁
  have hlow := hlower p hp₁
  have hup := reducedPower_upper_rational F c U t p a b hconn hc hpos hroot ha hab
    (hupper p hp₂)
  exact ⟨E571RootedPower.graph_bipartite _ _ _ (reduced_bipartite F c U t hc), hup, hlow⟩

end E571Densification
