import Submission.ClusterFinish
import Submission.ClusterCap

/-! Uniform version of the finite cluster extraction. All cutoffs here may depend
on the fixed host class `P` (in particular on its maximum-degree coefficient), but
never on the order at which the near-extremal graph is taken. -/

open Finset SimpleGraph
namespace E713.Cluster
set_option exponentiation.threshold 4096
universe v
variable (P : ∀ {V : Type v} [Fintype V], SimpleGraph V → Prop)
variable (rel : ∀ {V : Type v}, SimpleGraph V → V → V → Prop)

open Classical in
/-- One bounded-degree common-neighborhood capture, excluding a sparse set of labels.
Built-in decisions and finite enumerations of a graph are irrelevant to this property. -/
noncomputable def IsCapture {V : Type v} [Fintype V] (G : SimpleGraph V)
    (rel₀ : V → V → Prop) (L : ℕ) (ε : ℝ) : Prop :=
  ∃ (J : SimpleGraph V) (Z : Finset V), J.maxDegree ≤ L ∧
    failMass G (fun S => ¬ (S : Set V).Pairwise J.Adj) ≤ ε * (nV V)^2 ∧
    (Z.card : ℝ) ≤ ε*nV V ∧ ∀ u ∉ Z, ∀ w ∉ Z, J.Adj u w → rel₀ u w

/-- Input on a class of graphs, all examined at large orders. -/
abbrev HaveCapture : Prop := ∀ ε : ℝ, 0 < ε → ∃ L N : ℕ,
  ∀ {V : Type v} [Fintype V] (G : SimpleGraph V), P G → N ≤ Fintype.card V → IsCapture G (rel G) L ε

abbrev HaveCap : Prop := ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
  ∀ {V : Type v} [Fintype V] (G : SimpleGraph V), P G → N ≤ Fintype.card V →
    failMass G (fun S => 28 < S.card) ≤ ε * (nV V)^2

abbrev HaveTail : Prop := ∀ ε : ℝ, 0 < ε → ∃ R N : ℕ,
  ∀ {V : Type v} [Fintype V] (G : SimpleGraph V), P G → N ≤ Fintype.card V →
    failMass G (fun S => R < S.card) ≤ ε * (nV V)^2

theorem cap_of_capture (D : ℝ) (hD : 0 ≤ D)
    (deg : ∀ {V : Type v} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], P G →
      ∀ u, (G.degree u : ℝ) ≤ D * Real.sqrt (nV V))
    (htail : HaveTail P) (hcap : HaveCapture P @rel)
    (collapse : ∀ {V : Type v} [Fintype V] (G : SimpleGraph V), P G →
      ∀ F : Finset V, F.card = 29 → (F : Set V).Pairwise (rel G) → (common G F).card ≤ 119) :
    HaveCap P := by
  classical
  intro ε hε
  obtain ⟨R,N₁,hR⟩ := htail (ε/4) (by positivity)
  let a := ε / (4 * ((R:ℝ)+1) * (D^2+1))
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : a ≤ ε/4 := by
    dsimp only [a]; apply div_le_div_of_nonneg_left hε.le (by norm_num)
    nlinarith only [sq_nonneg D, Nat.cast_nonneg (α:=ℝ) R,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) R) (sq_nonneg D)]
  obtain ⟨L,N₂,hL⟩ := hcap a ha
  let X : ℝ := (R:ℝ)*2^(L+1)*(119:ℝ)^2
  obtain ⟨N₃,h₃⟩ := exists_nat_ge (4*X/ε)
  refine ⟨max N₁ (max N₂ N₃), ?_⟩
  intro V inst G hg hn
  have h₁ := hR G hg ((le_max_left ..).trans hn)
  obtain ⟨J,Z,hL',hfail,hZ,hrob⟩ := hL G hg ((le_max_left N₂ N₃).trans ((le_max_right ..).trans hn))
  have hN₃ : N₃ ≤ Fintype.card V := (le_max_right N₂ N₃).trans ((le_max_right ..).trans hn)
  have hX : 4*X ≤ nV V * ε := (div_le_iff₀ hε).mp <| h₃.trans (by exact_mod_cast hN₃)
  have hn₀ : 0 ≤ nV V := Nat.cast_nonneg _
  have hB (F : Finset V) (hFc : F.card = 28+1) (hFZ : Disjoint F Z) (hp : (F : Set V).Pairwise J.Adj) :
      ((common G F).card : ℝ) ≤ 119 := by
    exact_mod_cast collapse G hg F hFc (fun _ hu _ hv hne => hrob _ (disjoint_left.mp hFZ hu)
      _ (disjoint_left.mp hFZ hv) (hp hu hv hne))
  have h := failMass_above_le_of_collapse_moment G J 28 R Z
    (fun u => (J.degree_le_maxDegree _).trans hL') hB
  have hsq : ∀ u : V, (G.degree u : ℝ)^2 ≤ D^2*nV V := by
    intro u; simpa only [mul_pow, Real.sq_sqrt hn₀] using
      (sq_le_sq₀ (Nat.cast_nonneg _) (mul_nonneg hD (Real.sqrt_nonneg _))).mpr (deg G hg u)
  have hZsum : ∑ u ∈ Z, (G.degree u : ℝ)^2 ≤ a*D^2*(nV V)^2 := calc
    _ ≤ ∑ _u ∈ Z, D^2*nV V := sum_le_sum fun u _ => hsq u
    _ = (Z.card : ℝ)*(D^2*nV V) := by simp
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hZ (mul_nonneg (sq_nonneg D) hn₀)]
  have hA : (R:ℝ)*a*D^2 ≤ ε/4 := by
    have hh : a*(4*((R:ℝ)+1)*(D^2+1)) = ε := by
      dsimp only [a]; exact div_mul_cancel₀ _ (by positivity)
    nlinarith only [hh, ha.le, mul_nonneg ha.le (sq_nonneg D), mul_nonneg ha.le (Nat.cast_nonneg (α:=ℝ) R)]
  have hsum := mul_le_mul_of_nonneg_right hA (sq_nonneg (nV V))
  have hXn := mul_le_mul_of_nonneg_right hX hn₀
  dsimp only [X] at hXn
  nlinarith only [h, h₁, hfail, mul_le_mul_of_nonneg_left hZsum (Nat.cast_nonneg (α:=ℝ) R),
    hXn, hsum, mul_le_mul_of_nonneg_right hb (sq_nonneg (nV V))]

/-- Assembly at fixed regularity (encoded in `P`). `L` is chosen *before* the cap
accuracy. The host order and hence the packing order cutoff may be arbitrarily large. -/
theorem end_of_uniform (hcap : HaveCapture P @rel) (hhigh : HaveCap P) :
    ∃ N : ℕ, ∀ {V : Type v} [Fintype V] (G : SimpleGraph V) (k : ℕ), P G →
      N ≤ Fintype.card V → 10^125 ≤ (2:ℕ)^k → EndOrder (nV V) k →
      (1-endTau)*nV V*Real.sqrt (28*nV V) ≤ volume G → ∃ m : ℕ, EndData G (rel G) m k := by
  classical
  obtain ⟨L,N₁,hs⟩ := hcap endTax (by norm_num [endTax])
  obtain ⟨N₂,hh⟩ := hhigh (endHigh L) (endHigh_pos L)
  obtain ⟨N₃,h₃⟩ := exists_nat_ge ((endScale L)^2)
  refine ⟨max N₁ (max N₂ N₃),?_⟩
  intro V inst G k hg hn hk hord he
  have hn₁ : N₁ ≤ Fintype.card V := (le_max_left ..).trans hn
  have hn₂ : N₂ ≤ Fintype.card V := (le_max_left N₂ N₃).trans ((le_max_right ..).trans hn)
  have hn₃ : N₃ ≤ Fintype.card V := (le_max_right N₂ N₃).trans ((le_max_right ..).trans hn)
  obtain ⟨J,Z,hL,hc,hZ,hrob⟩ := hs G hg hn₁
  let d := Real.sqrt (28 * nV V)
  have hn₀ : 0 ≤ nV V := Nat.cast_nonneg _
  have hd2 : d^2 = 28*nV V := Real.sq_sqrt (by positivity)
  have hsc : endScale L ≤ d := le_of_sq_le_sq (hd2 ▸ (h₃.trans ((by exact_mod_cast hn₃ : (N₃:ℝ) ≤ nV V).trans (by linarith)))) (Real.sqrt_nonneg _)
  refine finish_capture G J (rel G) Z L k rfl hsc he ?_ ?_ hZ hL hrob hk hord
  · change _ ≤ endTax * nV V * d^2
    rw [hd2]; nlinarith only [hc, mul_nonneg (by norm_num [endTax] : 0 ≤ endTax) (sq_nonneg (nV V))]
  · change _ ≤ endHigh L * nV V * d^2
    rw [hd2]; nlinarith only [hh G hg hn₂, mul_nonneg (endHigh_pos L).le (sq_nonneg (nV V))]

end E713.Cluster
