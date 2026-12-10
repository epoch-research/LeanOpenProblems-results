import Submission.CorridorCount
import Submission.CorridorExtract
import Submission.CorridorLayout

/-! # Counting the clean auxiliary edges in a guarded-subdivision-free graph -/

namespace Erdos571.Corridor
open SimpleGraph Finset Function
open Erdos571.Densification

variable {A B V : Type*} {R : A → B → Prop}

/-- A model-free host with rare forbidden subpaths and bounded multiplicities at
short pins admits a density estimate in terms of the old extremal number. -/
theorem corridor_edge_budget [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k K d L M : ℕ} (bad : (j : ℕ) → Finset (Seq V j))
    (hk : 1 ≤ k) (hnpos : 0 < Fintype.card V) (hdpos : 0 < d)
    (hmin : ∀ v, d ≤ G.degree v) (hmax : ∀ v, G.degree v ≤ K*d)
    (hd : countDegreeThreshold k K ≤ d) (hL : countBadThreshold k K ≤ L)
    (hb : ∀ j, 2 ≤ j → j ≤ k → L * (bad j).card ≤ Fintype.card V * d^j)
    (hp : ∀ j, 1 ≤ j → j ≤ k → ∀ x y : V, (pin (eligible G bad j j) x y).card ≤ M)
    (hc : (relGraph R).Connected) (hf : (guardGraph k R).Free G) :
    ∃ n' : ℕ, n' ≤ 2 * K*d ∧
      d^(k+2) ≤ 2 * extractLoss k M * Fintype.card V * extremalNumber n' (relGraph R) := by
  classical
  let Ω := eligible G bad k (k+2)
  have hmΩ : Fintype.card V * d^(k+2) ≤ 2 * Ω.card := many_eligible G bad hk hmin hmax hb hd hL
  have hpos : 0 < 2*Ω.card := lt_of_lt_of_le (Nat.mul_pos hnpos (pow_pos hdpos _)) hmΩ
  have hne : Ω.Nonempty := Finset.card_pos.mp (by omega)
  have hΩ {p} (h : p ∈ Ω) : IsWalk G p ∧ Injective p ∧ Avoids bad k p := (Finset.mem_filter.mp h).2
  obtain ⟨c, hcn, he⟩ := extractCore G hk Ω hne (fun _ h => (hΩ h).1)
    (fun _ h => (hΩ h).2.1) (sliceBound_eligible G bad hp)
  exact ⟨_, (c.card_auxVerts_le hmax).trans_eq (mul_assoc ..).symm,
    Nat.le_of_mul_le_mul_left (c := Fintype.card V) (by
      calc
        _ ≤ 2*Ω.card := hmΩ
        _ ≤ 2*(extractLoss k M * Fintype.card V^2 * c.P.card) := Nat.mul_le_mul_left _ he
        _ = Fintype.card V * (2*extractLoss k M * Fintype.card V*c.P.card) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ <| Nat.mul_le_mul_left _ <| c.card_le_extremalNumber hk hcn hc hf) hnpos⟩

/-- Exponent transfer on the degree (`x` is the excess over 1 in the old edge exponent). -/
noncomputable def degreeFactor (k K M : ℕ) (C x : ℝ) :=
  (2*(extractLoss k M : ℝ)*C*(2*(K:ℝ))^(1+x)) ^ (1/((k:ℝ)+1-x))

/-- The light case of the guarded subdivision transfer, on the output of the
almost-regular extraction with integral lower and upper degree bounds. -/
theorem corridor_degree_le [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k K d L M : ℕ} (bad : (j : ℕ) → Finset (Seq V j))
    (hk : 1 ≤ k) (hnpos : 0 < Fintype.card V) (hdpos : 0 < d)
    (hmin : ∀ v, d ≤ G.degree v) (hmax : ∀ v, G.degree v ≤ K*d)
    (hd : countDegreeThreshold k K ≤ d) (hL : countBadThreshold k K ≤ L)
    (hb : ∀ j, 2 ≤ j → j ≤ k → L * (bad j).card ≤ Fintype.card V * d^j)
    (hp : ∀ j, 1 ≤ j → j ≤ k → ∀ u v : V, (pin (eligible G bad j j) u v).card ≤ M)
    (hc : (relGraph R).Connected) (hf : (guardGraph k R).Free G)
    {x C : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (hC : 0 ≤ C)
    (hex : ∀ n : ℕ, (extremalNumber n (relGraph R) : ℝ) ≤ C * (n:ℝ)^(1+x)) :
    (d:ℝ) ≤ degreeFactor k K M C x * (Fintype.card V:ℝ)^(1/((k:ℝ)+1-x)) := by
  obtain ⟨n', hn', he⟩ := corridor_edge_budget G bad hk hnpos hdpos hmin hmax hd hL hb hp hc hf
  have dd : (0:ℝ) < d := by exact_mod_cast hdpos
  have hp0 : (0:ℝ) ≤ 1+x := by linarith
  have he' : (d:ℝ)^(k+2) ≤ 2*(extractLoss k M:ℝ)*(Fintype.card V:ℝ)*(extremalNumber n' (relGraph R):ℝ) := by exact_mod_cast he
  have hn'R : (n':ℝ) ≤ 2*(K:ℝ)*(d:ℝ) := by exact_mod_cast hn'
  let P : ℝ := 2*(extractLoss k M:ℝ)*C*(2*(K:ℝ))^(1+x)
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hsum : (0:ℝ) < (k:ℝ)+1-x := by have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
                                      linarith
  have hh : (d:ℝ)^((k:ℝ)+1-x) ≤ P*(Fintype.card V:ℝ) := by
    apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos dd (1+x))).mp
    calc
      _ = (d:ℝ)^(k+2) := by rw [←Real.rpow_add dd, show ((k:ℝ)+1-x)+(1+x) = ((k+2:ℕ):ℝ) by push_cast; ring, Real.rpow_natCast]
      _ ≤ _ := he'
      _ ≤ 2*(extractLoss k M:ℝ)*(Fintype.card V:ℝ)*(C*(2*(K:ℝ)*(d:ℝ))^(1+x)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (hex _).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hn'R hp0) hC)
      _ = _ := by rw [Real.mul_rpow (by positivity : 0 ≤ 2*(K:ℝ)) dd.le]; dsimp [P]; ring
  have hfinal := (Real.le_rpow_inv_iff_of_pos dd.le (mul_nonneg hP (by positivity)) hsum).mpr hh
  rw [Real.mul_rpow hP (by positivity)] at hfinal
  simpa only [degreeFactor, one_div, P] using hfinal

end Erdos571.Corridor
