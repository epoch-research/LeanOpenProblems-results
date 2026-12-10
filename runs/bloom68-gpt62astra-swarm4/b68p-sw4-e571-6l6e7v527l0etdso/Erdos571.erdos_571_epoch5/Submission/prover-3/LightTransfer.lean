import Submission.AlmostRegular
import Submission.LightStages
import Submission.LightModel
import Submission.LightScale

/-! # Transferring one graph's extremal exponent through a light-path port model -/
namespace Erdos571
open SimpleGraph Filter Asymptotics Finset Routes LightPack
open scoped Classical

/-- If heavy paths are sparse and a model of the old forbidden graph through the central
segments would give the new one, the new graph has the transformed extremal upper bound. -/
theorem upper_of_ports {X Y : Type*} (H : SimpleGraph X) (J : SimpleGraph Y) (l : ℕ)
    {x : ℝ} (hx₀ : 0 ≤ x) (hx : x < 1)
    (hJ : (fun n : ℕ => (extremalNumber n J : ℝ)) =O[atTop] (fun n => (n:ℝ)^(1+x)))
    (hs : HeavySparse H (l+1))
    (hport : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (A D : Finset (Fin n)) (R : A → D → Prop),
      PortModel G R l → J ⊑ relGraph R → H ⊑ G) :
    (fun n : ℕ => (extremalNumber n H : ℝ)) =O[atTop]
      (fun n => (n:ℝ) ^ (1 + 1/((l:ℝ)+2-x))) := by
  let e := 1 / ((l:ℝ) + 2 - x)
  have he : 0 < e := one_div_pos.mpr (by linarith [Nat.cast_nonneg (α := ℝ) l])
  obtain ⟨a, ha, haJ⟩ := LightScale.extremalNumber_le_mul_rpow_of_isBigO J hx₀ hJ
  apply upper_of_almost_regular H he
  intro K
  obtain ⟨B, d₀, hmany⟩ := Routes.many_light hs K
  let M := 2^(l+4) * packingFactor l B (B^2)
  let c := (M:ℝ)*a
  have hc : 0 ≤ c := mul_nonneg (Nat.cast_nonneg M) (by linarith)
  let scale := (c * (2 * (K:ℝ)) ^ (1+x)) ^ e
  refine ⟨max scale (max (d₀:ℝ) 1), ?_⟩
  intro n G hfree hn hdeg
  let d := G.minDegree
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hnexp := Real.one_le_rpow hn1 he.le
  by_cases hd : max d₀ 1 ≤ d
  · have hdpos : 0 < d := (le_max_right ..).trans hd
    obtain ⟨F,P,hB,hP,hcount⟩ := hmany n G d ((le_max_left ..).trans hd) hn G.minDegree_le_degree hdeg hfree
    have hpos : 0 < P.card := by
      by_contra! hp
      rw [Nat.eq_zero_of_le_zero hp, Nat.mul_zero] at hcount
      exact (not_lt_of_ge hcount) (Nat.mul_pos hn (pow_pos hdpos _))
    obtain ⟨A,D,R,⟨model⟩,hsize,hedges⟩ := LightModel.extract G hdeg hP hB hpos
    have hmacro : J.Free (relGraph R) := fun h => hfree (hport n G A D R model h)
    have hcard : Nat.card (PortEdge R) ≤ extremalNumber (A.card + D.card) J := by
      simpa only [Fintype.card_sum, Fintype.card_coe] using
        (LightModel.card_portEdge_le R).trans (card_edgeFinset_le_extremalNumber hmacro)
    have hnum : d ^ (l+3) ≤ M * n * Nat.card (PortEdge R) := by
      apply Nat.le_of_mul_le_mul_left _ hn
      calc
        n * d ^ (l+3) ≤ 2 ^ (l+4) * P.card := hcount
        _ ≤ 2 ^ (l+4) * ((Fintype.card (Fin n))^2 * packingFactor l B (B^2) * Nat.card (PortEdge R)) :=
          Nat.mul_le_mul_left _ hedges
        _ = _ := by rw [Fintype.card_fin]; dsimp [M]; ring
    have hbound := (Nat.cast_le (α:=ℝ).mpr hcard).trans (haJ _)
    have hpow : ((A.card + D.card : ℕ) : ℝ) ^ (1+x) ≤ (2 * (K:ℝ) * d) ^ (1+x) := by
      apply Real.rpow_le_rpow (Nat.cast_nonneg _) _ (by linarith)
      exact_mod_cast (show A.card+D.card ≤ 2*K*d from hsize.trans_eq (Nat.mul_assoc ..).symm)
    have hcount' : (d:ℝ) ^ (l+3) ≤ c * n * (2 * (K:ℝ) * d) ^ (1+x) := calc
      _ ≤ (M:ℝ) * n * Nat.card (PortEdge R) := by exact_mod_cast hnum
      _ ≤ (M:ℝ) * n * (a * ((A.card+D.card : ℕ) : ℝ) ^ (1+x)) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
      _ ≤ (M:ℝ) * n * (a * (2 * (K:ℝ) * d) ^ (1+x)) := by gcongr
      _ = _ := by dsimp [c]; ring
    have hmain := LightScale.degree_le_of_scaled_light_count hx (Nat.cast_nonneg K) hc
      (Nat.cast_nonneg n) (Nat.cast_nonneg d) hcount'
    exact hmain.trans (mul_le_mul_of_nonneg_right (le_max_left scale _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  · have hd' : (d:ℝ) ≤ max (d₀:ℝ) 1 := by exact_mod_cast Nat.le_of_not_ge hd
    have hC : 0 ≤ max scale (max (d₀:ℝ) 1) := (zero_le_one.trans (le_max_right ..)).trans (le_max_right ..)
    exact (hd'.trans (le_max_right ..)).trans (le_mul_of_one_le_right hC hnexp)

end Erdos571
