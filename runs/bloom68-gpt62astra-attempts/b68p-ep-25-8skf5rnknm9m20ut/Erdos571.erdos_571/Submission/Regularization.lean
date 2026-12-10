import Submission.Contracts
import Submission.RGTrim
import Submission.RGHost

/-! Passage from a bound for almost regular bipartite hosts to an ordinary edge bound.
The degree-window constant depends only on the exponent, not on the host. -/
namespace E571
open Finset SimpleGraph RG

private theorem exists_cutoff {η : ℝ} (hη : 0 < η) : ∃ q : ℕ, 0 < q ∧ 4 ≤ (q:ℝ)^η := by
  obtain ⟨q,hq⟩ := exists_nat_gt ((4:ℝ)^η⁻¹)
  have pos : 0 < (4:ℝ)^η⁻¹ := by positivity
  refine ⟨q, Nat.cast_pos.mp (pos.trans hq), ?_⟩
  calc (4:ℝ) = ((4:ℝ)^η⁻¹)^η := (Real.rpow_inv_rpow (by norm_num) hη.ne').symm
       _ ≤ _ := Real.rpow_le_rpow pos.le hq.le hη.le

private theorem core_order_pow {η : ℝ} (hη : 0 ≤ η) (h₁ : η ≤ 1) {k n : ℕ} (h : k ≤ 2*n) :
    (k:ℝ)^η ≤ 2 * (n:ℝ)^η := calc
  _ ≤ ((2:ℝ)*n)^η := Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) hη
  _ = (2:ℝ)^η * (n:ℝ)^η := Real.mul_rpow (by norm_num) (by positivity)
  _ ≤ (2:ℝ)^(1:ℝ) * (n:ℝ)^η := by gcongr; norm_num
  _ = _ := by rw [Real.rpow_one]

/-- Regularize a density-maximizing disjoint rectangle of the ordinary graph and
apply the assumed bipartite degree bound to its nonempty core. -/
theorem regularization : Regularization := by
  classical
  intro P m η hη h₁ hreg
  obtain ⟨q,hq,hqpow⟩ := exists_cutoff hη
  obtain ⟨C,hC⟩ := hreg (16*q) (by positivity)
  refine ⟨2*(8+32*C), ?_⟩
  intro V _ G _ hno
  obtain ⟨X,Y,hdis,hmax⟩ := maximizer G η
  let n := scale X Y
  let e := edges G X Y
  have density_bound : score G η X Y ≤ 8+32*(C:ℝ) := by
    change (e:ℝ) / (n:ℝ)^(1+η) ≤ _
    by_cases hn0 : n = 0
    · simp only [hn0, Nat.cast_zero, Real.zero_rpow (by linarith : 1+η ≠ 0), div_zero]
      positivity
    have hn : 0 < n := Nat.pos_of_ne_zero hn0
    have hnr : 0 < (n:ℝ) := by exact_mod_cast hn
    apply (div_le_iff₀ (Real.rpow_pos_of_pos hnr _)).mpr
    rw [Real.rpow_add hnr, Real.rpow_one]
    let d := e / (8*n)
    have floor_lo : 8*n*d ≤ e := Nat.mul_div_le ..
    have floor_hi : e < 8*n*(d+1) := Nat.lt_mul_div_succ e (by positivity)
    by_cases hd0 : d = 0
    · -- The degree parameter would vanish; use the linear edge bound instead.
      rw [hd0, zero_add, mul_one] at floor_hi
      have pow1 : 1 ≤ (n:ℝ)^η := Real.one_le_rpow (by exact_mod_cast hn) hη.le
      calc (e:ℝ) ≤ 8*(n:ℝ) := by exact_mod_cast floor_hi.le
           _ ≤ 8*((n:ℝ)*(n:ℝ)^η) := by nlinarith only [mul_le_mul_of_nonneg_left pow1 hnr.le]
           _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) C]) (by positivity)
    · have hd : 0 < d := Nat.pos_of_ne_zero hd0
      have he : 0 < e := lt_of_lt_of_le (by positivity : 0 < 8*n*d) floor_lo
      have hi : e ≤ 16*n*d := calc
        e ≤ 8*n*(d+1) := floor_hi.le
        _ ≤ 8*n*(2*d) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
      obtain ⟨S,hS,T,hT,hs,degS,degT⟩ := regular_core G hη.le hqpow X Y hdis hmax he hn floor_lo hi
      let _ : Nonempty S := hs.to_subtype
      have bound := hC (cross G S T) (side S T) (cross_proper G S T) d hd (by
        rintro (x|y)
        · rw [cross_degree_left]; exact degS x x.property
        · rw [cross_degree_right]; exact degT y y.property)
        (fun hr ↦ hno (route_of_cross G S T (hdis.mono hS hT) hr))
      have hord : Fintype.card (S ⊕ T) ≤ 2*n := by
        rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
        have l : S.card ≤ n := (card_le_card hS).trans (le_max_left ..)
        have r : T.card ≤ n := (card_le_card hT).trans (le_max_right ..)
        omega
      have b := bound.trans (mul_le_mul_of_nonneg_left (core_order_pow hη.le h₁ hord) (by positivity))
      calc (e:ℝ) ≤ 16*(n:ℝ)*d := by exact_mod_cast hi
           _ ≤ 16*(n:ℝ)*(C*(2*(n:ℝ)^η)) := mul_le_mul_of_nonneg_left b (by positivity)
           _ = (32*C)*((n:ℝ)*(n:ℝ)^η) := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  obtain ⟨A,B,hab,cut⟩ := half_cut G
  have size_le : scale A B ≤ Fintype.card V := max_le A.card_le_univ B.card_le_univ
  have hp : (scale A B : ℝ)^(1+η) ≤ (Fintype.card V : ℝ)^(1+η) :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast size_le) (by linarith)
  have b := (hmax A B hab).trans (mul_le_mul density_bound hp (by positivity) (by positivity))
  calc (G.edgeFinset.card : ℝ) ≤ 2*(edges G A B:ℝ) := by exact_mod_cast cut
       _ ≤ 2*((8+32*(C:ℝ))*(Fintype.card V:ℝ)^(1+η)) := by linarith only [b]
       _ = _ := by push_cast; ring

end E571
