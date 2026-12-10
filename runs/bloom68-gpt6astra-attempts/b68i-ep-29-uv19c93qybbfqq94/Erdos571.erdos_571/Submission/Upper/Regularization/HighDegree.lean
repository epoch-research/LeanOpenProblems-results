import Submission.Upper.Regularization.Counting

/-! High-degree deletion in a normalized-density maximizing vertex set. -/
set_option backward.isDefEq.respectTransparency false
namespace Erdos571.Upper.Regularization
open Finset Function SimpleGraph
open scoped Classical
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)

/-- A small vertex set carries little degree mass in a normalized-density
maximizer. A best fixed-cardinality subset of its complement replaces the
usual uniform random sample, by the proved subset-average inequality. -/
theorem small_set_degree_sum (U A : Finset V) (hAU : A ⊆ U) (hU : U.Nonempty)
    (α : ℝ) (_hα : 0 < α) (hα1 : α ≤ 1)
    (hmax : ∀ S ⊆ U, (mass G S : ℝ) ≤
      (mass G U : ℝ)*((S.card : ℝ)/(U.card : ℝ))^(1+α))
    (hq : (A.card : ℝ)/(U.card : ℝ) ≤ 1/2) :
    (cross G A U : ℝ) ≤ 5*(mass G U : ℝ)*((A.card : ℝ)/(U.card : ℝ))^α := by
  let p : ℝ := U.card
  let a : ℝ := A.card
  let E : ℝ := mass G U
  let q : ℝ := a/p
  have hp : 0 < p := by dsimp [p]; exact_mod_cast card_pos.mpr hU
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hq0 : 0 ≤ q := div_nonneg ha0 hp.le
  change q ≤ 1/2 at hq
  by_cases hAzero : A.card = 0
  · have hA : A = ∅ := card_eq_zero.mp hAzero
    simp only [hA, cross_empty_left, Nat.cast_zero]
    positivity
  have ha : 0 < a := by dsimp [a]; exact_mod_cast Nat.pos_of_ne_zero hAzero
  have hqpos : 0 < q := div_pos ha hp
  let B := U \ A
  have hBU : B ⊆ U := sdiff_subset
  have hcard : A.card + B.card = U.card := by simpa [B, add_comm] using card_sdiff_add_card_eq_card hAU
  have hcardR : a+(B.card : ℝ) = p := by dsimp [a, p]; exact_mod_cast hcard
  have hsmall : A.card ≤ B.card := by
    have hq' : a ≤ (1/2)*p := (div_le_iff₀ hp).mp hq
    have hh : (A.card : ℝ) ≤ B.card := by change a ≤ _; linarith
    exact_mod_cast hh
  obtain ⟨T, hTB, hTa, havg⟩ := exists_subset_average B A.card hsmall
    (fun v => (degreeInto G A v : ℝ))
  have hTU : T ⊆ U := hTB.trans hBU
  have hdisj : Disjoint A T :=
    (disjoint_sdiff_self_right : Disjoint A (U \ A)).mono_right hTB
  have hST : A ∪ T ⊆ U := union_subset hAU hTU
  have hsize : (A ∪ T).card = 2*A.card := by rw [card_union_of_disjoint hdisj, hTa]; omega
  have havg' : a*(cross G A B : ℝ) ≤ (B.card : ℝ)*(cross G A T : ℝ) := by
    rw [cross_symm G A B, cross_symm G A T]
    simpa only [cross, Nat.cast_sum, a] using havg
  have hcross : (cross G A B : ℝ) ≤ E * 2^(1+α) * q^α := by
    have hc : (cross G A T : ℝ) ≤ mass G (A ∪ T) := by
      exact_mod_cast cross_mono G (subset_union_left : A ⊆ A ∪ T) (subset_union_right : T ⊆ A ∪ T)
    have hm := hmax (A ∪ T) hST
    have hm' : (mass G (A ∪ T) : ℝ) ≤ E*(2*q)^(1+α) := by
      simpa only [hsize, Nat.cast_mul, Nat.cast_ofNat, E, q, a, p, mul_div_assoc] using hm
    have hBa : (B.card : ℝ) ≤ p := by linarith
    have hb : a*(cross G A B : ℝ) ≤ p*(E*(2*q)^(1+α)) :=
      havg'.trans ((mul_le_mul_of_nonneg_left (hc.trans hm') (by positivity)).trans
        (mul_le_mul_of_nonneg_right hBa (by positivity)))
    have hqp : q*p = a := by dsimp [q]; exact div_mul_cancel₀ a hp.ne'
    have hpow : (2*q)^(1+α) = 2^(1+α)*(q*q^α) := by
      rw [Real.mul_rpow (by norm_num) hq0, Real.rpow_add hqpos, Real.rpow_one]
    rw [hpow] at hb
    apply (mul_le_mul_iff_right₀ ha).mp
    calc
      _ ≤ p*(E*(2^(1+α)*(q*q^α))) := hb
      _ = a*(E*2^(1+α)*q^α) := by rw [← hqp]; ring
  have hmass : (mass G A : ℝ) ≤ E*q^α := by
    have hm := hmax A hAU
    change (mass G A : ℝ) ≤ E*q^(1+α) at hm
    rw [Real.rpow_add hqpos, Real.rpow_one] at hm
    apply hm.trans
    have hq1 : q ≤ 1 := by linarith
    have hh := mul_le_mul_of_nonneg_right hq1 (Real.rpow_nonneg hq0 α)
    simpa only [one_mul] using mul_le_mul_of_nonneg_left hh hE
  have htwo : (2 : ℝ)^(1+α) ≤ 4 := by
    have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (show 1+α ≤ (2 : ℝ) by linarith)
    norm_num at hh ⊢
    exact hh
  have hcross' : (cross G A B : ℝ) ≤ 4*E*q^α := by
    apply hcross.trans
    nlinarith [Real.rpow_nonneg hq0 α,
      mul_le_mul_of_nonneg_left htwo (mul_nonneg hE (Real.rpow_nonneg hq0 α))]
  have hu : A ∪ B = U := union_sdiff_of_subset hAU
  have he := cross_union_right (G := G) (S := A)
    (disjoint_sdiff_self_right : Disjoint A B)
  rw [hu] at he
  have heR : (cross G A U : ℝ) = (mass G A : ℝ)+(cross G A B : ℝ) := by exact_mod_cast he
  change (cross G A U : ℝ) ≤ 5*E*q^α
  linarith

/-- Choose a degree cutoff depending only on the fixed positive exponent. -/
theorem exists_cutoff (α : ℝ) (hα : 0 < α) :
    ∃ K : ℕ, 2 ≤ K ∧ (20 : ℝ) ≤ (K : ℝ)^α := by
  obtain ⟨K, hK⟩ := exists_nat_gt (max (2 : ℝ) ((20 : ℝ)^(1/α)))
  have hK2 : (2 : ℝ) ≤ K := (le_max_left _ _).trans hK.le
  refine ⟨K, by exact_mod_cast hK2, ?_⟩
  have hx : (20 : ℝ)^(1/α) ≤ K := (le_max_right _ _).trans hK.le
  have hh := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 20) _) hx hα.le
  have he : ((20 : ℝ)^(1/α))^α = 20 := by
    rw [← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ hα.ne', Real.rpow_one]
  rwa [he] at hh

/-- Deleting vertices above a fixed multiple of the average degree keeps at
least half the ordered edge mass of a normalized-density maximizer. -/
theorem delete_high_degree (U : Finset V) (hU : U.Nonempty) (hE : 0 < mass G U)
    (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1) (K : ℕ) (hK : 2 ≤ K)
    (hKpow : (20 : ℝ) ≤ (K : ℝ)^α)
    (hmax : ∀ S ⊆ U, (mass G S : ℝ) ≤
      (mass G U : ℝ)*((S.card : ℝ)/(U.card : ℝ))^(1+α)) :
    ∃ B ⊆ U, (mass G U : ℝ) ≤ 2*(mass G B : ℝ) ∧
      ∀ v ∈ B, (degreeInto G U v : ℝ) ≤ (K : ℝ)*(mass G U : ℝ)/(U.card : ℝ) := by
  let p : ℝ := U.card
  let E : ℝ := mass G U
  have hp : 0 < p := by dsimp [p]; exact_mod_cast card_pos.mpr hU
  have hER : 0 < E := by dsimp [E]; exact_mod_cast hE
  have hKR : 0 < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  let A := U.filter (fun v => (K : ℝ)*E/p < (degreeInto G U v : ℝ))
  have hAU : A ⊆ U := filter_subset _ _
  let q : ℝ := (A.card : ℝ)/p
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hsum : (A.card : ℝ)*((K : ℝ)*E/p) ≤ E := by
    calc
      _ = ∑ _v ∈ A, (K : ℝ)*E/p := by simp
      _ ≤ ∑ v ∈ A, (degreeInto G U v : ℝ) := sum_le_sum fun v hv => (mem_filter.mp hv).2.le
      _ = (cross G A U : ℝ) := by simp [cross]
      _ ≤ E := by dsimp [E, mass]; exact_mod_cast cross_mono G hAU (Subset.refl U)
  have hqK : q ≤ 1/(K : ℝ) := by
    have he : (A.card : ℝ)*((K : ℝ)*E/p) = ((K : ℝ)*q)*E := by dsimp [q]; ring
    rw [he] at hsum
    have hh : (K : ℝ)*q ≤ 1 := (mul_le_mul_iff_left₀ hER).mp (by simpa only [one_mul] using hsum)
    apply (le_div_iff₀ hKR).mpr
    nlinarith
  have hqhalf : q ≤ 1/2 := hqK.trans (by
    apply (div_le_div_iff₀ hKR (by norm_num : (0 : ℝ) < 2)).mpr
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK
    linarith)
  have hsmall := small_set_degree_sum G U A hAU hU α hα hα1 hmax hqhalf
  have hqpow : q^α ≤ 1/20 := by
    apply (Real.rpow_le_rpow hq0 hqK hα.le).trans
    rw [Real.div_rpow (by norm_num) hKR.le, Real.one_rpow]
    exact (div_le_div_iff₀ (Real.rpow_pos_of_pos hKR α) (by norm_num : (0 : ℝ) < 20)).mpr (by nlinarith)
  have hcut : (cross G A U : ℝ) ≤ E/4 := by
    apply hsmall.trans
    have hh := mul_le_mul_of_nonneg_left hqpow (show 0 ≤ 5*E by positivity)
    change 5*E*q^α ≤ E/4
    linarith
  refine ⟨U \ A, sdiff_subset, ?_, ?_⟩
  · have hh : E ≤ (mass G (U \ A) : ℝ)+2*(cross G A U : ℝ) := by
      dsimp [E]
      exact_mod_cast mass_compl_lower G U A hAU
    change E ≤ _
    linarith
  · intro v hv
    have hvU := (mem_sdiff.mp hv).1
    have hvA := (mem_sdiff.mp hv).2
    have hn : ¬ (K : ℝ)*E/p < (degreeInto G U v : ℝ) := by
      intro hh
      exact hvA (mem_filter.mpr ⟨hvU, hh⟩)
    exact le_of_not_gt hn

end Erdos571.Upper.Regularization
