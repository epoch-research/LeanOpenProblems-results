import Submission.Proof.MixedCoverageGamma
import Submission.Proof.SingleWeakCollisionBasics

/-! Absolute physical first and second moments. No homomorphism-relative law,
no thin diagonal, and no clique-conditioned sampling appear. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
open Finset WeakSector
open scoped Classical
namespace MixedCoverage
attribute [local instance 2000] WeakSector.graphDecidable sampleFintype
variable {V : Type*} [Fintype V]

noncomputable def r (T K B : SimpleGraph V) (role : V → Fin 4) (p b z : V) : ℝ :=
  ∑ A, coeff T K B role p A z b
noncomputable def centreLoad (T K B : SimpleGraph V) (role : V → Fin 4) (b : V) : ℝ :=
  ∑ p, ∑ z, r T K B role p b z / (K.degree p:ℝ)

lemma r_nonneg (T K B : SimpleGraph V) (role : V → Fin 4) (p b z : V) : 0 ≤ r T K B role p b z :=
  sum_nonneg (fun A _ => coeff_nonneg _ _ _ _ _ _ _ _)
lemma r_cap (T K B : SimpleGraph V) (hTK : T ≤ K) (role : V → Fin 4) (U : ℝ) (hU : 0 ≤ U)
    (hcap : SingleWeak.OffBMesocap K (B.edgeFinset : Set (Sym2 V)) U) (p b z : V) :
    r T K B role p b z ≤ U := by
  by_cases hpos : ∃ A, coeff T K B role p A z b ≠ 0
  · obtain ⟨A,hA⟩ := hpos
    have hi := (coeff_support hA).1
    have hb := pool_data T K B hTK p A z b hi.2.2.2
    have hpb := hcap p b hb.2.2.1.symm (by simpa using hb.2.2.2)
    calc
      _ ≤ ∑ A : V, if A ∈ K.neighborFinset p ∩ K.neighborFinset b then (1:ℝ) else 0 := by
        apply sum_le_sum
        intro A _
        by_cases h : coeff T K B role p A z b = 0
        · rw [h]; split_ifs <;> norm_num
        · have hcell := (coeff_support h).1
          have hc := pool_data T K B hTK p A z b hcell.2.2.2
          have hm : A ∈ K.neighborFinset p ∩ K.neighborFinset b := by simp [hcell.1,hc.1.symm]
          rw [if_pos hm]; exact coeff_le_one _ _ _ _ _ _ _ _
      _ = (codeg K p b:ℝ) := by simp only [sum_boole,filter_mem_eq_inter,univ_inter,codeg]
      _ ≤ _ := hpb
  · have hz (A : V) : coeff T K B role p A z b = 0 := by by_contra h; exact hpos ⟨A,h⟩
    simp only [r,hz,sum_const_zero]; exact hU

lemma coeff_row_supported (T K B : SimpleGraph V) (role : V → Fin 4) (p A z : V) :
    (∑ b, coeff T K B role p A z b) ≤ if K.Adj p A ∧ K.Adj p z then (1:ℝ) else 0 := by
  by_cases h : K.Adj p A ∧ K.Adj p z
  · rw [if_pos h]; exact coeff_sum_le _ _ _ _ _ _ _
  · have hz (b : V) : coeff T K B role p A z b = 0 := by
      by_contra hn; have hi := (coeff_support hn).1; exact h ⟨hi.1,hi.2.1⟩
    simp only [hz,sum_const_zero,if_neg h,le_refl]

lemma r_row (T K B : SimpleGraph V) (role : V → Fin 4) (p z : V) :
    (∑ b, r T K B role p b z) ≤ if K.Adj p z then (K.degree p:ℝ) else 0 := by
  unfold r
  rw [sum_comm]
  calc
    _ ≤ ∑ A : V, if K.Adj p A ∧ K.Adj p z then (1:ℝ) else 0 :=
      sum_le_sum (fun A _ => coeff_row_supported _ _ _ _ _ _ _)
    _ = _ := by
      by_cases h : K.Adj p z
      · simp only [h,and_true,if_true]
        have he : (univ.filter (K.Adj p)) = K.neighborFinset p := by ext A; simp
        simp only [sum_boole,he,K.card_neighborFinset_eq_degree]
      · simp [h]

lemma r_total (T K B : SimpleGraph V) (role : V → Fin 4) :
    (∑ p, ∑ z, ∑ b, r T K B role p b z / (K.degree p:ℝ)) ≤ ∑ p : V, (K.degree p:ℝ) := by
  apply sum_le_sum
  intro p _
  calc
    _ ≤ ∑ z : V, (if K.Adj p z then (K.degree p:ℝ) else 0)/(K.degree p:ℝ) := by
      apply sum_le_sum
      intro z _
      rw [← sum_div]
      exact div_le_div_of_nonneg_right (r_row _ _ _ _ _ _) (Nat.cast_nonneg _)
    _ = (K.degree p:ℝ) := by
      by_cases hp : K.degree p=0
      · simp [hp]
      · have hd : (K.degree p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp
        have he : univ.filter (K.Adj p) = K.neighborFinset p := by ext A; simp
        simp only [ite_div,div_self hd,zero_div,sum_boole,he,K.card_neighborFinset_eq_degree]

/-- Same-anchor witnesses: the exact degree denominator cancels. -/
theorem same_moment (T K B : SimpleGraph V) (hTK : T ≤ K) (role : V → Fin 4) (U M : ℝ) (hU : 0 ≤ U)
    (hcap : SingleWeak.OffBMesocap K (B.edgeFinset : Set (Sym2 V)) U)
    (hdeg : ∀ p, (K.degree p:ℝ) ≤ M) :
    (∑ p, ∑ z, ∑ b, r T K B role p b z ^2 / (K.degree p:ℝ)) ≤ U*(Fintype.card V:ℝ)*M := by
  have hpoint (p z b : V) : r T K B role p b z ^2/(K.degree p:ℝ) ≤
      U*(r T K B role p b z/(K.degree p:ℝ)) := by
    have h := mul_le_mul_of_nonneg_right (r_cap T K B hTK role U hU hcap p b z) (r_nonneg T K B role p b z)
    rw [pow_two]
    simpa only [mul_div_assoc] using div_le_div_of_nonneg_right h (Nat.cast_nonneg (K.degree p))
  calc
    _ ≤ U*(∑ p, ∑ z, ∑ b, r T K B role p b z/(K.degree p:ℝ)) := by
      simp only [mul_sum]; exact sum_le_sum (fun p _ => sum_le_sum (fun z _ => sum_le_sum (fun b _ => hpoint p z b)))
    _ ≤ U*(∑ p : V, (K.degree p:ℝ)) := mul_le_mul_of_nonneg_left (r_total _ _ _ _) hU
    _ ≤ U*(∑ _p : V, M) := mul_le_mul_of_nonneg_left (sum_le_sum (fun p _ => hdeg p)) hU
    _ = _ := by simp only [sum_const,card_univ,nsmul_eq_mul]; ring

lemma coeff_column (T K B : SimpleGraph V) (hTK : T ≤ K) (role : V → Fin 4) (h9 : SquareCore.LocalNine K B) (A z b : V) :
    (∑ p, coeff T K B role p A z b) ≤ if K.Adj b A ∧ K.Adj b z then (80:ℝ) else 0 := by
  by_cases hb : K.Adj b A ∧ K.Adj b z
  · rw [if_pos hb]
    calc
      _ ≤ ∑ p ∈ K.neighborFinset A ∩ K.neighborFinset z, kernel T K B A z p b := by
        have he : (∑ p ∈ K.neighborFinset A ∩ K.neighborFinset z, kernel T K B A z p b) =
            ∑ p : V, if p ∈ K.neighborFinset A ∩ K.neighborFinset z then kernel T K B A z p b else 0 := by
          rw [← sum_filter]; simp only [filter_mem_eq_inter,univ_inter]
        rw [he]
        apply sum_le_sum
        intro p _
        by_cases hp : p ∈ K.neighborFinset A ∩ K.neighborFinset z
        · rw [if_pos hp]; exact coeff_le_kernel _ _ _ _ _ _ _ _
        · have hz : coeff T K B role p A z b = 0 := by
            by_contra hn
            have hi := (coeff_support hn).1
            exact hp (by simp [hi.1.symm,hi.2.1.symm])
          simp only [hz,if_neg hp,le_refl]
      _ ≤ 80 := kernel_column T K B hTK h9 A z b
  · have hz (p : V) : coeff T K B role p A z b = 0 := by
      by_contra hn
      have hi := pool_data T K B hTK p A z b (coeff_support hn).1.2.2.2
      exact hb ⟨hi.1.symm,hi.2.1.symm⟩
    simp only [hz,sum_const_zero,if_neg hb,le_refl]

lemma centreLoad_nonneg (T K B : SimpleGraph V) (role : V → Fin 4) (b : V) :
    0 ≤ centreLoad T K B role b := by
  apply sum_nonneg; intro p _; apply sum_nonneg; intro z _
  exact div_nonneg (r_nonneg _ _ _ _ _ _ _) (Nat.cast_nonneg _)

/-- Whole-pool column cancellation replaces every bounded-codegree C. -/
theorem centreLoad_le (T K B : SimpleGraph V) (hTK : T ≤ K) (role : V → Fin 4) (h9 : SquareCore.LocalNine K B)
    (m : ℝ) (hm : 0 < m) (hmin : ∀ p, 0 < K.degree p → m ≤ K.degree p) (b : V) :
    centreLoad T K B role b ≤ (80/m)*(K.degree b:ℝ)^2 := by
  have hpoint (p A z : V) : coeff T K B role p A z b/(K.degree p:ℝ) ≤ coeff T K B role p A z b/m := by
    by_cases hp : 0 < K.degree p
    · exact div_le_div₀ (coeff_nonneg _ _ _ _ _ _ _ _) le_rfl hm (hmin p hp)
    · have hd : K.degree p=0 := Nat.eq_zero_of_not_pos hp
      simp only [hd,Nat.cast_zero,div_zero]
      exact div_nonneg (coeff_nonneg _ _ _ _ _ _ _ _) hm.le
  have hsum : (∑ p, ∑ z, ∑ A, coeff T K B role p A z b) ≤ 80*(K.degree b:ℝ)^2 := by
    rw [SingleWeak.sum_reverse_three]
    calc
      _ ≤ ∑ A : V, ∑ z : V, if K.Adj b A ∧ K.Adj b z then (80:ℝ) else 0 :=
        sum_le_sum (fun A _ => sum_le_sum (fun z _ => coeff_column _ _ _ hTK _ h9 A z b))
      _ = _ := by
        have hn : univ.filter (K.Adj b) = K.neighborFinset b := by ext A; simp
        have hrow (A : V) : (∑ z : V, if K.Adj b A ∧ K.Adj b z then (80:ℝ) else 0) =
            if K.Adj b A then (K.degree b:ℝ)*80 else 0 := by
          by_cases hA : K.Adj b A
          · simp only [hA,true_and,if_true]
            rw [← sum_filter,hn]
            simp only [sum_const,K.card_neighborFinset_eq_degree,nsmul_eq_mul]
          · simp [hA]
        simp_rw [hrow]
        rw [← sum_filter,hn]
        simp only [sum_const,K.card_neighborFinset_eq_degree,nsmul_eq_mul]
        ring
  calc
    _ = ∑ p, ∑ z, ∑ A, coeff T K B role p A z b/(K.degree p:ℝ) := by simp only [centreLoad,r,sum_div]
    _ ≤ ∑ p, ∑ z, ∑ A, coeff T K B role p A z b/m :=
      sum_le_sum (fun p _ => sum_le_sum (fun z _ => sum_le_sum (fun A _ => hpoint p A z)))
    _ = (∑ p, ∑ z, ∑ A, coeff T K B role p A z b)/m := by simp only [sum_div]
    _ ≤ (80*(K.degree b:ℝ)^2)/m := div_le_div_of_nonneg_right hsum hm.le
    _ = _ := by ring

theorem centre_second_moment (T K B : SimpleGraph V) (hTK : T ≤ K) (role : V → Fin 4) (h9 : SquareCore.LocalNine K B)
    (M m : ℝ) (hM : 0 ≤ M) (hm : 0 < m) (hmin : ∀ p, 0 < K.degree p → m ≤ K.degree p)
    (hdeg : ∀ p, (K.degree p:ℝ) ≤ M) :
    (∑ b, centreLoad T K B role b ^2) ≤ 6400*(Fintype.card V:ℝ)*M^4/m^2 := by
  have hb (b : V) : centreLoad T K B role b ≤ (80/m)*M^2 :=
    (centreLoad_le _ _ _ hTK _ h9 m hm hmin b).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (hdeg b) 2) (by positivity))
  calc
    _ ≤ ∑ _b : V, ((80/m)*M^2)^2 := sum_le_sum (fun b _ =>
      pow_le_pow_left₀ (centreLoad_nonneg _ _ _ _ _) (hb b) 2)
    _ = _ := by simp only [sum_const,card_univ,nsmul_eq_mul]; ring

lemma codeg_eq_sum (K : SimpleGraph V) (p q : V) : (codeg K p q:ℝ) =
    ∑ z : V, if K.Adj p z ∧ K.Adj q z then (1:ℝ) else 0 := by
  have he : univ.filter (fun z => K.Adj p z ∧ K.Adj q z) = K.neighborFinset p ∩ K.neighborFinset q := by ext z; simp
  simp only [sum_boole,he,codeg]

lemma sum_codeg_le (K : SimpleGraph V) (M : ℝ) (hM : 0 ≤ M) (hdeg : ∀ p, (K.degree p:ℝ) ≤ M) :
    (∑ p : V, ∑ q : V, (codeg K p q:ℝ)) ≤ (Fintype.card V:ℝ)*M^2 := by
  have hrow (p : V) : (∑ q : V, (codeg K p q:ℝ)) ≤ (K.degree p:ℝ)*M := by
    simp_rw [codeg_eq_sum]
    rw [sum_comm]
    have hz (z : V) : (∑ q : V, if K.Adj p z ∧ K.Adj q z then (1:ℝ) else 0) =
        if K.Adj p z then (K.degree z:ℝ) else 0 := by
      by_cases h : K.Adj p z
      · have he : univ.filter (fun q => K.Adj q z) = K.neighborFinset z := by ext q; simp [K.adj_comm]
        simp only [h,true_and,if_true,sum_boole,he,K.card_neighborFinset_eq_degree]
      · simp [h]
    simp_rw [hz]
    have he : univ.filter (K.Adj p) = K.neighborFinset p := by ext z; simp
    calc
      _ ≤ ∑ z : V, if K.Adj p z then M else 0 := by
        apply sum_le_sum; intro z _; split_ifs; exact hdeg z; exact le_rfl
      _ = _ := by rw [← sum_filter,he]; simp
  calc
    _ ≤ ∑ p : V, (K.degree p:ℝ)*M := sum_le_sum (fun p _ => hrow p)
    _ ≤ ∑ _p : V, M*M := sum_le_sum (fun p _ => mul_le_mul_of_nonneg_right (hdeg p) hM)
    _ = _ := by simp only [sum_const,card_univ,nsmul_eq_mul]; ring

/-- Repeated first middles are paid directly, not by a fibre-injectivity claim. -/
theorem codeg_second_moment (K : SimpleGraph V) (M : ℝ) (hM : 0 ≤ M)
    (hdeg : ∀ p, (K.degree p:ℝ) ≤ M) :
    (∑ p : V, ∑ q : V, (codeg K p q:ℝ)^2) ≤ (Fintype.card V:ℝ)*M^3 := by
  have hcodeg (p q : V) : (codeg K p q:ℝ) ≤ M := by
    have hc : codeg K p q ≤ K.degree p := by
      exact (card_le_card inter_subset_left).trans_eq (K.card_neighborFinset_eq_degree p)
    exact (Nat.cast_le.mpr hc).trans (hdeg p)
  calc
    _ ≤ M*(∑ p : V, ∑ q : V, (codeg K p q:ℝ)) := by
      simp only [mul_sum]
      apply sum_le_sum; intro p _; apply sum_le_sum; intro q _
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (hcodeg p q) (Nat.cast_nonneg _)
    _ ≤ M*((Fintype.card V:ℝ)*M^2) := mul_le_mul_of_nonneg_left (sum_codeg_le K M hM hdeg) hM
    _ = _ := by ring

end MixedCoverage
