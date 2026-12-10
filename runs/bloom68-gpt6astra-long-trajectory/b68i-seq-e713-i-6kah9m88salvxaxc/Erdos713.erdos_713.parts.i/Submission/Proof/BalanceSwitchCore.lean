import Submission.Proof.BalanceOwnership

/-! Actual distinct-root regeneration, including the diagonal collision loss.
No analytic conclusion is postulated as a certificate field. -/
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace Balance713
open Finset SimpleGraph
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable
noncomputable section

 theorem sum_except {A : Type*} [Fintype A] (f : A → ℝ) (y : A) :
    (∑ v, if y = v then 0 else f v) + f y = ∑ v, f v := by
  classical
  have h : (∑ v, if y = v then f v else 0) = f y := by simp
  rw [← h,← sum_add_distrib]
  apply sum_congr rfl; intro v _; split_ifs <;> ring

namespace Selective
variable {G : SimpleGraph V} {b M eta : ℝ}
variable (F : FundedPack G b M) (O : Ownership F.pack eta)

 theorem c_cap (hb : 0 ≤ b) (heta : 0 < eta) (p : Sym2 V) (v : V) :
    O.c p v ≤ 2 * F.pack.demand p * b / eta := by
  calc
    O.c p v ≤ ∑ z, (b/eta) * F.pack.q p z := by
      apply sum_le_sum; intro z _
      by_cases hz : eta < F.pack.q p z
      · have hw : O.assigned.val p s(v,z) ≤ b :=
          (O.assigned_le _ _).trans (by
            unfold SquareWeight.matrix; split_ifs
            · exact F.weight_le hb _
            · exact hb)
        calc
          _ ≤ O.assigned.val p s(v,z) :=
            mul_le_of_le_one_right (O.assigned.nonneg _ _) (O.retain_le_one _ _ _)
          _ ≤ b := hw
          _ = (b/eta)*eta := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left hz.le (div_nonneg hb heta.le)
      · simp only [Ownership.retain,if_neg hz,mul_zero]
        exact mul_nonneg (div_nonneg hb heta.le) (F.pack.q_nonneg _ _)
    _ = _ := by rw [← mul_sum,F.pack.total_q]; ring

 theorem ratio_A_nonneg (p : Sym2 V) : 0 ≤ O.assigned.row p / F.pack.demand p :=
  div_nonneg (O.assigned.row_nonneg _) (F.pack.demand_nonneg _)

 theorem ratio_A_le_one (p : Sym2 V) : O.assigned.row p / F.pack.demand p ≤ 1 := by
  by_cases hz : F.pack.demand p = 0
  · simp [hz]
  · exact (div_le_one (lt_of_le_of_ne (F.pack.demand_nonneg p) (Ne.symm hz))).mpr (O.A_le_T p)

 theorem A_zero_of_T_zero {p : Sym2 V} (hz : F.pack.demand p = 0) : O.assigned.row p = 0 :=
  le_antisymm (by simpa [hz] using O.A_le_T p) (O.assigned.row_nonneg p)

 theorem c_zero_of_A_zero {p : Sym2 V} (hz : O.assigned.row p = 0) (v : V) : O.c p v = 0 :=
  le_antisymm (by simpa [hz] using O.c_le_A p v) (O.c_nonneg p v)

 theorem mu_off {p : Sym2 V} {v : V} (h : ¬IsWedge G (p,v)) : F.mu (p,v) = 0 :=
  F.wedge_off (p,v) (by simpa using h)

 def generated : Channel G where
  val p := Sym2.lift ⟨fun y v => if y = v then 0 else
    (O.c p y * F.mu (p,v) + O.c p v * F.mu (p,y)) / F.pack.demand p,
    fun y v => by
      by_cases h : y = v
      · subst v; simp
      · simp only [if_neg h,if_neg (Ne.symm h)]; ring⟩
  nonneg p r := by
    induction r using Sym2.inductionOn with
    | _ y v =>
      change 0 ≤ if y = v then 0 else _
      split_ifs
      · exact le_rfl
      · exact div_nonneg (add_nonneg (mul_nonneg (O.c_nonneg _ _) (F.mu_nonneg _))
          (mul_nonneg (O.c_nonneg _ _) (F.mu_nonneg _))) (F.pack.demand_nonneg _)
  off p r hr := by
    induction r using Sym2.inductionOn with
    | _ y v =>
      change (if y = v then 0 else _) = 0
      by_cases h : y = v
      · simp [h]
      · rw [if_neg h]
        by_cases hy : IsWedge G (p,y)
        · have hv : ¬IsWedge G (p,v) := fun hv => hr ((pair_actual_iff G p y v).mpr ⟨hy,hv,h⟩)
          rw [O.c_off hv,mu_off F hv]; ring
        · rw [O.c_off hy,mu_off F hy]; ring

 theorem generated_val (p : Sym2 V) (y v : V) :
    (generated F O).val p s(y,v) = if y = v then 0 else
      (O.c p y * F.mu (p,v) + O.c p v * F.mu (p,y)) / F.pack.demand p := rfl

 theorem root_formula (ht : F.Tight) (p : Sym2 V) (y : V) :
    (generated F O).root p y = O.c p y +
      (O.assigned.row p / F.pack.demand p) * F.mu (p,y) -
      2 * O.c p y * F.mu (p,y) / F.pack.demand p := by
  have hm : (∑ v, F.mu (p,v)) = F.pack.demand p := by
    rw [← funding_eq_sum F.wedge_off]; exact ht p
  have hs := sum_except (fun v =>
    (O.c p y * F.mu (p,v) + O.c p v * F.mu (p,y)) / F.pack.demand p) y
  change (generated F O).root p y + _ = _ at hs
  simp only [← sum_div,sum_add_distrib,← mul_sum,← sum_mul,hm,O.c_total] at hs
  by_cases hz : F.pack.demand p = 0
  · have hc := c_zero_of_A_zero F O (A_zero_of_T_zero F O hz) y
    simp only [hz,div_zero,mul_zero,add_zero] at hs
    simp only [hz,hc,div_zero,zero_add,zero_mul,sub_zero]
    exact hs
  · have he :
        (O.c p y * F.pack.demand p + O.assigned.row p * F.mu (p,y)) / F.pack.demand p -
          (O.c p y * F.mu (p,y) + O.c p y * F.mu (p,y)) / F.pack.demand p =
        O.c p y + (O.assigned.row p / F.pack.demand p) * F.mu (p,y) -
          2 * O.c p y * F.mu (p,y) / F.pack.demand p := by field_simp; ring
    linarith

 def nu : WedgeKey V → ℝ := fun r =>
    (O.assigned.row r.1 / F.pack.demand r.1) * F.mu r

 theorem nu_nonneg (r : WedgeKey V) : 0 ≤ nu F O r :=
  mul_nonneg (ratio_A_nonneg F O _) (F.mu_nonneg _)

 theorem nu_le (r : WedgeKey V) : nu F O r ≤ F.mu r := by
  exact mul_le_of_le_one_left (F.mu_nonneg _) (ratio_A_le_one F O _)

 theorem root_le (ht : F.Tight) (p : Sym2 V) (v : V) :
    (generated F O).root p v ≤ O.c p v + nu F O (p,v) := by
  rw [root_formula F O ht]
  exact sub_le_self _ (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (O.c_nonneg _ _))
    (F.mu_nonneg _)) (F.pack.demand_nonneg _))

 theorem sum_nu (ht : F.Tight) (p : Sym2 V) : (∑ v, nu F O (p,v)) = O.assigned.row p := by
  simp only [nu,← mul_sum]
  rw [← funding_eq_sum F.wedge_off,ht p]
  by_cases hz : F.pack.demand p = 0
  · rw [hz,A_zero_of_T_zero F O hz]; ring
  · exact div_mul_cancel₀ _ hz

 theorem row_formula (ht : F.Tight) (p : Sym2 V) :
    (generated F O).row p = O.assigned.row p -
      ∑ v, O.c p v * F.mu (p,v) / F.pack.demand p := by
  have h := (generated F O).total_root p
  simp_rw [root_formula F O ht] at h
  have he : (∑ v, 2 * O.c p v * F.mu (p,v) / F.pack.demand p) =
      2 * ∑ v, O.c p v * F.mu (p,v) / F.pack.demand p := by
    rw [mul_sum]; apply sum_congr rfl; intro v _; ring
  simp only [sum_sub_distrib,sum_add_distrib,O.c_total,he] at h
  have hn := sum_nu F O ht p
  change (∑ v, (O.assigned.row p / F.pack.demand p) * F.mu (p,v)) = _ at hn
  rw [hn] at h
  linarith

 theorem row_le_A (ht : F.Tight) (p : Sym2 V) : (generated F O).row p ≤ O.assigned.row p := by
  rw [row_formula F O ht]
  exact sub_le_self _ (sum_nonneg (fun v _ => div_nonneg
    (mul_nonneg (O.c_nonneg _ _) (F.mu_nonneg _)) (F.pack.demand_nonneg _)))

 theorem c_mu_bound (hM : 0 < M) (heta : 0 < eta) (p : Sym2 V) (y v : V) :
    O.c p y * F.mu (p,v) / F.pack.demand p ≤ O.c p y / (M*eta) := by
  by_cases ha : O.assigned.row p = 0
  · rw [c_zero_of_A_zero F O ha]; simp
  · have hap := lt_of_le_of_ne (O.assigned.row_nonneg p) (Ne.symm ha)
    have ht := O.T_high hap
    calc
      _ ≤ (O.c p y * (1/M)) / F.pack.demand p :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (F.mu_le hM _) (O.c_nonneg _ _))
          (F.pack.demand_nonneg _)
      _ ≤ (O.c p y * (1/M)) / eta := div_le_div_of_nonneg_left
        (mul_nonneg (O.c_nonneg _ _) (by positivity)) heta ht.le
      _ = _ := by ring

 theorem cross_atom_bound (hM : 0 < M) (heta : 0 < eta) (p : Sym2 V) (y v : V) :
    (generated F O).val p s(y,v) ≤ (O.c p y + O.c p v) / (M*eta) := by
  rw [generated_val]
  split_ifs
  · exact div_nonneg (add_nonneg (O.c_nonneg _ _) (O.c_nonneg _ _)) (mul_nonneg hM.le heta.le)
  · rw [add_div,add_div]
    exact add_le_add (c_mu_bound F O hM heta p y v) (c_mu_bound F O hM heta p v y)

 theorem row_lower (ht : F.Tight) (hM : 0 < M) (heta : 0 < eta) (p : Sym2 V) :
    (1-1/(M*eta)) * O.assigned.row p ≤ (generated F O).row p := by
  rw [row_formula F O ht]
  have h : (∑ v, O.c p v * F.mu (p,v) / F.pack.demand p) ≤ O.assigned.row p / (M*eta) := by
    calc
      _ ≤ ∑ v, O.c p v / (M*eta) := sum_le_sum (fun v _ => c_mu_bound F O hM heta p v v)
      _ = _ := by rw [← sum_div,O.c_total]
  simp only [div_eq_mul_inv] at h ⊢
  nlinarith only [h]

 theorem generated_cap (hb : 0 ≤ b) (hM : 0 < M) (heta : 0 < eta)
    (p r : Sym2 V) : (generated F O).val p r ≤ 4*b/(M*eta) := by
  induction r using Sym2.inductionOn with
  | _ y v =>
    rw [generated_val]
    split_ifs
    · positivity
    · by_cases hz : F.pack.demand p = 0
      · rw [hz,div_zero]; positivity
      · have htp := lt_of_le_of_ne (F.pack.demand_nonneg p) (Ne.symm hz)
        have hbound (z t : V) : O.c p z * F.mu (p,t) / F.pack.demand p ≤ 2*b/(M*eta) := by
          calc
            _ = (O.c p z / F.pack.demand p) * F.mu (p,t) := by ring
            _ ≤ (2*b/eta) * (1/M) := by
              apply mul_le_mul
              · apply (div_le_iff₀ htp).mpr
                calc
                  O.c p z ≤ 2 * F.pack.demand p * b / eta := c_cap F O hb heta p z
                  _ = _ := by ring
              · exact F.mu_le hM _
              · exact F.mu_nonneg _
              · positivity
            _ = _ := by ring
        rw [add_div]
        have h1 := hbound y v
        have h2 := hbound v y
        simp only [div_eq_mul_inv] at h1 h2 ⊢
        nlinarith only [h1,h2]

 theorem cross_root_bound (hM : 0 < M) (heta : 0 < eta) (p : Sym2 V) (x : V) :
    (generated F O).transpose.root p x ≤ 2/(M*eta) := by
  induction p using Sym2.inductionOn with
  | _ y v =>
    calc
      _ ≤ ∑ z, (O.c s(x,z) y + O.c s(x,z) v) / (M*eta) :=
        sum_le_sum (fun z _ => cross_atom_bound F O hM heta s(x,z) y v)
      _ ≤ ∑ z, (F.pack.q s(x,z) y + F.pack.q s(x,z) v) / (M*eta) := by
        apply sum_le_sum; intro z _
        apply div_le_div_of_nonneg_right _ (mul_nonneg hM.le heta.le)
        have h1 := O.light_c_le_q s(x,z) y
        have h2 := O.light_c_le_q s(x,z) v
        have h3 := O.light.q_nonneg s(x,z) y
        have h4 := O.light.q_nonneg s(x,z) v
        linarith
      _ = (F.pack.edgeLoad s(x,y) + F.pack.edgeLoad s(x,v)) / (M*eta) := by
        rw [← sum_div,sum_add_distrib,F.pack.one_incidence,F.pack.one_incidence]
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith [F.load_le_one s(x,y),F.load_le_one s(x,v)])
        (mul_nonneg hM.le heta.le)
end Selective
end
end Balance713
