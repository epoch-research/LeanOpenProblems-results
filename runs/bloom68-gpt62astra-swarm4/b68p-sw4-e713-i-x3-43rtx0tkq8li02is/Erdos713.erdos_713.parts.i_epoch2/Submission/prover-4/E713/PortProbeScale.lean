import Submission.E713.PortProbe

/-! # Quantitative square-root-order form of the screened probe estimate

`B` is allowed to depend arbitrarily on the chosen `η`. No rate of convergence or
uniform dependence on `η` is assumed. -/

open SimpleGraph Finset
open scoped Classical BigOperators
noncomputable section
namespace E713.Port

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- The normalized finite estimate. At fixed `η` and `B`, the error terms are
explicitly of orders `n^(-1/2)` and `n^(-1/12)`. -/
theorem probe_budget_sqrt_order (P : MatchingFamily G) {L c C₀ R η : ℝ} {B : ℕ}
    (hn : 0 < Fintype.card V) (hL : 0 ≤ L) (hC : 0 ≤ C₀) (hη : 0 ≤ η)
    (hher : HereditaryBound G L)
    (hreg : SemiRegular G (c*Real.sqrt (Fintype.card V)) (C₀*Real.sqrt (Fintype.card V)))
    (hnear : ∀ v, (nearF G v ⌈η*Real.sqrt (Fintype.card V)⌉₊).card ≤ B)
    (hArc : (arcCount G : ℝ) ≤ R*(Fintype.card V : ℝ)^(5/3 : ℝ)) :
    let n : ℝ := Fintype.card V
    let d := Real.sqrt n
    (c-(3+2*B)/d)*((P.mass : ℝ)/n^2) ≤
      3*taboo*η + (B*C₀^2+3*taboo)/d + (R*L*(2*C₀)*Real.sqrt (2*C₀))/n^(1/12 : ℝ) := by
  classical
  intro n d
  have hn' : 0 < n := by change 0 < (Fintype.card V : ℝ); exact_mod_cast hn
  have hd : 0 < d := Real.sqrt_pos.2 hn'
  have hd2 : d^2 = n := Real.sq_sqrt hn'.le
  let t := ⌈η*d⌉₊
  have ht : (t : ℝ) ≤ η*d+1 := (Nat.ceil_lt_add_one (mul_nonneg hη hd.le)).le
  have hs := probe_budget_sharp_of_arcCount P hL (mul_nonneg hC hd.le) hher hreg hnear hArc
  change (c*d-3-2*B)*P.mass ≤ n*B*(C₀*d)^2 + 3*taboo*t*n^2 +
    R*n^(5/3 : ℝ)*(L*(2*(C₀*d))*Real.sqrt (2*(C₀*d))) at hs
  have sroot : Real.sqrt (2*(C₀*d)) = Real.sqrt (2*C₀)*Real.sqrt d := by
    rw [← mul_assoc,Real.sqrt_mul (by positivity)]
  have hpow : Real.sqrt d = n^(1/4 : ℝ) := by
    change Real.sqrt (Real.sqrt n) = _
    rw [Real.sqrt_eq_rpow (Real.sqrt n),Real.sqrt_eq_rpow,← Real.rpow_mul hn'.le]
    norm_num
  have hprod : n^(5/3 : ℝ)*Real.sqrt d*n^(1/12 : ℝ) = n^2 := by
    rw [hpow, ← Real.rpow_add hn', ← Real.rpow_add hn']
    norm_num
  have hrat : n^(5/3 : ℝ)*Real.sqrt d / n^2 = 1/n^(1/12 : ℝ) := by
    apply (div_eq_div_iff (by positivity) (Real.rpow_pos_of_pos hn' _).ne').mpr
    simpa only [one_mul] using hprod
  have ha : R*n^(5/3 : ℝ)*(L*(2*(C₀*d))*Real.sqrt (2*(C₀*d))) / (n^2*d) =
      (R*L*(2*C₀)*Real.sqrt (2*C₀))/n^(1/12 : ℝ) := by
    rw [sroot]
    calc
      _ = (R*L*(2*C₀)*Real.sqrt (2*C₀)) * (n^(5/3 : ℝ)*Real.sqrt d/n^2) := by
        field_simp [hd.ne']
      _ = _ := by rw [hrat]; ring
  have hb : (n*B*(C₀*d)^2 + 3*taboo*(η*d+1)*n^2)/(n^2*d) = 3*taboo*η + (B*C₀^2+3*taboo)/d := by
    rw [← hd2]
    field_simp [hd.ne']; ring
  calc
    _ = ((c*d-3-2*B)*P.mass)/(n^2*d) := by field_simp [hd.ne']; ring
    _ ≤ (n*B*(C₀*d)^2 + 3*taboo*(η*d+1)*n^2 +
        R*n^(5/3 : ℝ)*(L*(2*(C₀*d))*Real.sqrt (2*(C₀*d))))/(n^2*d) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact hs.trans (by gcongr)
    _ = _ := by rw [add_div,ha,hb]

open Filter
open scoped Topology

/-- Large-order consequence of `probe_budget_sqrt_order` on any index filter.
For each fixed positive `η` the uniform-in-label near-set bound need only hold
eventually, and its value `B` can depend on `η`. -/
theorem probe_mass_tendsto_zero {I : Type*} {l : Filter I} {n : I → ℕ}
    (H : (i : I) → SimpleGraph (Fin (n i))) (P : (i : I) → MatchingFamily (H i))
    {L c C₀ R : ℝ} (hn : Tendsto n l atTop) (hL : 0 ≤ L) (hc : 0 < c) (hC : 0 ≤ C₀)
    (hher : ∀ᶠ i in l, HereditaryBound (H i) L)
    (hreg : ∀ᶠ i in l, SemiRegular (H i) (c*Real.sqrt (n i)) (C₀*Real.sqrt (n i)))
    (hArc : ∀ᶠ i in l, (arcCount (H i) : ℝ) ≤ R*(n i : ℝ)^(5/3 : ℝ))
    (hnear : ∀ η : ℝ, 0 < η → ∃ B : ℕ, ∀ᶠ i in l, ∀ v, (nearF (H i) v ⌈η*Real.sqrt (n i)⌉₊).card ≤ B) :
    Tendsto (fun i => ((P i).mass : ℝ)/(n i : ℝ)^2) l (𝓝 0) := by
  classical
  have hn' : Tendsto (fun i => (n i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hn
  have hd : Tendsto (fun i => Real.sqrt (n i)) l atTop := Real.tendsto_sqrt_atTop.comp hn'
  have hpow : Tendsto (fun i => (n i : ℝ)^(1/12 : ℝ)) l atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/12)).comp hn'
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := c*ε/(12*taboo)
  have hη : 0 < η := by dsimp only [η]; positivity
  have hbase : 3*taboo*η = c*ε/4 := by dsimp [η,taboo]; ring
  obtain ⟨B,hB⟩ := hnear η hη
  have hs := (hd.const_div_atTop (3+2*(B : ℝ))).eventually_lt_const (half_pos hc)
  have he := ((hd.const_div_atTop (B*C₀^2+3*taboo)).add
    (hpow.const_div_atTop (R*L*(2*C₀)*Real.sqrt (2*C₀)))).eventually_lt_const
      (by rw [zero_add]; positivity : (0 : ℝ)+0 < c*ε/4)
  filter_upwards [hn.eventually_gt_atTop 0,hher,hreg,hArc,hB,hs,he] with i hni hher' hreg' hArc' hB' hs' he'
  have h := probe_budget_sqrt_order (P i) (by simpa only [Fintype.card_fin] using hni) hL hC hη.le hher'
    (by simpa only [Fintype.card_fin] using hreg') (by simpa only [Fintype.card_fin] using hB')
    (by simpa only [Fintype.card_fin] using hArc')
  simp only [Fintype.card_fin] at h
  rw [hbase] at h
  have hnn : 0 ≤ ((P i).mass : ℝ)/(n i : ℝ)^2 := by positivity
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hnn]
  by_contra! hbad
  have hc' : c/2 ≤ c-(3+2*(B : ℝ))/Real.sqrt (n i) := by linarith
  linarith [mul_le_mul_of_nonneg_right hc' hnn, mul_le_mul_of_nonneg_left hbad (half_pos hc).le]

/-- Little-o formulation for the sum of matched pairs over ordered distinct primaries. -/
theorem probe_mass_isLittleO {I : Type*} {l : Filter I} {n : I → ℕ}
    (H : (i : I) → SimpleGraph (Fin (n i))) (P : (i : I) → MatchingFamily (H i))
    {L c C₀ R : ℝ} (hn : Tendsto n l atTop) (hL : 0 ≤ L) (hc : 0 < c) (hC : 0 ≤ C₀)
    (hher : ∀ᶠ i in l, HereditaryBound (H i) L)
    (hreg : ∀ᶠ i in l, SemiRegular (H i) (c*Real.sqrt (n i)) (C₀*Real.sqrt (n i)))
    (hArc : ∀ᶠ i in l, (arcCount (H i) : ℝ) ≤ R*(n i : ℝ)^(5/3 : ℝ))
    (hnear : ∀ η : ℝ, 0 < η → ∃ B : ℕ, ∀ᶠ i in l, ∀ v, (nearF (H i) v ⌈η*Real.sqrt (n i)⌉₊).card ≤ B) :
    Asymptotics.IsLittleO l (fun i => ((P i).mass : ℝ)) (fun i => (n i : ℝ)^2) := by
  apply Asymptotics.isLittleO_of_tendsto' _ (probe_mass_tendsto_zero H P hn hL hc hC hher hreg hArc hnear)
  filter_upwards [hn.eventually_gt_atTop 0] with i hni
  have hpos : 0 < (n i : ℝ)^2 := by positivity
  exact fun h => (hpos.ne' h).elim

end E713.Port
