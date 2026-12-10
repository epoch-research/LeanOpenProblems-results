import Submission.Proof.MinorExtractPoor
import Submission.Proof.HeightCalibrateRestriction

/-! # Static-estimate clients
A future ordinary incidence estimate can be priced on whole restricted
numerical tables using any little-oh envelope. The same degree-128 input
also implies the (weaker) conic input of the separate calibration package. -/
namespace MinorExtract
noncomputable section
open MixedMinor Finset MvPolynomial
open scoped Classical

/-- The third mark is unrestricted. No monotonicity of `f` or estimate below
its asymptotic cutoff. A power saving is one possible source of `tail`. -/
theorem PoorCarriers.of_bound {d n₀ : ℕ} {f : ℕ → ℝ}
    (tail : ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n ≥ N, f n ≤ δ*(n:ℝ)^2)
    (static : ∀ T : MesoPack.Table, n₀ ≤ T.pins.card → ∀ i j : Fin 3, i ≠ j → ∀ P Q : Plane ℝ,
      P ≠ 0 → P.totalDegree ≤ d → Q ≠ 0 → Q.totalDegree ≤ d →
      (∀ h ∈ T.sites, OnWall P (T.w h i) ∧ OnWall Q (T.w h j)) → (T.sites.card:ℝ) ≤ f T.pins.card) :
    PoorCarriers d := by
  apply PoorCarriers.of_static; intro L lp
  have hL : 0 < (L:ℝ) := Nat.cast_pos.mpr lp
  obtain ⟨m,hm⟩ := tail (L:ℝ)⁻¹ (inv_pos.mpr hL)
  refine ⟨max m n₀,?_⟩; intro T ht i j ne P Q hp dp hq dq wall
  have b := (static T ((le_max_right ..).trans ht) i j ne P Q hp dp hq dq wall).trans (hm _ ((le_max_left ..).trans ht))
  have a := mul_le_mul_of_nonneg_left b hL.le
  rw [← mul_assoc,mul_inv_cancel₀ hL.ne',one_mul] at a; exact_mod_cast a

open HeightCalibrate
private def powers₆ : Six → ℕ × ℕ := ![(0,0),(1,0),(0,1),(2,0),(1,1),(0,2)]
private def exp₆ (j : Six) : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![(powers₆ j).1,(powers₆ j).2]
private theorem exp₆_inj : Function.Injective exp₆ := by
  have pi : Function.Injective powers₆ := by intro i j; fin_cases i <;> fin_cases j <;> decide
  intro i j h; exact pi (Prod.ext (congrArg (· 0) h) (congrArg (· 1) h))

/-- The six-feature conic of calibration supplies one *real* degree-two
polynomial (no nonvanishing test involving a field constant is needed). -/
theorem carried_of_conic {I : Type*} {pos : I → ℂ} {A : Finset I} (h : Reading.Conic pos A) : Carried pos 2 A := by
  obtain ⟨l,nl,z⟩ := h; let b := Pi.basisFun ℝ Six; let c (i : Six) := l (b i)
  let Q : Plane ℝ := ∑ i : Six, monomial (exp₆ i) (c i)
  have val (v : Six → ℝ) : ∑ j, c j * v j = l v := by
    have e := congrArg l (b.sum_repr v); simpa [c,b,mul_comm] using e
  refine ⟨Q,?_,?_,?_⟩
  · intro h; apply nl
    have cz (i : Six) : c i = 0 := by
      have e := congrArg (MvPolynomial.coeff (exp₆ i)) h
      simpa [Q,coeff_sum,coeff_monomial,exp₆_inj.eq_iff] using e
    apply LinearMap.ext; intro v; change l v = 0; rw [← val]; simp [cz]
  · apply totalDegree_finsetSum_le; intro i _; apply (totalDegree_monomial_le ..).trans
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_two]; fin_cases i <;> decide
  · intro i hi; change atPt _ (∑ _, _) = 0; rw [map_sum,← z i hi,← val]
    apply sum_congr rfl; intro j _
    simp only [atPt,eval_monomial,Finsupp.prod_pow,Fin.prod_univ_two]; fin_cases j <;> simp [exp₆,powers₆,mon]

/-- A single static two-carrier input also discharges calibration's physical
conic bound. It does not discharge its anchoring or nonstationarity premises. -/
theorem PoorCarriers.calibration {d : ℕ} (poor : PoorCarriers d) (hd : 2 ≤ d) : Physical.OrdinarySparse := by
  intro L lp; obtain ⟨N,hN⟩ := poor L lp; refine ⟨N,?_⟩
  intro T hn i j ne A B ac bc
  obtain ⟨P,hp,dp,wa⟩ := carried_of_conic ac; obtain ⟨Q,hq,dq,wb⟩ := carried_of_conic bc
  apply (Nat.mul_le_mul_left L (card_le_card (t := hits T i j P Q) ?_)).trans (hN T hn i j ne P Q hp (dp.trans hd) hq (dq.trans hd))
  intro x hx; obtain ⟨hs,ha,hb⟩ := mem_filter.mp hx; exact mem_filter.mpr ⟨hs,wa _ ha,wb _ hb⟩

end
end MinorExtract
