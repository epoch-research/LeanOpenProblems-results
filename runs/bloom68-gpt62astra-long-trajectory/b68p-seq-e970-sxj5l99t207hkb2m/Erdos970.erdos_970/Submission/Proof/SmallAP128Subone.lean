import Submission.Proof.SmallAP128Weights

/-! The ordinary, ordered character sums on the real segment to the LEFT of 1.
The power sum for the constant function has a negative constant term there.
No evaluation of a conditionally convergent series as an unordered tsum. -/
namespace Erdos970.Research.SmallAP128
open Real Finset Filter MeasureTheory
open scoped Topology Interval Classical
noncomputable section

def scalarSum (s : ℝ) (m : ℕ) := ∑ k∈Ioc 0 m,(k:ℝ)^(-s)
def scalarDiff (s : ℝ) (n : ℕ) := scalarSum s (n+1)-((n+1:ℕ):ℝ)^(1-s)/(1-s)
def scalarZ (s : ℝ) := ⨅ n,scalarDiff s n

private theorem scalar_delta {s : ℝ} (sp : 0 < s) (sl : s < 1) {m n : ℕ} (mp : 0 < m) (mn : m ≤ n) :
    let err := scalarSum s n - scalarSum s m - ((n:ℝ)^(1-s)-(m:ℝ)^(1-s))/(1-s);
    -(m:ℝ)^(-s) ≤ err ∧ err ≤ 0 := by
  let f := fun x : ℝ => x^(-s)
  have anti : AntitoneOn f (Set.Icc (m:ℝ) n) := fun _ hx _ _ xy => rpow_le_rpow_of_nonpos ((Nat.cast_pos.mpr mp).trans_le hx.1) xy (by linarith)
  have lhs := anti.sum_le_integral_Ico mn; have rhs := anti.integral_le_sum_Ico mn
  have e : (∫ x in (m:ℝ)..n, f x)=((n:ℝ)^(1-s)-(m:ℝ)^(1-s))/(1-s) := by rw [show f=fun x : ℝ => x^(-s) by rfl,integral_rpow (.inl (by linarith)),neg_add_eq_sub]
  have bnd := sum_Ioc_consecutive (fun k : ℕ => f k) (Nat.zero_le m) mn
  have shifted : (∑ k∈Ico m n,f ↑(k+1)) = ∑ k∈Ioc m n,f k := by rw [sum_Ico_add' (fun k : ℕ => f k),Ico_add_one_right_eq_Icc,Icc_add_one_left_eq_Ioc]
  have ends : (∑ k∈Ico m n, f k)+f n=f m+∑ k∈Ioc m n, f k := by
    rw [sum_Ico_add_eq_sum_Icc mn,add_sum_Ioc_eq_sum_Icc (f:=fun i : ℕ => f i) mn]
  rw [e,shifted] at lhs; rw [e] at rhs
  change _+_=scalarSum s n at bnd
  dsimp only; change -(f m) ≤ _ ∧ _ ≤ 0
  change scalarSum s m+_=scalarSum s n at bnd
  constructor  <;> linarith only [bnd,lhs,rhs,ends,(rpow_nonneg (Nat.cast_nonneg n) (-s) : 0 ≤ f n)]

private theorem scalar_order {s : ℝ} (sp : 0 < s) (sl : s < 1) : Antitone (scalarDiff s) := by
  intro m n mn; have d := (scalar_delta sp sl (m:=m+1) (by omega) (Nat.succ_le_succ mn)).2
  unfold scalarDiff; rw [sub_div] at d; linarith

/-- The negative constant in the ordinary power sum at any `0 < s < 1`, with sharp truncation order. -/
theorem scalarZ_spec {s : ℝ} (sp : 0 < s) (sl : s < 1) :
    scalarZ s  ≤  1-1/(1-s) ∧ ∀ n : ℕ, 0 < n →
      |scalarSum s n-((n:ℝ)^(1-s)/(1-s)+scalarZ s)|  ≤  (n:ℝ)^(-s) := by
  have low (m n : ℕ) : scalarDiff s m-((m+1:ℕ):ℝ)^(-s)  ≤  scalarDiff s n := by
    rcases le_total m n with le|le
    · have d := (scalar_delta sp sl (m:=m+1) (by omega) (Nat.succ_le_succ le)).1; rw [sub_div] at d; unfold scalarDiff; linarith
    · exact (sub_le_self _ (by positivity)).trans (scalar_order sp sl le)
  have bdd : BddBelow (Set.range (scalarDiff s)) := ⟨_,fun _ ⟨n,e⟩ => e ▸ low 0 n⟩
  constructor
  · exact (ciInf_le bdd 0).trans_eq (by simp [scalarDiff,scalarSum,show Ioc (0:ℕ) 1={1} by decide])
  · rintro (_|m) hp
    · omega
    have hi := ciInf_le bdd m; have lo := le_ciInf (low m)
    change scalarZ s ≤ scalarDiff s m at hi; change _  ≤  scalarZ s at lo
    unfold scalarDiff at hi lo; apply abs_le.mpr; constructor  <;> linarith only [lo,hi,show 0 ≤ ((m+1:ℕ):ℝ)^(-s) by positivity]

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

theorem subone_tail (nt : χ≠1) {s : ℝ} (sp : 0 < s) {m n : ℕ} (mn : m ≤ n) :
    ‖lpartial χ s n-lpartial χ s m‖  ≤  ((m+1:ℕ):ℝ)^(-s)*(2*q) := by
  have h := sum_Ioc_consecutive (fun k : ℕ => ((k:ℝ)^(-s)) • χ k) (Nat.zero_le m) mn
  have e : lpartial χ s n-lpartial χ s m=block χ (fun k => (k:ℝ)^(-s)) m n := by unfold lpartial block; rw [←h]; abel
  rw [e]; apply block_cap χ nt (wp:=fun i _ => rpow_nonneg (Nat.cast_nonneg _) _)
  intro i hi j _ ij; exact rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr (show 0 < i from (Nat.succ_pos m).trans_le hi)) (Nat.cast_le.mpr ij) (by linarith)

omit [NeZero q] in
private theorem pow_tail_zero {s : ℝ} (sp : 0 < s) : Tendsto (fun m : ℕ => ((m+1:ℕ):ℝ)^(-s)*(2*q)) atTop (𝓝 0) := by
  simpa using ((tendsto_rpow_neg_atTop sp).comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).mul_const (2*(q:ℝ))

private theorem ordered_exists (nt : χ≠1) {s : ℝ} (sp : 0 < s) : ∃ z, Tendsto (lpartial χ s) atTop (𝓝 z) := by
  apply cauchySeq_tendsto_of_complete; apply Metric.cauchySeq_iff'.mpr; intro ε ep
  obtain ⟨m,hm⟩ := ((pow_tail_zero (q:=q) sp).eventually (gt_mem_nhds ep)).exists
  exact ⟨m,fun n hn => (by simpa only [dist_eq_norm] using (subone_tail χ nt sp hn).trans_lt hm)⟩

/-- The ordinary Dirichlet sum on the positive real ray, defined by ordered partial sums. -/
def orderedL (s : ℝ) : ℂ := if h : χ≠1 ∧ 0 < s then (ordered_exists χ h.1 h.2).choose else 0

theorem ordered_limit (nt : χ≠1) {s : ℝ} (sp : 0 < s) : Tendsto (lpartial χ s) atTop (𝓝 (orderedL χ s)) := by
  simpa only [orderedL,dif_pos (show χ≠1 ∧ 0 < s from ⟨nt,sp⟩)] using (ordered_exists χ nt sp).choose_spec

theorem ordered_error (nt : χ≠1) {s : ℝ} (sp : 0 < s) (m : ℕ) : ‖orderedL χ s-lpartial χ s m‖  ≤  ((m+1:ℕ):ℝ)^(-s)*(2*q) := by
  apply le_of_tendsto (((ordered_limit χ nt sp).sub_const _).norm); filter_upwards [eventually_ge_atTop m] with n mn; exact subone_tail χ nt sp mn

theorem ordered_one (nt : χ≠1) : orderedL χ 1=χ.LFunction 1 := by
  have e (m : ℕ) := L_one_error χ nt m
  have E : Tendsto (fun m => ‖lpartial χ 1 m-χ.LFunction 1‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => norm_nonneg _) (g:=fun m : ℕ => ((m+1:ℕ):ℝ)^(-(1:ℝ))*(2*q)) (fun m => ?_) (pow_tail_zero one_pos)
    rw [norm_sub_rev,rpow_neg_one,←div_eq_inv_mul]; simpa only [lpartial,rpow_neg_one] using e m
  exact tendsto_nhds_unique (ordered_limit χ nt one_pos) (tendsto_iff_dist_tendsto_zero.mpr (by simpa only [dist_eq_norm] using E))

theorem ordered_continuous (nt : χ≠1) {t : ℝ} (tp : 0 < t) : ContinuousOn (orderedL χ) (Set.Ici t) := by
  apply TendstoUniformlyOn.continuousOn (F:=fun n s => lpartial χ s n) (p:=atTop)
  · apply Metric.tendstoUniformlyOn_iff.mpr; intro ε ep; filter_upwards [(pow_tail_zero (q:=q) tp).eventually (gt_mem_nhds ep)] with n h
    intro s hs; rw [dist_eq_norm]; exact (ordered_error χ nt (tp.trans_le hs) n).trans_lt ((mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (Nat.succ_pos n)) (neg_le_neg hs)) (by positivity)).trans_lt h)
  · apply Eventually.frequently; filter_upwards [] with n
    intro s _; apply ContinuousAt.continuousWithinAt
    unfold lpartial block; apply tendsto_finsetSum; intro k hk
    have hp := Nat.cast_pos (α:=ℝ).mpr (mem_Ioc.mp hk).1
    change ContinuousAt (fun t : ℝ => ((k:ℝ)^(-t)) • χ k) s; fun_prop (disch := positivity)

end
end Erdos970.Research.SmallAP128
