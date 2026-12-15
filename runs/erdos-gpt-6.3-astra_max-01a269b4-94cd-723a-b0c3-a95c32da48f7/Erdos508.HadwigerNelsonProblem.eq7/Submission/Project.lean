import Submission.Window

/-! # Splitting coefficients of stationary families

The orthogonal projection to the subspace of continuous coefficients
can be tested by averaging on arbitrarily small windows. This allows
us to check stationarity of the complementary projection without
constructing the shift operators on the closed linear span.
-/

namespace Erdos508.Average
open Filter Topology InnerProductSpace
open scoped RealInnerProductSpace
noncomputable section

lemma eq_of_nice {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ M : Mean ℝ, Nice M → M f = M g) : f 0 = g 0 := by
  obtain ⟨T,hT⟩ := has_trans
  have t (v : ℝ → ℝ) (hv : Continuous v) :
      Tendsto (fun d => window T 0 d v) (𝓝[>] 0) (𝓝 (v 0)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp (hv.continuousAt (x := 0)) (ε/2) (by positivity)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)] with d hd hd'
    change 0 < d at hd
    change d < δ at hd'
    let w := fun x => v (0+d*Int.fract x)
    have E (x) : |w x - v 0| ≤ ε/2 := by
      have ⟨p,q⟩ := window_mem (b := 0) hd x
      rw [zero_add d] at q
      have b := h (x := 0+d*Int.fract x) (by rw [Real.dist_eq,sub_zero,abs_of_nonneg p]; exact q.trans hd')
      rw [Real.dist_eq] at b
      exact b.le
    have b : Bnd w := by
      have : Bnd (fun x => w x - v 0) := ⟨_,E⟩
      simpa using (this.add (Bnd.const (v 0)))
    have q := T.bound E
    rw [T.sub b (Bnd.const _),T.const] at q
    rw [Real.dist_eq]
    exact q.trans_lt (half_lt_self he)
  exact tendsto_nhds_unique ((t f hf).congr' (by
    filter_upwards [self_mem_nhdsWithin] with d hd
    exact h _ (hT.nice_window 0 hd))) (t g hg)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def Stationary (V : ℝ → H) := ∀ x y u, ⟪V (x+u),V (y+u)⟫ = ⟪V x,V y⟫

def vectors (V : ℝ → H) : Submodule ℝ H where
  carrier := {w | Continuous (fun t => ⟪V t,w⟫)}
  add_mem' := by
    intro x y hx hy
    change Continuous _ at hx hy ⊢
    simp_rw [inner_add_right]
    exact hx.add hy
  zero_mem' := by change Continuous _; simp; exact continuous_const
  smul_mem' := by
    intro a x hx
    change Continuous _ at hx ⊢
    simp_rw [real_inner_smul_right]
    exact continuous_const.mul hx

namespace Stationary
variable {V : ℝ → H} (h : Stationary V)

include h

lemma norm_eq (x : ℝ) : ‖V x‖ = ‖V 0‖ := by
  have a := h 0 0 x
  simp only [zero_add,real_inner_self_eq_norm_sq] at a
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp a

lemma bnd (w : H) : Bnd (fun t => ⟪V t,w⟫) :=
  ⟨‖V 0‖ * ‖w‖,fun t => by simpa only [h.norm_eq t] using abs_real_inner_le_norm (V t) w⟩

lemma closed : IsClosed (vectors V : Set H) := by
  apply isClosed_of_closure_subset
  intro w hw
  obtain ⟨u,hu,tu⟩ := mem_closure_iff_seq_limit.mp hw
  have tt : TendstoUniformly (fun n t => ⟪V t,u n⟫) (fun t => ⟪V t,w⟫) atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε he
    have tt : Tendsto (fun n => ‖V 0‖ * ‖w-u n‖) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := ‖V 0‖)).mul ((tendsto_const_nhds (x := w)).sub tu).norm
    filter_upwards [tt.eventually (gt_mem_nhds he)] with n hn t
    rw [Real.dist_eq, ← inner_sub_right]
    apply lt_of_le_of_lt (abs_real_inner_le_norm _ _)
    rw [h.norm_eq]
    exact hn
  exact tt.continuous (Eventually.of_forall hu).frequently

variable [CompleteSpace H]

theorem affine {M : Mean ℝ} (hm : Nice M) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    ∃ u ∈ vectors V, ∀ w : H, M (fun t => ⟪V (a*t+b),w⟫) = ⟪u,w⟫ := by
  let α := fun t => a*t+b
  have bd (w : H) : Bnd (fun t => ⟪V (α t),w⟫) := (h.bnd w).comp α
  let L : H →ₗ[ℝ] ℝ := {
    toFun := fun w => M (fun t => ⟪V (α t),w⟫)
    map_add' := by intro x y; simp_rw [inner_add_right]; exact M.add (bd x) (bd y)
    map_smul' := by intro c x; simp_rw [real_inner_smul_right]; exact M.scale c (bd x) }
  have nb (w) : ‖L w‖ ≤ ‖V 0‖ * ‖w‖ := by
    rw [Real.norm_eq_abs]
    apply M.bound
    intro t
    simpa only [h.norm_eq] using abs_real_inner_le_norm (V (α t)) w
  let u := (toDual ℝ H).symm (L.mkContinuous _ nb)
  have e (w) : M (fun t => ⟪V (a*t+b),w⟫) = ⟪u,w⟫ :=
    (toDual_symm_apply (y := L.mkContinuous _ nb)).symm
  refine ⟨u,?_,e⟩
  have c := (hm _ (bd (V 0))).comp (show Continuous (fun x => -(x/a)) by fun_prop)
  apply c.congr
  intro x
  rw [real_inner_comm,← e]
  apply M.cong
  intro t
  unfold α
  rw [show a*(t + -(x/a))+b = a*t+b+(-x) by field_simp; ring]
  simpa using h (a*t+b) x (-x)


variable [(vectors V).HasOrthogonalProjection]

lemma affine_eq {M : Mean ℝ} (hm : Nice M) {a : ℝ} (ha : a ≠ 0) (b : ℝ) (w : H) :
    M (fun t => ⟪V (a*t+b),w⟫) = M (fun t => ⟪V (a*t+b),(vectors V).starProjection w⟫) := by
  obtain ⟨u,hu,e⟩ := h.affine hm ha b
  have m := Submodule.starProjection_inner_eq_zero w u hu
  rw [inner_sub_left,real_inner_comm u,real_inner_comm u ((vectors V).starProjection w)] at m
  rw [e,e]
  exact sub_eq_zero.mp m

lemma cont (w : H) : Continuous (fun x => ⟪V x,(vectors V).starProjection w⟫) :=
  (vectors V).starProjection_apply_mem w

lemma shift (x y u : ℝ) :
    ⟪V (x+u),(vectors V).starProjection (V (y+u))⟫ = ⟪V x,(vectors V).starProjection (V y)⟫ := by
  let c (a b : ℝ) := (h.cont (V b)).comp
    (show Continuous (fun t : ℝ => 1*t+a) by fun_prop)
  suffices e : ⟪V (1*0+(x+u)),(vectors V).starProjection (V (y+u))⟫ =
      ⟪V (1*0+x),(vectors V).starProjection (V y)⟫ by simpa only [mul_zero,zero_add] using e
  apply eq_of_nice (c (x+u) (y+u)) (c x y)
  intro M hm
  change M (fun t => ⟪V (1*t+(x+u)),_⟫) = M (fun t => ⟪V (1*t+x),_⟫)
  rw [← h.affine_eq hm one_ne_zero,← h.affine_eq hm one_ne_zero x]
  exact M.cong fun t => by rw [← add_assoc]; exact h _ _ u

omit h in
def residual (V : ℝ → H) [(vectors V).HasOrthogonalProjection] (x : ℝ) :=
  V x - (vectors V).starProjection (V x)

lemma residual_inner (x y : ℝ) :
    ⟪residual V x,residual V y⟫ = ⟪V x,V y⟫ - ⟪V x,(vectors V).starProjection (V y)⟫ := by
  have e := Submodule.starProjection_inner_eq_zero (V x) _ ((vectors V).starProjection_apply_mem (V y))
  unfold residual
  rw [inner_sub_right,e,sub_zero,inner_sub_left,Submodule.inner_starProjection_left_eq_right]

lemma stationary_residual : Stationary (residual V) := by
  intro x y u
  rw [h.residual_inner,h.residual_inner,h x y u,h.shift]

lemma residual_affine {M : Mean ℝ} (hm : Nice M) {a : ℝ} (ha : a ≠ 0) (b : ℝ) (w : H) :
    M (fun t => ⟪residual V (a*t+b),w⟫) = 0 := by
  unfold residual
  simp_rw [inner_sub_left,Submodule.inner_starProjection_left_eq_right]
  rw [M.sub ((h.bnd _).comp (fun t => a*t+b)) ((h.bnd _).comp _),
    h.affine_eq hm ha b,sub_self]

end Stationary
end
end Erdos508.Average
