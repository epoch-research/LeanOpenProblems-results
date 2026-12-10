import Submission.FW16Smooth
import Submission.FW16Approx

/-! # Four-direction rigidity of planar vector fields
-/

namespace FW16
open Set Filter MeasureTheory
open scoped ContDiff Topology

private theorem cubic_zero_of_four {a b c d : ℝ} (x : Fin 4 → ℝ) (hx : x.Injective)
    (h : ∀ i, a + x i * (b + x i * (c + x i * d)) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have hpair {i j : Fin 4} (hij : i ≠ j) :
      b + (x i + x j)*c + (x i^2 + x i*x j + x j^2)*d = 0 := by
    apply ((mul_eq_zero.mp (show (x i - x j) * _ = 0 from ?_))).resolve_left (sub_ne_zero.mpr (hx.ne hij))
    linear_combination h i - h j
  have htrip {i j k : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      c + (x i + x j + x k)*d = 0 := by
    apply ((mul_eq_zero.mp (show (x j - x k) * _ = 0 from ?_))).resolve_left (sub_ne_zero.mpr (hx.ne hjk))
    linear_combination hpair hij - hpair hik
  have h012 := htrip (i:=0) (j:=1) (k:=2) (by decide) (by decide) (by decide)
  have h013 := htrip (i:=0) (j:=1) (k:=3) (by decide) (by decide) (by decide)
  have hd : d = 0 := by
    apply ((mul_eq_zero.mp (show (x 2 - x 3) * _ = 0 from ?_))).resolve_left (sub_ne_zero.mpr (hx.ne (by decide)))
    linear_combination h012 - h013
  have hc : c = 0 := by simpa [hd] using h012
  have hb : b = 0 := by simpa [hd,hc] using hpair (i:=0) (j:=1) (by decide)
  exact ⟨by simpa [hd,hc,hb] using h 0,hb,hc,hd⟩

private theorem ddF {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (a b p : E) :
    D a (D b f) p = fderiv ℝ (fderiv ℝ f) p a b := by
  have hd := (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) p
  let ev := ContinuousLinearMap.apply ℝ ℝ b
  exact congrArg (fun L : E →L[ℝ] ℝ => L a) ((ev.hasFDerivAt.comp p hd.hasFDerivAt).fderiv)

private theorem expand_dd {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (m : ℝ) (p : E) :
    D (dir m) (D (dir m) f) p = D dx (D dx f) p +
      2*m*(D dx (D dy f) p) + m^2*(D dy (D dy f) p) := by
  simp only [ddF hf]
  have hdir : dir m = dx + m • dy := by ext <;> simp [dir, dx, dy]
  have h₂ : ContDiff ℝ 2 f := contDiff_infty.mp hf 2
  have hs := h₂.contDiffAt.isSymmSndFDerivAt (x:=p) (by simp) dy dx
  rw [hdir]
  simp only [map_add, map_smul, add_apply, smul_apply,
    smul_eq_mul, hs]
  ring

theorem coordinate_of_four_directions {P Q : E → ℝ} (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q)
    {m : Fin 4 → ℝ} (hm : m.Injective) (p : E)
    (h : ∀ i, D (dir (m i)) (D (dir (m i)) Q) p = m i * D (dir (m i)) (D (dir (m i)) P) p) :
    D dx (D dx Q) p = 0 ∧ 2*D dx (D dy Q) p = D dx (D dx P) p ∧
      D dy (D dy Q) p = 2*D dx (D dy P) p ∧ D dy (D dy P) p = 0 := by
  have test := cubic_zero_of_four (a:=D dx (D dx Q) p) (b:=2*D dx (D dy Q) p-D dx (D dx P) p)
    (c:=D dy (D dy Q) p-2*D dx (D dy P) p) (d:=-D dy (D dy P) p) m hm (by
      intro i
      have he := h i
      rw [expand_dd hQ, expand_dd hP] at he
      linear_combination he)
  exact ⟨test.1,sub_eq_zero.mp test.2.1,sub_eq_zero.mp test.2.2.1,neg_eq_zero.mp test.2.2.2⟩

theorem smooth_proj_of_four {S : Set E} (ho : IsOpen S) (hc : Convex ℝ S)
    {P Q : E → ℝ} (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q)
    {m : Fin 4 → ℝ} (hm : m.Injective)
    (h : ∀ p∈S, ∀ i, D (dir (m i)) (D (dir (m i)) Q) p = m i * D (dir (m i)) (D (dir (m i)) P) p) :
    ∃ c : PCoeff, EqOn P (px c) S ∧ EqOn Q (py c) S :=
  smooth_proj_of_coordinate_pde_infty ho hc hP hQ
    (fun p hp => coordinate_of_four_directions hP hQ hm p (h p hp))

theorem ae_closed_proj {μ : Measure E} {P Q : E → ℝ} (c : ℕ → PCoeff)
    (hc : ∀ᵐ z ∂μ, Tendsto (fun j => (px (c j) z, py (c j) z)) atTop (𝓝 (P z, Q z))) :
    ∃ d : PCoeff, ∀ᵐ z ∂μ, P z = px d z ∧ Q z = py d z := by
  let T : Set E := {z | Tendsto (fun j => (px (c j) z, py (c j) z)) atTop (𝓝 (P z,Q z))}
  let M : (Fin 8 → ℝ) →ₗ[ℝ] (T → E) := {
    toFun := fun d z => (px d z.val, py d z.val)
    map_add' := by intro a b; funext z; ext <;> simp [px,py] <;> ring
    map_smul' := by intro r a; funext z; ext <;> simp [px,py] <;> ring }
  have H : Tendsto (fun j => M (c j)) atTop (𝓝 (fun z:T => (P z.val,Q z.val))) :=
    tendsto_pi_nhds.mpr fun p => p.property
  obtain ⟨d, hd⟩ := M.range.closed_of_finiteDimensional.mem_of_tendsto H
    (Eventually.of_forall (fun j => LinearMap.mem_range_self M (c j)))
  refine ⟨d, ?_⟩
  filter_upwards [hc] with z hz
  have eq1 : (px d z, py d z) = (P z,Q z) := congrFun hd (⟨z,hz⟩: T)
  exact ⟨(congrArg Prod.fst eq1).symm,(congrArg Prod.snd eq1).symm⟩

theorem ae_proj_local {Ω S : Set E} (hΩ : IsOpen Ω) (hS : IsOpen S) (cS : Convex ℝ S)
    (hSc : IsCompact (closure S)) (hSΩ : closure S ⊆ Ω)
    {P Q : E → ℝ} (hP : LocallyIntegrableOn P Ω volume) (hQ : LocallyIntegrableOn Q Ω volume)
    {m : Fin 4 → ℝ} (hm : m.Injective) {U V : Fin 4 → ℝ → ℝ}
    (hprof : ∀ i, ∀ᵐ z ∂volume.restrict Ω, Q z - m i * P z = z.1 * U i (z.2 - m i * z.1) + V i (z.2 - m i * z.1)) :
    ∃ d : PCoeff, ∀ᵐ z ∂volume.restrict S, P z = px d z ∧ Q z = py d z := by
  obtain ⟨Pn,Qn,hnP,hnQ,hpde,hlim⟩ := approx_directional_profiles_on hΩ hS hSc hSΩ hP hQ hprof
  choose c hc using fun n => smooth_proj_of_four hS cS (hnP n) (hnQ n) hm (hpde n)
  apply ae_closed_proj c
  filter_upwards [ae_restrict_mem hS.measurableSet,hlim] with p hp h
  have hcP : (fun n => px (c n) p) = fun n => Pn n p := funext fun n => ((hc n).1 hp).symm
  have hcQ : (fun n => py (c n) p) = fun n => Qn n p := funext fun n => ((hc n).2 hp).symm
  exact (hcP ▸ h.1).prodMk_nhds (hcQ ▸ h.2)

open Metric

private theorem convex_exhaustion {Ω : Set E} (hΩ : IsOpen Ω) (hc : Convex ℝ Ω) (hne : Ω.Nonempty) :
    ∃ S : ℕ → Set E, (∀ n, IsOpen (S n) ∧ Convex ℝ (S n) ∧ IsCompact (closure (S n)) ∧ closure (S n) ⊆ Ω) ∧
      ∀ p∈Ω, ∀ᶠ n in atTop, p ∈ S n := by
  let r (n:ℕ) : ℝ := 1 / ((n:ℝ)+1)
  let K (n:ℕ) : Set E := ⋂ (w:E) (_h : ‖w‖ ≤ r n), (fun y => y + w) ⁻¹' closure Ω
  let S (n:ℕ) := interior (K n) ∩ ball 0 ((n:ℝ)+1)
  have memK (n:ℕ) (p:E) : p∈K n ↔ ∀ w, ‖w‖ ≤ r n → p+w∈closure Ω := by simp [K]
  have clK (n:ℕ) : IsClosed (K n) := isClosed_iInter fun w => isClosed_iInter (fun _ =>
    isClosed_closure.preimage (continuous_id.add continuous_const))
  have cvK (n:ℕ) : Convex ℝ (K n) := by
    intro p hp q hq a b ha hb hab
    refine (memK n _).2 <| fun w hw => ?_
    have hh := hc.closure ((memK n p).1 hp w hw) ((memK n q).1 hq w hw) ha hb hab
    convert hh using 1
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
  have subK (n:ℕ) : K n ⊆ Ω := by
    intro p hp
    have hi : p ∈ interior (closure Ω) := mem_interior_iff_mem_nhds.2 (mem_nhds_iff.2 <|
      ⟨r n, by dsimp [r]; positivity, fun y hy => by
        have hx := (memK n p).1 hp (y-p) (le_of_lt (by simpa [dist_eq_norm_sub] using hy))
        simpa [add_sub_cancel] using hx⟩)
    simpa only [hc.interior_closure_eq_interior_of_nonempty_interior (hΩ.interior_eq.symm ▸ hne),
      hΩ.interior_eq] using hi
  refine ⟨S,?_,?_⟩
  · intro n
    exact ⟨isOpen_interior.inter isOpen_ball,(cvK n).interior.inter (convex_ball ..),
      (isCompact_closedBall (0:E) ((n:ℝ)+1)).of_isClosed_subset isClosed_closure
        (closure_minimal (fun p hp => ball_subset_closedBall hp.2) isClosed_closedBall),
      (closure_minimal (fun p hp => interior_subset hp.1) (clK n)).trans (subK n)⟩
  · intro p hp
    obtain ⟨ε,hε,hB⟩ := Metric.mem_nhds_iff.1 (hΩ.mem_nhds hp)
    have hr0 : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [(tendsto_order.1 hr0).2 (ε/2) (by positivity),
      (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_gt_atTop ‖p‖] with n hn1 hn2
    refine ⟨mem_interior_iff_mem_nhds.2 <| mem_nhds_iff.2 ⟨ε/2,by positivity,?_⟩,
      mem_ball_zero_iff.2 (by linarith)⟩
    intro y hy
    apply (memK n y).2
    intro w hw
    apply subset_closure (hB ?_)
    calc dist (y+w) p ≤ dist (y+w) y + dist y p := dist_triangle ..
      _ < ε := by have h := mem_ball.1 hy; rw [dist_eq_norm_sub (y+w),add_sub_cancel_left]; linarith

theorem ae_proj_four_web {Ω : Set E} (hΩ : IsOpen Ω) (cΩ : Convex ℝ Ω)
    {P Q : E → ℝ} (hP : LocallyIntegrableOn P Ω volume) (hQ : LocallyIntegrableOn Q Ω volume)
    {m : Fin 4 → ℝ} (hm : m.Injective) {U V : Fin 4 → ℝ → ℝ}
    (hprof : ∀ i, ∀ᵐ z ∂volume.restrict Ω, Q z - m i * P z = z.1 * U i (z.2 - m i * z.1) + V i (z.2 - m i * z.1)) :
    ∃ d : PCoeff, ∀ᵐ z ∂volume.restrict Ω, P z = px d z ∧ Q z = py d z := by
  rcases eq_empty_or_nonempty Ω with rfl | hne
  · exact ⟨fun _ => 0, by simp⟩
  obtain ⟨S,hS,hcover⟩ := convex_exhaustion hΩ cΩ hne
  choose d hd using fun n => ae_proj_local hΩ (hS n).1 (hS n).2.1 (hS n).2.2.1 (hS n).2.2.2 hP hQ hm hprof
  have hgood : ∀ᵐ z ∂volume.restrict Ω, ∀ n, z ∈ S n → P z = px (d n) z ∧ Q z = py (d n) z :=
    ae_restrict_of_ae (ae_all_iff.2 fun n => (ae_restrict_iff' (hS n).1.measurableSet).1 (hd n))
  apply ae_closed_proj d
  filter_upwards [hgood,ae_restrict_mem hΩ.measurableSet] with z h hz
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [hcover z hz] with n hn
  rw [← (h n hn).1,← (h n hn).2]

end FW16
