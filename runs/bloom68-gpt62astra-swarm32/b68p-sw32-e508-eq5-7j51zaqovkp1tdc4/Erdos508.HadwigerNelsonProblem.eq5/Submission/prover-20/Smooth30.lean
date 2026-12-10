import Submission.Radial1API
import Submission.AffineInt12

/-! # Linear local oscillatory integrals for singular translations -/

open AffineInt12 Radial1 Set Filter Topology
open scoped RealInnerProductSpace

namespace Smooth30
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma local_c {φ : ℝ → ℝ} (hc : Continuous φ) (hs : HasCompactSupport φ) : Local φ := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0:ℝ)).1 hs.isBounded
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuous hc
  refine ⟨max R 0, max M 0, le_max_right .., le_max_right .., fun x => ?_, fun x hx => ?_⟩
  · simpa only [Real.norm_eq_abs] using (hM x).trans (le_max_left M 0)
  · by_contra h
    have := hR (subset_tsupport φ (show x ∈ Function.support φ from h))
    simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
    linarith [le_max_left R 0]

private noncomputable def cut (R x : ℝ) : ℝ := if |x| ≤ R then 1 else 0

private lemma local_cut (R : ℝ) (hR : 0 ≤ R) : Local (cut R) := by
  refine ⟨R,1,hR,zero_le_one,?_,?_⟩
  · intro x; unfold cut; split <;> norm_num
  · intro x hx; simp [cut, not_le.mpr hx]

private lemma local_sub {f g : ℝ → ℝ} (hf : Local f) (hg : Local g) : Local (f-g) := by
  obtain ⟨R,M,hR,hM,fb,fs⟩ := hf
  obtain ⟨S,K,hS,hK,gb,gs⟩ := hg
  refine ⟨max R S, M+K,hR.trans (le_max_left ..), by positivity, fun x => ?_, fun x hx => ?_⟩
  · exact (abs_sub (f x) (g x)).trans (add_le_add (fb x) (gb x))
  · simp [fs x (lt_of_le_of_lt (le_max_left ..) hx),gs x (lt_of_le_of_lt (le_max_right ..) hx)]

private lemma local_mul {f g : ℝ → ℝ} (hf : Local f) {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ x, |g x| ≤ B) : Local (f*g) := by
  obtain ⟨R,M,hR,hM,fb,fs⟩ := hf
  refine ⟨R,M*B,hR,by positivity, fun x => ?_, fun x hx => ?_⟩
  · rw [Pi.mul_apply,abs_mul]; gcongr; exacts [fb _, hg _]
  · simp [fs x hx]

private lemma local_smul (c : ℝ) {f : ℝ → ℝ} (hf : Local f) : Local (c • f) := by
  obtain ⟨R,M,hR,hM,fb,fs⟩ := hf
  refine ⟨R,|c| * M,hR,by positivity, fun x => ?_, fun x hx => ?_⟩
  · simpa [abs_mul] using mul_le_mul_of_nonneg_left (fb x) (abs_nonneg c)
  · simp [fs _ hx]

private lemma local_translate (s : ℝ) {f : ℝ → ℝ} (hf : Local f) : Local (fun x => f (x+s)) := by
  obtain ⟨R,M,hR,hM,fb,fs⟩ := hf
  refine ⟨R+|s|,M,by positivity,hM,fun x => fb _,fun x hx => fs _ ?_⟩
  linarith [abs_sub x (-s), abs_sub (x+s) s, show |x+s-s| = |x| by ring_nf]

private lemma ext_sub (e : CovExt) {f g : ℝ → ℝ} (hf : Local f) (hg : Local g) :
    e.toFun (f-g) = e.toFun f - e.toFun g := by
  have he : f-g = f + (-1:ℝ) • g := by ext; simp [sub_eq_add_neg]
  rw [he,e.add hf (local_smul _ hg),e.smul _ hg]; ring

private lemma mono' (e : CovExt) {f g : ℝ → ℝ} (hf : Local f) (hg : Local g) (h : ∀ x, f x ≤ g x) :
    e.toFun f ≤ e.toFun g := by
  have hh := e.pos (local_sub hg hf) (fun x => sub_nonneg.mpr (h x))
  rwa [ext_sub e hg hf,sub_nonneg] at hh

private lemma abs_bound (e : CovExt) {f : ℝ → ℝ} (hf : Local f) {B R : ℝ} (_hB : 0 ≤ B) (hR : 0 ≤ R)
    (fb : ∀ x, |f x| ≤ B) (fs : ∀ x, R < |x| → f x = 0) : |e.toFun f| ≤ B * e.toFun (cut R) := by
  have k := local_cut R hR
  rw [abs_le]; constructor
  · have l := mono' e (local_smul (-B) k) hf (by
      intro x; change -B * (if |x| ≤ R then 1 else 0) ≤ f x
      split_ifs with h; · simpa using (abs_le.mp (fb x)).1
      simp [fs x (lt_of_not_ge h)])
    rwa [e.smul _ k,neg_mul] at l
  · have l := mono' e hf (local_smul B k) (by
      intro x; change f x ≤ B * (if |x| ≤ R then 1 else 0)
      split_ifs with h; · simpa using (abs_le.mp (fb x)).2
      simp [fs x (lt_of_not_ge h)])
    rwa [e.smul _ k] at l

private lemma move (ρ : Rep ℝ H) (s : ℝ) (x y : H) : inner ℝ (ρ.op s x) y = inner ℝ x (ρ.op (-s) y) := by
  have h := (ρ.op s).inner_map_map x (ρ.op (-s) y)
  rwa [←ρ.add_op,add_neg_cancel,ρ.zero_op] at h

/-- Against a local weight, a matrix coefficient of a non-continuous representation is still integrable in the extended sense used here. -/
private lemma weighted_local (ρ : Rep ℝ H) {φ : ℝ → ℝ} (hf : Local φ) (a b : ℝ) (x y : H) :
    Local (fun t => φ t * inner ℝ (ρ.op (a*t+b) x) y) := by
  refine local_mul hf (B := ‖x‖*‖y‖) (by positivity) ?_
  intro t; simpa only [LinearIsometry.norm_map] using abs_real_inner_le_norm (ρ.op (a*t+b) x) y

private lemma weighted_sub (e : CovExt) (ρ : Rep ℝ H) {φ ψ : ℝ → ℝ} (hf : Local φ) (hg : Local ψ)
    (a b : ℝ) (x y : H) :
    e.toFun (fun t => (φ t - ψ t) * inner ℝ (ρ.op (a*t+b) x) y) =
    e.toFun (fun t => φ t * inner ℝ (ρ.op (a*t+b) x) y) -
    e.toFun (fun t => ψ t * inner ℝ (ρ.op (a*t+b) x) y) := by
  rw [←ext_sub e (weighted_local ρ hf a b x y) (weighted_local ρ hg a b x y)]
  congr 1; funext; simp [sub_mul]

private lemma weighted_bound (e : CovExt) (ρ : Rep ℝ H) {φ : ℝ → ℝ} {R M : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M)
    (fb : ∀ t, |φ t| ≤ M) (fs : ∀ t, R < |t| → φ t = 0) (a b : ℝ) (x y : H) :
    |e.toFun (fun t => φ t * inner ℝ (ρ.op (a*t+b) x) y)| ≤ (M * ‖y‖ * e.toFun (cut R)) * ‖x‖ := by
  rw [show M * ‖y‖ * e.toFun (cut R) * ‖x‖ = (M * (‖x‖*‖y‖)) * e.toFun (cut R) by ring]
  apply abs_bound e (weighted_local ρ ⟨R,M,hR,hM,fb,fs⟩ a b x y) (by positivity) hR
  · intro t; rw [abs_mul]; gcongr
    · exact fb t
    · simpa only [LinearIsometry.norm_map] using abs_real_inner_le_norm (ρ.op (a*t+b) x) y
  · intro t ht; simp [fs t ht]

variable [CompleteSpace H]

private lemma represent (e : CovExt) (ρ : Rep ℝ H) {φ : ℝ → ℝ} (hf : Local φ) (a b : ℝ) (y : H) :
    ∃ w : H, ∀ x, inner ℝ w x = e.toFun (fun t => φ t * inner ℝ (ρ.op (a*t+b) x) y) := by
  let L : H →ₗ[ℝ] ℝ := {
    toFun := fun x => e.toFun (fun t => φ t * inner ℝ (ρ.op (a*t+b) x) y)
    map_add' := by
      intro x x'; rw [←e.add (weighted_local ρ hf a b x y) (weighted_local ρ hf a b x' y)]
      congr 1; funext; simp [inner_add_left, mul_add]
    map_smul' := by
      intro c x; simp only [RingHom.id_apply,smul_eq_mul]
      rw [←e.smul c (weighted_local ρ hf a b x y)]
      congr 1; funext; simp [real_inner_smul_left]; ring }
  obtain ⟨R,M,hR,hM,fb,fs⟩ := hf
  let Le : H →L[ℝ] ℝ := L.mkContinuous (M * ‖y‖ * e.toFun (cut R)) (fun x =>
    weighted_bound e ρ hR hM fb fs a b x y)
  exact ⟨(InnerProductSpace.toDual ℝ H).symm Le, fun x => InnerProductSpace.toDual_symm_apply⟩

/-- Nonzero-speed affine translates of a singular vector have zero weak extended integral
against any continuous compactly supported scalar test. No measurability of the orbit is used. -/
theorem affine_zero (e : CovExt) (ρ : Rep ℝ H) (x y : H)
    (hx : ∀ w : H, Continuous (fun s : ℝ => ρ.op s w) → inner ℝ x w = 0)
    {φ : ℝ → ℝ} (hc : Continuous φ) (hs : HasCompactSupport φ) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    e.toFun (fun t => φ t * inner ℝ (ρ.op (a*t+b) x) y) = 0 := by
  have hf := local_c hc hs
  obtain ⟨w, hw⟩ := represent e ρ hf a b y
  rw [←hw x,real_inner_comm]
  apply hx w
  have ⟨R,M,hR,hM,fb,fs⟩ := hf
  have hR' : 0 ≤ R+1 := by linarith
  let C := ‖y‖ * e.toFun (cut (R+1))
  have hC : 0 ≤ C := mul_nonneg (norm_nonneg _) (e.pos (local_cut _ hR') (by
    intro z; unfold cut; split <;> positivity))
  rw [continuous_iff_continuousAt]
  intro p
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  let η : ℝ := ε / (C+1)
  have hη : 0 < η := div_pos hε (by linarith)
  obtain ⟨δ,hδ,hδ'⟩ := Metric.uniformContinuous_iff.mp (hs.uniformContinuous_of_continuous hc) η hη
  refine ⟨min δ 1 * |a|, mul_pos (lt_min hδ zero_lt_one) (abs_pos.mpr ha), ?_⟩
  intro q hq
  let s := q-p
  have hl : |s/a| < min δ 1 := by
    simpa only [abs_div,div_lt_iff₀ (abs_pos.mpr ha),s,Real.dist_eq] using hq
  have hd : |s/a| < δ := lt_of_lt_of_le hl (min_le_left ..)
  have h1 : |s/a| < 1 := lt_of_lt_of_le hl (min_le_right ..)
  have he_shift (v : H) : inner ℝ (ρ.op s w - w) v =
      e.toFun (fun t => (φ (t+s/a) - φ t) * inner ℝ (ρ.op (a*t+b) v) y) := by
    rw [inner_sub_left, move ρ s, hw, hw, weighted_sub e ρ (local_translate _ hf) hf]
    congr 1
    rw [← e.trans (weighted_local ρ hf a b (ρ.op (-s) v) y) (s/a)]
    congr 1; funext t; rw [←ρ.add_op]; congr 4; field_simp; ring
  have hdiff (t : ℝ) : |φ (t+s/a) - φ t| ≤ η := by
    apply le_of_lt; apply hδ'; simpa [Real.dist_eq, abs_div] using hd
  have hoff (t : ℝ) (ht : R+1 < |t|) : φ (t+s/a) - φ t = 0 := by
    have ht' : R < |t+s/a| := by
      have hv := abs_sub (t+s/a) (s/a)
      rw [add_sub_cancel_right] at hv; linarith
    rw [fs _ ht', fs _ (by linarith)]; ring
  let d := ρ.op s w - w
  have hbound := weighted_bound e ρ hR' (le_of_lt hη) hdiff hoff a b d y
  rw [←he_shift d, show ρ.op s w - w = d from rfl, real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at hbound
  have hnorm : ‖d‖ ≤ η*C := by
    by_cases h0 : ‖d‖ = 0
    · rw [h0]; positivity
    · apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
      dsimp only [C]; nlinarith only [hbound]
  have hen : η*C < ε := by
    have heq : η*(C+1) = ε := div_mul_cancel₀ _ (by linarith)
    linarith
  calc dist (ρ.op q w) (ρ.op p w) = dist (ρ.op p (ρ.op s w)) (ρ.op p w) := by
         rw [←ρ.add_op, show p+s=q by dsimp [s]; ring]
       _ = ‖d‖ := by rw [(ρ.op p).isometry.dist_eq,dist_eq_norm]
       _ ≤ η*C := hnorm
       _ < ε := hen

#print axioms affine_zero

open MeasureTheory

/-- Testing against continuous compact functions suffices for all bounded compactly
supported integrable weights, even when the multiplier `g` is not measurable. -/
theorem integrable_weight (e : CovExt) {g : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B) (bg : ∀ t, |g t| ≤ B)
    (ht : ∀ φ : ℝ → ℝ, Continuous φ → HasCompactSupport φ → e.toFun (φ*g) = 0)
    {f : ℝ → ℝ} (hf : Local f) (hi : Integrable f volume) : e.toFun (f*g) = 0 := by
  have hbnd {d : ℝ → ℝ} (hd : Local d) (hI : Integrable d volume) :
      |e.toFun (d*g)| ≤ B * ∫ t, ‖d t‖ := by
    let h := fun t => |d t|
    have hL : Local h := by
      obtain ⟨R,M,hR,hM,db,ds⟩ := hd
      exact ⟨R,M,hR,hM,fun t => by simpa [h] using db t, fun t ht' => by simp [h,ds t ht']⟩
    have p := local_mul hd hB bg
    have hb (t : ℝ) : |(d*g) t| ≤ B * h t := by
      rw [Pi.mul_apply,abs_mul,mul_comm]; exact mul_le_mul_of_nonneg_right (bg _) (abs_nonneg _)
    have hh : |e.toFun (d*g)| ≤ B * e.toFun h := by
      rw [abs_le]; constructor
      · have hm := mono' e (local_smul (-B) hL) p (fun z => by simpa using (abs_le.mp (hb z)).1)
        rwa [e.smul _ hL,neg_mul] at hm
      · have hm := mono' e p (local_smul B hL) (fun z => by simpa using (abs_le.mp (hb z)).2)
        rwa [e.smul _ hL] at hm
    rw [e.regular hL hI.abs] at hh
    simpa only [Real.norm_eq_abs] using hh
  apply abs_nonpos_iff.mp
  apply le_of_forall_pos_le_add
  intro ε hε
  have hd : 0 < ε / (B+1) := div_pos hε (by linarith)
  obtain ⟨φ,hcs,happrox,hc,hiφ⟩ := hi.exists_hasCompactSupport_integral_sub_le hd
  have hfφ := local_c hc hcs
  have hdφ := hbnd (local_sub hf hfφ) (hi.sub hiφ)
  rw [sub_mul, ext_sub e (local_mul hf hB bg) (local_mul hfφ hB bg), ht φ hc hcs, sub_zero] at hdφ
  have heq : ε / (B + 1) * (B+1) = ε := div_mul_cancel₀ _ (by linarith)
  calc _ ≤ B * (ε/(B+1)) := hdφ.trans (mul_le_mul_of_nonneg_left happrox hB)
       _ ≤ 0+ε := by nlinarith only [heq,hd]

/-- Fundamental lemma in the local-extension API: testing `g` against all compact
continuous weights identifies a continuous `g` pointwise. -/
theorem zero_of_tests (e : CovExt) {g : ℝ → ℝ} (hc : Continuous g)
    (ht : ∀ φ : ℝ → ℝ, Continuous φ → HasCompactSupport φ → e.toFun (φ*g) = 0) (t : ℝ) : g t = 0 := by
  by_contra hg
  obtain ⟨b,hb,hn,hbt⟩ := exists_continuous_nonneg_pos t
  let φ := (b : ℝ→ℝ)*g
  have hφ : Continuous φ := b.continuous.mul hc
  have hcs : HasCompactSupport φ := hb.mul_right
  have htest := ht φ hφ hcs
  have hcc := hφ.mul hc
  have hh : HasCompactSupport (φ*g) := hcs.mul_right
  rw [e.regular (local_c hcc hh) (hcc.integrable_of_hasCompactSupport hh)] at htest
  have hp := hcc.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := volume) (x := t) hh
    (fun s => by change 0 ≤ b s * g s * g s; rw [mul_assoc]; exact mul_nonneg (hn s) (mul_self_nonneg _))
    (mul_ne_zero (mul_ne_zero hbt hg) hg)
  exact (ne_of_gt hp) htest

end Smooth30
