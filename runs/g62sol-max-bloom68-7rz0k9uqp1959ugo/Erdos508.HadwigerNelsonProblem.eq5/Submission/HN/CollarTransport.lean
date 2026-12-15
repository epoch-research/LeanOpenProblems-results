import Submission.HN.CollarGeometry
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected

/-! # Exact two-colour transport in open planar windows -/

open Set Metric Filter Function Topology
open scoped Topology ComplexConjugate

namespace HN.Collar

noncomputable section

/-- The properness condition for the unit graph on a window. -/
def ProperOn (W : Set ℂ) (c : ℂ → Bool) : Prop :=
  ∀ ⦃x y⦄, x ∈ W → y ∈ W → dist x y = 1 → c x ≠ c y

/-- Points of the window incident to a unit edge inside the window. -/
def active (W : Set ℂ) : Set ℂ := W ∩ HNOpenTopology.unitShadow W

theorem isOpen_active {W : Set ℂ} (hW : IsOpen W) : IsOpen (active W) :=
  hW.inter (HNOpenTopology.isOpen_unitShadow hW)

/-- A sufficiently small positive parameter can be chosen in any neighbourhood of zero. -/
theorem exists_pos_near_zero {P : ℝ → Prop} (h : ∀ᶠ t in 𝓝 (0 : ℝ), P t) :
    ∃ t ∈ Ioo (0 : ℝ) 1, P t := by
  have hn : NeBot (𝓝[Ioo (0 : ℝ) 1] 0) := mem_closure_iff_nhdsWithin_neBot.mp (by
    rw [closure_Ioo zero_ne_one]; simp)
  have ht : ∀ᶠ t in 𝓝[Ioo (0 : ℝ) 1] 0, t ∈ Ioo (0 : ℝ) 1 := self_mem_nhdsWithin
  exact (ht.and (nhdsWithin_le_nhds h)).exists

/-- A unit direction near one, with prescribed imaginary coordinate. -/
private def nearOne (t : ℝ) : ℂ := conj (upperUnit t) * Complex.I

private theorem continuous_nearOne : Continuous nearOne := by
  unfold nearOne
  fun_prop

private theorem nearOne_im (t : ℝ) : (nearOne t).im = t := by
  simp [nearOne, upperUnit, Complex.mul_im]

@[simp] private theorem nearOne_zero : nearOne 0 = 1 := by
  apply Complex.ext <;> simp [nearOne, upperUnit, Complex.mul_re, Complex.mul_im]

private theorem norm_nearOne {t : ℝ} (ht : t ^ 2 ≤ 1) : ‖nearOne t‖ = 1 := by
  simp [nearOne, norm_upperUnit ht]

/-- Two exact unit edges translate the start by `t I u`. The middle
vertex approaches `x + u` as `t` tends to zero. -/
private theorem chord_steps {u : ℂ} (hu : ‖u‖ = 1) {t : ℝ} (ht : t ^ 2 ≤ 4) (x : ℂ) :
    dist x (x + nearOne (t / 2) * u) = 1 ∧
      dist (x + nearOne (t / 2) * u) (x + (t : ℂ) * Complex.I * u) = 1 := by
  have hU : ‖nearOne (t / 2)‖ = 1 := norm_nearOne (by nlinarith)
  constructor
  · rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_mul, hU, hu, one_mul]
  · have h : nearOne (t / 2) - (t : ℂ) * Complex.I = conj (nearOne (t / 2)) := by
      apply Complex.ext
      · simp [Complex.mul_re]
      · simp [Complex.mul_im, nearOne_im]
        ring
    rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_mul, h, norm_mul, RCLike.norm_conj, hU, hu,
      one_mul]

private theorem eq_of_ne_of_ne {a b d : Bool} (h₁ : a ≠ b) (h₂ : b ≠ d) : a = d := by
  cases a <;> cases b <;> cases d <;> simp_all

/-- Exact four-walk transport, alternating between any two open windows.
No measurability or openness of either colour class is assumed. -/
theorem eventually_eq_of_cross_edge {W V : Set ℂ} (hW : IsOpen W) (hV : IsOpen V)
    {c d : ℂ → Bool} (hc : ∀ ⦃x y⦄, x ∈ W → y ∈ V → dist x y = 1 → c x ≠ d y)
    {x y : ℂ} (hxW : x ∈ W) (hy : y ∈ V) (hxy : dist x y = 1) :
    ∀ᶠ z in 𝓝 x, c z = c x := by
  let u := y - x
  have hu : ‖u‖ = 1 := by rw [← dist_eq_norm, dist_comm, hxy]
  have hu₀ : u ≠ 0 := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
  have hxu : x + u = y := by dsimp [u]; abel
  have hnear : ∀ᶠ s in 𝓝 (0 : ℝ), x + nearOne s * u ∈ V := by
    have hcont : Continuous (fun s => x + nearOne s * u) :=
      continuous_const.add (continuous_nearOne.mul continuous_const)
    apply hcont.continuousAt.eventually_mem (hV.mem_nhds _)
    simpa [hxu] using hy
  obtain ⟨s, hs, hsv⟩ := exists_pos_near_zero hnear
  let v₀ := nearOne s
  let v := v₀ * u
  have hs₂ : s ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one s).mpr (by
    rw [abs_of_pos hs.1]; exact hs.2.le)
  have hv : ‖v‖ = 1 := by rw [norm_mul, norm_nearOne hs₂, hu, one_mul]
  have hvi : v₀.im ≠ 0 := by rw [nearOne_im]; exact hs.1.ne'
  let B := fun z : ℂ => -((z - x) / u).re / v₀.im
  let A := fun z : ℂ => ((z - x) / u).im - B z * v₀.re
  have hB : Continuous B := by unfold B; fun_prop
  have hA : Continuous A := by unfold A; fun_prop
  have hBx : B x = 0 := by simp [B]
  have hAx : A x = 0 := by simp [A, hBx]
  let X := fun z : ℂ => x + (A z : ℂ) * Complex.I * u
  let M := fun z : ℂ => x + nearOne (A z / 2) * u
  let N := fun z : ℂ => X z + nearOne (B z / 2) * v
  have hX : Continuous X := by unfold X; fun_prop
  have hM : Continuous M := continuous_const.add
    ((continuous_nearOne.comp (hA.div_const 2)).mul continuous_const)
  have hN : Continuous N := hX.add ((continuous_nearOne.comp (hB.div_const 2)).mul continuous_const)
  have hXx : X x = x := by simp [X, hAx]
  have hXW : X x ∈ W := by rw [hXx]; exact hxW
  have hMW : M x ∈ V := by simpa [M, hAx, hxu] using hy
  have hNW : N x ∈ V := by simpa [N, hXx, hBx, v, v₀] using hsv
  have hdecomp (z : ℂ) : X z + (B z : ℂ) * Complex.I * v = z := by
    have hr : (A z : ℂ) * Complex.I + (B z : ℂ) * Complex.I * v₀ = (z - x) / u := by
      apply Complex.ext
      ·
        simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, zero_sub,
          mul_one, add_zero, zero_add]
        dsimp [B]
        field_simp
      · simp [A, Complex.mul_re, Complex.mul_im]
    calc
      X z + (B z : ℂ) * Complex.I * v = x + ((A z : ℂ) * Complex.I + (B z : ℂ) * Complex.I * v₀) * u := by
        dsimp [X, v]; ring
      _ = z := by rw [hr, div_mul_cancel₀ _ hu₀]; abel
  have hAsq : ∀ᶠ z in 𝓝 x, A z ^ 2 < 4 :=
    (hA.pow 2).continuousAt.eventually_lt continuousAt_const (by simp [hAx])
  have hBsq : ∀ᶠ z in 𝓝 x, B z ^ 2 < 4 :=
    (hB.pow 2).continuousAt.eventually_lt continuousAt_const (by simp [hBx])
  filter_upwards [hW.mem_nhds hxW, hX.continuousAt.eventually_mem (hW.mem_nhds hXW),
    hM.continuousAt.eventually_mem (hV.mem_nhds hMW),
    hN.continuousAt.eventually_mem (hV.mem_nhds hNW), hAsq, hBsq] with z hz hx' hm hn ha hb
  obtain ⟨hd₁, hd₂⟩ := chord_steps hu ha.le x
  obtain ⟨hd₃, hd₄⟩ := chord_steps hv hb.le (X z)
  rw [hdecomp z] at hd₄
  have hd₂' := (dist_comm (X z) (M z)).trans hd₂
  have hd₄' := (dist_comm z (N z)).trans hd₄
  exact ((eq_of_ne_of_ne (hc hxW hm hd₁) (hc hx' hm hd₂').symm).trans
    (eq_of_ne_of_ne (hc hx' hn hd₃) (hc hz hn hd₄').symm)).symm

/-- Every proper two-colouring is locally constant at each active point. -/
theorem eventually_eq_of_active {W : Set ℂ} (hW : IsOpen W) {c : ℂ → Bool}
    (hc : ProperOn W c) {x : ℂ} (hx : x ∈ active W) : ∀ᶠ z in 𝓝 x, c z = c x := by
  obtain ⟨hxW, y, hy, hxy⟩ := hx
  exact eventually_eq_of_cross_edge hW hW hc hxW hy hxy

theorem continuousOn_active {W : Set ℂ} (hW : IsOpen W) {c : ℂ → Bool}
    (hc : ProperOn W c) : ContinuousOn c (active W) := by
  intro x hx
  have he := eventually_eq_of_active hW hc hx
  have hc' : ContinuousAt c x := tendsto_const_nhds.congr' (he.mono fun _ h => h.symm)
  exact hc'.continuousWithinAt

section LocalConstancy

variable {Y : Type*} [TopologicalSpace Y]

theorem eq_of_preconnected_of_continuousOn {s : Set Y} (hs : IsPreconnected s)
    {f : Y → Bool} (hf : ContinuousOn f s) {x y : Y} (hx : x ∈ s) (hy : y ∈ s) : f x = f y :=
  (hs.image f hf).subsingleton (mem_image_of_mem f hx) (mem_image_of_mem f hy)

theorem eventually_eq_of_continuousAt {f : Y → Bool} {x : Y} (hf : ContinuousAt f x) :
    ∀ᶠ y in 𝓝 x, f y = f x :=
  hf.eventually_mem ((isOpen_discrete ({f x} : Set Bool)).mem_nhds (mem_singleton _))

/-- Extend a binary trace whose one-sided values are already locally
constant on a dense set. No assumption on the trace outside `D` is used. -/
theorem extend_trace {D S : Set Y} (hd : S ⊆ closure D) {f : Y → Bool}
    (hlocal : ∀ x ∈ S, ∃ b, ∀ᶠ y in 𝓝[D] x, f y = b) :
    ∃ g : Y → Bool, ContinuousOn g S ∧ EqOn g f (S ∩ D) := by
  classical
  let g : Y → Bool := fun x => if hx : x ∈ S then (hlocal x hx).choose else false
  have hg (x : Y) (hx : x ∈ S) : ∀ᶠ y in 𝓝[D] x, f y = g x := by
    simpa [g, hx] using (hlocal x hx).choose_spec
  refine ⟨g, ?_, ?_⟩
  · intro x hx
    have hmem := eventually_nhdsWithin_iff.mp (hg x hx)
    obtain ⟨V, hsub, hV, hxV⟩ := mem_nhds_iff.mp hmem
    have he : ∀ᶠ y in 𝓝[S] x, g y = g x := by
      have hv : ∀ᶠ y in 𝓝[S] x, y ∈ V := nhdsWithin_le_nhds (hV.mem_nhds hxV)
      filter_upwards [hv, self_mem_nhdsWithin] with y hy hyS
      have hn : NeBot (𝓝[D] y) := mem_closure_iff_nhdsWithin_neBot.mp (hd hyS)
      have hh : ∀ᶠ z in 𝓝[D] y, f z = g x := by
        apply eventually_nhdsWithin_iff.mpr
        have hVn : ∀ᶠ z in 𝓝 y, z ∈ V := hV.mem_nhds hy
        exact hVn.mono (fun z hz => hsub hz)
      obtain ⟨z, h₁, h₂⟩ := (hg y hyS |>.and hh).exists
      exact h₁.symm.trans h₂
    exact tendsto_const_nhds.congr' (he.mono fun _ h => h.symm)
  · intro x hx
    exact (mem_of_mem_nhds ((eventually_nhdsWithin_iff.mp (hg x hx.1))) hx.2).symm

end LocalConstancy

private theorem preconnected_ball_sdiff_finite (x : ℂ) {r : ℝ} (hr : 0 < r)
    {E : Set ℂ} (hE : E.Finite) : IsPreconnected (ball x r \ E) := by
  let e : OpenPartialHomeomorph ℂ ℂ := OpenPartialHomeomorph.univBall x r
  have hes : e.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have het : e.target = ball x r := OpenPartialHomeomorph.univBall_target _ hr
  have hei : Injective e := fun a b hab => e.injOn (by simp [hes]) (by simp [hes]) hab
  have hfin : (e ⁻¹' E).Finite := hE.preimage hei.injOn
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]
    norm_num
  have hconn := (hfin.countable.isPathConnected_compl_of_one_lt_rank hrank).isConnected.isPreconnected
  have himg : e '' (e ⁻¹' E)ᶜ = ball x r \ E := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨het ▸ e.map_source (by simp [hes]), hw⟩
    · intro hz
      have hz' : z ∈ e.target := het.symm ▸ hz.1
      exact ⟨e.symm z, by simpa [e.right_inv hz'] using hz.2, e.right_inv hz'⟩
  rw [← himg]
  exact hconn.image _ (OpenPartialHomeomorph.continuous_univBall x r).continuousOn

/-- In an open window with finitely many inactive points, a proper
binary colouring can be chosen continuous on the whole window. -/
theorem continuous_proper_of_finite_inactive {W : Set ℂ} (hW : IsOpen W)
    (hfin : (W \ active W).Finite) {c : ℂ → Bool} (hc : ProperOn W c) :
    ∃ g : ℂ → Bool, ContinuousOn g W ∧ ProperOn W g := by
  let E := W \ active W
  have hA : active W = W \ E := by
    ext x
    change x ∈ W ∧ x ∈ HNOpenTopology.unitShadow W ↔ _
    simp [E, active]
  have hd : Dense Eᶜ := hfin.countable.dense_compl ℝ
  have hcl : W ⊆ closure (active W) := by
    intro x hx
    refine mem_closure_iff.mpr (fun U hU hxU => ?_)
    obtain ⟨y, hy', hy⟩ := hd.exists_mem_open (hU.inter hW) ⟨x, hxU, hx⟩
    exact ⟨y, hy.1, hA.symm ▸ ⟨hy.2, hy'⟩⟩
  have hcc := continuousOn_active hW hc
  have hloc (x : ℂ) (hx : x ∈ W) : ∃ b, ∀ᶠ y in 𝓝[active W] x, c y = b := by
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hW x hx
    have hs : IsPreconnected (ball x r \ E) := preconnected_ball_sdiff_finite x hr hfin
    have ht : ball x r \ E ⊆ active W := fun _ hy => hA.symm ▸ ⟨hsub hy.1, hy.2⟩
    obtain ⟨y, hy', hy⟩ := hd.exists_mem_open isOpen_ball ⟨x, mem_ball_self hr⟩
    refine ⟨c y, eventually_nhdsWithin_iff.mpr ?_⟩
    have h : ∀ᶠ z in 𝓝 x, z ∈ ball x r := ball_mem_nhds _ hr
    filter_upwards [h] with z hz hzA
    exact eq_of_preconnected_of_continuousOn hs (hcc.mono ht)
      ⟨hz, (hA ▸ hzA).2⟩ ⟨hy, hy'⟩
  obtain ⟨g, hg, hag⟩ := extend_trace hcl hloc
  refine ⟨g, hg, fun {x y} hx hy hxy => ?_⟩
  rw [hag ⟨hx, hx, y, hy, hxy⟩, hag ⟨hy, hy, x, hx, (dist_comm y x).trans hxy⟩]
  exact hc hx hy hxy

end
end HN.Collar
