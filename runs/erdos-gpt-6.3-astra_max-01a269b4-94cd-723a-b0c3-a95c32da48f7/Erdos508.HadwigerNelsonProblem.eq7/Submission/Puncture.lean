import Submission.Automatic
import Submission.Rigidity

/-! # The possible jump at the origin

A weak limit of the Gram vectors on a punctured neighborhood realizes
the continuous part of the kernel. We only need existence of its value at 0.
-/

namespace Erdos508.Average
open Filter Topology InnerProductSpace
open scoped RealInnerProductSpace
noncomputable section

lemma weak_lim {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (u : Ultrafilter ℂ) (V : ℂ → H) (h : ∀ x, ‖V x‖ = 1) :
    ∃ z : H, ∀ w : H, Tendsto (fun x => ⟪V x,w⟫) (u : Filter ℂ) (𝓝 ⟪z,w⟫) := by
  let M := Mean.limit u (Mean.point : ℂ → Mean ℂ)
  have b (w : H) (x) : |⟪V x,w⟫| ≤ ‖w‖ := by simpa only [h,one_mul] using abs_real_inner_le_norm (V x) w
  have bd (w : H) : Bnd (fun t => ⟪V t,w⟫) := ⟨_,b w⟩
  let L : H →ₗ[ℝ] ℝ := {
    toFun := fun w => M (fun t => ⟪V t,w⟫)
    map_add' := by intro x y; simp_rw [inner_add_right]; exact M.add (bd x) (bd y)
    map_smul' := by intro c x; simp_rw [real_inner_smul_right]; exact M.scale c (bd x) }
  have nb (w) : ‖L w‖ ≤ 1 * ‖w‖ := by
    rw [Real.norm_eq_abs,one_mul]; exact M.bound (b w)
  refine ⟨(toDual ℝ H).symm (L.mkContinuous 1 nb),fun w => ?_⟩
  rw [toDual_symm_apply]
  exact Mean.to_limit u Mean.point (bd w)

namespace Radial
variable {c : ℂ → ℝ}

theorem origin (h : Radial c) : ∃ L : ℝ, 0 ≤ L ∧ L ≤ 1 ∧
    ∀ ε > 0, ∃ δ > 0, ∀ x : ℂ, x ≠ 0 → ‖x‖ < δ → |c x - L| < ε := by
  obtain ⟨H,ng,ip,cp,V,hV⟩ := h.gram
  let u := Ultrafilter.of (𝓝[≠] (0:ℂ))
  let l := (u : Filter ℂ)
  have le : l ≤ 𝓝[≠] (0:ℂ) := Ultrafilter.of_le _
  have nz : ∀ᶠ z in l, z ≠ 0 := le self_mem_nhdsWithin
  have t0 : Tendsto id l (𝓝 (0:ℂ)) := le.trans nhdsWithin_le_nhds
  have n (x) : ‖V x‖ = 1 := by
    have a := hV x x
    rw [sub_self,h.one,real_inner_self_eq_norm_sq] at a
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (a.trans (one_pow 2).symm)
  choose W hW using fun x : ℂ => weak_lim u (fun z => V (x+z)) (fun _ => n _)
  let L := ⟪W 0,V 0⟫
  have tl : Tendsto c l (𝓝 L) := by
    simpa only [zero_add,hV,zero_sub,h.even] using hW 0 (V 0)
  let g (z : ℂ) := if z = 0 then L else c z
  have tg (x : ℂ) : Tendsto (fun z => c (x-z)) l (𝓝 (g x)) := by
    by_cases e : x = 0
    · simpa only [e,g,if_true,zero_sub,h.even] using (show Tendsto (fun z => c (0-z)) l (𝓝 L) by
        simpa only [zero_sub,h.even] using tl)
    · unfold g
      rw [if_neg e]
      apply (h.continuous_off_zero e).tendsto.comp
      simpa only [sub_zero,id_eq] using ((tendsto_const_nhds (x := x)).sub t0)
  have a (x y) : ⟪W x,V y⟫ = g (y-x) := by
    apply tendsto_nhds_unique (hW x (V y))
    simpa only [hV,sub_add_eq_sub_sub] using tg (y-x)
  have b (x y) : ⟪W x,W y⟫ = g (y-x) := by
    apply tendsto_nhds_unique (hW x (W y))
    refine (tg (y-x)).congr' ?_
    have nz' : ∀ᶠ z in l, x+z-y ≠ 0 := by
      by_cases e : x = y
      · simpa only [e,add_sub_cancel_left] using nz
      · have a' : Tendsto (fun z => x+z-y) l (𝓝 (x-y)) := by
          simpa only [add_zero,id_eq] using (((tendsto_const_nhds (x := x)).add t0).sub (tendsto_const_nhds (x := y)))
        exact a'.eventually_ne (sub_ne_zero.mpr e)
    filter_upwards [nz'] with z hz
    rw [real_inner_comm,a]
    unfold g
    rw [if_neg hz,show x+z-y = - (y-x-z) by abel,h.even]
  have d (x y : ℂ) : dist (W x) (W y) ^ 2 = 2 * (L-g (y-x)) := by
    rw [dist_eq_norm_sub,norm_sub_sq_real,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
      b,b,b,sub_self,sub_self,show g 0 = L by simp [g]]
    ring
  have hl : 0 ≤ L := by simpa only [b,sub_self,g,if_true] using
    (real_inner_self_nonneg (x := W 0))
  refine ⟨L,hl,le_of_tendsto tl (Eventually.of_forall fun z => (le_abs_self _).trans (h.abs_le z)),?_⟩
  intro ε he
  obtain ⟨z,hz,hc⟩ := (nz.and (tl.eventually (lt_mem_nhds
    (show L-ε/4 < L by linarith)))).exists
  refine ⟨2*‖z‖,by positivity,?_⟩
  intro x hx hd
  obtain ⟨s,t,hs,ht,ex⟩ := two_chord hz hd.le
  have ds := d 0 s
  have dt := d 0 t
  have dx := d t s
  have ne (a : ℂ) (e : ‖a‖ = ‖z‖) : a ≠ 0 := norm_ne_zero_iff.mp (e ▸ norm_ne_zero_iff.mpr hz)
  rw [sub_zero,show g s = c z by unfold g;rw [if_neg (ne s hs),h.by_norm hs]] at ds
  rw [sub_zero,show g t = c z by unfold g;rw [if_neg (ne t ht),h.by_norm ht]] at dt
  rw [ex,show g x = c x from if_neg hx] at dx
  have ab := pow_le_pow_left₀ dist_nonneg (dist_triangle (W t) (W 0) (W s)) 2
  rw [dist_comm (W t) (W 0)] at ab
  have cross := sq_nonneg (dist (W 0) (W t) - dist (W 0) (W s))
  rw [_root_.abs_lt]
  constructor <;> nlinarith [sq_nonneg (dist (W t) (W s))]

end Radial
end
end Erdos508.Average
