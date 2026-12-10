import Submission.HN.HNTemp.RibbonChart

noncomputable section
open Complex Real Filter Set
open scoped Topology
namespace HNRibbon

/-- On a small angular chart around a contact, these are all the two-sum domains used
by the ribbon construction. Raw P/M refer to the phases before moving by multiples of π/3. -/
structure Admits (E : Set ℂ) (β : ℝ) (P M : Set ℝ) : Prop where
  z : ∀ t ∈ P, ∀ s ∈ M, arc β s t ∈ E
  y : ∀ d ∈ M, ∀ w ∈ P, cis d - cis (β+w) ∈ E
  apex : ∀ a ∈ P, ∀ v ∈ P, cis a + cis (-β+v) ∈ E

lemma triangle_of_eqs {β : ℝ} (hβ : sixty β) (C : ArcChart β)
    {E : Set ℂ} {P M : Set ℝ} (hE : Admits E β P M) {p : Vars}
    (hr : cis (C.D p) + cis (β + C.H p) = arc β p.2.1 p.1 + cis (β+p.2.2) ∧
          cis (C.A p) + cis (-β + C.V p) = arc β p.2.1 p.1 + cis (-β+C.H p))
    (ht : p.1 ∈ P) (hs : p.2.1 ∈ M) (hd : C.D p ∈ M) (hw : p.2.2 ∈ P)
    (ha : C.A p ∈ P) (hv : C.V p ∈ P) : arc β p.2.1 p.1 ∈ TriLocus E := by
  let z := arc β p.2.1 p.1
  let y := cis (C.D p) - cis (β+p.2.2)
  let A := cis (C.A p) + cis (-β + C.V p)
  refine ⟨hE.z _ ht _ hs, y, hE.y _ hd _ hw,A,hE.apex _ ha _ hv,?_,?_,?_⟩
  · change ‖y-z‖ = 1
    rw [show y-z = -cis (β+C.H p) by dsimp [y,z]; linear_combination hr.1,norm_neg,norm_cis]
  · change ‖A-z‖ = 1
    rw [show A-z = cis (-β+C.H p) by dsimp [A,z]; linear_combination hr.2,norm_cis]
  · rw [show A-y = cis (C.H p) by dsimp [A,y]; linear_combination hr.2 - hr.1 + root_sum hβ (C.H p),norm_cis]

lemma eventually_cube {Q : Vars → Prop} (hq : ∀ᶠ x in 𝓝 0, Q x) :
    ∃ δ > (0 : ℝ), ∀ t s w : ℝ, |t| < δ → |s| < δ → |w| < δ → Q (t,s,w) := by
  obtain ⟨δ,hδ,H⟩ := Metric.mem_nhds_iff.mp hq
  refine ⟨δ,hδ,fun t s w ht hs hw => H ?_⟩
  change dist (t,s,w) (0:Vars) < δ
  simpa only [dist_zero_right, Prod.norm_def, Real.norm_eq_abs, max_lt_iff] using And.intro ht (And.intro hs hw)

lemma eventually_square {Q : ℝ × ℝ → Prop} (hq : ∀ᶠ x in 𝓝 0, Q x) :
    ∃ δ > (0 : ℝ), ∀ t s : ℝ, |t| < δ → |s| < δ → Q (t,s) := by
  obtain ⟨δ,hδ,H⟩ := Metric.mem_nhds_iff.mp hq
  refine ⟨δ,hδ,fun t s ht hs => H ?_⟩
  change dist (t,s) (0:ℝ×ℝ) < δ
  simpa only [dist_zero_right, Prod.norm_def, Real.norm_eq_abs, max_lt_iff] using And.intro ht hs

private lemma bound_change {f : ℝ → ℝ} {s B : ℝ} (hs : 0<s)
    (hdf : ∀ x ∈ Icc (-s) s, DifferentiableAt ℝ f x)
    (hd : ∀ x ∈ Icc (-s) s, |deriv f x| ≤ B) : |f (-s)-f s| ≤ B * (2*s) := by
  have hg := (Convex.norm_image_sub_le_of_norm_deriv_le (𝕜:=ℝ) hdf
    (by simpa only [Real.norm_eq_abs] using hd) (convex_Icc (-s) s)
    (show s ∈ Icc (-s) s by constructor <;> linarith)
    (show -s ∈ Icc (-s) s by constructor <;> linarith))
  simpa only [Real.norm_eq_abs, show -s-s=-(2*s) by ring,abs_neg, abs_of_pos (show 0 < 2*s by positivity)] using hg

/- Bound for the curvature of a ribbon whose two sampling phases are s and −s. -/
lemma isolated_estimates {β : ℝ} (hβ : sixty β) (C : ArcChart β) :
    ∃ K ≥ (1:ℝ), ∃ δ > (0:ℝ), ∀ t s : ℝ, |t|<δ → 0<s → s<δ →
      let p := (t,s,-s)
      |C.D p-s| ≤ s/5 ∧ |C.V p+s| ≤ s/5 ∧ |C.A p-t| ≤ (2*K*s) * (|t|+s) := by
  obtain ⟨K,hK⟩ := C.bound_Aw (sin_ne_of_sixty hβ)
  let K' : ℝ := max 1 K
  have hk1 : 1 ≤ K' := le_max_left ..
  have hk2 : (K:ℝ) ≤ K' := le_max_right ..
  obtain ⟨δ,hδ,H⟩ := eventually_cube <| (C.closeW (sin_ne_of_sixty hβ)).and
    (hK.and ((C.smoothD.eventually (by decide)).and ((C.smoothV.eventually (by decide)).and
      (C.smoothA.eventually (by decide)))))
  obtain ⟨δ',hδ',H'⟩ := eventually_square C.diag
  refine ⟨K',hk1,min δ δ',lt_min hδ hδ',?_⟩
  intro t s ht hs hss
  dsimp only
  rw [lt_min_iff] at ht hss
  obtain ⟨hd,_,ha,hv⟩ := H' t s ht.2 (by simpa [abs_of_pos hs] using hss.2)
  have Hx (x : ℝ) (hx : x ∈ Icc (-s) s) := H t s x ht.1
    (by simpa [abs_of_pos hs] using hss.1) ((abs_le.mpr hx).trans_lt hss.1)
  have h1 := bound_change (f:=fun w => C.D (t,s,w)) (B:=1/10) hs
    (fun x hx => (has_partW ((Hx x hx).2.2.1.differentiableAt one_ne_zero)).differentiableAt)
    (fun x hx => by rw [(has_partW ((Hx x hx).2.2.1.differentiableAt one_ne_zero)).deriv]; exact (Hx x hx).1.1.le)
  have h2 := bound_change (f:=fun w => C.V (t,s,w) - w) (B:=1/10) hs
    (fun x hx => ((has_partW ((Hx x hx).2.2.2.1.differentiableAt one_ne_zero)).sub (hasDerivAt_id x)).differentiableAt)
    (fun x hx => by
      have hh : HasDerivAt (fun w => C.V (t,s,w)-w) (partW C.V (t,s,x)-1) x :=
        (has_partW ((Hx x hx).2.2.2.1.differentiableAt one_ne_zero)).sub (hasDerivAt_id x)
      rw [hh.deriv]; exact (Hx x hx).1.2.1.le)
  have h3 := bound_change (f:=fun w => C.A (t,s,w)) (B:=K'*(|t|+s)) hs
    (fun x hx => (has_partW ((Hx x hx).2.2.2.2.differentiableAt one_ne_zero)).differentiableAt)
    (fun x hx => by
      rw [(has_partW ((Hx x hx).2.2.2.2.differentiableAt one_ne_zero)).deriv]
      refine (Hx x hx).2.1.trans (mul_le_mul hk2 ?_ (norm_nonneg _) (by linarith))
      simpa only [Prod.norm_def, Real.norm_eq_abs,abs_of_pos hs,max_le_iff] using
        (show |t| ≤ |t|+s ∧ s ≤ |t|+s ∧ |x| ≤ |t|+s from ⟨by linarith, by linarith [abs_nonneg t],(abs_le.mpr hx).trans (by linarith [abs_nonneg t])⟩))
  rw [hd] at h1; rw [hv,sub_self,sub_zero,sub_neg_eq_add] at h2; rw [ha] at h3
  exact ⟨by linarith,by linarith,by linarith⟩


/-- At a genuine jump the wide arcs themselves have unit-triangle neighborhoods, up to a
quadratic end cutoff. This proof is independent of bounds on derivatives of the mask. -/
theorem isolated_wings {β : ℝ} (hβ : sixty β) {E : Set ℂ} {P M : Set ℝ}
    (adm : Admits E β P M) {L₀ : ℝ} (h₀ : 0 < L₀)
    (hP : Ioo (-L₀) 0 ⊆ P) (hM : Ioo 0 L₀ ⊆ M) :
    ∃ K > (0:ℝ), ∃ L > (0:ℝ), ∀ s ∈ Ioo 0 L,
      ArcsNear (TriLocus E) (-L) (-(K*s^2)) (arc β s) := by
  let C := arcChart hβ
  obtain ⟨K,hK,δ,hδ,H⟩ := isolated_estimates hβ C
  obtain ⟨δ',hδ',H'⟩ := eventually_cube C.eqn
  let L := min (min δ δ') (min (L₀/4) (1/(8*K)))
  have kpos : 0 < K := by linarith
  have hl : 0 < L := lt_min (lt_min hδ hδ') (lt_min (by linarith) (by positivity))
  have h1 : L ≤ δ := (min_le_left ..).trans (min_le_left ..)
  have h2 : L ≤ δ' := (min_le_left ..).trans (min_le_right ..)
  have h3 : L ≤ L₀/4 := (min_le_right ..).trans (min_le_left ..)
  have h4 : L ≤ 1/(8*K) := (min_le_right ..).trans (min_le_right ..)
  refine ⟨8*K,by positivity,L,hl,?_⟩
  intro s hs u v hu huv hv ε hε
  refine ⟨arc β s, ?_,?_⟩
  · have hh : Continuous cis := (smooth_cis (n:=1)).continuous
    exact ((hh.comp (continuous_const.add continuous_id)).add continuous_const).continuousOn
  intro t ht
  refine ⟨?_,by simpa only [dist_self] using hε⟩
  have htlo : -L < t := hu.trans_le ht.1
  have hthi : t < -(8*K*s^2) := ht.2.trans_lt hv
  have hs0 := hs.1
  have hs1 := hs.2
  have ht0 : t < 0 := hthi.trans_le (neg_nonpos.mpr (by positivity))
  have hts : |t| < L := by rw [abs_of_neg ht0]; linarith
  have hss : |s| < L := by simpa only [abs_of_pos hs0] using hs1
  have he := H' t s (-s) (hts.trans_le h2) (hss.trans_le h2) (by simpa only [abs_neg] using hss.trans_le h2)
  obtain ⟨hd,hv,ha⟩ := H t s (hts.trans_le h1) hs0 (hs1.trans_le h1)
  have hsmall := (lt_div_iff₀ (show 0<8*K by positivity)).mp (hs1.trans_le h4)
  have hb : 2*K*s*(-t) ≤ (-t)/4 := by nlinarith [mul_nonneg (show 0≤-t by linarith) (le_of_lt (sub_pos.mpr hsmall))]
  have hab : |C.A (t,s,-s)-t| < -t := by rw [abs_of_neg ht0] at ha; nlinarith
  obtain ⟨hα,hα'⟩ := abs_lt.mp hab
  obtain ⟨hD,hD'⟩ := abs_le.mp hd
  obtain ⟨hV,hV'⟩ := abs_le.mp hv
  exact triangle_of_eqs hβ C adm he (hP ⟨by linarith,ht0⟩) (hM ⟨hs0,by linarith⟩)
    (hM ⟨by linarith,by linarith⟩) (hP ⟨by linarith,by linarith⟩)
    (hP ⟨by linarith,by linarith⟩) (hP ⟨by linarith,by linarith⟩)

end HNRibbon
