import Mathlib

open Set Filter Complex Topology

namespace HN
namespace Safe19

/-- Choose continuously a specified common unit neighbor of two transversely meeting unit circles. -/
theorem twoStep {x y z : ℂ} (hx : ‖y-x‖ = 1) (hz : ‖y-z‖ = 1)
    (hne : z ≠ x) (hlt : ‖z-x‖ < 2) {V : Set ℂ} (hV : V ∈ 𝓝 y) :
    ∀ᶠ w : ℂ × ℂ in 𝓝 (x,z), ∃ a ∈ V, ‖a-w.1‖ = 1 ∧ ‖a-w.2‖ = 1 := by
  let k := (y-x)/(z-x)
  have h0 := sub_ne_zero.mpr hne
  have hpos : 0 < normSq (z-x) := normSq_pos.mpr h0
  have hkm : k*(z-x) = y-x := div_mul_cancel₀ _ h0
  have hkm' : (k-1)*(z-x) = y-z := by rw [sub_mul,hkm]; ring
  have hS : normSq k * normSq (z-x) = 1 := by rw [← normSq_mul, hkm, normSq_eq_norm_sq, hx]; norm_num
  have hS' : normSq (k-1) * normSq (z-x) = 1 := by rw [← normSq_mul, hkm', normSq_eq_norm_sq, hz]; norm_num
  have hRe : k.re = (1/2:ℝ) := by
    have he := mul_right_cancel₀ hpos.ne' (hS.trans hS'.symm)
    simp [normSq_apply] at he
    nlinarith
  have hIm : k.im ^ 2 = 1 / normSq (z-x) - 1/4 := by
    field_simp
    simp [normSq_apply,hRe] at hS ⊢
    nlinarith
  let sg : ℝ := if 0 ≤ k.im then 1 else -1
  have hsg2 : sg^2=1 := by dsimp [sg]; split <;> norm_num
  have hsg : sg * Real.sqrt (1 / normSq (z-x) - 1/4) = k.im := by
    rw [←hIm, Real.sqrt_sq_eq_abs]; dsimp [sg]; split_ifs with h
    · simp [abs_of_nonneg h]
    · simp [abs_of_neg (lt_of_not_ge h)]
  let wK : ℂ × ℂ → ℂ := fun w => ⟨1/2, sg * Real.sqrt (1 / normSq (w.2-w.1)-1/4)⟩
  have hwK : wK (x,z)=k := Complex.ext hRe.symm hsg
  let wA : ℂ × ℂ → ℂ := fun w => w.1 + wK w*(w.2-w.1)
  have hwA : wA (x,z)=y := by dsimp only [wA]; rw [hwK,hkm]; ring
  have hc0 : ContinuousAt (fun w : ℂ × ℂ => normSq (w.2-w.1)) (x,z) := continuous_normSq.continuousAt.comp (continuousAt_snd.sub continuousAt_fst)
  have hcontK : ContinuousAt wK (x,z) := by
    apply Complex.equivRealProdCLM.symm.continuousAt.comp (f := fun w : ℂ × ℂ => (1/2, sg * Real.sqrt (1 / normSq (w.2-w.1)-1/4)))
    exact continuousAt_const.prodMk (continuousAt_const.mul <| Real.continuous_sqrt.continuousAt.comp <|
       (continuousAt_const.div hc0 hpos.ne').sub continuousAt_const)
  have hcontA : ContinuousAt wA (x,z) := continuousAt_fst.add (hcontK.mul (continuousAt_snd.sub continuousAt_fst))
  have h1 : ∀ᶠ w in 𝓝 (x,z), wA w ∈ V := hcontA.tendsto (hwA ▸ hV)
  have hcontS : Continuous fun w : ℂ × ℂ => normSq (w.2-w.1) := continuous_normSq.comp (continuous_snd.sub continuous_fst)
  have hltS : normSq (z-x)<4 := by rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg (z-x)]
  filter_upwards [h1, hcontS.continuousAt.eventually_lt continuousAt_const hltS,
     continuousAt_const.eventually_lt hcontS.continuousAt hpos] with w hw hlt' hpos'
  change normSq (w.2-w.1)<4 at hlt'
  change 0<normSq (w.2-w.1) at hpos'
  have hrad : 0 ≤ 1 / normSq (w.2-w.1) - 1/4 := by rw [sub_nonneg]; exact (le_div_iff₀ hpos').2 (by linarith)
  have heq : (sg * Real.sqrt (1 / normSq (w.2-w.1)-1/4))^2 = 1 / normSq (w.2-w.1) - 1/4 := by
    rw [mul_pow,hsg2,Real.sq_sqrt hrad,one_mul]
  have hb : normSq (wK w) * normSq (w.2-w.1) = 1 := by
    rw [normSq_apply (wK w)]; change ((1/2)*(1/2)+_ * _) * _=1
    rw [←sq, ←sq ((wK w).im),heq]; field_simp; ring
  have hb' : normSq (wK w - 1) * normSq (w.2-w.1) = 1 := by
    convert hb using 2
    simp only [normSq_apply, sub_re, sub_im, one_re, one_im, wK]; ring
  have hh : ‖wK w*(w.2-w.1)‖ = 1 := by rw [← normSq_mul,normSq_eq_norm_sq] at hb; nlinarith [norm_nonneg (wK w*(w.2-w.1))]
  have hh' : ‖(wK w-1)*(w.2-w.1)‖ = 1 := by rw [← normSq_mul,normSq_eq_norm_sq] at hb'; nlinarith [norm_nonneg ((wK w-1)*(w.2-w.1))]
  exact ⟨wA w, hw, (show wA w-w.1=wK w*(w.2-w.1) by dsimp [wA];ring) ▸ hh, (show wA w-w.2=(wK w-1)*(w.2-w.1) by dsimp [wA];ring) ▸ hh'⟩

/-- Move a unit neighbor away from the two degenerate choices relative to a fixed other neighbor. -/
theorem neighborMove {x y z : ℂ} (hx : ‖x-y‖ = 1) (hz : ‖z-y‖ = 1)
    {V : Set ℂ} (ho : IsOpen V) (hv : z ∈ V) :
    ∃ w ∈ V, ‖w-y‖ = 1 ∧ w ≠ x ∧ ‖w-x‖ < 2 := by
  classical
  let _ : Nontrivial Circle := ⟨⟨-1,1,Circle.neg_ne_self _⟩⟩
  let xu : Circle := ⟨x-y, mem_sphere_zero_iff_norm.mpr hx⟩
  let zu : Circle := ⟨z-y, mem_sphere_zero_iff_norm.mpr hz⟩
  let V' : Set Circle := {u | y + (u:ℂ) ∈ V}
  have hV' : IsOpen V' := ho.preimage (continuous_const.add continuous_subtype_val)
  have hzu : zu ∈ V' := by change y+(z-y)∈V; simpa using hv
  have hd := (dense_compl_singleton xu).inter_of_isOpen_right (dense_compl_singleton (-xu)) isOpen_compl_singleton
  obtain ⟨u,hu,hu',hu''⟩ := dense_iff_inter_open.mp hd V' hV' ⟨zu,hzu⟩
  have hne : (u:ℂ) ≠ x-y := fun h => hu' (Circle.ext h)
  have hant : (u:ℂ) ≠ -(x-y) := fun h => hu'' (Circle.ext h)
  have hlt := parallelogram_law_with_norm ℝ (u:ℂ) (x-y)
  rw [Circle.norm_coe, hx] at hlt
  have hp : 0 < ‖(u:ℂ)+(x-y)‖ := norm_pos_iff.mpr (by intro he; exact hant (eq_neg_of_add_eq_zero_left he))
  refine ⟨y + (u:ℂ),hu,by simpa using Circle.norm_coe u, fun he => hne (by linear_combination he),?_⟩
  rw [show y+(u:ℂ)-x=(u:ℂ)-(x-y) by ring]
  nlinarith [sq_pos_of_pos hp]

/-- The one-step unit neighborhood of an open set is open. -/
def danger (D : Set ℂ) : Set ℂ := {y | ∃ x ∈ D, ‖y-x‖ = 1}

lemma open_danger {D : Set ℂ} (hD : IsOpen D) : IsOpen (danger D) := by
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨x,hx,hxy⟩
  have hc : ContinuousAt (fun w:ℂ => w-(y-x)) y := continuousAt_id.sub continuousAt_const
  have hx' : y-(y-x) ∈ D := by simpa using hx
  filter_upwards [hc.tendsto (hD.mem_nhds hx')] with w hw
  refine ⟨w-(y-x),hw,?_⟩
  simpa using hxy

/-- Binary stable palettes cannot have both of their colors blocked by neighboring stable palettes. -/
theorem safe_at (c : ℂ → Fin 5) (hc : ∀ x y : ℂ, ‖x-y‖=1 → c x ≠ c y)
    (G : Set ℂ) (L : ℂ → Finset (Fin 5))
    (ho : IsOpen G) (loc : ∀ x ∈ G, ∀ᶠ z in 𝓝 x, L z = L x)
    (mem : ∀ x ∈ G, c x ∈ L x) (bd : ∀ x ∈ G, (L x).card ≤ 2)
    (hcl : ∀ x ∈ G, ∀ i ∈ L x, x ∈ closure {z | c z=i}) :
    let A := fun i : Fin 5 => {x | x∈G ∧ i∈L x}
    ∀ y ∈ G, ∃ i, y ∈ A i ∧ y ∉ danger (A i) := by
  classical
  dsimp only
  intro y hy
  let A := fun i : Fin 5 => {x | x∈G ∧ i∈L x}
  have hA : ∀ i, IsOpen (A i) := by
    intro i
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨hg, hi⟩
    filter_upwards [ho.mem_nhds hg, loc x hg] with z hz hl
    exact ⟨hz,hl ▸ hi⟩
  have Lnon : (L y).Nonempty := ⟨c y,mem y hy⟩
  have Leither : ∃ a b, a∈L y ∧ b∈L y ∧ ∀ i ∈ L y, i=a ∨ i=b := by
    have hn := Finset.card_pos.mpr Lnon
    have hb := bd y hy
    rcases (show (L y).card=1 ∨ (L y).card=2 by omega) with hc1|hc2
    · obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hc1
      exact ⟨a,a,by simp [ha],by simp [ha],by simp [ha]⟩
    · obtain ⟨a,b,_,ha⟩ := Finset.card_eq_two.mp hc2
      exact ⟨a,b,by simp [ha],by simp [ha],by simp [ha]⟩
  obtain ⟨a,b,ha,hb,hab⟩ := Leither
  by_contra! h
  obtain ⟨x,hx,hxy⟩ := h a ⟨hy,ha⟩
  obtain ⟨z,hz,hzy⟩ := h b ⟨hy,hb⟩
  change x ∈ A a at hx
  change z ∈ A b at hz
  have hx' : ‖x-y‖=1 := (norm_sub_rev _ _).trans hxy
  have hz' : ‖z-y‖=1 := (norm_sub_rev _ _).trans hzy
  obtain ⟨z', hzA, hyz', hne, hlt⟩ := neighborMove hx' hz' (hA b) hz
  have hV : {u | c u=a ∨ c u=b} ∈ 𝓝 y := by
    filter_upwards [loc y hy, ho.mem_nhds hy] with u hL hu
    exact hab (c u) (hL ▸ mem u hu)
  have he := twoStep hxy ((norm_sub_rev _ _).trans hyz') hne hlt hV
  let W := {w : ℂ × ℂ | c w.1=a ∧ c w.2=b}
  have hw : (x,z')∈closure W := by
    have hw' : W = {t : ℂ | c t=a} ×ˢ {t : ℂ | c t=b} := rfl
    rw [hw',closure_prod_eq]
    exact ⟨hcl _ hx.1 _ hx.2,hcl _ hzA.1 _ hzA.2⟩
  obtain ⟨⟨x',z''⟩,⟨v,hv,hxv,hzv⟩,hcA,hcB⟩ := mem_closure_iff_nhds.mp hw _ he
  rcases hv with hv|hv
  · exact hc v x' hxv (hv.trans hcA.symm)
  · exact hc v z'' hzv (hv.trans hcB.symm)

end Safe19
end HN
