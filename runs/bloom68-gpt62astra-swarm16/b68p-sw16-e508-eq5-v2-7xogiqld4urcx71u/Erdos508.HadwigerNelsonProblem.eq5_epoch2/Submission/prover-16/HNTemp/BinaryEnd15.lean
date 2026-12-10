import FormalConjecturesUtil
import Submission.HNMaskThicken

/-! Finite chamber palette and irrational boundary-transport endgames for the
binary angular mask obstruction. All geometric hypotheses are explicit. -/
namespace HN15
open Set Real
open scoped Topology

private theorem fourth (a b c d : Fin 3)
    (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) (hda : d ≠ a) (hdb : d ≠ b) : c = d := by
  omega

/-- `O,I` are the outer and inner chamber hues at each of the 6 spokes.
`K j` is one color realized at a small central point seeing the three
outer and three inner chambers specified by the two alternatives. -/
structure Chambers where
  O : Fin 6 → Fin 3
  I : Fin 6 → Fin 3
  K : Fin 6 → Fin 3
  OO (j : Fin 6) : O j ≠ O (j+1)
  OI (j : Fin 6) : O j ≠ I (j+1)
  seesO (j k : Fin 6) (h : k = j-1 ∨ k = j ∨ k = j+1) : K j ≠ O k
  seesI (j k : Fin 6) (h : ¬(k = j-1 ∨ k = j ∨ k = j+1)) : K j ≠ I k

lemma Chambers.O_alt (Z : Chambers) (j : Fin 6) : Z.O j = Z.O (j+2) := by
  have a : j = j+1-1 := by omega
  have b : j+2 = j+1+1 := by fin_cases j <;> decide
  exact fourth (Z.K (j+1)) (Z.O (j+1)) _ _ (Z.seesO _ _ (Or.inr (Or.inl rfl)))
    (Z.seesO _ _ (Or.inl a)).symm (Z.OO j) (Z.seesO _ _ (Or.inr (Or.inr b))).symm
    (by rw [b]; exact (Z.OO _).symm)

lemma Chambers.I_eq_O (Z : Chambers) (j : Fin 6) : Z.I j = Z.O j := by
  have a : j+2 = (j+3)-1 := by fin_cases j <;> decide
  have b : (j+5)+1 = j := by fin_cases j <;> decide
  have c : Z.O j = Z.O (j+2) := Z.O_alt j
  have d : Z.O (j+3) = Z.O (j+5) := by simpa [add_assoc] using Z.O_alt (j+3)
  exact fourth (Z.K (j+3)) (Z.O (j+3)) _ _ (Z.seesO _ _ (Or.inr (Or.inl rfl)))
    (Z.seesI _ _ (by fin_cases j <;> decide)).symm
    (by simpa only [b, ← d] using (Z.OI (j+5)).symm)
    (by rw [c]; exact (Z.seesO _ _ (Or.inl a)).symm)
    (by simpa only [b, ← d] using (Z.OO (j+5)).symm)

/-- Each of the three tips sees an inner OR outer chamber on the
corresponding even spoke. They cannot form a trichromatic triangle. -/
theorem Chambers.no_seam (Z : Chambers) (C : Fin 3 → Fin 3)
    (touch : ∀ j : Fin 3, let k : Fin 6 := ⟨2*j.val, by omega⟩
      C j ≠ Z.O k ∨ C j ≠ Z.I k) (h : Function.Injective C) : False := by
  have e : ∀ j : Fin 3, C j ≠ Z.O 0 := by
    intro j
    have ht := touch j
    dsimp only at ht
    rw [Z.I_eq_O, or_self] at ht
    have e2 := Z.O_alt 0
    have e4 := Z.O_alt 2
    fin_cases j <;> first | exact ht | exact fun q ↦ ht (q.trans e2) | exact fun q ↦ ht ((q.trans e2).trans e4)
  obtain ⟨i,hi⟩ := (Finite.injective_iff_surjective.mp h) (Z.O 0)
  exact e i hi

noncomputable def tiltAngle : ℝ := Real.arccos (5/6)
noncomputable def tilt : Circle := Circle.exp tiltAngle

lemma cos_tiltAngle : Real.cos tiltAngle = 5/6 := Real.cos_arccos (by norm_num) (by norm_num)
lemma sin_tiltAngle : Real.sin tiltAngle = √11 / 6 := by
  rw [tiltAngle, Real.sin_arccos]
  have h : 1 - (5/6:ℝ)^2 = 11/6^2 := by norm_num
  rw [h, Real.sqrt_div (by norm_num)]
  norm_num

lemma coe_tilt : (tilt : ℂ) = (5 + Complex.I * (Real.sqrt 11 : ℝ)) / 6 := by
  rw [tilt, Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    cos_tiltAngle, sin_tiltAngle]
  push_cast
  ring

lemma irrational_tiltAngle : Irrational (tiltAngle / (2 * π)) := by
  rintro ⟨q,hq⟩
  have he := (eq_div_iff (by positivity : 2*π ≠ 0)).mp hq
  have hn := niven (θ := tiltAngle) ⟨2*q, by push_cast; linarith⟩
    ⟨5/6, by rw [cos_tiltAngle]; norm_num⟩
  norm_num [cos_tiltAngle] at hn

theorem dense_tilt (x : Circle) : DenseRange (fun n : ℕ ↦ tilt^n * x) := by
  have hp : 2*π ≠ 0 := by positivity
  let : Fact (0 < 2 * π) := ⟨by positivity⟩
  have h₂ : DenseRange (fun n : ℤ ↦ n • ((tiltAngle : ℝ) : AddCircle (2*π))) :=
    AddCircle.denseRange_zsmul_coe_iff.mpr irrational_tiltAngle
  have h₃ := denseRange_zsmul_iff_nsmul.mp h₂
  have hc : DenseRange (@AddCircle.toCircle (2*π)) := by
    have e : @AddCircle.toCircle (2*π) = (AddCircle.homeomorphCircle hp : AddCircle (2*π) → Circle) :=
      funext (fun a ↦ (AddCircle.homeomorphCircle_apply hp a).symm)
    rw [e]; exact (AddCircle.homeomorphCircle hp).surjective.denseRange
  have he : DenseRange (fun n : ℕ ↦ tilt^n) := by
    simpa [Function.comp_def, AddCircle.toCircle_nsmul, AddCircle.toCircle_apply_mk,hp,tilt] using
      (hc.comp h₃ AddCircle.continuous_toCircle)
  exact (Homeomorph.mulRight x).surjective.denseRange.comp he (Homeomorph.mulRight x).continuous

/-- A closed contact set cannot miss a pure arc yet be forward invariant
under the irrational tilt at a dense family of its points. -/
theorem no_invariant_contact {K E : Set Circle} (hK : IsClosed K) (hNE : K.Nonempty)
    (hmiss : K ≠ univ) (hE : K ⊆ closure E) (hstep : ∀ t ∈ E, tilt*t ∈ K) : False := by
  have hmap : K ⊆ (fun t ↦ tilt*t) ⁻¹' K :=
    hE.trans <| (hK.preimage (continuous_const.mul continuous_id)).closure_subset_iff.mpr hstep
  obtain ⟨x,hx⟩ := hNE
  have hh (n : ℕ) : tilt^n*x ∈ K := by
    induction n with
    | zero => simpa
    | succ n ih => simpa only [pow_succ', mul_assoc, Set.mem_preimage] using hmap ih
  apply hmiss
  refine eq_univ_of_forall (fun y ↦ ?_)
  exact hK.closure_subset_iff.mpr (range_subset_iff.mpr hh) ((dense_tilt x) y)

/-- On the angular line the right endpoints of the pure gaps are dense
in the closed common contact set, regardless of the widths of the gaps. -/
theorem approx_left_gaps {U V : Set ℝ} (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (hd : Dense (U ∪ V)) : (U ∪ V)ᶜ ⊆ closure {b | b ∉ U ∪ V ∧
      ∃ a : ℝ, a < b ∧ (Ioo a b ⊆ U ∨ Ioo a b ⊆ V)} := by
  intro x hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨s, hsI, hsUV⟩ := (hd.inter_open_nonempty (Ioo (x-ε) x) isOpen_Ioo
    (nonempty_Ioo.mpr (by linarith)))
  let T := Ici s ∩ (U ∪ V)ᶜ
  have hclosed : IsClosed T := isClosed_Ici.inter (hU.union hV).isClosed_compl
  have hxT : x ∈ T := ⟨hsI.2.le,hx⟩
  have hbelow : BddBelow T := ⟨s,fun y hy ↦ hy.1⟩
  have hb := hclosed.csInf_mem ⟨x,hxT⟩ hbelow
  have hslt : s < sInf T := lt_of_le_of_ne hb.1 (by rintro h; exact hb.2 (h ▸ hsUV))
  have hbx : sInf T ≤ x := csInf_le hbelow hxT
  have hsub : Ioo s (sInf T) ⊆ U ∪ V := by
    intro a ha
    by_contra haU
    have haT : a ∈ T := ⟨ha.1.le,haU⟩
    exact ha.2.not_ge (csInf_le hbelow haT)
  refine ⟨sInf T, ⟨hb.2,s,hslt,IsPreconnected.subset_or_subset hU hV hUV hsub isPreconnected_Ioo⟩,?_⟩
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hbx)]
  linarith [hsI.1]

/-- An angular gap on the left of a direction; `U` is the regular open
support envelope of one of the two signs (not required to equal a color class). -/
def LeftGap (b : Circle) (U : Set Circle) : Prop :=
  ∃ a t : ℝ, Circle.exp t = b ∧ a < t ∧ Ioo a t ⊆ Circle.exp ⁻¹' U

/-- Topological endgame with just the implication at terminal points of pure
arcs. A single *forward* tilt suffices; no inverse transport is assumed. -/
theorem no_local_gap_transport {U V : Set Circle} (hU : IsOpen U) (hV : IsOpen V)
    (hu : U.Nonempty) (hv : V.Nonempty) (hdis : Disjoint U V) (hd : Dense (U∪V))
    (transport : ∀ b ∉ U ∪ V, (LeftGap b U ∨ LeftGap b V) → tilt*b ∉ U ∪ V) : False := by
  let K := (U ∪ V)ᶜ
  have hK : IsClosed K := (hU.union hV).isClosed_compl
  have hnon : K.Nonempty := by
    by_contra hk
    have hall : (univ : Set Circle) ⊆ U ∪ V := by
      intro x _
      by_contra h
      exact hk ⟨x,h⟩
    rcases IsPreconnected.subset_or_subset hU hV hdis hall isPreconnected_univ with h|h
    · obtain ⟨x,hx⟩ := hv; exact disjoint_left.mp hdis (h trivial) hx
    · obtain ⟨x,hx⟩ := hu; exact disjoint_left.mp hdis hx (h trivial)
  have hmiss : K ≠ univ := by
    obtain ⟨x,hx⟩ := hu
    intro he
    have : x ∈ K := he ▸ mem_univ x
    exact this (.inl hx)
  have hc : Continuous (fun t : ℝ ↦ Circle.exp t) := isLocalHomeomorph_circleExp.continuous
  let E := {b : Circle | b ∉ U ∪ V ∧ (LeftGap b U ∨ LeftGap b V)}
  apply no_invariant_contact (K := K) (E := E) hK hnon hmiss _ (fun x hx ↦ transport x hx.1 hx.2)
  intro x hx
  obtain ⟨t, rfl⟩ := Circle.exp_surjective x
  change t ∈ (Circle.exp ⁻¹' closure E)
  rw [isLocalHomeomorph_circleExp.isOpenMap.preimage_closure_eq_closure_preimage hc]
  have hl := approx_left_gaps (hU.preimage hc) (hV.preimage hc) (hdis.preimage Circle.exp)
    (hd.preimage isLocalHomeomorph_circleExp.isOpenMap) hx
  apply closure_mono _ hl
  rintro b ⟨hb,a,ha,hw|hw⟩
  · exact ⟨hb,Or.inl ⟨a,b,rfl,ha,hw⟩⟩
  · exact ⟨hb,Or.inr ⟨a,b,rfl,ha,hw⟩⟩

#print axioms no_local_gap_transport

#print axioms no_invariant_contact
#print axioms Chambers.no_seam
#print axioms approx_left_gaps
end HN15
