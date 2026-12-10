import Submission.Sel.DilationGerm
import Submission.Sel.DilationGap

/-! The equal-shift-sign dynamical contradiction on the real line. There is
no analytic conjugacy or tangent-set hypothesis. The expansion only has to be
strictly differentiable at zero; the reversing test need only be differentiable
there in the ordinary sense. -/
namespace HNSel.Dilation
open Set Filter Metric
open scoped Topology
noncomputable section

/-- Any expanding patch with a strict derivative and arbitrarily small
positive `A` points has a whole right neighborhood in the closure of `A`. -/
theorem Patch.dense_right {A : Set ℝ} {G : ℝ → ℝ} {R l K c d : ℝ}
    (P : Patch A G R l K c) (acc : RightAcc A) (hg : HasStrictDerivAt G d 0) (hd : 1 < d) :
    ∃ ε > 0, Ioo 0 ε ⊆ closure A := by
  let E := 1+shift l*c/K
  have hshift : 0 < shift l := div_pos (sub_pos.mpr P.expand) (zero_lt_one.trans P.expand)
  have hE : 1 < E := lt_add_of_pos_right _ (div_pos (mul_pos hshift P.cone_pos) P.Kpos)
  have hE₀ := zero_lt_one.trans hE; have hd₀ := zero_lt_one.trans hd
  obtain ⟨H,hdH,hHE⟩ := exists_between (show d < E*d by nlinarith only [mul_pos (sub_pos.mpr hE) hd₀])
  obtain ⟨p,hp,hpd⟩ := exists_between ((div_lt_iff₀ hE₀).mpr (by simpa only [mul_comm d E] using hHE) : H/E < d)
  have hH := hd₀.trans hdH; have hp₀ := (div_pos hH hE₀).trans hp
  have hgain : 1 < E*p/H := (one_lt_div hH).mpr (by simpa only [mul_comm E p] using (div_lt_iff₀ hE₀).mp hp)
  obtain ⟨T,hT,_,hfine⟩ := secants_of_strict hg hpd hdH
  refine ⟨min R T,lt_min P.radius hT,?_⟩
  rintro x ⟨hx,hx'⟩
  by_contra hn
  have hW' : ∀ᶠ z in 𝓝 x, z ∉ closure A := isClosed_closure.isOpen_compl.mem_nhds hn
  have hW : ∀ᶠ z in 𝓝 x, z ∉ A := hW'.mono fun _ hz => notMem_of_notMem_closure hz
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff.mp hW
  let w := min x r / 2
  have hw : 0 < w := half_pos (lt_min hx hr)
  have hwx : w < x := (half_lt_self (lt_min hx hr)).trans_le (min_le_left ..)
  have hwr : w < r := (half_lt_self (lt_min hx hr)).trans_le (min_le_right ..)
  have hxR := (lt_min_iff.mp hx').1.le
  have hxT := (lt_min_iff.mp hx').2.le
  apply P.no_hole acc hxR hp₀ hH (fun _ _ h₁ h₂ h₃ => hfine h₁ h₂ (h₃.trans hxT)) hgain
  refine ⟨sub_pos.mpr hwx,sub_lt_self x hw,le_rfl,?_⟩
  rintro z ⟨hz₁,hz₂⟩
  apply hr'; rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hz₂)]; linarith

/-- Stronger density conclusion, without openness of either phase. -/
theorem dense_right_of_localRule {A B : Set ℝ} {J G : ℝ → ℝ} {δ j d : ℝ}
    (hδ : 0 < δ) (hm : 0 ∈ frontier A) (acc : RightAcc A) (hleft : Ioo (-δ) 0 ⊆ B)
    (hj₀ : J 0 = 0) (hg₀ : G 0 = 0) (hj : HasDerivAt J j 0) (hj' : j < 0)
    (hg : HasStrictDerivAt G d 0) (hd : 1 < d) (rule : LocalRule A B J G δ) :
    ∃ ε > 0, Ioo 0 ε ⊆ closure A := by
  obtain ⟨R,l,K,c,P⟩ := patch_of_rule hδ hm hleft hj₀ hg₀ hj hj' hg hd rule
  exact P.dense_right acc hg hd

/-- **Equal shifted signs**: there are no actual `B` points in some interval
immediately right of zero. Only `B` needs to be open, and `A,B` need not cover
the complement of their frontiers. -/
theorem no_B_right {A B : Set ℝ} {J G : ℝ → ℝ} {δ j d : ℝ}
    (hδ : 0 < δ) (hB : IsOpen B) (hab : Disjoint A B) (hm : 0 ∈ frontier A)
    (acc : RightAcc A) (hleft : Ioo (-δ) 0 ⊆ B) (hj₀ : J 0 = 0) (hg₀ : G 0 = 0)
    (hj : HasDerivAt J j 0) (hj' : j < 0) (hg : HasStrictDerivAt G d 0) (hd : 1 < d)
    (rule : LocalRule A B J G δ) : ∃ ε > 0, Disjoint (Ioo 0 ε) B := by
  obtain ⟨ε,hε,H⟩ := dense_right_of_localRule hδ hm acc hleft hj₀ hg₀ hj hj' hg hd rule
  exact ⟨ε,hε,(hab.closure_left hB).mono_left H⟩

/-- The closure boundary really is a mixed center at zero under the one-sided
hypotheses; it need not be supplied separately. -/
lemma frontier_support_at_gap {A : Set ℝ} {δ : ℝ} (hδ : 0 < δ) (acc : RightAcc A)
    (hleft : Ioo (-δ) 0 ⊆ (closure A)ᶜ) : 0 ∈ frontier (closure A) := by
  rw [frontier_eq_closure_inter_closure,closure_closure]
  constructor
  · apply Metric.mem_closure_iff.mpr
    intro r hr
    obtain ⟨x,hx,hx₀,hxr⟩ := acc r hr
    exact ⟨x,hx,by simpa [Real.dist_eq,abs_of_pos hx₀] using hxr⟩
  · apply closure_mono hleft
    rw [closure_Ioo (neg_neg_of_pos hδ).ne]
    exact right_mem_Icc.mpr (neg_neg_of_pos hδ).le

/-- Rules on an externally specified common boundary `F` suffice. In fact
only the local inclusion `frontier (closure A) ⊆ F` is needed, not equality.
`A` need not be regular open: the rule is tested on *actual* `A` points and
is extended to the closure only inside the smaller cone. -/
theorem no_B_right_of_supportRule {A B F : Set ℝ} {J G : ℝ → ℝ} {δ j d : ℝ}
    (hδ : 0 < δ) (hB : IsOpen B) (hab : Disjoint A B) (acc : RightAcc A)
    (hleft : Ioo (-δ) 0 ⊆ B) (centers : ∀ y : ℝ, |y| < δ → y ∈ frontier (closure A) → y ∈ F)
    (hj₀ : J 0 = 0) (hg₀ : G 0 = 0) (hj : HasDerivAt J j 0) (hj' : j < 0)
    (hg : HasStrictDerivAt G d 0) (hd : 1 < d) (rule : LocalRuleAt A B F J G δ) :
    ∃ ε > 0, Disjoint (Ioo 0 ε) B := by
  have hdis := hab.closure_left hB
  have hm := frontier_support_at_gap hδ acc (hleft.trans hdis.symm.subset_compl_right)
  have rule' : LocalRuleAt A B (frontier (closure A)) J G δ :=
    fun y u hy hu hyF => rule y u hy hu (centers y hy hyF)
  obtain ⟨r,hr,c,hc,hc',mv⟩ := cone_of_rule hδ hleft hj₀ hj hj' rule'
  obtain ⟨T,hT,ct,_⟩ := secants_of_strict hg hd (lt_add_one d)
  obtain ⟨R,l,K,P⟩ := patch_of_cone hm (half_pos (lt_min hr hT)) (half_pos hc) (by linarith : c/2 ≤ 1)
    (mv.on_closure hr hT hc hc' ct) hg₀ hg hd
  have hacc : RightAcc (closure A) := by
    intro t ht; obtain ⟨x,hx,h₁,h₂⟩ := acc t ht; exact ⟨x,subset_closure hx,h₁,h₂⟩
  obtain ⟨ε,hε,hI⟩ := P.dense_right hacc hg hd
  rw [closure_closure] at hI
  exact ⟨ε,hε,hdis.mono_left hI⟩

/-- Analytic formulation of the requested contradiction. Both accumulation
hypotheses concern actual points on the right; no tangent, positive density,
or lower bound on gap sizes is assumed. -/
theorem equal_shift_contradiction {A B F : Set ℝ} {J G : ℝ → ℝ} {δ j d : ℝ}
    (hδ : 0 < δ) (hB : IsOpen B) (hab : Disjoint A B) (accA : RightAcc A) (accB : RightAcc B)
    (hleft : Ioo (-δ) 0 ⊆ B) (centers : ∀ y : ℝ, |y| < δ → y ∈ frontier (closure A) → y ∈ F)
    (hj₀ : J 0 = 0) (hg₀ : G 0 = 0) (hj : HasDerivAt J j 0) (hj' : j < 0)
    (analytic : AnalyticAt ℝ G 0) (hg : HasDerivAt G d 0) (hd : 1 < d)
    (rule : LocalRuleAt A B F J G δ) : False := by
  have hstrict := (analytic.contDiffAt (n := 1)).hasStrictDerivAt' hg one_ne_zero
  obtain ⟨ε,hε,hdis⟩ := no_B_right_of_supportRule hδ hB hab accA hleft centers hj₀ hg₀ hj hj' hstrict hd rule
  obtain ⟨x,hx,hx₀,hxε⟩ := accB ε hε
  exact disjoint_left.mp hdis ⟨hx₀,hxε⟩ hx

end
end HNSel.Dilation
