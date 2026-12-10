import Submission.HNSix.MatchChart
import Submission.HNSix.AngData

/-! # The matching circumference coloring

The only trace input is absence of a common open arc of three distinct
supports at this particular center. The remaining angular exclusions are
proved, not assumed. The extra color E denotes the relative interior of
its angular trace, and need not be the only hue there.
-/
namespace HNSix.MatchGeom
open Set Filter Metric Complex
open scoped Topology
noncomputable section

/-- No three distinct closed supports contain a common open circular arc at `x`. -/
def NoTripleArcAt (F : Hue → Set ℂ) (x : ℂ) : Prop :=
  ∀ t i j k, i ≠ j → i ≠ k → j ≠ k → t ∈ arc F x i → t ∈ arc F x j → t ∈ arc F x k → False

/-- `HasMatch` after naming the four central colors `0,1,2,3`, in matching order. -/
structure Named (F : Hue → Set ℂ) (x : ℂ) : Prop where
  center : ∀ i, x ∈ F i ↔ i ≠ 4
  graph : ∀ i j, Weak F x i j ↔
    ((i=0 ∧ j=1) ∨ (i=1 ∧ j=0) ∨ (i=2 ∧ j=3) ∨ (i=3 ∧ j=2))

def pair (F : Hue → Set ℂ) (x : ℂ) (a b : Hue) : Set ℝ := (fun t => x+dir t) ⁻¹' only F {a,b}

variable {F : Hue → Set ℂ} {x : ℂ}
lemma open_pair (hF : IsFiveCover F) (x : ℂ) (a b : Hue) : IsOpen (pair F x a b) :=
  (open_only hF _).preimage (continuous_const.add continuous_dir)
lemma pair_symm (F : Hue → Set ℂ) (x : ℂ) (a b : Hue) : pair F x b a = pair F x a b := by
  simp only [pair,Set.pair_comm b a]
lemma pair_nonempty {a b : Hue} (h : Weak F x a b) : (pair F x a b).Nonempty := by
  obtain ⟨_,_,_,y,hu,h⟩ := h
  obtain ⟨t,ht⟩ := exists_dir (show ‖y-x‖ = 1 by rwa [dist_eq_norm] at hu)
  exact ⟨t, by simpa only [pair,mem_preimage,ht,add_sub_cancel] using! h⟩
lemma pair_arc (hF : IsFiveCover F) {a b : Hue} (ha : x ∈ F a) : pair F x a b ⊆ arc F x b := by
  apply interior_maximal _ (open_pair hF x a b)
  intro t ht
  exact pair_other hF ha ht (by simp [dist_eq_norm])

lemma Named.Pne (H : Named F x) : (pair F x 0 1).Nonempty :=
  pair_nonempty ((H.graph 0 1).mpr (by decide))
lemma Named.Dne (H : Named F x) : (pair F x 2 3).Nonempty :=
  pair_nonempty ((H.graph 2 3).mpr (by decide))

lemma chord (t : ℝ) : ‖dir (t+1)-dir t‖ = 1 ∧ det (dir t) (dir (t+1)-dir t) ≠ 0 := by
  have hc : (dir 1).re = 1/2 := by simp [rate, Real.cos_pi_div_three]
  have hs : 0 < (dir 1).im := by simp [rate,Real.sin_pi_div_three]
  constructor
  · rw [dir_add, ← mul_sub_one, norm_mul, norm_dir, one_mul]
    have h := Complex.sq_norm (dir 1-1)
    have h' := Complex.sq_norm (dir 1)
    simp only [norm_dir,Complex.normSq_apply, Complex.sub_re, Complex.sub_im, one_re, one_im, sub_zero, hc] at h h'
    nlinarith [norm_nonneg (dir 1-1)]
  · have heq : ∀ u v : ℂ, det u (u*v-u) = ‖u‖^2*v.im := by
      intro u v; simp [det,Complex.sq_norm,Complex.normSq_apply]; ring
    rw [dir_add,heq,norm_dir]; simpa using hs.ne'

/-- In particular a single stable hue cannot recur at an adjacent site,
    even if the second membership is only in its closed trace. -/
lemma arc_not_adj (hF : IsFiveCover F) {i : Hue} {t : ℝ} (ht : t ∈ arc F x i) :
    t+1 ∉ trace F x i := by
  have h := transverse hF ht (chord t).1 (chord t).2
  simpa [trace,add_assoc] using h

/-- Simultaneous angular stability for all five closed traces. -/
def stable (F : Hue → Set ℂ) (x : ℂ) : Set ℝ := ⋂ i : Hue, (frontier (trace F x i))ᶜ
lemma open_stable (F : Hue → Set ℂ) (x : ℂ) : IsOpen (stable F x) :=
  isOpen_iInter_of_finite fun _ => isClosed_frontier.isOpen_compl
lemma dense_stable (hF : IsFiveCover F) (x : ℂ) : Dense (stable F x) := by
  apply dense_iInter_of_isOpen (fun _ => isClosed_frontier.isOpen_compl)
  intro i t; rw [closure_compl,interior_frontier (closed_trace hF x i)]; simp
lemma arc_of_stable {t : ℝ} (ht : t ∈ stable F x) {i : Hue} (hi : x+dir t ∈ F i) : t ∈ arc F x i := by
  rw [arc,← self_sdiff_frontier]; exact ⟨hi,mem_iInter.mp ht i⟩

lemma dense_marks (hF : IsFiveCover F) (H : Named F x) (hT : NoTripleArcAt F x) :
    Dense (pair F x 0 1 ∪ pair F x 2 3 ∪ arc F x 4) := by
  apply (dense_stable hF x).mono
  intro t ht
  by_cases he : x+dir t ∈ F 4
  · exact Or.inr (arc_of_stable ht he)
  apply Or.inl
  obtain ⟨i,hi⟩ := hF.2.1 (x+dir t)
  have hi4 : i ≠ 4 := fun e => he (e ▸ hi)
  obtain ⟨j,hj,hji⟩ : ∃ j, x+dir t ∈ F j ∧ j ≠ i := by
    by_contra! h
    exact hF.2.2 i _ (unique_interior hF h) _ ((H.center i).mpr hi4) (by simp [dist_eq_norm])
  have hj4 : j ≠ 4 := fun e => he (e ▸ hj)
  have ho : ∀ k, x+dir t ∈ F k → k=i ∨ k=j := by
    intro k hk
    by_contra! hh
    exact hT t k j i hh.2 hh.1 hji (arc_of_stable ht hk) (arc_of_stable ht hj) (arc_of_stable ht hi)
  have hw : Weak F x i j := ⟨hji.symm,(H.center i).mpr hi4,(H.center j).mpr hj4,
    x+dir t,by simp [dist_eq_norm],ho⟩
  rcases (H.graph i j).mp hw with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inl ho
  · exact Or.inl (pair_symm F x 0 1 ▸ (show t ∈ pair F x 1 0 from ho))
  · exact Or.inr ho
  · exact Or.inr (pair_symm F x 2 3 ▸ (show t ∈ pair F x 3 2 from ho))

/-- A transverse parallelogram has an interior fifth-hue fourth vertex. -/
lemma sum_interior (hF : IsFiveCover F) (H : Named F x) {p d : ℝ}
    (hp : p ∈ pair F x 0 1) (hd : d ∈ pair F x 2 3) (hs : det (dir p) (dir d) ≠ 0) :
    x+dir p+dir d ∈ interior (F 4) := by
  have ht : det (dir d) (dir p) ≠ 0 := by simpa only [det_swap (dir p) (dir d),neg_ne_zero] using hs
  have h0 := transverse hF (pair_arc hF ((H.center 1).mpr (by decide)) ((pair_symm F x 1 0) ▸ hp)) (norm_dir d) hs
  have h1 := transverse hF (pair_arc hF ((H.center 0).mpr (by decide)) hp) (norm_dir d) hs
  have h2 := transverse hF (pair_arc hF ((H.center 3).mpr (by decide)) ((pair_symm F x 3 2) ▸ hd)) (norm_dir p) ht
  have h3 := transverse hF (pair_arc hF ((H.center 2).mpr (by decide)) hd) (norm_dir p) ht
  rw [add_right_comm] at h2 h3
  apply unique_interior hF
  intro i hi; fin_cases i <;> first | rfl | contradiction

/-- All sums of *two closure marks* lie in the fifth support. First use
    density of transverse directions inside each open mark, then close
    separately in the two variables. -/
lemma sum_closures (hF : IsFiveCover F) (H : Named F x) {p d : ℝ}
    (hp : p ∈ closure (pair F x 0 1)) (hd : d ∈ closure (pair F x 2 3)) : x+dir p+dir d ∈ F 4 := by
  let S := fun q : ℝ => (fun s => x+dir q+dir s) ⁻¹' F 4
  have hS : ∀ q, IsClosed (S q) := fun q => (closed_phase hF 4).preimage (continuous_const.add continuous_dir)
  have hm (q) (hq : q ∈ pair F x 0 1) : pair F x 2 3 ⊆ S q := by
    let T := {s : ℝ | det (dir s) (dir q) ≠ 0}
    have hden : Dense T := dense_skew (dir_ne_zero q)
    refine (hden.open_subset_closure_inter (open_pair hF _ _ _)).trans (closure_minimal ?_ (hS q))
    intro s hs
    have he := hs.2
    change x+dir q+dir s ∈ F 4
    exact interior_subset (sum_interior hF H hq hs.1 (fun hz => he ((det_swap (dir q) (dir s)).trans (by simp [hz]))))
  have hC : IsClosed ((fun q => x+dir q+dir d) ⁻¹' F 4) := (closed_phase hF 4).preimage
    ((continuous_const.add continuous_dir).add continuous_const)
  exact closure_minimal (fun q hq => closure_minimal (hm q hq) (hS q) hd) hC hp

/-- One open auxiliary mark suffices to exclude adjacent closure points
    of the other mark. Transport is applied again, on a translated circle. -/
lemma no_adj_of_sums (hF : IsFiveCover F) {A B : Set ℝ} (hB : IsOpen B) (hB' : B.Nonempty)
    {i : Hue} (h : ∀ p ∈ closure A, ∀ d ∈ B, x+dir p+dir d ∈ F i) :
    ∀ p ∈ closure A, p+1 ∉ closure A := by
  intro p hp hp'
  let v := dir (p+1)-dir p
  have hv : ‖v‖ = 1 := (chord p).1
  have hv' : v ≠ 0 := norm_ne_zero_iff.mp (hv ▸ one_ne_zero)
  obtain ⟨d,hd',hd⟩ := (dense_skew hv').exists_mem_open hB hB'
  have ha : d ∈ arc F (x+dir p) i := interior_maximal (h p hp) hB hd
  have ht := transverse hF ha hv hd'
  have hy := h (p+1) hp' d hd
  apply ht
  convert! hy using 1; dsimp [v]; ring

/-- The genuine angular coloring, before imposing projective separation. -/
def coloring (hF : IsFiveCover F) (H : Named F x) (hT : NoTripleArcAt F x) : Angular.Coloring where
  P := pair F x 0 1
  D := pair F x 2 3
  E := arc F x 4
  openP := open_pair hF _ _ _
  openD := open_pair hF _ _ _
  openE := isOpen_interior
  denseMarks := dense_marks hF H hT
  perP t := by simp only [pair,mem_preimage,dir_add_six]
  perD t := by simp only [pair,mem_preimage,dir_add_six]
  perE t := by
    have h : (fun s : ℝ => s+6) ⁻¹' trace F x 4 = trace F x 4 := by ext s; simp [trace,dir_add_six]
    have he := (isOpenMap_add_right (6:ℝ)).preimage_interior_eq_interior_preimage (continuous_add_const _) (trace F x 4)
    rw [h] at he; exact Set.ext_iff.mp he t
  adjP := no_adj_of_sums hF (open_pair hF _ 2 3) H.Dne fun _ hp _ hd => sum_closures hF H hp (subset_closure hd)
  adjD := no_adj_of_sums hF (open_pair hF _ 0 1) H.Pne fun p hp d hd =>
    add_right_comm x (dir d) (dir p) ▸ sum_closures hF H (subset_closure hd) hp
  anti p hp hd := (H.center 4).mp (by simpa only [dir_add_three,add_neg_cancel_right] using sum_closures hF H hp hd) rfl
  adjE _ ht he := arc_not_adj hF ht (interior_subset he)

end
end HNSix.MatchGeom
