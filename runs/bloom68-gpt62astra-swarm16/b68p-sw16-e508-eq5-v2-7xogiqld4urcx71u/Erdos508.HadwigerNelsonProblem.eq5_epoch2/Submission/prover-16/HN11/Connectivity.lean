import Submission.HN11.Cone
import Submission.HN11.Grid

/-! Connectivity of the projectively inseparable pairs of hues in a disk profile. -/

namespace HN11
open Set Metric MeasureTheory Filter
open scoped Topology ENNReal

private def area (v z : ℂ) : ℝ := v.re * z.im - v.im * z.re

private noncomputable def axisChart (v w : ℂ) (hd : area v w ≠ 0) : ℂ ≃ₜ ℝ × ℝ where
  toFun z := (area v z, area w z)
  invFun p := ⟨(w.re * p.1 - v.re * p.2) / area v w, (w.im * p.1 - v.im * p.2) / area v w⟩
  left_inv z := by
    apply Complex.ext <;> apply (div_eq_iff hd).2 <;> unfold area <;> ring
  right_inv z := by
    apply Prod.ext <;> change _ * (_ / area v w) - _ * (_ / area v w) = _
    all_goals rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]; apply (div_eq_iff hd).2; unfold area; ring
  continuous_toFun := by unfold area; fun_prop
  continuous_invFun := by
    apply Complex.equivRealProdCLM.symm.continuous.comp (f := fun p : ℝ × ℝ =>
      ((w.re * p.1 - v.re * p.2) / area v w, (w.im * p.1 - v.im * p.2) / area v w))
    fun_prop

private theorem dense_missing_projection {S T : Set ℂ} {f : ℂ → ℝ} (hc : Continuous f)
    (h : ∀ a ∈ S, ∀ b ∈ closure T, f a ≠ f b) : Dense (f '' (closure S ∩ closure T))ᶜ := by
  intro p
  by_cases hp : p ∈ f '' (closure S ∩ closure T)
  · obtain ⟨b,hb,rfl⟩ := hp
    refine closure_mono (s := f '' S) ?_ (image_closure_subset_closure_image hc (mem_image_of_mem f hb.1))
    rintro _ ⟨a,ha,rfl⟩ ⟨b,hb,he⟩
    exact h a ha b hb.2 he.symm
  · exact subset_closure hp

private theorem axisLine {v a b : ℂ} (hv : v ≠ 0) (h : area v a = area v b) :
    ∃ t : ℝ, a + t • v = b := by
  unfold area at h
  by_cases hvr : v.re = 0
  · have hvi : v.im ≠ 0 := fun hi => hv (Complex.ext (by simpa using hvr) (by simpa using hi))
    refine ⟨(b.im-a.im) / v.im, ?_⟩
    apply Complex.ext
    · simpa only [Complex.add_re, Complex.smul_re, smul_eq_mul, hvr, mul_zero, add_zero] using (show a.re = b.re by simpa [hvr,hvi] using h)
    · simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]; field_simp; ring
  · refine ⟨(b.re-a.re) / v.re, ?_⟩
    apply Complex.ext
    · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]; field_simp; ring
    · simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]; field_simp; linarith

/-- A bad pair cannot separate any open connected domain by contact of the two
closed supports. In addition every color-density point is outside the opposite support. -/
theorem badCone_nonseparator {A B : Set ℂ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (h : BadCone A B) :
    Disjoint (core A) (closure (core B)) ∧
    ∀ U : Set ℂ, IsOpen U → IsPreconnected U → IsPreconnected (U \ (closure (core A) ∩ closure (core B))) := by
  obtain ⟨v,w,hd,hvw⟩ := badCone_lines hA hB h
  refine ⟨Set.disjoint_left.mpr (fun {_} ha hb => ?_), ?_⟩
  · exact (hvw _ ha 0).1 (by simpa using hb)
  · intro U hU hc
    let e := axisChart v w hd
    apply preconnected_sdiff_grid e _ _ hU hc
    · rw [image_image]; apply dense_missing_projection (f := fun z => area v z)
      · unfold area; fun_prop
      intro a ha b hb he
      have hnv : v ≠ 0 := fun hv => by subst v; simp at hd
      obtain ⟨t,rfl⟩ := axisLine hnv he
      exact (hvw a ha t).1 hb
    · rw [image_image]; apply dense_missing_projection (f := fun z => area w z)
      · unfold area; fun_prop
      intro a ha b hb he
      have hnw : w ≠ 0 := fun hw => by subst w; simp at hd
      obtain ⟨t,rfl⟩ := axisLine hnw he
      exact (hvw a ha t).2 hb

private def Removable (K : Set ℂ) : Prop := IsClosed K ∧
  ∀ U : Set ℂ, IsOpen U → IsPreconnected U → IsPreconnected (U \ K)

private theorem removable_empty : Removable ∅ := ⟨isClosed_empty, by simp⟩

private theorem removable_union {K L : Set ℂ} (hK : Removable K) (hL : Removable L) :
    Removable (K ∪ L) := by
  refine ⟨hK.1.union hL.1, fun U ho hc => ?_⟩
  rw [← sdiff_sdiff]
  exact hL.2 _ (ho.sdiff hK.1) (hK.2 U ho hc)

private theorem removable_finite {ι : Type*} (t : Finset ι) (f : ι → Set ℂ)
    (h : ∀ i ∈ t, Removable (f i)) : Removable (⋃ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using removable_empty
  | @insert i s hi ih =>
    rw [Finset.set_biUnion_insert]
    exact removable_union (h i (Finset.mem_insert_self ..))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- The graph on active colors of a measurable disk profile is connected if
for each missing edge one can exhibit a positive-area cone of avoided differences. -/
theorem preconnected_of_badCones {ι : Type*} [Fintype ι] (G : SimpleGraph ι)
    (A : ι → Set ℂ) (hA : ∀ i, MeasurableSet (A i))
    {U : Set ℂ} (hu : IsOpen U) (huc : IsPreconnected U)
    (hcover : U ⊆ ⋃ i, closure (core (A i))) (hactive : ∀ i, (U ∩ core (A i)).Nonempty)
    (hmiss : ∀ i j : ι, i ≠ j → ¬G.Adj i j → BadCone (A i) (A j)) : G.Preconnected := by
  classical
  intro p q
  by_contra hn
  let left := Finset.univ.filter (G.Reachable p)
  let right := Finset.univ.filter (fun j => ¬G.Reachable p j)
  let F (i : ι) := closure (core (A i))
  have hF (i : ι) : IsClosed (F i) := isClosed_closure
  let L := ⋃ i ∈ left, F i
  let R := ⋃ i ∈ right, F i
  have hl (i : ι) : i ∈ left ↔ G.Reachable p i := by simp [left]
  have hr (i : ι) : i ∈ right ↔ ¬G.Reachable p i := by simp [right]
  have bad {i j} (hi : i ∈ left) (hj : j ∈ right) : BadCone (A i) (A j) ∧ BadCone (A j) (A i) := by
    have hnij : i ≠ j := fun e => (hr j).1 hj (e ▸ (hl i).1 hi)
    have hnedge : ¬G.Adj i j := fun hadj => (hr j).1 hj (((hl i).1 hi).trans hadj.reachable)
    exact ⟨hmiss _ _ hnij hnedge, hmiss _ _ hnij.symm fun he => hnedge he.symm⟩
  have remove : Removable (L ∩ R) := by
    have heq : L ∩ R = ⋃ i ∈ left, ⋃ j ∈ right, F i ∩ F j := by
      ext x; simp [L,R]; grind
    rw [heq]
    exact removable_finite _ _ fun i hi => removable_finite _ _ fun j hj =>
      ⟨(hF _).inter (hF _), (badCone_nonseparator (hA i) (hA j) (bad hi hj).1).2⟩
  let V := U \ (L ∩ R)
  have hcV : IsPreconnected V := remove.2 U hu huc
  have hp : p ∈ left := (hl p).2 .rfl
  have hq : q ∈ right := (hr q).2 hn
  have hLV : (V ∩ L).Nonempty := by
    obtain ⟨x,hxU,hx⟩ := hactive p
    have hxL : x ∈ L := mem_iUnion₂_of_mem hp (subset_closure hx)
    refine ⟨x,⟨hxU,fun h => ?_⟩,hxL⟩
    obtain ⟨j,hj,hxj⟩ := mem_iUnion₂.mp h.2
    exact Set.disjoint_left.mp (badCone_nonseparator (hA _) (hA _) (bad hp hj).1).1 hx hxj
  have hRV : (V ∩ R).Nonempty := by
    obtain ⟨x,hxU,hx⟩ := hactive q
    have hxR : x ∈ R := mem_iUnion₂_of_mem hq (subset_closure hx)
    refine ⟨x,⟨hxU,fun h => ?_⟩,hxR⟩
    obtain ⟨j,hj,hxj⟩ := mem_iUnion₂.mp h.1
    exact Set.disjoint_left.mp (badCone_nonseparator (hA _) (hA _) (bad hj hq).2).1 hx hxj
  have cov : V ⊆ L ∪ R := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover hx.1)
    by_cases h : G.Reachable p i
    · exact Or.inl (mem_iUnion₂_of_mem ((hl i).2 h) hi)
    · exact Or.inr (mem_iUnion₂_of_mem ((hr i).2 h) hi)
  obtain ⟨x,hx1,hx2⟩ := isPreconnected_closed_iff.1 hcV L R (left.finite_toSet.isClosed_biUnion fun _ _ => hF _)
    (right.finite_toSet.isClosed_biUnion fun _ _ => hF _) cov hLV hRV
  exact hx1.2 hx2

end HN11
