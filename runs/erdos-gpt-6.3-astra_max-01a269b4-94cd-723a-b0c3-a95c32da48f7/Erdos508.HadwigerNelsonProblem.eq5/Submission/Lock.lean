import Submission.Qdefs

/-! Two adjacent splits force the common color's presence on the rim to be locally constant. -/

open Set Filter Topology
noncomputable section
namespace HN

/-- At a transverse intersection, the circle about `y` meets either prescribed
side of the circle about `x` arbitrarily close to `z`. -/
private lemma lock_hit {x y z : ℂ} (b : Bool) (hzy : dist z y = 1)
    (hzx : dist z x = 1) (hxy : dist x y ∈ Ioo 0 2) :
    ∃ᶠ w in 𝓝 z, dist w y = 1 ∧ Side b w x := by
  obtain ⟨s,rfl⟩ := exists_rim hzy
  rw [dist_comm] at hzx
  intro h
  have hv : ∀ᶠ v in 𝓝 s, ¬ Side b (rim y v) x := by
    filter_upwards [(continuous_rim y).continuousAt.eventually h] with v h' hs
    exact h' ⟨dist_rim _ _,hs⟩
  apply rim_deriv_ne hzx hxy.1 hxy.2
  cases b
  · have hm : IsLocalMax (fun v => dist x (rim y v) ^ 2) s := by
      filter_upwards [hv] with v h
      rw [hzx, dist_comm x]
      exact pow_le_pow_left₀ dist_nonneg (le_of_not_gt h) _
    exact hm.hasDerivAt_eq_zero (rim_deriv y x s)
  · have hm : IsLocalMin (fun v => dist x (rim y v) ^ 2) s := by
      filter_upwards [hv] with v h
      rw [hzx, dist_comm x]
      exact pow_le_pow_left₀ zero_le_one (le_of_not_gt h) _
    exact hm.hasDerivAt_eq_zero (rim_deriv y x s)

/-- If the first vertex had both colors, a unit step to the `{e,a}` side at
its neighbor would force both there, forbidding a step back to the `{e,a}`
side at the first vertex. -/
private lemma lock_excl {S : Cover} (P : Paint S) {x : ℂ} {t s : ℝ} {e a c : C}
    (hd : dist (rim x s) (rim x t) = 1)
    (h : Split S x t e a c) (k : Split S x s e a c)
    (he : e ∈ pal S (rim x t)) : a ∉ pal S (rim x t) := by
  intro ha
  obtain ⟨b,h⟩ := h
  obtain ⟨d,k⟩ := k
  have near : ∀ᶠ q in 𝓝 (rim x s), dist x q ∈ Ioo 0 2 := by
    apply (show ContinuousAt (fun q => dist x q) (rim x s) by fun_prop).eventually
    exact isOpen_Ioo.eventually_mem (by norm_num)
  obtain ⟨q,⟨hqt,hqd⟩,hq,hxq⟩ :=
    ((lock_hit d hd (dist_rim x s) (by norm_num)).and_eventually (k.and near)).exists
  have hpair := hq.1 hqd
  rw [dist_comm] at hqt
  obtain ⟨p,⟨hpq,hpb⟩,hp⟩ :=
    ((lock_hit b hqt (dist_rim x t) hxq).and_eventually h).exists
  have hall : e ∈ pal S q ∧ a ∈ pal S q := by
    have hne := P.adj he hqt
    have hna := P.adj ha hqt
    grind
  exact P.pure_excl hall.1 hall.2 hpair hpq (hp.1 hpb)

/-- At adjacent splits, the common color is either present on a neighborhood
of `t` along the rim or absent on such a neighborhood. -/
theorem split_lock {S : Cover} (P : Paint S) {x : ℂ} {t s : ℝ} {e a c : C}
    (hea : e ≠ a) (hec : e ≠ c) (hac : a ≠ c) (hadj : s = t+1 ∨ t = s+1)
    (h : Split S x t e a c) (k : Split S x s e a c) :
    ∀ᶠ u in 𝓝 t, (e ∈ pal S (rim x u) ↔ e ∈ pal S (rim x t)) := by
  by_cases he : e ∈ pal S (rim x t)
  · have hd : dist (rim x s) (rim x t) = 1 := by
      rcases hadj with rfl|rfl
      · exact dist_rim_next _ _
      · rw [dist_comm, dist_rim_next]
    have ha := lock_excl P hd h k he
    obtain ⟨b,hb⟩ := h
    have hf : ∀ᶠ z in 𝓝 (rim x t), Side b z x → e ∈ pal S z := by
      filter_upwards [hb,P.shrink _] with z hz hs hside
      obtain ⟨i,hi⟩ := P.covers z
      have hor : i = e ∨ i = a := hz.1 hside hi
      rcases hor with rfl|rfl
      · exact hi
      · exact (ha (hs hi)).elim
    filter_upwards [(continuous_rim x).continuousAt.eventually
      (eventually_eventually_nhds.mpr hf)] with u hu
    obtain ⟨z,hz,hf',hs⟩ :=
      ((freq_side b (dist_rim x u)).and_eventually (hu.and (P.shrink _))).exists
    exact iff_of_true (hs (hf' hz)) he
  · filter_upwards [(continuous_rim x).continuousAt.eventually (P.shrink (rim x t))] with u hu
    exact iff_of_false (fun h => he (hu h)) he

end HN
