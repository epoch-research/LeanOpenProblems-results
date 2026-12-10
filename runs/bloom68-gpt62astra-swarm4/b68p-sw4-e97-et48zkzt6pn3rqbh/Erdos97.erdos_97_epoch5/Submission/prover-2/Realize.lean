import Submission.Geometry

/-! # From strict radial margins to the finite unit-distance configuration -/

open scoped RealInnerProductSpace Topology EuclideanGeometry
open EuclideanGeometry Filter

namespace E97
noncomputable section

/-- The one-variable radial comparison used for pairs of different types on one cap. -/
def Comparison : Prop := ∀ (h k x y : ℝ) (f g : ℝ → ℝ),
  f 0 = 0 → g 0 = 0 → HasDerivAt f x 0 → HasDerivAt g y 0 → h ≠ k →
    |h-k| < 2 * (x-y)^2 →
      ∀ᶠ e in 𝓝[>] (0 : ℝ), radius k e * Real.cos (g e - f e) < radius h e

private theorem within_cap (cmp : Comparison) (h k x y : ℝ) (f g : ℝ → ℝ)
    (f0 : f 0 = 0) (g0 : g 0 = 0) (df : HasDerivAt f x 0) (dg : HasDerivAt g y 0)
    (hgap : h ≠ k → |h-k| < 2*(x-y)^2) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), let a := polar (radius h e) (f e); let b := polar (radius k e) (g e);
      a ≠ b → ⟪a,b⟫ < ⟪a,a⟫ := by
  by_cases he : h = k
  · subst k
    apply Eventually.of_forall
    intro e
    exact exposed_of_equal_norm (by rw [polar_norm_sq, polar_norm_sq])
  filter_upwards [cmp h k x y f g f0 g0 df dg he (hgap he),
    (radius_pos_near h).filter_mono nhdsWithin_le_nhds] with e hc hr
  dsimp only
  intro _
  rw [polar_inner, polar_self, sq]
  exact mul_lt_mul_of_pos_left hc hr

private theorem across_caps (h k : ℝ) (f g : ℝ → ℝ) (f0 : f 0 = 0) (g0 : g 0 = 0)
    (df : ContinuousAt f 0) (dg : ContinuousAt g 0) : ∀ᶠ e in 𝓝[>] (0 : ℝ),
      ⟪polar (radius h e) (f e), -polar (radius k e) (g e)⟫ < 0 := by
  apply Eventually.filter_mono nhdsWithin_le_nhds
  have hc : ContinuousAt (fun e => Real.cos (g e - f e)) 0 := Real.continuous_cos.continuousAt.comp (dg.sub df)
  filter_upwards [radius_pos_near h, radius_pos_near k,
    hc.tendsto.eventually_const_lt (show 0 < Real.cos (g 0 - f 0) by simp [g0,f0])]
    with e hh hk hl
  rw [inner_neg_right, neg_lt_zero, polar_inner]
  exact mul_pos hh (mul_pos hk hl)

variable {A : Palette} (F : Frame A)

private theorem dP (p : F.P) : HasDerivAt (angle A (F.wp p)) (F.D - A.xc (F.c p)) 0 :=
  F.balP p ▸ angle_deriv A (F.wp p)
private theorem dQ (q : F.Q) : HasDerivAt (angle A (F.wq q)) (F.D - A.xt (F.t q)) 0 :=
  F.balQ q ▸ angle_deriv A (F.wq q)

private theorem support_event (cmp : Comparison) (i j : F.P ⊕ F.Q) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), loc F i e ≠ loc F j e →
      ⟪loc F i e,loc F j e⟫ < ⟪loc F i e,loc F i e⟫ := by
  cases i with
  | inl p =>
    cases j with
    | inl u =>
      apply within_cap cmp _ _ _ _ _ _ (angle_zero ..) (angle_zero ..) (dP F p) (dP F u)
      intro h
      have hne : F.c p ≠ F.c u := fun eq => h (by rw [eq])
      convert! A.gapc (F.c p) (F.c u) hne using 1
      · simp only [neg_sub_neg, abs_sub_comm]
      · ring
    | inr v =>
      filter_upwards [across_caps (-A.hc (F.c p)) (A.ht (F.t v))
        _ _ (angle_zero ..) (angle_zero ..) (dP F p).continuousAt (dQ F v).continuousAt]
        with e he
      exact fun _ => he.trans_le real_inner_self_nonneg
  | inr q =>
    cases j with
    | inl u =>
      filter_upwards [across_caps (-A.hc (F.c u)) (A.ht (F.t q))
        _ _ (angle_zero ..) (angle_zero ..) (dP F u).continuousAt (dQ F q).continuousAt]
        with e he
      intro _
      rw [real_inner_comm]
      exact he.trans_le real_inner_self_nonneg
    | inr v =>
      have hgap : A.ht (F.t q) ≠ A.ht (F.t v) → |A.ht (F.t q) - A.ht (F.t v)| <
            2*((F.D - A.xt (F.t q)) - (F.D - A.xt (F.t v)))^2 := by
        intro h
        have hne : F.t q ≠ F.t v := fun eq => h (by rw [eq])
        convert! A.gapt (F.t q) (F.t v) hne using 1
        ring
      filter_upwards [within_cap cmp (A.ht (F.t q)) (A.ht (F.t v)) _ _
        _ _ (angle_zero ..) (angle_zero ..) (dQ F q) (dQ F v) hgap] with e he
      simpa only [loc, Sum.elim_inr, negPoint, ne_eq, neg_inj, inner_neg_left, inner_neg_right,
        neg_neg] using he

private theorem neighbors_event (i : F.P ⊕ F.Q) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), ∃ f : Fin 4 → F.P ⊕ F.Q,
      Function.Injective (fun j => loc F (f j) e) ∧ ∀ j, dist (loc F i e) (loc F (f j) e) = 1 := by
  have hepos : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e := self_mem_nhdsWithin
  cases i with
  | inl p =>
    obtain ⟨a, ha, hs⟩ := F.nearP p
    have hb : ∀ᶠ e in 𝓝 (0 : ℝ), ∀ i, dist (posPoint F p e) (negPoint F (a i) e) = 1 :=
      eventually_all.mpr fun i => bar_at F _ _ (hs i).1 (hs i).2
    have hr : ∀ᶠ e in 𝓝 (0 : ℝ), ∀ i, 0 < radius (A.ht (F.t (a i))) e :=
      eventually_all.mpr fun i => radius_pos_near _
    filter_upwards [hepos, (hr.and hb).filter_mono nhdsWithin_le_nhds] with e he H
    refine ⟨fun j => .inr (a j), ?_, H.2⟩
    intro x y hxy
    apply ha (A.inyt ?_)
    exact same_radius_of_polar_eq he.ne' (H.1 x) (H.1 y) (neg_injective hxy)
  | inr q =>
    obtain ⟨a, ha, hs⟩ := F.nearQ q
    have hb : ∀ᶠ e in 𝓝 (0 : ℝ), ∀ i, dist (posPoint F (a i) e) (negPoint F q e) = 1 :=
      eventually_all.mpr fun i => bar_at F _ _ (hs i).1 (hs i).2
    have hr : ∀ᶠ e in 𝓝 (0 : ℝ), ∀ i, 0 < radius (-A.hc (F.c (a i))) e :=
      eventually_all.mpr fun i => radius_pos_near _
    filter_upwards [hepos, (hr.and hb).filter_mono nhdsWithin_le_nhds] with e he H
    refine ⟨fun j => .inl (a j), ?_, fun j => (dist_comm ..).trans (H.2 j)⟩
    intro x y hxy
    apply ha (A.inyc ?_)
    exact neg_injective (same_radius_of_polar_eq he.ne' (H.1 x) (H.1 y) hxy)

include F in
/-- Collapsing repeated words to distinct sites preserves all four witnesses, whose types
(and hence radii from the origin) are different. Each site's radial functional exposes it. -/
theorem realize (cmp : Comparison) : ∃ B : Finset ℝ², B.Nonempty ∧ ConvexIndep B ∧
    ∀ p ∈ B, 4 ≤ (B.filter fun q => dist p q = 1).card := by
  classical
  have hs := eventually_all.mpr (fun i => eventually_all.mpr (support_event F cmp i))
  have hn := eventually_all.mpr (neighbors_event F)
  obtain ⟨e, he, hn⟩ := (hs.and hn).exists
  let V := F.P ⊕ F.Q
  let v : V → ℝ² := fun i => loc F i e
  let B : Finset ℝ² := Finset.univ.image v
  have hin (i : V) : v i ∈ B := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  refine ⟨B, ⟨v (.inr F.seed), hin _⟩, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    let U := {w : ℝ² | ⟪v i,w⟫ < ⟪v i,v i⟫}
    have hc : Convex ℝ U := convex_halfSpace_lt (innerSL ℝ (v i)).toLinearMap.isLinear _
    have hsub : (↑B : Set ℝ²) \ {v i} ⊆ U := by
      rintro w ⟨hw, hne⟩
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw
      exact he i j fun hij => hne (Set.mem_singleton_iff.mpr hij.symm)
    intro h
    have hz : ⟪v i,v i⟫ < ⟪v i,v i⟫ := (convexHull_min hsub hc) h
    exact lt_irrefl _ hz
  · intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨a, ha, hd⟩ := hn i
    have h := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin 4)))
      (t := B.filter fun q => dist (v i) q = 1) (fun j => v (a j))
      (fun j _ => Finset.mem_filter.mpr ⟨hin _, hd j⟩) ha.injOn
    simpa using h

end
end E97
