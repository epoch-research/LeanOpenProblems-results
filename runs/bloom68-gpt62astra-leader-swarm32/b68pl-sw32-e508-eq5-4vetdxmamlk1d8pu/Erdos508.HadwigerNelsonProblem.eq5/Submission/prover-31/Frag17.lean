import Mathlib

/-! # Finite clopen fragments of compact supports
A relation open around the pairs in each connected component is already respected by a
finite clopen partition.  The formulation with a discrete quotient keeps fragment IDs finite.
-/

namespace HN.Fragments
open Set Topology TopologicalSpace

theorem exists_quotient_of_open_relation {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] {R : Set (X × X)} (ho : IsOpen R)
    (hc : ∀ x y : X, y ∈ connectedComponent x → (x, y) ∈ R) :
    ∃ Q : DiscreteQuotient X, ∀ x y, Q.proj x = Q.proj y → (x, y) ∈ R := by
  classical
  let f (s : Clopens X) := (s : Set X) ×ˢ ((s : Set X)ᶜ)
  have H : Rᶜ ⊆ ⋃ s, f s := by
    rintro ⟨x,y⟩ hxy
    have hn := mt (hc x y) hxy
    rw [connectedComponent_eq_iInter_isClopen, mem_iInter] at hn
    push Not at hn
    obtain ⟨s, hs⟩ := hn
    exact mem_iUnion.mpr ⟨⟨s.val,s.prop.1⟩, s.prop.2, hs⟩
  obtain ⟨A, hA⟩ := ho.isClosed_compl.isCompact.elim_finite_subcover f
    (fun s ↦ s.isClopen.isOpen.prod s.isClopen.compl.isOpen) H
  let Q := A.inf fun s ↦ DiscreteQuotient.ofIsClopen s.isClopen
  refine ⟨Q, fun x y h ↦ ?_⟩
  by_contra hxy
  obtain ⟨s, hs, hx, hy⟩ := mem_iUnion₂.mp (hA hxy)
  have hle : Q ≤ DiscreteQuotient.ofIsClopen s.isClopen := Finset.inf_le hs
  have hh : x ∈ s ↔ y ∈ s := hle (Quotient.exact' h)
  exact hy (hh.mp hx)

theorem exists_quotient_dist_lt {X : Type*} [MetricSpace X] [CompactSpace X] {r : ℝ}
    (hc : ∀ x y : X, y ∈ connectedComponent x → dist x y < r) :
    ∃ Q : DiscreteQuotient X, ∀ x y, Q.proj x = Q.proj y → dist x y < r :=
  exists_quotient_of_open_relation (X := X) (R := {p | dist p.1 p.2 < r})
    (isOpen_lt (continuous_fst.dist continuous_snd) continuous_const) hc


/-- The compact closed fragments, indexed even when the original compact set is empty. -/
theorem exists_finite_compact_fragments {X : Type*} [MetricSpace X] {K : Set X}
    (hK : IsCompact K) {r : ℝ}
    (hc : ∀ x ∈ K, ∀ y ∈ connectedComponentIn K x, dist x y < r) :
    ∃ (n : ℕ) (F : Fin n → Set X), (⋃ i, F i) = K ∧
      (∀ i, IsCompact (F i)) ∧ (∀ i, (F i).Nonempty) ∧
      (Pairwise fun i j ↦ Disjoint (F i) (F j)) ∧
      ∀ i x, x ∈ F i → ∀ y ∈ F i, dist x y < r := by
  classical
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have HH : ∀ x y : K, y ∈ connectedComponent x → dist x y < r := by
    intro x y hy
    refine hc x.val x.prop y.val ?_
    rw [connectedComponentIn_eq_image x.prop]
    exact ⟨y, hy, rfl⟩
  obtain ⟨Q, hQ⟩ := exists_quotient_dist_lt HH
  let _ : Fintype Q := Fintype.ofFinite _
  let e := Fintype.equivFin Q
  let F (i : Fin (Fintype.card Q)) : Set X := Subtype.val '' (Q.proj ⁻¹' { e.symm i })
  refine ⟨_, F, ?_, ?_, ?_, ?_, ?_⟩
  · ext x; constructor
    · intro h; obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.mp h; exact t.prop
    · intro h; let t : K := ⟨x,h⟩; exact mem_iUnion.mpr ⟨e (Q.proj t), t, by simp, rfl⟩
  · intro i
    exact ((Q.isClosed_preimage _).isCompact).image continuous_subtype_val
  · intro i; obtain ⟨x, hx⟩ := Q.proj_surjective (e.symm i)
    exact ⟨x.val, x, hx, rfl⟩
  · intro i j hij; rw [Set.disjoint_left]; intro x hx hy
    obtain ⟨t, ht, rfl⟩ := hx; obtain ⟨t', ht', htt⟩ := hy
    obtain rfl := Subtype.ext htt
    exact hij <| e.symm.injective <| ht.symm.trans ht'
  · rintro i x ⟨t, ht, rfl⟩ y ⟨s, hs, rfl⟩
    exact hQ t s (ht.trans hs.symm)

section UnitAvoid
variable {E : Type*} [NormedAddCommGroup E] {U K : Set E}

/-- An open independent hue misses its closed support at unit separation. -/
theorem dist_ne_one_of_open_avoids (hU : IsOpen U)
    (hind : ∀ x ∈ U, ∀ y ∈ U, dist x y ≠ 1)
    {x y : E} (hx : x ∈ U) (hy : y ∈ closure U) : dist x y ≠ 1 := by
  intro hxy
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp hU x hx
  obtain ⟨z, hz, hyz⟩ := Metric.mem_closure_iff.mp hy r hr
  have hm : x + (z-y) ∈ U := by
    refine hb ?_
    rw [Metric.mem_ball,dist_eq_norm]
    simpa [dist_eq_norm, norm_sub_rev] using hyz
  apply hind _ hm z hz
  simpa [dist_eq_norm, add_sub, sub_add, sub_sub, add_assoc] using hxy

/-- On a connected part of one hue's support, the distance from any other point of the
same closed support cannot straddle one (values *equal* to one are permitted). -/
theorem no_straddle_one (hU : IsOpen U)
    (hind : ∀ x ∈ U, ∀ y ∈ U, dist x y ≠ 1)
    (hK : IsPreconnected K) (hKU : K ⊆ closure U)
    {x : E} (hx : x ∈ closure U) {a b : E} (ha : a ∈ K) (hb : b ∈ K)
    (ha' : dist x a < 1) (hb' : 1 < dist x b) : False := by
  let r := min (1 - dist x a) (dist x b - 1)
  have hr : 0 < r := lt_min (by linarith) (by linarith)
  obtain ⟨z, hz, hxz⟩ := Metric.mem_closure_iff.mp hx r hr
  have h1 : dist z a ≤ 1 := by
    have h := dist_triangle z x a
    rw [dist_comm z x] at h
    linarith [lt_of_lt_of_le hxz (min_le_left _ _)]
  have h2 : 1 ≤ dist z b := by
    linarith [dist_triangle x z b, lt_of_lt_of_le hxz (min_le_right _ _)]
  obtain ⟨t, ht, htt⟩ := hK.intermediate_value ha hb
    (continuous_const.dist continuous_id).continuousOn (show (1:ℝ) ∈ Icc (dist z a) (dist z b) from ⟨h1,h2⟩)
  exact dist_ne_one_of_open_avoids hU hind hz (hKU ht) htt

theorem support_component_dist_le (hU : IsOpen U)
    (hind : ∀ x ∈ U, ∀ y ∈ U, dist x y ≠ 1)
    (hK : IsPreconnected K) (hKU : K ⊆ closure U)
    {x y : E} (hx : x ∈ K) (hy : y ∈ K) : dist x y ≤ 1 := by
  by_contra! hd
  exact no_straddle_one hU hind hK hKU (hKU hx) hx hy (by simp) hd

/-- Compact subwindows of a hue support split into finitely many disjoint pieces of
pairwise distance strictly less than `r`, for any `r > 1`. -/
theorem open_hue_fragments (hU : IsOpen U) (hind : ∀ x ∈ U, ∀ y ∈ U, dist x y ≠ 1)
    (hK : IsCompact K) (hKU : K ⊆ closure U) {r : ℝ} (hr : 1 < r) :
    ∃ (n : ℕ) (F : Fin n → Set E), (⋃ i, F i) = K ∧
      (∀ i, IsCompact (F i)) ∧ (∀ i, (F i).Nonempty) ∧
      (Pairwise fun i j ↦ Disjoint (F i) (F j)) ∧
      ∀ i x, x ∈ F i → ∀ y ∈ F i, dist x y < r :=
  exists_finite_compact_fragments hK fun x hx _ hy ↦ lt_of_le_of_lt
    (support_component_dist_le hU hind isPreconnected_connectedComponentIn
      ((connectedComponentIn_subset K x).trans hKU) (mem_connectedComponentIn hx) hy) hr

end UnitAvoid

/-- Reindex compact fragments for a finite number of hues in a compact patch. Distinct
fragments of the same hue are disjoint; masks may therefore be used with fragment IDs. -/
theorem finite_hue_cover {E : Type*} [NormedAddCommGroup E] {ι : Type*} [Fintype ι]
    (U : ι → Set E) (hO : ∀ i, IsOpen (U i)) (hD : Dense (⋃ i, U i))
    (hA : ∀ i x, x ∈ U i → ∀ y ∈ U i, dist x y ≠ 1) (K : Set E) (hK : IsCompact K)
    {r : ℝ} (hr : 1 < r) :
    ∃ (n : ℕ) (col : Fin n → ι) (F : Fin n → Set E),
      (∀ i, (⋃ j ∈ {j | col j = i}, F j) = K ∩ closure (U i)) ∧
      (⋃ j, F j) = K ∧ (∀ j, IsCompact (F j)) ∧ (∀ j, (F j).Nonempty) ∧
      (∀ j k, j ≠ k → col j = col k → Disjoint (F j) (F k)) ∧
      ∀ i x, x ∈ F i → ∀ y ∈ F i, dist x y < r := by
  classical
  choose ns P hUi hKi hnEi hdi hdr using (fun i ↦ open_hue_fragments (hO i) (hA i)
    (hK.inter_right isClosed_closure) (Set.inter_subset_right (s := K) (t := closure (U i))) hr)
  let e := Fintype.equivFin (Σ i, Fin (ns i))
  let col (j : Fin _) : ι := (e.symm j).1
  let Fpre (t : (i : ι) × Fin (ns i)) : Set E := P t.1 t.2
  let F (j : Fin _) : Set E := Fpre (e.symm j)
  have HU (i) : (⋃ j ∈ {j | col j = i}, F j) = K ∩ closure (U i) := by
    ext z; constructor
    · intro hz; obtain ⟨j,hj,hzF⟩ := mem_iUnion₂.mp hz
      change (e.symm j).1 = i at hj
      subst i
      rw [← hUi]
      exact mem_iUnion.mpr ⟨(e.symm j).2,hzF⟩
    · intro hz
      rw [← hUi] at hz
      obtain ⟨k,hk⟩ := mem_iUnion.mp hz
      refine mem_iUnion₂.mpr ⟨e ⟨i,k⟩, ?_, ?_⟩
      · simp [col]
      · simp only [F, Equiv.symm_apply_apply]
        exact hk
  refine ⟨_, col, F, HU, ?_, fun j ↦ hKi _ _, fun j ↦ hnEi _ _, ?_, fun i ↦ hdr _ _⟩
  · ext z; constructor
    · intro hz; obtain ⟨j,hj⟩ := mem_iUnion.mp hz
      have hz' : z ∈ K ∩ closure (U (col j)) := HU _ ▸ mem_iUnion₂.mpr ⟨j,rfl,hj⟩
      exact hz'.1
    · intro hz; have hh := hD z
      rw [closure_iUnion_of_finite] at hh
      obtain ⟨i,hi⟩ := mem_iUnion.mp hh
      obtain ⟨j,_,hj⟩ := mem_iUnion₂.mp ((HU i).symm ▸ (show z ∈ K ∩ closure (U i) from ⟨hz,hi⟩))
      exact mem_iUnion.mpr ⟨j,hj⟩
  · intro j k hjk hsame
    obtain ⟨⟨u,a⟩,rfl⟩ := e.surjective j; obtain ⟨⟨v,b⟩,rfl⟩ := e.surjective k
    simp [col] at hsame; subst v
    simp only [F, Equiv.symm_apply_apply]
    exact @hdi u a b (fun hab ↦ hjk <| congrArg e (by simp [hab]))

end HN.Fragments
