import Submission.Geometry
/-!
# Five points contain a convex quadrilateral

Every five planar points with no three collinear contain four in convex position.
The proof reduces a hypothetical counterexample to a triangle containing two
additional points. Barycentric coordinates show that neither additional point
can belong to two of the three smaller triangles determined by the other.

The integer-coordinate configuration `(0,0), (3,0), (0,3), (1,1)` shows that
four points do not suffice. No emptiness condition on the selected polygon is used.
-/
open EuclideanGeometry
namespace Erdos107FivePoints

private theorem triangle_coeff {a b c x : ℝ²} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (hx : x ∈ convexHull ℝ ({a, b, c} : Set ℝ²)) :
    ∃ u v w : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ u + v + w = 1 ∧
      u • a + v • b + w • c = x := by
  classical
  have hx' : x ∈ convexHull ℝ (({a, b, c} : Finset ℝ²) : Set ℝ²) := by
    simpa using hx
  obtain ⟨f, hf, hs, he⟩ := Finset.mem_convexHull'.mp hx'
  refine ⟨f a, f b, f c, hf a (by simp), hf b (by simp), hf c (by simp), ?_, ?_⟩
  · simpa [hab, hac, hbc, add_assoc] using hs
  · simpa [hab, hac, hbc, add_assoc] using he

private theorem affineMap_triangle (f : ℝ² →ᵃ[ℝ] ℝ) (a b c : ℝ²)
    {u v w : ℝ} (hs : u + v + w = 1) :
    f (u • a + v • b + w • c) = u * f a + v * f b + w * f c := by
  have hs' : ∑ i : Fin 3, (![u, v, w] : Fin 3 → ℝ) i = 1 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hs
  have h := Finset.univ.map_affineCombination (![a, b, c] : Fin 3 → ℝ²)
    (![u, v, w] : Fin 3 → ℝ) hs' f
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hs',
    Finset.affineCombination_eq_linear_combination _ _ _ hs'] at h
  simpa [Fin.sum_univ_succ, Function.comp_def, add_assoc] using h

private noncomputable def triangleBasis {a b c : ℝ²}
    (h : ¬ Collinear ℝ ({a, b, c} : Set ℝ²)) : AffineBasis (Fin 3) ℝ ℝ² :=
  let hi := affineIndependent_iff_not_collinear_set.mpr h
  ⟨![a, b, c], hi, hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp)⟩

private theorem triangleBasis_coord {a b c : ℝ²}
    (h : ¬ Collinear ℝ ({a, b, c} : Set ℝ²)) :
    (triangleBasis h).coord 0 a = 1 ∧ (triangleBasis h).coord 0 b = 0 ∧
      (triangleBasis h).coord 0 c = 0 := by
  have ha := (triangleBasis h).coord_apply_eq (0 : Fin 3)
  have hb := (triangleBasis h).coord_apply_ne (by decide : (0 : Fin 3) ≠ 1)
  have hc := (triangleBasis h).coord_apply_ne (by decide : (0 : Fin 3) ≠ 2)
  exact ⟨ha, hb, hc⟩

private theorem exists_independent_hull (s : Finset ℝ²) :
    ∃ t ⊆ s, ConvexIndep (t : Set ℝ²) ∧
      convexHull ℝ (t : Set ℝ²) = convexHull ℝ (s : Set ℝ²) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : ConvexIndep (s : Set ℝ²)
    · exact ⟨s, Finset.Subset.refl _, hs, rfl⟩
    simp only [ConvexIndep, not_forall, exists_prop, not_not] at hs
    obtain ⟨a, ha, hmem⟩ := hs
    have he : convexHull ℝ ((s.erase a : Finset ℝ²) : Set ℝ²) =
        convexHull ℝ (s : Set ℝ²) := by
      refine Set.Subset.antisymm (convexHull_mono (by simp)) ?_
      apply convexHull_min _ (convex_convexHull _ _)
      intro x hx
      by_cases hxa : x = a
      · subst x
        simpa only [Finset.coe_erase] using hmem
      · exact subset_convexHull _ _ (by simp [hx, hxa])
    obtain ⟨t, ht, hI, hH⟩ := ih (s.erase a) (Finset.erase_ssubset ha)
    exact ⟨t, ht.trans (Finset.erase_subset _ _), hI, hH.trans he⟩

private theorem triple_ne {a b c : ℝ²}
    (h : ¬ Collinear ℝ ({a, b, c} : Set ℝ²)) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have hi := (affineIndependent_iff_not_collinear_set.mpr h).injective
  exact ⟨fun he => (by decide : (0 : Fin 3) ≠ 1) (hi he),
    fun he => (by decide : (0 : Fin 3) ≠ 2) (hi he),
    fun he => (by decide : (1 : Fin 3) ≠ 2) (hi he)⟩

private theorem triangle_coeff' {a b c x : ℝ²}
    (h : ¬ Collinear ℝ ({a, b, c} : Set ℝ²))
    (hx : x ∈ convexHull ℝ ({a, b, c} : Set ℝ²)) :
    ∃ u v w : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ u + v + w = 1 ∧
      u • a + v • b + w • c = x :=
  triangle_coeff (triple_ne h).1 (triple_ne h).2.1 (triple_ne h).2.2 hx

private theorem triangle_coord_lt_one {a b c x : ℝ²}
    (h : ¬ Collinear ℝ ({a, b, c} : Set ℝ²))
    (hx : x ∈ convexHull ℝ ({a, b, c} : Set ℝ²)) (hxa : x ≠ a) :
    (triangleBasis h).coord 0 x < 1 := by
  obtain ⟨u, v, w, hu, hv, hw, hs, he⟩ := triangle_coeff' h hx
  obtain ⟨ha, hb, hc⟩ := triangleBasis_coord h
  have hfx : (triangleBasis h).coord 0 x = u := by
    rw [← he, affineMap_triangle _ _ _ _ hs, ha, hb, hc]
    ring
  rw [hfx]
  by_contra hn
  have hv0 : v = 0 := by linarith
  have hw0 : w = 0 := by linarith
  have hu1 : u = 1 := by linarith
  apply hxa
  simpa [hv0, hw0, hu1] using he.symm

private theorem triangle_vertex_notMem {a b c d e : ℝ²}
    (h : ¬ Collinear ℝ ({a, b, c} : Set ℝ²))
    (hd : d ∈ convexHull ℝ ({a, b, c} : Set ℝ²))
    (he : e ∈ convexHull ℝ ({a, b, c} : Set ℝ²)) (hda : d ≠ a) (hea : e ≠ a) :
    a ∉ convexHull ℝ ({b, d, e} : Set ℝ²) := by
  let f := (triangleBasis h).coord 0
  obtain ⟨ha, hb, hc⟩ := triangleBasis_coord h
  have hd' : f d < 1 := triangle_coord_lt_one h hd hda
  have he' : f e < 1 := triangle_coord_lt_one h he hea
  have hsub : convexHull ℝ ({b, d, e} : Set ℝ²) ⊆ f ⁻¹' Set.Iio 1 := by
    apply convexHull_min _ ((convex_Iio (1 : ℝ)).affine_preimage f)
    simpa only [Set.insert_subset_iff, Set.singleton_subset_iff, Set.mem_preimage,
      Set.mem_Iio] using (show f b < 1 ∧ f d < 1 ∧ f e < 1 from ⟨by simp [f, hb], hd', he'⟩)
  intro hx
  have hh : f a < 1 := hsub hx
  change (triangleBasis h).coord 0 a < 1 at hh
  linarith

/-- Two of the three small triangles around an interior point cannot contain
another point in general position. -/
private theorem incompatible_triangles {a b c d e : ℝ²}
    (hABC : ¬ Collinear ℝ ({a, b, c} : Set ℝ²))
    (hABE : ¬ Collinear ℝ ({a, b, e} : Set ℝ²))
    (hBCE : ¬ Collinear ℝ ({b, c, e} : Set ℝ²))
    (hDBE : ¬ Collinear ℝ ({d, b, e} : Set ℝ²))
    (he : e ∈ convexHull ℝ ({a, b, c} : Set ℝ²))
    (hd₁ : d ∈ convexHull ℝ ({a, b, e} : Set ℝ²))
    (hd₂ : d ∈ convexHull ℝ ({b, c, e} : Set ℝ²)) : False := by
  let f := (triangleBasis hDBE).coord 0
  obtain ⟨hfd, hfb, hfe⟩ := triangleBasis_coord hDBE
  change f d = 1 at hfd
  change f b = 0 at hfb
  change f e = 0 at hfe
  have hfa : 0 < f a := by
    obtain ⟨u, v, w, hu, hv, hw, hs, hh⟩ := triangle_coeff' hABE hd₁
    have hf := congrArg f hh
    rw [affineMap_triangle _ _ _ _ hs, hfb, hfe, hfd] at hf
    by_contra hn
    have hm := mul_nonpos_of_nonneg_of_nonpos hu (le_of_not_gt hn)
    nlinarith
  have hfc : 0 < f c := by
    obtain ⟨u, v, w, hu, hv, hw, hs, hh⟩ := triangle_coeff' hBCE hd₂
    have hf := congrArg f hh
    rw [affineMap_triangle _ _ _ _ hs, hfb, hfe, hfd] at hf
    by_contra hn
    have hm := mul_nonpos_of_nonneg_of_nonpos hv (le_of_not_gt hn)
    nlinarith
  obtain ⟨u, v, w, hu, hv, hw, hs, hh⟩ := triangle_coeff' hABC he
  have hf := congrArg f hh
  rw [affineMap_triangle _ _ _ _ hs, hfb, hfe] at hf
  have hu0 : u = 0 := by
    have hm : u * f a = 0 := by nlinarith [mul_nonneg hw hfc.le, mul_nonneg hu hfa.le]
    exact (mul_eq_zero.mp hm).resolve_right hfa.ne'
  have hw0 : w = 0 := by
    have hm : w * f c = 0 := by nlinarith [mul_nonneg hw hfc.le, mul_nonneg hu hfa.le]
    exact (mul_eq_zero.mp hm).resolve_right hfc.ne'
  have hv1 : v = 1 := by linarith
  apply (triple_ne hDBE).2.2
  simpa [hu0, hw0, hv1] using hh

private theorem not_independent_four {a b d e : ℝ²}
    (h : ¬ ConvexIndep ({a, b, d, e} : Set ℝ²)) :
    a ∈ convexHull ℝ ({b, d, e} : Set ℝ²) ∨
    b ∈ convexHull ℝ ({a, d, e} : Set ℝ²) ∨
    d ∈ convexHull ℝ ({a, b, e} : Set ℝ²) ∨
    e ∈ convexHull ℝ ({a, b, d} : Set ℝ²) := by
  simp only [ConvexIndep, not_forall, exists_prop, not_not] at h
  obtain ⟨x, hx, hm⟩ := h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with hx | hx | hx | hx
  · subst x
    left
    apply convexHull_mono (s := ({a, b, d, e} : Set ℝ²) \ {a}) _ hm
    intro x hx
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    tauto
  · subst x
    right; left
    apply convexHull_mono (s := ({a, b, d, e} : Set ℝ²) \ {b}) _ hm
    intro x hx
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    tauto
  · subst x
    right; right; left
    apply convexHull_mono (s := ({a, b, d, e} : Set ℝ²) \ {d}) _ hm
    intro x hx
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    tauto
  · subst x
    right; right; right
    apply convexHull_mono (s := ({a, b, d, e} : Set ℝ²) \ {e}) _ hm
    intro x hx
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    tauto

private theorem quadrilateral_alternative {a b c d e : ℝ²}
    (hABC : ¬ Collinear ℝ ({a, b, c} : Set ℝ²))
    (hd : d ∈ convexHull ℝ ({a, b, c} : Set ℝ²))
    (he : e ∈ convexHull ℝ ({a, b, c} : Set ℝ²))
    (hda : d ≠ a) (hea : e ≠ a) (hdb : d ≠ b) (heb : e ≠ b)
    (h : ¬ ConvexIndep ({a, b, d, e} : Set ℝ²)) :
    d ∈ convexHull ℝ ({a, b, e} : Set ℝ²) ∨
    e ∈ convexHull ℝ ({a, b, d} : Set ℝ²) := by
  rcases not_independent_four h with ha | hb | hd | he
  · exact (triangle_vertex_notMem hABC hd he hda hea ha).elim
  · have hBAC : ¬ Collinear ℝ ({b, a, c} : Set ℝ²) := by
      simpa only [Set.insert_comm b a] using hABC
    have hd' : d ∈ convexHull ℝ ({b, a, c} : Set ℝ²) := by
      simpa only [Set.insert_comm b a] using hd
    have he' : e ∈ convexHull ℝ ({b, a, c} : Set ℝ²) := by
      simpa only [Set.insert_comm b a] using he
    exact (triangle_vertex_notMem hBAC hd' he' hdb heb hb).elim
  · exact Or.inl hd
  · exact Or.inr he

private theorem not_independent_of_no_four {s : Finset ℝ²}
    (h : ¬ HasConvexNGon 4 (s : Set ℝ²)) {a b c d : ℝ²}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hd : d ∈ s)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ¬ ConvexIndep ({a, b, c, d} : Set ℝ²) := by
  classical
  intro hI
  apply h
  refine ⟨{a, b, c, d}, by simp [hab, hac, had, hbc, hbd, hcd], ?_, ?_⟩
  · simpa only [Finset.coe_insert, Finset.coe_singleton, Set.insert_subset_iff,
      Set.singleton_subset_iff, Finset.mem_coe] using ⟨ha, hb, hc, hd⟩
  · simpa using hI

/-- Any five planar points with no three collinear contain four in convex position. -/
theorem five_points_hasConvexNGon_four {s : Finset ℝ²} (hcard : s.card = 5)
    (hgen : NonTrilinear (s : Set ℝ²)) : HasConvexNGon 4 (s : Set ℝ²) := by
  classical
  by_contra hno
  obtain ⟨t, hts, hI, hH⟩ := exists_independent_hull s
  have htcard : t.card ≤ 3 := by
    by_contra hn
    have hfour : 4 ≤ t.card := by omega
    exact hno (Erdos107.hasConvexNGon_le hfour
      ⟨t, rfl, Finset.coe_subset.mpr hts, hI⟩)
  obtain ⟨u, htu, hus, hucard⟩ := Finset.exists_subsuperset_card_eq hts htcard (by omega : 3 ≤ s.card)
  have huH : convexHull ℝ (u : Set ℝ²) = convexHull ℝ (s : Set ℝ²) := by
    refine Set.Subset.antisymm (convexHull_mono (Finset.coe_subset.mpr hus)) ?_
    rw [← hH]
    exact convexHull_mono (Finset.coe_subset.mpr htu)
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hucard
  have ha : a ∈ s := hus (by simp)
  have hb : b ∈ s := hus (by simp)
  have hc : c ∈ s := hus (by simp)
  have hrest : (s \ {a, b, c}).card = 2 := by
    rw [Finset.card_sdiff_of_subset hus, hcard]
    simp [hab, hac, hbc]
  obtain ⟨d, e, hde, hrem⟩ := Finset.card_eq_two.mp hrest
  have hd : d ∈ s ∧ d ≠ a ∧ d ≠ b ∧ d ≠ c := by
    have hh : d ∈ s \ {a, b, c} := by rw [hrem]; simp
    simpa only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] using hh
  have he : e ∈ s ∧ e ≠ a ∧ e ≠ b ∧ e ≠ c := by
    have hh : e ∈ s \ {a, b, c} := by rw [hrem]; simp
    simpa only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] using hh
  have hinside : ∀ x ∈ s, x ∈ convexHull ℝ ({a, b, c} : Set ℝ²) := by
    intro x hx
    have hh := subset_convexHull ℝ (s : Set ℝ²) hx
    rw [← huH] at hh
    simpa using hh
  have hABC := hgen ha hb hc hab hbc hac
  have hAB := quadrilateral_alternative hABC (hinside d hd.1) (hinside e he.1)
    hd.2.1 he.2.1 hd.2.2.1 he.2.2.1
    (not_independent_of_no_four hno ha hb hd.1 he.1 hab hd.2.1.symm he.2.1.symm
      hd.2.2.1.symm he.2.2.1.symm hde)
  have hBCA : ({b, c, a} : Set ℝ²) = {a, b, c} := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hACB : ({a, c, b} : Set ℝ²) = {a, b, c} := by rw [Set.pair_comm c b]
  have hBC := quadrilateral_alternative (a := b) (b := c) (c := a) (d := d) (e := e)
    (by simpa only [hBCA] using hABC)
    (by simpa only [hBCA] using hinside d hd.1) (by simpa only [hBCA] using hinside e he.1)
    hd.2.2.1 he.2.2.1 hd.2.2.2 he.2.2.2
    (not_independent_of_no_four hno hb hc hd.1 he.1 hbc hd.2.2.1.symm he.2.2.1.symm
      hd.2.2.2.symm he.2.2.2.symm hde)
  have hAC := quadrilateral_alternative (a := a) (b := c) (c := b) (d := d) (e := e)
    (by simpa only [hACB] using hABC)
    (by simpa only [hACB] using hinside d hd.1) (by simpa only [hACB] using hinside e he.1)
    hd.2.1 he.2.1 hd.2.2.2 he.2.2.2
    (not_independent_of_no_four hno ha hc hd.1 he.1 hac hd.2.1.symm he.2.1.symm
      hd.2.2.2.symm he.2.2.2.symm hde)
  have hbad (p q : ℝ²)
      (hp : p ∈ s ∧ p ≠ a ∧ p ≠ b ∧ p ≠ c)
      (hq : q ∈ s ∧ q ≠ a ∧ q ≠ b ∧ q ≠ c) (hpq : p ≠ q) :
      ¬ (p ∈ convexHull ℝ ({a, b, q} : Set ℝ²) ∧
        p ∈ convexHull ℝ ({b, c, q} : Set ℝ²)) ∧
      ¬ (p ∈ convexHull ℝ ({a, b, q} : Set ℝ²) ∧
        p ∈ convexHull ℝ ({a, c, q} : Set ℝ²)) ∧
      ¬ (p ∈ convexHull ℝ ({b, c, q} : Set ℝ²) ∧
        p ∈ convexHull ℝ ({a, c, q} : Set ℝ²)) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨hp₁, hp₂⟩
      exact incompatible_triangles hABC
        (hgen ha hb hq.1 hab hq.2.2.1.symm hq.2.1.symm)
        (hgen hb hc hq.1 hbc hq.2.2.2.symm hq.2.2.1.symm)
        (hgen hp.1 hb hq.1 hp.2.2.1 hq.2.2.1.symm hpq)
        (hinside q hq.1) hp₁ hp₂
    · rintro ⟨hp₁, hp₂⟩
      apply incompatible_triangles (a := b) (b := a) (c := c) (d := p) (e := q)
        (hgen hb ha hc hab.symm hac hbc)
        (hgen hb ha hq.1 hab.symm hq.2.1.symm hq.2.2.1.symm)
        (hgen ha hc hq.1 hac hq.2.2.2.symm hq.2.1.symm)
        (hgen hp.1 ha hq.1 hp.2.1 hq.2.1.symm hpq) _ _ hp₂
      · simpa only [Set.insert_comm b a] using hinside q hq.1
      · simpa only [Set.insert_comm b a] using hp₁
    · rintro ⟨hp₁, hp₂⟩
      apply incompatible_triangles (a := b) (b := c) (c := a) (d := p) (e := q)
        (hgen hb hc ha hbc hac.symm hab.symm)
        (hgen hb hc hq.1 hbc hq.2.2.2.symm hq.2.2.1.symm)
        (hgen hc ha hq.1 hac.symm hq.2.1.symm hq.2.2.2.symm)
        (hgen hp.1 hc hq.1 hp.2.2.2 hq.2.2.2.symm hpq) _ hp₁ _
      · simpa only [hBCA] using hinside q hq.1
      · simpa only [Set.insert_comm c a] using hp₂
  have hbadD := hbad d e hd he hde
  have hbadE := hbad e d he hd hde.symm
  rcases hAB with hAB | hAB
  · rcases hBC with hBC | hBC
    · exact hbadD.1 ⟨hAB, hBC⟩
    · rcases hAC with hAC | hAC
      · exact hbadD.2.1 ⟨hAB, hAC⟩
      · exact hbadE.2.2 ⟨hBC, hAC⟩
  · rcases hBC with hBC | hBC
    · rcases hAC with hAC | hAC
      · exact hbadD.2.2 ⟨hBC, hAC⟩
      · exact hbadE.2.1 ⟨hAB, hAC⟩
    · exact hbadE.1 ⟨hAB, hBC⟩


private def point (x y : ℝ) : ℝ² := WithLp.toLp 2 ![x, y]

private theorem noncollinear_of_det_ne {a b c : ℝ²}
    (h : (b 0 - a 0) * (c 1 - a 1) - (c 0 - a 0) * (b 1 - a 1) ≠ 0) :
    ¬ Collinear ℝ ({a, b, c} : Set ℝ²) := by
  intro hc
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (by simp : a ∈ ({a, b, c} : Set ℝ²))).mp hc
  obtain ⟨r, hr⟩ := hv b (by simp)
  obtain ⟨s, hs⟩ := hv c (by simp)
  apply h
  rw [hr, hs]
  simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- An integer-coordinate triangle together with its centroid. -/
noncomputable def fourPointExample : Finset ℝ² := by
  classical
  exact {point 0 0, point 3 0, point 0 3, point 1 1}

theorem fourPointExample_card : fourPointExample.card = 4 := by
  norm_num [fourPointExample, point]

theorem fourPointExample_nonTrilinear : NonTrilinear (fourPointExample : Set ℝ²) := by
  intro x hx y hy z hz hxy hyz hxz
  simp only [fourPointExample, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy hz
  rcases hx with rfl | rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl | rfl <;> try contradiction
  all_goals apply noncollinear_of_det_ne; norm_num [point]

private theorem example_interior : point 1 1 ∈ convexHull ℝ ({point 0 0, point 3 0, point 0 3} : Set ℝ²) := by
  apply mem_convexHull_of_exists_fintype (fun _ : Fin 3 => (1 / 3 : ℝ))
    (![point 0 0, point 3 0, point 0 3] : Fin 3 → ℝ²)
  · norm_num
  · norm_num [Fin.sum_univ_succ]
  · intro i
    fin_cases i <;> simp
  · ext i
    fin_cases i <;> norm_num [Fin.sum_univ_succ, point, PiLp.add_apply, PiLp.smul_apply]

theorem fourPointExample_not_hasConvexNGon_four :
    ¬ HasConvexNGon 4 (fourPointExample : Set ℝ²) := by
  classical
  rintro ⟨t, ht, hsub, hI⟩
  have hEq : t = fourPointExample := Finset.eq_of_subset_of_card_le
    (Finset.coe_subset.mp hsub) (by rw [ht, fourPointExample_card])
  subst t
  have hpts : ({point 0 0, point 3 0, point 0 3} : Set ℝ²) ⊆
      (fourPointExample : Set ℝ²) \ {point 1 1} := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> norm_num [fourPointExample, point]
  exact hI (point 1 1) (by simp [fourPointExample])
    (convexHull_mono hpts example_interior)

/-- Four points in general position need not contain a convex quadrilateral. -/
theorem four_points_counterexample :
    ∃ s : Finset ℝ², s.card = 4 ∧ NonTrilinear (s : Set ℝ²) ∧
      ¬ HasConvexNGon 4 (s : Set ℝ²) :=
  ⟨fourPointExample, fourPointExample_card, fourPointExample_nonTrilinear,
    fourPointExample_not_hasConvexNGon_four⟩

end Erdos107FivePoints
