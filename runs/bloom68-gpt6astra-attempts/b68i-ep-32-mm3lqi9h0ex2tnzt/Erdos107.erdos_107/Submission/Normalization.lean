import Submission.Projective
/-! Finite projective normalization at a strictly exposed point. -/
open EuclideanGeometry
namespace Erdos107.Projective

lemma orient_origin_swap (a b : ℝ²) : orient 0 b a = -orient 0 a b := by
  simp only [orient, PiLp.zero_apply, sub_zero]
  ring

lemma chart_height_diff (c : ℝ) (a b : ℝ²)
    (ha : a 0 + c ≠ 0) (hb : b 0 + c ≠ 0) :
    chart c b 1 - chart c a 1 =
      (orient 0 a b + c * (b 1 - a 1)) / ((a 0 + c) * (b 0 + c)) := by
  change b 1 / (b 0 + c) - a 1 / (a 0 + c) = _
  simp only [orient, PiLp.zero_apply, sub_zero]
  field_simp
  ring

/-- A positive-coordinate family whose directions from the origin are distinct
admits a positive chart and shear. The origin becomes the leftmost point and
the horizontal order of the other points agrees with their radial order. -/
theorem exists_positive_normalization {α : Type*} [Fintype α] (p : α → ℝ²)
    (hx : ∀ i, 0 < p i 0) (hy : ∀ i, 0 < p i 1)
    (hg : ∀ i j, i ≠ j → orient 0 (p i) (p j) ≠ 0) :
    ∃ c r : ℝ, 0 < c ∧ 0 < r ∧
      (∀ i, Upper.shear r (chart c 0) 0 < Upper.shear r (chart c (p i)) 0) ∧
      Function.Injective (fun i => Upper.shear r (chart c (p i)) 0) ∧
      (∀ i j, Upper.shear r (chart c (p i)) 0 < Upper.shear r (chart c (p j)) 0 ↔
        0 < orient 0 (p i) (p j)) := by
  obtain ⟨K, hK⟩ := Lower.finite_upper
    (fun ij : α × α => (p ij.1 1 - p ij.2 1) / orient 0 (p ij.1) (p ij.2))
  let M : ℝ := max K 0 + 1
  have hM : 0 < M := by dsimp [M]; have := le_max_right K 0; linarith
  have hKM : K < M := by dsimp [M]; have := le_max_left K 0; linarith
  let c : ℝ := 1 / M
  have hc : 0 < c := div_pos zero_lt_one hM
  have hd (i : α) : 0 < p i 0 + c := add_pos (hx i) hc
  let q : α → ℝ² := fun i => chart c (p i)
  have hdir (i j : α) (hij : 0 < orient 0 (p i) (p j)) : q i 1 < q j 1 := by
    have hb : (p i 1 - p j 1) / orient 0 (p i) (p j) < M := (hK (i,j)).trans hKM
    have hb' := (div_lt_iff₀ hij).mp hb
    have hnum : 0 < orient 0 (p i) (p j) + c * (p j 1 - p i 1) := by
      apply (mul_pos_iff_of_pos_left hM).mp
      have hid : M * (orient 0 (p i) (p j) + c * (p j 1 - p i 1)) =
          M * orient 0 (p i) (p j) + p j 1 - p i 1 := by
        dsimp [c]
        field_simp
        ring
      rw [hid]
      linarith
    apply sub_pos.mp
    dsimp [q]
    rw [chart_height_diff c (p i) (p j) (ne_of_gt (hd i)) (ne_of_gt (hd j))]
    exact div_pos hnum (mul_pos (hd i) (hd j))
  have hqi : Function.Injective (fun i => q i 1) := by
    intro i j he
    by_contra hij
    rcases lt_or_gt_of_ne (hg i j hij) with hh | hh
    · have hh' : 0 < orient 0 (p j) (p i) := by rw [orient_origin_swap]; linarith
      exact (hdir j i hh').ne he.symm
    · exact (hdir i j hh).ne he
  have hdir_iff (i j : α) : q i 1 < q j 1 ↔ 0 < orient 0 (p i) (p j) := by
    refine ⟨?_, hdir i j⟩
    intro hij
    have hne : i ≠ j := fun he => hij.ne (by rw [he])
    rcases lt_or_gt_of_ne (hg i j hne) with hh | hh
    · have hh' : 0 < orient 0 (p j) (p i) := by rw [orient_origin_swap]; linarith
      exact False.elim (lt_asymm hij (hdir j i hh'))
    · exact hh
  obtain ⟨B, hB⟩ := Lower.finite_upper
    (fun ij : α × α => (q ij.1 0 - q ij.2 0) / (q ij.2 1 - q ij.1 1))
  let r : ℝ := max B 0 + 1
  have hr : 0 < r := by dsimp [r]; have := le_max_right B 0; linarith
  have hBr : B < r := by dsimp [r]; have := le_max_left B 0; linarith
  have hs (i j : α) (hij : q i 1 < q j 1) :
      Upper.shear r (q i) 0 < Upper.shear r (q j) 0 := by
    change q i 0 + r * q i 1 < q j 0 + r * q j 1
    have hb := (hB (i,j)).trans hBr
    have hb' := (div_lt_iff₀ (sub_pos.mpr hij)).mp hb
    nlinarith
  have hsi : Function.Injective (fun i => Upper.shear r (q i) 0) := by
    intro i j he
    apply hqi
    rcases lt_trichotomy (q i 1) (q j 1) with hlt | heq | hgt
    · exact False.elim ((hs i j hlt).ne he)
    · exact heq
    · exact False.elim ((hs j i hgt).ne he.symm)
  refine ⟨c,r,hc,hr,?_,hsi,?_⟩
  · intro i
    change -1 / ((0 : ℝ²) 0 + c) + r * ((0 : ℝ²) 1 / ((0 : ℝ²) 0 + c)) <
      -1 / (p i 0 + c) + r * (p i 1 / (p i 0 + c))
    simp only [PiLp.zero_apply, zero_add, zero_div, mul_zero, add_zero]
    have hbase : -1 / c < -1 / (p i 0 + c) := by
      apply (div_lt_div_iff₀ hc (hd i)).mpr
      nlinarith [hx i]
    have hterm := mul_pos hr (div_pos (hy i) (hd i))
    linarith
  · intro i j
    rw [← hdir_iff]
    refine ⟨?_, hs i j⟩
    intro hij
    rcases lt_trichotomy (q i 1) (q j 1) with hlt | heq | hgt
    · exact hlt
    · have he : i = j := hqi heq
      subst j
      exact False.elim (lt_irrefl _ hij)
    · exact False.elim (lt_asymm hij (hs j i hgt))

noncomputable def vertical (t : ℝ) : ℝ² →ₗ[ℝ] ℝ² where
  toFun p := point (p 0) (p 1 + t * p 0)
  map_add' p q := by
    ext i
    fin_cases i
    · rfl
    · change p 1 + q 1 + t * (p 0 + q 0) = (p 1 + t * p 0) + (q 1 + t * q 0)
      ring
  map_smul' a p := by
    ext i
    fin_cases i
    · rfl
    · change a * p 1 + t * (a * p 0) = a * (p 1 + t * p 0)
      ring

lemma vertical_injective (t : ℝ) : Function.Injective (vertical t) := by
  intro p q he
  have h₀ := congrArg (fun z : ℝ² => z 0) he
  have h₁ := congrArg (fun z : ℝ² => z 1) he
  change p 0 = q 0 at h₀
  change p 1 + t * p 0 = q 1 + t * q 0 at h₁
  ext i
  fin_cases i
  · exact h₀
  · rw [h₀] at h₁
    exact add_right_cancel h₁

lemma orient_vertical (t : ℝ) (a b c : ℝ²) :
    orient (vertical t a) (vertical t b) (vertical t c) = orient a b c := by
  change (b 0 - a 0) * (c 1 + t * c 0 - (a 1 + t * a 0)) -
    (c 0 - a 0) * (b 1 + t * b 0 - (a 1 + t * a 0)) = _
  unfold orient
  ring

noncomputable def normalize (t c r : ℝ) (p : ℝ²) : ℝ² :=
  Upper.shear r (chart c (vertical t p))

/-- Normalize a finite family strictly to the right of the origin. No two
family points may be on the same line through the origin. The transformation
is an explicit composition of two shears and a positive projective chart. -/
theorem exists_normalization {α : Type*} [Fintype α] (p : α → ℝ²)
    (hx : ∀ i, 0 < p i 0)
    (hg : ∀ i j, i ≠ j → orient 0 (p i) (p j) ≠ 0) :
    ∃ t c r : ℝ, 0 < c ∧ 0 < r ∧
      (∀ i, normalize t c r 0 0 < normalize t c r (p i) 0) ∧
      Function.Injective (fun i => normalize t c r (p i) 0) ∧
      (∀ i j, normalize t c r (p i) 0 < normalize t c r (p j) 0 →
        0 < orient (normalize t c r 0) (normalize t c r (p i)) (normalize t c r (p j))) := by
  obtain ⟨t, ht⟩ := Lower.finite_upper (fun i => -p i 1 / p i 0)
  let q : α → ℝ² := fun i => vertical t (p i)
  have hqx : ∀ i, 0 < q i 0 := hx
  have hqy (i : α) : 0 < q i 1 := by
    change 0 < p i 1 + t * p i 0
    have hh := (div_lt_iff₀ (hx i)).mp (ht i)
    linarith
  have hqg (i j : α) (hij : i ≠ j) : orient 0 (q i) (q j) ≠ 0 := by
    change orient 0 (vertical t (p i)) (vertical t (p j)) ≠ 0
    rw [← (vertical t).map_zero, orient_vertical]
    exact hg i j hij
  obtain ⟨c,r,hc,hr,hleft,hinj,hdir⟩ := exists_positive_normalization q hqx hqy hqg
  refine ⟨t,c,r,hc,hr,?_,hinj,?_⟩
  · simpa only [normalize, (vertical t).map_zero] using hleft
  · intro i j hij
    have hh := (hdir i j).mp hij
    dsimp [normalize]
    rw [Upper.orient_shear, (vertical t).map_zero,
      orient_chart c 0 (q i) (q j) (by simpa using ne_of_gt hc)
        (ne_of_gt (add_pos (hqx i) hc)) (ne_of_gt (add_pos (hqx j) hc))]
    apply div_pos hh
    simpa using mul_pos (mul_pos hc (add_pos (hqx i) hc)) (add_pos (hqx j) hc)

/-- The denominator of the projective step is unchanged by the vertical shear. -/
lemma orient_normalize (t c r : ℝ) (a b d : ℝ²)
    (ha : a 0 + c ≠ 0) (hb : b 0 + c ≠ 0) (hd : d 0 + c ≠ 0) :
    orient (normalize t c r a) (normalize t c r b) (normalize t c r d) =
      orient a b d / ((a 0 + c) * (b 0 + c) * (d 0 + c)) := by
  dsimp [normalize]
  rw [Upper.orient_shear, orient_chart c (vertical t a) (vertical t b) (vertical t d)
    ha hb hd, orient_vertical]
  rfl

lemma normalize_injOn (t c r : ℝ) :
    Set.InjOn (normalize t c r) {p : ℝ² | p 0 + c ≠ 0} := by
  intro a ha b hb hab
  apply vertical_injective t
  apply chart_injOn c (x₁ := vertical t a) (x₂ := vertical t b) ha hb
  exact Upper.shear_injective r hab

/-- Every convexly independent selection after normalization was already
convexly independent before normalization. -/
lemma convexIndep_of_normalize (t c r : ℝ) {s : Set ℝ²}
    (hs : ∀ x ∈ s, 0 < x 0 + c)
    (hi : ConvexIndep (normalize t c r '' s)) : ConvexIndep s := by
  apply Upper.convexIndep_of_image (vertical t).toAffineMap (vertical_injective t)
  apply convexIndep_of_chart c
  · rintro _ ⟨x,hx,rfl⟩
    exact hs x hx
  · apply Upper.convexIndep_of_image (Upper.shear r).toAffineMap (Upper.shear_injective r)
    change ConvexIndep ((fun x => Upper.shear r (chart c (vertical t x))) '' s) at hi
    simpa only [Set.image_image, LinearMap.coe_toAffineMap, Function.comp_def] using hi

lemma normalize_nonTrilinear (t c r : ℝ) {s : Set ℝ²}
    (hs : ∀ x ∈ s, 0 < x 0 + c) (hg : NonTrilinear s) :
    NonTrilinear (normalize t c r '' s) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨d, hd, rfl⟩ hab hbd had hline
  have hh := orient_eq_zero_of_collinear hline
  rw [orient_normalize t c r a b d (ne_of_gt (hs a ha)) (ne_of_gt (hs b hb))
    (ne_of_gt (hs d hd)), div_eq_zero_iff] at hh
  rcases hh with hh | hh
  · apply hg ha hb hd
      (fun he => hab (congrArg (normalize t c r) he))
      (fun he => hbd (congrArg (normalize t c r) he))
      (fun he => had (congrArg (normalize t c r) he))
    exact Upper.collinear_of_orient_eq_zero hh
  · exact (mul_ne_zero (mul_ne_zero (ne_of_gt (hs a ha))
      (ne_of_gt (hs b hb))) (ne_of_gt (hs d hd))) hh

/-- Finset version of the normalization lemma, with the exposed vertex included.
The hypothesis that every other point has positive first coordinate says that
the vertical line through the origin strictly supports the configuration. -/
theorem exists_normalization_at_origin (s : Finset ℝ²)
    (hzero : (0 : ℝ²) ∈ s)
    (hright : ∀ x ∈ s, x ≠ 0 → 0 < x 0)
    (hgen : NonTrilinear (s : Set ℝ²)) :
    ∃ t c r : ℝ, 0 < c ∧ 0 < r ∧
      (∀ x ∈ s, 0 < x 0 + c) ∧
      Set.InjOn (fun x => normalize t c r x 0) (s : Set ℝ²) ∧
      (∀ x ∈ s, x ≠ 0 → normalize t c r 0 0 < normalize t c r x 0) ∧
      (∀ x ∈ s, ∀ y ∈ s, x ≠ 0 → y ≠ 0 →
        normalize t c r x 0 < normalize t c r y 0 →
        0 < orient (normalize t c r 0) (normalize t c r x) (normalize t c r y)) := by
  classical
  let u := s.erase 0
  let p : u → ℝ² := fun i => i.1
  have hmem (i : u) : p i ∈ s := (Finset.mem_erase.mp i.2).2
  have hne (i : u) : p i ≠ 0 := (Finset.mem_erase.mp i.2).1
  have hx (i : u) : 0 < p i 0 := hright (p i) (hmem i) (hne i)
  have hg (i j : u) (hij : i ≠ j) : orient 0 (p i) (p j) ≠ 0 := by
    intro he
    apply hgen hzero (hmem i) (hmem j) (Ne.symm (hne i))
      (fun hv => hij (Subtype.ext hv)) (Ne.symm (hne j))
    exact Upper.collinear_of_orient_eq_zero he
  obtain ⟨t,c,r,hc,hr,hleft,hinj,hdir⟩ := exists_normalization p hx hg
  have hleft' (x : ℝ²) (hxs : x ∈ s) (hx0 : x ≠ 0) :
      normalize t c r 0 0 < normalize t c r x 0 := by
    exact hleft ⟨x, Finset.mem_erase.mpr ⟨hx0,hxs⟩⟩
  refine ⟨t,c,r,hc,hr,?_,?_,hleft',?_⟩
  · intro x hxs
    by_cases hx0 : x = 0
    · subst x
      simpa using hc
    · exact add_pos (hright x hxs hx0) hc
  · intro x hxs y hys hxy
    by_cases hx0 : x = 0
    · subst x
      by_cases hy0 : y = 0
      · exact hy0.symm
      · exact False.elim ((hleft' y hys hy0).ne hxy)
    · by_cases hy0 : y = 0
      · subst y
        exact False.elim ((hleft' x hxs hx0).ne hxy.symm)
      · have he := hinj (a₁ := ⟨x, Finset.mem_erase.mpr ⟨hx0,hxs⟩⟩)
          (a₂ := ⟨y, Finset.mem_erase.mpr ⟨hy0,hys⟩⟩) hxy
        exact congrArg Subtype.val he
  · intro x hxs y hys hx0 hy0 hxy
    exact hdir ⟨x, Finset.mem_erase.mpr ⟨hx0,hxs⟩⟩
      ⟨y, Finset.mem_erase.mpr ⟨hy0,hys⟩⟩ hxy

/-- Every nonempty finite general-position configuration can be normalized so
that a distinguished vertex is leftmost and all ordered triples through it
have positive orientation. Convex independence pulls back to the original set.
This is only a change of coordinates, not an Erdős--Szekeres upper bound. -/
theorem normalize_finset (s : Finset ℝ²) (hs : s.Nonempty)
    (hgen : NonTrilinear (s : Set ℝ²)) :
    ∃ o ∈ s, ∃ F : ℝ² → ℝ²,
      Set.InjOn (fun x => F x 0) (s : Set ℝ²) ∧
      NonTrilinear (F '' (s : Set ℝ²)) ∧
      (∀ x ∈ s, x ≠ o → F o 0 < F x 0) ∧
      (∀ x ∈ s, ∀ y ∈ s, x ≠ o → y ≠ o → F x 0 < F y 0 →
        0 < orient (F o) (F x) (F y)) ∧
      (∀ u : Set ℝ², u ⊆ (s : Set ℝ²) → ConvexIndep (F '' u) → ConvexIndep u) := by
  classical
  let p : s → ℝ² := fun i => i.1
  have hp : Function.Injective p := Subtype.val_injective
  have hg : NonTrilinear (Set.range p) := by
    apply Set.Triplewise.mono (s := (s : Set ℝ²)) ?_ hgen
    rintro _ ⟨i,rfl⟩
    exact i.2
  obtain ⟨v,hv⟩ := Upper.exists_regular_shear hp hg
  obtain ⟨o,ho,hmin⟩ := s.exists_min_image (fun x => Upper.shear v x 0) hs
  let g : ℝ² →ᵃ[ℝ] ℝ² :=
    (AffineEquiv.vaddConst ℝ (-(Upper.shear v o))).toAffineMap.comp
      (Upper.shear v).toAffineMap
  have hg_apply (x : ℝ²) : g x = Upper.shear v x - Upper.shear v o := by rfl
  have hgo : g o = 0 := by rw [hg_apply, sub_self]
  have hgi : Function.Injective g := by
    intro a b he
    rw [hg_apply,hg_apply] at he
    exact Upper.shear_injective v (sub_left_inj.mp he)
  have hgor (a b d : ℝ²) : orient (g a) (g b) (g d) = orient a b d := by
    simp only [hg_apply, sub_eq_add_neg, Lower.orient_shift, Upper.orient_shear]
  let w := s.image g
  have hmem (x : ℝ²) (hxs : x ∈ s) : g x ∈ w := Finset.mem_image.mpr ⟨x,hxs,rfl⟩
  have hw0 : (0 : ℝ²) ∈ w := hgo ▸ hmem o ho
  have hwright (x : ℝ²) (hxw : x ∈ w) (hx0 : x ≠ 0) : 0 < x 0 := by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hxw
    have hle := hmin a ha
    have hne : Upper.shear v o 0 ≠ Upper.shear v a 0 := by
      intro he
      have he' := hv.inj (a₁ := ⟨o,ho⟩) (a₂ := ⟨a,ha⟩) he
      have hea : o = a := congrArg Subtype.val he'
      exact hx0 (hea ▸ hgo)
    rw [hg_apply]
    change 0 < Upper.shear v a 0 - Upper.shear v o 0
    exact sub_pos.mpr (lt_of_le_of_ne hle hne)
  have hwgen : NonTrilinear (w : Set ℝ²) := by
    rw [Finset.coe_image]
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ _ ⟨d,hd,rfl⟩ hab hbd had hline
    apply hgen ha hb hd
      (fun he => hab (congrArg g he)) (fun he => hbd (congrArg g he))
      (fun he => had (congrArg g he))
    apply Upper.collinear_of_orient_eq_zero
    rw [← hgor]
    exact orient_eq_zero_of_collinear hline
  obtain ⟨t,c,r,hc,hr,hden,hni,hleft,hdir⟩ :=
    exists_normalization_at_origin w hw0 hwright hwgen
  let F : ℝ² → ℝ² := fun x => normalize t c r (g x)
  have hnotzero (x : ℝ²) (hxo : x ≠ o) : g x ≠ 0 := by
    intro he
    exact hxo (hgi (he.trans hgo.symm))
  refine ⟨o,ho,F,?_,?_,?_,?_,?_⟩
  · intro x hxs y hys he
    exact hgi (hni (hmem x hxs) (hmem y hys) he)
  · have hh := normalize_nonTrilinear t c r hden hwgen
    simpa only [w, F, Finset.coe_image, Set.image_image, Function.comp_def] using hh
  · intro x hxs hxo
    have hh := hleft (g x) (hmem x hxs) (hnotzero x hxo)
    simpa only [F,hgo] using hh
  · intro x hxs y hys hxo hyo hxy
    have hh := hdir (g x) (hmem x hxs) (g y) (hmem y hys)
      (hnotzero x hxo) (hnotzero y hyo) hxy
    simpa only [F,hgo] using hh
  · intro u hu hi
    apply Upper.convexIndep_of_image g hgi
    apply convexIndep_of_normalize t c r
    · rintro _ ⟨x,hx,rfl⟩
      exact hden (g x) (hmem x (hu hx))
    · simpa only [Set.image_image,Function.comp_def,F] using hi

end Erdos107.Projective
