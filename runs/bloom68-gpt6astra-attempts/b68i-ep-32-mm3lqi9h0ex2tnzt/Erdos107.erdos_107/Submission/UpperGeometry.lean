import Submission.UpperCupCap
/-! Coordinate and supporting-line lemmas for the classical upper bound. -/
open EuclideanGeometry
namespace Erdos107.Upper

lemma orient_refl_left (a b : ℝ²) : orient a b a = 0 := by simp [orient]
lemma orient_refl_right (a b : ℝ²) : orient a b b = 0 := by simp [orient]
lemma orient_cycle (a b c : ℝ²) : orient b c a = orient a b c := by unfold orient; ring
lemma orient_mix (a b x y : ℝ²) (u v : ℝ) (hs : u + v = 1) :
    orient a b (u • x + v • y) = u * orient a b x + v * orient a b y := by
  simp only [orient, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination (a 1 * (b 0 - a 0) - a 0 * (b 1 - a 1)) * hs

/-- An open half-plane together with a single point on its boundary is convex. -/
lemma convex_halfplane_vertex (a b : ℝ²) :
    Convex ℝ {x | 0 < orient a b x ∨ x = b} := by
  rw [convex_iff_forall_pos]
  intro x hx y hy u v hu hv hs
  change 0 < orient a b (u • x + v • y) ∨ u • x + v • y = b
  rcases hx with hx | rfl <;> rcases hy with hy | rfl
  · left
    rw [orient_mix _ _ _ _ _ _ hs]
    exact add_pos (mul_pos hu hx) (mul_pos hv hy)
  · left
    rw [orient_mix _ _ _ _ _ _ hs, orient_refl_right, mul_zero, add_zero]
    exact mul_pos hu hx
  · left
    rw [orient_mix _ _ _ _ _ _ hs, orient_refl_right, mul_zero, zero_add]
    exact mul_pos hv hy
  · right
    rw [← add_smul, hs, one_smul]

lemma not_mem_hull_of_edge {s : Set ℝ²} {a b : ℝ²} (hab : a ≠ b)
    (hs : ∀ x ∈ s, 0 < orient a b x ∨ x = b) : a ∉ convexHull ℝ s := by
  intro ha
  have hh := convexHull_min hs (convex_halfplane_vertex a b) ha
  rcases hh with hh | hh
  · simp only [orient_refl_left, lt_self_iff_false] at hh
  · exact hab hh

variable {α : Type*} [DecidableEq α] {p : α → ℝ²}

/-- Every cup is in convex position. -/
lemma cup_convexIndep (hp : Lower.Regular p) {s : Finset α} (hs : Lower.Cup p s) :
    ConvexIndep (p '' (s : Set α)) := by
  rintro _ ⟨a, ha, rfl⟩ hmem
  by_cases hright : ∃ b ∈ s, p a 0 < p b 0
  · let t := s.filter (fun b ↦ p a 0 < p b 0)
    have ht : t.Nonempty := by
      obtain ⟨b, hb, hab⟩ := hright
      exact ⟨b, Finset.mem_filter.mpr ⟨hb, hab⟩⟩
    obtain ⟨b, hb, hmin⟩ := t.exists_min_image (fun b ↦ p b 0) ht
    have hbs : b ∈ s := (Finset.mem_filter.mp hb).1
    have hab : p a 0 < p b 0 := (Finset.mem_filter.mp hb).2
    apply not_mem_hull_of_edge (b := p b) (fun he ↦ hab.ne (congrArg (fun x : ℝ² ↦ x 0) he)) ?_ hmem
    rintro _ ⟨⟨c, hc, rfl⟩, hca⟩
    by_cases hcb : c = b
    · right; rw [hcb]
    left
    have hca' : p c 0 ≠ p a 0 := fun he ↦ hca (by simp [hp.inj he])
    rcases lt_or_gt_of_ne hca' with hlt | hlt
    · rw [orient_cycle]
      exact hs c hc a ha b hbs hlt hab
    · have hbc : p b 0 < p c 0 :=
        lt_of_le_of_ne (hmin c (Finset.mem_filter.mpr ⟨hc, hlt⟩)) (hp.inj.ne (Ne.symm hcb))
      exact hs a ha b hbs c hc hab hbc
  · have hsub : p '' (s : Set α) \ {p a} ⊆ {x : ℝ² | x 0 < p a 0} := by
      rintro _ ⟨⟨b, hb, rfl⟩, hba⟩
      have hle : p b 0 ≤ p a 0 := le_of_not_gt (fun hh ↦ hright ⟨b, hb, hh⟩)
      exact lt_of_le_of_ne hle (fun hh ↦ hba (by simp [hp.inj hh]))
    have hconv : Convex ℝ {x : ℝ² | x 0 < p a 0} :=
      (convex_Iio (p a 0)).linear_preimage (EuclideanSpace.proj (0 : Fin 2)).toLinearMap
    have hh : p a 0 < p a 0 := convexHull_min hsub hconv hmem
    exact lt_irrefl _ hh

/-- Convex independence pulls back through an injective affine map. -/
lemma convexIndep_of_image (f : ℝ² →ᵃ[ℝ] ℝ²) (hf : Function.Injective f)
    {s : Set ℝ²} (hs : ConvexIndep (f '' s)) : ConvexIndep s := by
  intro a ha hm
  apply hs (f a) ⟨a, ha, rfl⟩
  have hh : f a ∈ f '' convexHull ℝ (s \ {a}) := ⟨a, hm, rfl⟩
  rw [f.image_convexHull] at hh
  apply convexHull_mono (s := f '' (s \ {a})) ?_ hh
  rintro _ ⟨b, ⟨hb, hba⟩, rfl⟩
  exact ⟨⟨b, hb, rfl⟩, fun he ↦ hba (hf he)⟩

/-- Reflection in the horizontal axis exchanges cups and caps. -/
noncomputable def reflect : ℝ² →ₗ[ℝ] ℝ² where
  toFun x := point (x 0) (-x 1)
  map_add' x y := by
    ext i
    fin_cases i
    · rfl
    · change -(x 1 + y 1) = -x 1 + -y 1
      ring
  map_smul' r x := by
    ext i; fin_cases i <;> simp [point]

lemma reflect_injective : Function.Injective reflect := by
  intro x y he
  have h₀ := congrArg (fun z : ℝ² ↦ z 0) he
  have h₁ := congrArg (fun z : ℝ² ↦ z 1) he
  ext i
  fin_cases i
  · exact h₀
  · exact neg_injective h₁

lemma orient_reflect (a b c : ℝ²) :
    orient (reflect a) (reflect b) (reflect c) = -orient a b c := by
  change (b 0 - a 0) * (-c 1 - -a 1) - (c 0 - a 0) * (-b 1 - -a 1) = _
  unfold orient; ring

lemma cap_convexIndep (hp : Lower.Regular p) {s : Finset α} (hs : Lower.Cap p s) :
    ConvexIndep (p '' (s : Set α)) := by
  have hr : Lower.Regular (fun a ↦ reflect (p a)) := by
    refine ⟨hp.inj, ?_⟩
    intro a b c hab hbc
    rw [orient_reflect]
    exact neg_ne_zero.mpr (hp.gp a b c hab hbc)
  have hc : Lower.Cup (fun a ↦ reflect (p a)) s := by
    intro a ha b hb c hc hab hbc
    rw [orient_reflect]
    exact neg_pos.mpr (hs a ha b hb c hc hab hbc)
  apply convexIndep_of_image reflect.toAffineMap reflect_injective
  simpa only [Set.image_image, LinearMap.coe_toAffineMap, Function.comp_def] using cup_convexIndep hr hc

/-- The converse determinant criterion, including coincident-point cases. -/
lemma collinear_of_orient_eq_zero {a b c : ℝ²} (h : orient a b c = 0) :
    Collinear ℝ ({a, b, c} : Set ℝ²) := by
  have hline (r : ℝ) (hc : c = r • (b - a) + a) :
      Collinear ℝ ({a, b, c} : Set ℝ²) := by
    apply (collinear_iff_of_mem (by simp : a ∈ ({a, b, c} : Set ℝ²))).mpr
    refine ⟨b - a, ?_⟩
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨r, hc⟩
  unfold orient at h
  by_cases hb₀ : b 0 - a 0 = 0
  · by_cases hb₁ : b 1 - a 1 = 0
    · have hab : b = a := by
        ext i
        fin_cases i
        · exact sub_eq_zero.mp hb₀
        · exact sub_eq_zero.mp hb₁
      subst b
      simpa only [Set.insert_idem] using collinear_pair ℝ a c
    · apply hline ((c 1 - a 1) / (b 1 - a 1))
      ext i
      fin_cases i
      · change c 0 = (c 1 - a 1) / (b 1 - a 1) * (b 0 - a 0) + a 0
        rw [hb₀, mul_zero, zero_add]
        have hc₀ : c 0 - a 0 = 0 := by
          have hh : (c 0 - a 0) * (b 1 - a 1) = 0 := by rw [hb₀] at h; linarith
          exact (mul_eq_zero.mp hh).resolve_right hb₁
        linarith
      · change c 1 = (c 1 - a 1) / (b 1 - a 1) * (b 1 - a 1) + a 1
        field_simp [hb₁]; ring
  · apply hline ((c 0 - a 0) / (b 0 - a 0))
    ext i
    fin_cases i
    · change c 0 = (c 0 - a 0) / (b 0 - a 0) * (b 0 - a 0) + a 0
      field_simp [hb₀]; ring
    · change c 1 = (c 0 - a 0) / (b 0 - a 0) * (b 1 - a 1) + a 1
      field_simp [hb₀]
      nlinarith [h]

lemma collinear_iff_orient_eq_zero (a b c : ℝ²) :
    Collinear ℝ ({a, b, c} : Set ℝ²) ↔ orient a b c = 0 :=
  ⟨orient_eq_zero_of_collinear, collinear_of_orient_eq_zero⟩

/-- A determinant-preserving horizontal shear. -/
noncomputable def shear (t : ℝ) : ℝ² →ₗ[ℝ] ℝ² where
  toFun x := point (x 0 + t * x 1) (x 1)
  map_add' x y := by
    ext i
    fin_cases i
    · change (x 0 + y 0) + t * (x 1 + y 1) = (x 0 + t * x 1) + (y 0 + t * y 1)
      ring
    · rfl
  map_smul' r x := by
    ext i
    fin_cases i
    · change r * x 0 + t * (r * x 1) = r * (x 0 + t * x 1)
      ring
    · rfl

lemma shear_injective (t : ℝ) : Function.Injective (shear t) := by
  intro x y he
  have h₀ : x 0 + t * x 1 = y 0 + t * y 1 := congrArg (fun z : ℝ² ↦ z 0) he
  have h₁ := congrArg (fun z : ℝ² ↦ z 1) he
  change x 1 = y 1 at h₁
  ext i
  fin_cases i
  · rw [h₁] at h₀
    exact add_right_cancel h₀
  · exact h₁

lemma orient_shear (t : ℝ) (a b c : ℝ²) :
    orient (shear t a) (shear t b) (shear t c) = orient a b c := by
  change (b 0 + t * b 1 - (a 0 + t * a 1)) * (c 1 - a 1) -
    (c 0 + t * c 1 - (a 0 + t * a 1)) * (b 1 - a 1) = _
  unfold orient; ring

omit [DecidableEq α] in
/-- A finite general-position family admits an injective x-projection after a shear. -/
lemma exists_regular_shear [Fintype α] (hp : Function.Injective p)
    (hg : NonTrilinear (Set.range p)) :
    ∃ t : ℝ, Lower.Regular (fun a ↦ shear t (p a)) := by
  obtain ⟨t, ht⟩ := Lower.finite_upper
    (fun ab : α × α ↦ (p ab.2 0 - p ab.1 0) / (p ab.1 1 - p ab.2 1))
  refine ⟨t, ?_, ?_⟩
  · intro a b he
    change p a 0 + t * p a 1 = p b 0 + t * p b 1 at he
    by_cases hy : p a 1 = p b 1
    · apply hp
      ext i
      fin_cases i
      · rw [hy] at he
        exact add_right_cancel he
      · exact hy
    · have hh := ht (a, b)
      have heq : t = (p b 0 - p a 0) / (p a 1 - p b 1) := by
        apply (eq_div_iff (sub_ne_zero.mpr hy)).mpr
        nlinarith [he]
      exact False.elim (hh.ne heq.symm)
  · intro a b c hab hbc hzero
    rw [orient_shear] at hzero
    have hab' : p a ≠ p b := by
      intro he
      have hh : shear t (p a) 0 = shear t (p b) 0 := congrArg (fun x : ℝ² ↦ shear t x 0) he
      exact hab.ne hh
    have hbc' : p b ≠ p c := by
      intro he
      exact hbc.ne (congrArg (fun x : ℝ² ↦ shear t x 0) he)
    have hac' : p a ≠ p c := by
      intro he
      exact (hab.trans hbc).ne (congrArg (fun x : ℝ² ↦ shear t x 0) he)
    exact hg ⟨a, rfl⟩ ⟨b, rfl⟩ ⟨c, rfl⟩ hab' hbc' hac' (collinear_of_orient_eq_zero hzero)

end Erdos107.Upper
