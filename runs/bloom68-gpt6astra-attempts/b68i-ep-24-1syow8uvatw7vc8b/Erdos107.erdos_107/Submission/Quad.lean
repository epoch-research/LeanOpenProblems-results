import FormalConjecturesUtil

/-!
# Five points contain a convex quadrilateral

An elementary oriented-area proof, together with the sharp four-point counterexample.
This file imports only the common utilities and is independent of `Submission.Spec`.
-/

open EuclideanGeometry

namespace Erdos107.Quad

/-- Twice the signed area of a triangle. -/
noncomputable def area (a b c : ℝ²) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

lemma area_rotate (a b c : ℝ²) : area b c a = area a b c := by
  unfold area
  ring

lemma area_swap (a b c : ℝ²) : area b a c = -area a b c := by
  unfold area
  ring

@[simp] lemma area_self_left (a b : ℝ²) : area a a b = 0 := by simp [area]
@[simp] lemma area_self_right (a b : ℝ²) : area a b b = 0 := by unfold area; ring
@[simp] lemma area_self_outer (a b : ℝ²) : area a b a = 0 := by simp [area]

lemma area_eq_zero_of_collinear {a b c : ℝ²}
    (h : Collinear ℝ ({a, b, c} : Set ℝ²)) : area a b c = 0 := by
  by_cases hab : a = b
  · subst b; simp
  have hm := h.mem_affineSpan_of_mem_of_ne
    (by simp : a ∈ ({a, b, c} : Set ℝ²))
    (by simp : b ∈ ({a, b, c} : Set ℝ²))
    (by simp : c ∈ ({a, b, c} : Set ℝ²)) hab
  obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hm
  simp [area, AffineMap.lineMap_apply_module']
  ring

lemma collinear_of_area_eq_zero {a b c : ℝ²} (h : area a b c = 0) :
    Collinear ℝ ({a, b, c} : Set ℝ²) := by
  by_cases h0 : b 0 - a 0 = 0
  · by_cases h1 : b 1 - a 1 = 0
    · have hab : a = b := by
        ext i
        fin_cases i <;> dsimp <;> linarith
      subst b
      simpa using collinear_pair ℝ a c
    · have hm : c ∈ affineSpan ℝ ({a, b} : Set ℝ²) := by
        apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
        refine ⟨(c 1 - a 1) / (b 1 - a 1), ?_⟩
        ext i
        fin_cases i
        · simp [AffineMap.lineMap_apply_module']
          have hc : c 0 - a 0 = 0 := by
            unfold area at h
            rw [h0, zero_mul, zero_sub, neg_eq_zero] at h
            exact (mul_eq_zero.mp h).resolve_left h1
          rw [h0, mul_zero, zero_add]
          exact (sub_eq_zero.mp hc).symm
        · simp [AffineMap.lineMap_apply_module']
          field_simp [h1]
          ring
      have hh := collinear_insert_of_mem_affineSpan_pair hm
      convert hh using 1
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
  · have hm : c ∈ affineSpan ℝ ({a, b} : Set ℝ²) := by
      apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
      refine ⟨(c 0 - a 0) / (b 0 - a 0), ?_⟩
      ext i
      fin_cases i
      · simp [AffineMap.lineMap_apply_module']
        field_simp [h0]
        ring
      · simp [AffineMap.lineMap_apply_module']
        unfold area at h
        field_simp [h0]
        nlinarith
    have hh := collinear_insert_of_mem_affineSpan_pair hm
    convert hh using 1
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto

lemma area_ne_zero_of_not_collinear {a b c : ℝ²}
    (h : ¬Collinear ℝ ({a, b, c} : Set ℝ²)) : area a b c ≠ 0 :=
  fun hz => h (collinear_of_area_eq_zero hz)

lemma area_combo (a b x y : ℝ²) {u v : ℝ} (huv : u + v = 1) :
    area a b (u • x + v • y) = u * area a b x + v * area a b y := by
  have hv : v = 1 - u := by linarith
  rw [hv]
  simp [area]
  ring

lemma convex_area_halfplane (a b : ℝ²) (r : ℝ) :
    Convex ℝ {x : ℝ² | 0 ≤ area a b x * r} := by
  intro x hx y hy u v hu hv huv
  change 0 ≤ area a b (u • x + v • y) * r
  rw [area_combo a b x y huv, add_mul, mul_assoc, mul_assoc]
  exact add_nonneg (mul_nonneg hu hx) (mul_nonneg hv hy)

lemma area_nonneg_of_mem_triangle {a b c x : ℝ²}
    (hx : x ∈ convexHull ℝ ({a, b, c} : Set ℝ²)) :
    0 ≤ area a b x * area a b c := by
  apply convexHull_min (t := {x : ℝ² | 0 ≤ area a b x * area a b c})
    ?_ (convex_area_halfplane a b (area a b c)) hx
  intro y hy
  rcases hy with rfl | rfl | rfl
  · simp
  · simp
  · change (0 : ℝ) ≤ _ * _
    exact mul_self_nonneg _

/-- Product of the four oriented triangle areas of four points. -/
noncomputable def quad (a b c d : ℝ²) : ℝ :=
  area a b c * area a b d * area a c d * area b c d

lemma triangle_rotate (a b c : ℝ²) :
    ({b, c, a} : Set ℝ²) = {a, b, c} := by
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- A point in the other three points' hull forces the four-area product to be nonpositive. -/
lemma quad_nonpos_of_mem_triangle {a b c d : ℝ²}
    (hx : a ∈ convexHull ℝ ({b, c, d} : Set ℝ²)) : quad a b c d ≤ 0 := by
  have h₁ := area_nonneg_of_mem_triangle hx
  have h₂ := area_nonneg_of_mem_triangle (a := c) (b := d) (c := b)
    (x := a) (by simpa only [triangle_rotate] using hx)
  have h₃ := area_nonneg_of_mem_triangle (a := d) (b := b) (c := c)
    (x := a) (by simpa only [triangle_rotate] using hx)
  rw [area_rotate a b c] at h₁
  rw [area_rotate a c d, area_rotate b c d] at h₂
  rw [area_rotate c d b, area_rotate b c d] at h₃
  rw [area_rotate a d b, area_rotate b a d, area_swap a b d] at h₃
  by_contra hn
  have hp : 0 < quad a b c d := lt_of_not_ge hn
  have hw : area b c d ≠ 0 := by
    intro he
    simp [quad, he] at hp
  have hprod := mul_nonneg (mul_nonneg h₁ h₂) h₃
  have heq : (area a b c * area b c d * (area a c d * area b c d)) *
      (-area a b d * area b c d) = -(quad a b c d * (area b c d)^2) := by
    unfold quad
    ring
  rw [heq] at hprod
  have := mul_pos hp (sq_pos_of_ne_zero hw)
  linarith

lemma quad_rotate (a b c d : ℝ²) : quad b c d a = quad a b c d := by
  unfold quad
  rw [area_rotate a b c, area_rotate a b d, area_rotate a c d]
  ring

lemma four_rotate (a b c d : ℝ²) :
    ({b, c, d, a} : Set ℝ²) = {a, b, c, d} := by
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

lemma convexIndep_of_quad_pos {a b c d : ℝ²} (h : 0 < quad a b c d) :
    ConvexIndep ({a, b, c, d} : Set ℝ²) := by
  have first : ∀ a b c d : ℝ², 0 < quad a b c d →
      a ∉ convexHull ℝ (({a, b, c, d} : Set ℝ²) \ {a}) := by
    intro a b c d hp hm
    have hm' : a ∈ convexHull ℝ ({b, c, d} : Set ℝ²) := by
      apply convexHull_mono (s := ({a, b, c, d} : Set ℝ²) \ {a}) ?_ hm
      intro x hx
      simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      tauto
    exact (not_lt_of_ge (quad_nonpos_of_mem_triangle hm')) hp
  intro x hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact first _ _ _ _ h
  · have hh := first x c d a (by rwa [quad_rotate])
    rw [four_rotate a x c d] at hh
    exact hh
  · have hh := first x d a b (by rwa [quad_rotate, quad_rotate])
    rw [four_rotate b x d a, four_rotate a b x d] at hh
    exact hh
  · have hh := first x a b c (by rwa [quad_rotate, quad_rotate, quad_rotate])
    rw [four_rotate c x a b, four_rotate b c x a, four_rotate a b c x] at hh
    exact hh

lemma hasConvexNGon_of_quad_pos {P : Set ℝ²} {a b c d : ℝ²}
    (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hd : d ∈ P)
    (h : 0 < quad a b c d) : HasConvexNGon 4 P := by
  classical
  have hab : a ≠ b := by intro he; subst b; simp [quad] at h
  have hac : a ≠ c := by intro he; subst c; simp [quad] at h
  have had : a ≠ d := by intro he; subst d; simp [quad] at h
  have hbc : b ≠ c := by intro he; subst c; simp [quad] at h
  have hbd : b ≠ d := by intro he; subst d; simp [quad] at h
  have hcd : c ≠ d := by intro he; subst d; simp [quad] at h
  refine ⟨{a, b, c, d}, by simp [hab, hac, had, hbc, hbd, hcd], ?_, ?_⟩
  · intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  · simpa only [Finset.coe_insert, Finset.coe_singleton] using convexIndep_of_quad_pos h

/-- The product over the five quadruples is the square of the product over the ten triples. -/
lemma five_quad_pos (p : Fin 5 → ℝ²)
    (ha : ∀ i j k : Fin 5, i < j → j < k → area (p i) (p j) (p k) ≠ 0) :
    0 < quad (p 0) (p 1) (p 2) (p 3) ∨
    0 < quad (p 0) (p 1) (p 2) (p 4) ∨
    0 < quad (p 0) (p 1) (p 3) (p 4) ∨
    0 < quad (p 0) (p 2) (p 3) (p 4) ∨
    0 < quad (p 1) (p 2) (p 3) (p 4) := by
  have hprod : 0 <
      (quad (p 0) (p 1) (p 2) (p 3) * quad (p 0) (p 1) (p 2) (p 4)) *
      (quad (p 0) (p 1) (p 3) (p 4) * quad (p 0) (p 2) (p 3) (p 4)) *
      quad (p 1) (p 2) (p 3) (p 4) := by
    have heq :
        (quad (p 0) (p 1) (p 2) (p 3) * quad (p 0) (p 1) (p 2) (p 4)) *
        (quad (p 0) (p 1) (p 3) (p 4) * quad (p 0) (p 2) (p 3) (p 4)) *
        quad (p 1) (p 2) (p 3) (p 4) =
        (area (p 0) (p 1) (p 2) * area (p 0) (p 1) (p 3) *
        area (p 0) (p 1) (p 4) * area (p 0) (p 2) (p 3) *
        area (p 0) (p 2) (p 4) * area (p 0) (p 3) (p 4) *
        area (p 1) (p 2) (p 3) * area (p 1) (p 2) (p 4) *
        area (p 1) (p 3) (p 4) * area (p 2) (p 3) (p 4))^2 := by
      unfold quad
      ring
    rw [heq]
    apply sq_pos_of_ne_zero
    repeat' apply mul_ne_zero
    all_goals exact ha _ _ _ (by decide) (by decide)
  by_contra hn
  push Not at hn
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hn
  have hnonpos := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (mul_nonneg_of_nonpos_of_nonpos h₁ h₂)
      (mul_nonneg_of_nonpos_of_nonpos h₃ h₄)) h₅
  exact (not_lt_of_ge hnonpos) hprod

/-- Any five planar points with no three collinear contain a convex quadrilateral. -/
theorem five_points (pts : Finset ℝ²) (hcard : pts.card = 5)
    (hnt : NonTrilinear (pts : Set ℝ²)) : HasConvexNGon 4 pts := by
  classical
  let e : pts ≃ Fin 5 := pts.equivFinOfCardEq hcard
  let p : Fin 5 → ℝ² := fun i => (e.symm i).val
  have hp : Function.Injective p := Subtype.val_injective.comp e.symm.injective
  have hm (i : Fin 5) : p i ∈ (pts : Set ℝ²) := (e.symm i).property
  have ha : ∀ i j k : Fin 5, i < j → j < k → area (p i) (p j) (p k) ≠ 0 := by
    intro i j k hij hjk
    apply area_ne_zero_of_not_collinear
    exact hnt (hm i) (hm j) (hm k) (hp.ne hij.ne) (hp.ne hjk.ne)
      (hp.ne (hij.trans hjk).ne)
  rcases five_quad_pos p ha with h | h | h | h | h
  all_goals exact hasConvexNGon_of_quad_pos (hm _) (hm _) (hm _) (hm _) h

/-- The three outer vertices and a point strictly inside their triangle. -/
def outerA : ℝ² := !₂[0, 0]
/-- Second outer vertex. -/
def outerB : ℝ² := !₂[4, 0]
/-- Third outer vertex. -/
def outerC : ℝ² := !₂[0, 4]
/-- The interior point `(1, 1)`. -/
def innerPoint : ℝ² := !₂[1, 1]

/-- The explicit configuration `{(0,0), (4,0), (0,4), (1,1)}`. -/
noncomputable def counterexample : Finset ℝ² := {outerA, outerB, outerC, innerPoint}

lemma point_eq_iff (a b : ℝ²) : a = b ↔ a 0 = b 0 ∧ a 1 = b 1 := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨h₀, h₁⟩
    ext i
    fin_cases i
    · exact h₀
    · exact h₁

lemma counterexample_card : counterexample.card = 4 := by
  classical
  norm_num [counterexample, point_eq_iff, outerA, outerB, outerC, innerPoint]

lemma counterexample_nonTrilinear : NonTrilinear (counterexample : Set ℝ²) := by
  intro a ha b hb c hc hab hbc hac hcol
  have hz := area_eq_zero_of_collinear hcol
  simp only [counterexample, Finset.mem_coe, Finset.mem_insert,
    Finset.mem_singleton] at ha hb hc
  rcases ha with rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl | rfl <;>
    norm_num [area, outerA, outerB, outerC, innerPoint] at *

lemma innerPoint_mem_triangle :
    innerPoint ∈ convexHull ℝ ({outerA, outerB, outerC} : Set ℝ²) := by
  let T : Set ℝ² := {outerA, outerB, outerC}
  have hA : outerA ∈ convexHull ℝ T := subset_convexHull ℝ T (by simp [T])
  have hB : outerB ∈ convexHull ℝ T := subset_convexHull ℝ T (by simp [T])
  have hC : outerC ∈ convexHull ℝ T := subset_convexHull ℝ T (by simp [T])
  have hM : (1 / 2 : ℝ) • outerB + (1 / 2 : ℝ) • outerC ∈ convexHull ℝ T :=
    (convex_convexHull ℝ T) hB hC (by norm_num) (by norm_num) (by norm_num)
  have hI : (1 / 2 : ℝ) • outerA +
      (1 / 2 : ℝ) • ((1 / 2 : ℝ) • outerB + (1 / 2 : ℝ) • outerC) ∈
      convexHull ℝ T :=
    (convex_convexHull ℝ T) hA hM (by norm_num) (by norm_num) (by norm_num)
  have heq : (1 / 2 : ℝ) • outerA +
      (1 / 2 : ℝ) • ((1 / 2 : ℝ) • outerB + (1 / 2 : ℝ) • outerC) = innerPoint := by
    ext i
    fin_cases i <;> norm_num [outerA, outerB, outerC, innerPoint]
  rw [heq] at hI
  exact hI

lemma counterexample_not_convexIndep : ¬ConvexIndep (counterexample : Set ℝ²) := by
  intro h
  apply h innerPoint (by simp [counterexample])
  apply convexHull_mono (s := ({outerA, outerB, outerC} : Set ℝ²)) ?_
    innerPoint_mem_triangle
  intro x hx
  rcases hx with rfl | rfl | rfl <;>
    norm_num [counterexample, point_eq_iff, outerA, outerB, outerC, innerPoint]

lemma counterexample_no_quad : ¬HasConvexNGon 4 (counterexample : Set ℝ²) := by
  rintro ⟨S, hcard, hsub, hconv⟩
  have heq : S = counterexample := Finset.eq_of_subset_of_card_le
    (Finset.coe_subset.mp hsub) (by rw [counterexample_card, hcard])
  exact counterexample_not_convexIndep (heq ▸ hconv)

/-- Four points in general position need not contain a convex quadrilateral. -/
theorem four_point_counterexample : ∃ pts : Finset ℝ²,
    pts.card = 4 ∧ NonTrilinear (pts : Set ℝ²) ∧ ¬HasConvexNGon 4 pts :=
  ⟨counterexample, counterexample_card, counterexample_nonTrilinear, counterexample_no_quad⟩


/-- Planar convex independence is determined by subsets of at most four points. -/
theorem convexIndep_of_small_subsets (P : Set ℝ²)
    (h : ∀ T : Finset ℝ², (T : Set ℝ²) ⊆ P → T.card ≤ 4 → ConvexIndep T) :
    ConvexIndep P := by
  classical
  intro x hx hmem
  let T := Caratheodory.minCardFinsetOfMemConvexHull hmem
  have hsub : (T : Set ℝ²) ⊆ P \ {x} :=
    Caratheodory.minCardFinsetOfMemConvexHull_subseteq hmem
  have hind : AffineIndependent ℝ ((↑) : T → ℝ²) :=
    Caratheodory.affineIndependent_minCardFinsetOfMemConvexHull hmem
  have hdim : Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : T → ℝ²))) ≤ 2 := by
    simpa using (Submodule.finrank_le (vectorSpan ℝ (Set.range ((↑) : T → ℝ²))))
  have hcard : T.card ≤ 3 := by
    have hc := hind.card_le_finrank_succ
    simp only [Fintype.card_coe] at hc
    omega
  have hi : ConvexIndep (↑(insert x T) : Set ℝ²) := h (insert x T)
    (by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hx
      · exact (hsub hy).1)
    (le_trans (Finset.card_insert_le x T) (by omega))
  apply hi x (by simp)
  apply convexHull_mono (s := (T : Set ℝ²)) ?_
    (Caratheodory.mem_minCardFinsetOfMemConvexHull hmem)
  intro y hy
  exact ⟨by simp [hy], (hsub hy).2⟩

/-- Convex independence is inherited by subsets. -/
theorem convexIndep_mono {P Q : Set ℝ²} (hPQ : P ⊆ Q)
    (hQ : ConvexIndep Q) : ConvexIndep P := by
  intro x hx hmem
  apply hQ x (hPQ hx)
  exact convexHull_mono (s := P \ {x}) (t := Q \ {x})
    (fun y hy => ⟨hPQ hy.1, hy.2⟩) hmem

/-- For a finite set with at least four points, it suffices to check the four-subsets. -/
theorem convexIndep_iff_four_subsets (P : Finset ℝ²) (hcard : 4 ≤ P.card) :
    ConvexIndep (P : Set ℝ²) ↔
      ∀ T : Finset ℝ², T ⊆ P → T.card = 4 → ConvexIndep T := by
  constructor
  · intro h T hTP _
    exact convexIndep_mono (Finset.coe_subset.mpr hTP) h
  · intro h
    apply convexIndep_of_small_subsets
    intro T hTP hTcard
    obtain ⟨U, hTU, hUP, hUcard⟩ :=
      Finset.exists_subsuperset_card_eq (Finset.coe_subset.mp hTP) hTcard hcard
    exact convexIndep_mono (Finset.coe_subset.mpr hTU) (h U hUP hUcard)

/-- The nonconvex color cannot be homogeneous on five points in general position. -/
theorem convexIndep_of_homogeneous_four_subsets (P : Finset ℝ²)
    (hcard : 5 ≤ P.card) (hnt : NonTrilinear (P : Set ℝ²))
    (h : (∀ T : Finset ℝ², T ⊆ P → T.card = 4 → ConvexIndep T) ∨
      (∀ T : Finset ℝ², T ⊆ P → T.card = 4 → ¬ConvexIndep T)) :
    ConvexIndep (P : Set ℝ²) := by
  rcases h with h | h
  · exact (convexIndep_iff_four_subsets P (by omega)).mpr h
  · obtain ⟨S, hSP, hScard⟩ := Finset.exists_subset_card_eq hcard
    obtain ⟨T, hTcard, hTS, hT⟩ :=
      five_points S hScard (hnt.mono (Finset.coe_subset.mpr hSP))
    exact False.elim (h T ((Finset.coe_subset.mp hTS).trans hSP) hTcard hT)

/-- The geometric part of the Ramsey proof of the existence theorem. -/
theorem hasConvexNGon_of_homogeneous_four_subsets {n : ℕ}
    (P S : Finset ℝ²) (hSP : S ⊆ P) (hn : n ≤ S.card) (hfive : 5 ≤ S.card)
    (hnt : NonTrilinear (P : Set ℝ²))
    (h : (∀ T : Finset ℝ², T ⊆ S → T.card = 4 → ConvexIndep T) ∨
      (∀ T : Finset ℝ², T ⊆ S → T.card = 4 → ¬ConvexIndep T)) :
    HasConvexNGon n (P : Set ℝ²) := by
  have hS := convexIndep_of_homogeneous_four_subsets S hfive
    (hnt.mono (Finset.coe_subset.mpr hSP)) h
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hn
  exact ⟨T, hTcard, Finset.coe_subset.mpr (hTS.trans hSP),
    convexIndep_mono (Finset.coe_subset.mpr hTS) hS⟩

/-- Avoiding an n-gon can be checked by finding a nonconvex quadruple in each n-subset. -/
theorem no_convex_ngon_iff_four_obstructions {n : ℕ} (hn : 4 ≤ n)
    (P : Finset ℝ²) : ¬HasConvexNGon n (P : Set ℝ²) ↔
      ∀ S : Finset ℝ², S ⊆ P → S.card = n →
        ∃ T : Finset ℝ², T ⊆ S ∧ T.card = 4 ∧ ¬ConvexIndep T := by
  classical
  constructor
  · intro h S hSP hS
    have hnc : ¬ConvexIndep (S : Set ℝ²) := by
      intro hc
      exact h ⟨S, hS, Finset.coe_subset.mpr hSP, hc⟩
    rw [convexIndep_iff_four_subsets S (by omega)] at hnc
    push Not at hnc
    exact hnc
  · intro h hpoly
    obtain ⟨S, hS, hSP, hc⟩ := hpoly
    obtain ⟨T, hTS, _, hnc⟩ := h S (Finset.coe_subset.mp hSP) hS
    exact hnc (convexIndep_mono (Finset.coe_subset.mpr hTS) hc)

end Erdos107.Quad
