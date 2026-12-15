import Submission.Cover

/-! # A cutting for the negative locus of a quadratic form

Use a general-position sample to cut space into chambers. Only the chambers
meeting the null quadric in their strict interior contribute to the good
cover; all other chambers meeting the negative locus can be discarded as
unions of toxic cones.
-/

noncomputable section
namespace Erdos1083.Cut
open Module Finset Filter

variable {n m : ℕ} {δ η : ℝ} {D : Type} [AddCommGroup D] [Module ℝ D]

open scoped Classical in
private def Samples (n m : ℕ) (δ η : ℝ) (D : Type) [AddCommGroup D] [Module ℝ D] : Prop :=
  ∀ Y : Finset (Dual ℝ D), Y.Nonempty →
    (∀ x : D, x ≠ 0 → ((Y.filter fun y => y x = 0).card : ℝ) ≤ η * Y.card) →
    ∃ f : Fin m → Dual ℝ D, (∀ i, f i ∈ Y) ∧ GP f ∧
      ∀ v : Fin (n + 1) → D, LinearIndependent ℝ v →
        (∀ j, n ≤ #{i | f i (v j) = 0}) → (∀ i, ¬ Cross v (f i)) →
        ((Y.filter (Cross v)).card : ℝ) ≤ (Y.card : ℝ) / (m : ℝ) ^ (1 - δ)

/-- Transport the sample along a change of coordinates, keeping both the
sample size and the concentration threshold fixed. -/
private lemma samples_of_equiv {E : Type} [AddCommGroup E] [Module ℝ E]
    (e : E ≃ₗ[ℝ] D) (h : Samples n m δ η E) : Samples n m δ η D := by
  classical
  intro Y hY hlow
  let F := e.dualMap.toEquiv.toEmbedding
  have hlow' (x : E) (hx : x ≠ 0) :
      (((Y.map F).filter fun y => y x = 0).card : ℝ) ≤ η * (Y.map F).card := by
    rw [filter_map, card_map, card_map]
    exact hlow (e x) (e.map_eq_zero_iff.not.mpr hx)
  obtain ⟨g, hgY, hg, hcross⟩ := h (Y.map F) hY.map hlow'
  refine ⟨fun i => e.dualMap.symm (g i), ?_, ?_, ?_⟩
  · intro i
    obtain ⟨y, hy, he⟩ := mem_map.mp (hgY i)
    change e.dualMap y = g i at he
    change e.dualMap.symm (g i) ∈ Y
    rwa [← he, e.dualMap.symm_apply_apply]
  · intro S hS
    exact (hg S (hS.trans_eq e.finrank_eq.symm)).map' _ e.dualMap.symm.ker
  · intro v hv hr hmiss
    have hc := hcross (e.symm ∘ v) (hv.map' _ e.symm.ker) hr hmiss
    have he : Y.filter (Cross (e.symm ∘ v) ∘ F) = Y.filter (Cross v) := by
      apply filter_congr
      intro y _
      simp [F, Cross]
    rwa [filter_map, card_map, card_map, he] at hc

private lemma uniform_sampling (n : ℕ) (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∃ η : ℝ, 0 < η ∧
      ∀ {D : Type} [AddCommGroup D] [Module ℝ D] [FiniteDimensional ℝ D],
        finrank ℝ D = n + 1 → Samples n m δ η D := by
  let E := Fin (n + 1) → ℝ
  have hE : finrank ℝ E = n + 1 := by rw [finrank_pi, Fintype.card_fin]
  filter_upwards [sampling hE hδ] with m hm
  obtain ⟨η, hη, hs⟩ := hm
  refine ⟨η, hη, ?_⟩
  intro D _ _ _ hd
  exact samples_of_equiv (LinearEquiv.ofFinrankEq E D (hE.trans hd.symm)) hs

private def face (v : Fin (n + 1) → D) (j : Fin (n + 1)) : Set D :=
  {x | ∃ c : Fin (n + 1) → ℝ, c j = 0 ∧ ∑ i, c i • v i = x}

private lemma face_toxic (hd : finrank ℝ D = n + 1) (B : LinearMap.BilinForm ℝ D)
    {v : Fin (n + 1) → D} (hv : LinearIndependent ℝ v) (j : Fin (n + 1)) :
    Toxic n B (face v j) := by
  let b := basisOfLinearIndependentOfCardEqFinrank hv (by simp [hd])
  have hb : ⇑b = v := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  refine Or.inl ⟨b.coord j, ?_, ?_⟩
  · intro h
    have := LinearMap.congr_fun h (b j)
    simp [Basis.coord_apply] at this
  · rintro _ ⟨c, hc, rfl⟩
    rw [← hb]
    simp [map_sum, Basis.coord_apply, Finsupp.single_apply, hc]

/-- On a full-dimensional simplicial cone a nonzero form vanishing at an
interior point must take both signs on the rays. -/
private lemma cross_of_pos (hd : finrank ℝ D = n + 1) {v : Fin (n + 1) → D}
    (hv : LinearIndependent ℝ v) {y : Dual ℝ D} (hy : y ≠ 0) {x : D}
    (hx : Pos v x) (hz : y x = 0) : Cross v y := by
  obtain ⟨c, hc, rfl⟩ := hx
  simp only [map_sum, map_smul, smul_eq_mul] at hz
  obtain ⟨k, hk⟩ : ∃ k, y (v k) ≠ 0 := by
    by_contra! h
    let b := basisOfLinearIndependentOfCardEqFinrank hv (by simp [hd])
    have hb : ⇑b = v := coe_basisOfLinearIndependentOfCardEqFinrank _ _
    exact hy (b.ext fun i => by rw [hb]; exact h i)
  constructor
  · by_contra! h
    have hneg : ∑ i, c i * y (v i) < 0 :=
      sum_neg' (fun i _ => mul_nonpos_of_nonneg_of_nonpos (hc i).le (h i))
        ⟨k, mem_univ _, mul_neg_of_pos_of_neg (hc k) (lt_of_le_of_ne (h k) hk)⟩
    exact hneg.ne hz
  · by_contra! h
    have hpos : 0 < ∑ i, c i * y (v i) :=
      sum_pos' (fun i _ => mul_nonneg (hc i).le (h i))
        ⟨k, mem_univ _, mul_pos (hc k) (lt_of_le_of_ne (h k) hk.symm)⟩
    exact hpos.ne' hz

private def nnCone (v : Fin (n + 1) → D) : Set D :=
  {x | ∃ c : Fin (n + 1) → ℝ, (∀ j, 0 ≤ c j) ∧ ∑ j, c j • v j = x}

/-- If a chamber misses the null quadric and contains a strictly negative
point, then even its closed cones have nonpositive quadratic form. Otherwise
an open segment inside the chamber would hit the null quadric. -/
private lemma nnCone_toxic {B : LinearMap.BilinForm ℝ D} {f : Fin m → Dual ℝ D}
    {p : Fin m → Bool} {x : D} (hx : B x x < 0) (hs : HasSign f p x)
    (hz : p ∉ signs f {u | B u u = 0}) {v : Fin (n + 1) → D}
    (hv : ∀ j i, if p i then 0 ≤ f i (v j) else f i (v j) ≤ 0) :
    Toxic n B (nnCone v) := by
  refine Or.inr ⟨v, ?_, fun _ h => h⟩
  intro c hc
  let z := ∑ j, c j • v j
  change B z z ≤ 0
  by_contra! h
  let w (t : ℝ) := (1 - t) • x + t • z
  have hcont : Continuous (fun t => B (w t) (w t)) := by
    simp only [w, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    fun_prop
  have hmid : 0 ∈ Set.Ioo (B (w 0) (w 0)) (B (w 1) (w 1)) :=
    ⟨by simpa [w] using hx, by simpa [w] using h⟩
  obtain ⟨t, ht, he⟩ := intermediate_value_Ioo zero_le_one hcont.continuousOn hmid
  apply hz
  simp only [signs, mem_filter, mem_univ, true_and]
  refine ⟨w t, he, ?_⟩
  intro i
  simp only [w, z, map_add, map_smul, map_sum, smul_eq_mul]
  split
  · rename_i hi
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht.2) (by simpa [hi] using hs i))
      (mul_nonneg ht.1.le (sum_nonneg fun j _ =>
        mul_nonneg (hc j) (by simpa [hi] using hv j i)))
  · rename_i hi
    exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (sub_pos.mpr ht.2)
      (by simpa [hi] using hs i)) (mul_nonpos_of_nonneg_of_nonpos ht.1.le
      (sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hc j) (by simpa [hi] using hv j i)))

open scoped Classical in
/-- Potential exceptions: the sample hyperplanes, and for every simplicial
cone in every chamber, its coordinate hyperplanes and the closed cone itself.
We will only discard members of this list that are toxic. -/
private def candidates (f : Fin m → Dual ℝ D)
    (U : (Fin m → Bool) → Finset (Fin (n + 1) → D)) : Finset (Set D) :=
  (univ.image fun i => {x | f i x = 0}) ∪
    (univ.biUnion U).biUnion fun v => insert (nnCone v) (univ.image (face v))

private def toxicBudget (n m : ℕ) : ℕ :=
  m + 2 ^ m * ((n + 1).factorial * 2 ^ m) * (n + 2)

private lemma candidates_card {f : Fin m → Dual ℝ D}
    {U : (Fin m → Bool) → Finset (Fin (n + 1) → D)}
    (hU : ∀ p, #(U p) ≤ (n + 1).factorial * #(Zone.cubes (signs f Set.univ) univ p n)) :
    #(candidates f U) ≤ toxicBudget n m := by
  classical
  have hV : #(univ.biUnion U) ≤ 2 ^ m * ((n + 1).factorial * 2 ^ m) := by
    refine (card_biUnion_le_card_mul univ U ((n + 1).factorial * 2 ^ m) ?_).trans_eq ?_
    · intro p _
      refine (hU p).trans (Nat.mul_le_mul_left _ ((card_le_univ _).trans_eq ?_))
      simp [Fintype.card_finset]
    · simp
  unfold candidates toxicBudget
  refine (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans_eq (by simp)) ?_)
  refine (card_biUnion_le_card_mul _ _ (n + 2) ?_).trans (Nat.mul_le_mul_right _ hV)
  intro v _
  exact (card_insert_le _ _).trans (Nat.succ_le_succ (card_image_le.trans_eq (by simp)))

open scoped Classical in
/-- The geometric part of the cutting: the good pieces are charged only to
cubes of sign patterns realized on the null quadric. -/
private lemma cover_of_sample [FiniteDimensional ℝ D] (hd : finrank ℝ D = n + 1)
    (hm : n + 1 ≤ m) (B : LinearMap.BilinForm ℝ D) (Y : Finset (Dual ℝ D))
    (hY : ∀ y ∈ Y, y ≠ 0) {f : Fin m → Dual ℝ D} (hfY : ∀ i, f i ∈ Y) (hf : GP f)
    (hc : ∀ v : Fin (n + 1) → D, LinearIndependent ℝ v →
      (∀ j, n ≤ #{i | f i (v j) = 0}) → (∀ i, ¬ Cross v (f i)) →
      ((Y.filter (Cross v)).card : ℝ) ≤ (Y.card : ℝ) / (m : ℝ) ^ (1 - δ)) :
    ∃ C T : Finset (Set D),
      #C ≤ (n + 1).factorial *
        ∑ p ∈ signs f {x | B x x = 0}, #(Zone.cubes (signs f Set.univ) univ p n) ∧
      #T ≤ toxicBudget n m ∧ (∀ R ∈ T, Toxic n B R) ∧
      (∀ x, B x x < 0 → (∃ R ∈ T, x ∈ R) ∨ ∃ R ∈ C, x ∈ R) ∧
      ∀ R ∈ C, ((Y.filter fun y => ∃ x ∈ R, y x = 0).card : ℝ) ≤
        (Y.card : ℝ) / (m : ℝ) ^ (1 - δ) := by
  choose U hcard hlist hcov using cones hd hf (by simpa using hm)
  let Z := signs f {x | B x x = 0}
  let C := (Z.biUnion U).image fun v => {x | Pos v x}
  let T := (candidates f U).filter (Toxic n B)
  refine ⟨C, T, ?_, (card_filter_le _ _).trans (candidates_card hcard),
    fun _ h => (mem_filter.mp h).2, ?_, ?_⟩
  · refine card_image_le.trans (card_biUnion_le.trans ?_)
    rw [mul_sum]
    exact sum_le_sum fun p _ => hcard p
  · intro x hx
    by_cases hz : ∃ i, f i x = 0
    · obtain ⟨i, hi⟩ := hz
      refine Or.inl ⟨{z | f i z = 0}, mem_filter.mpr ⟨?_, ?_⟩, hi⟩
      · exact mem_union.mpr (.inl (mem_image_of_mem _ (mem_univ i)))
      · exact Or.inl ⟨f i, hY _ (hfY i), fun _ h => h⟩
    let p := fun i => decide (0 < f i x)
    have hs : HasSign f p x := by
      intro i
      simp only [p, decide_eq_true_eq]
      split
      · assumption
      · rename_i hi
        exact lt_of_le_of_ne (not_lt.mp hi) (fun h => hz ⟨i, h⟩)
    obtain ⟨v, hv, c, hcn, he⟩ := hcov p x hs
    obtain ⟨hli, hw, -⟩ := hlist p v hv
    have hV : v ∈ univ.biUnion U := mem_biUnion.mpr ⟨p, mem_univ _, hv⟩
    by_cases hp : p ∈ Z
    · by_cases hpos : ∀ j, 0 < c j
      · exact Or.inr ⟨{u | Pos v u}, mem_image.mpr ⟨v, mem_biUnion.mpr ⟨p, hp, hv⟩, rfl⟩,
          c, hpos, he⟩
      push Not at hpos
      obtain ⟨j, hj⟩ := hpos
      refine Or.inl ⟨face v j, mem_filter.mpr ⟨?_, face_toxic hd B hli j⟩,
        c, le_antisymm hj (hcn j), he⟩
      exact mem_union.mpr (.inr (mem_biUnion.mpr ⟨v, hV,
        mem_insert_of_mem (mem_image_of_mem _ (mem_univ j))⟩))
    · refine Or.inl ⟨nnCone v, mem_filter.mpr ⟨?_, nnCone_toxic hx hs hp hw⟩, c, hcn, he⟩
      exact mem_union.mpr (.inr (mem_biUnion.mpr ⟨v, hV, mem_insert_self _ _⟩))
  · intro R hR
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hR
    obtain ⟨p, _, hv⟩ := mem_biUnion.mp hv
    obtain ⟨hli, hw, hr⟩ := hlist p v hv
    refine (Nat.cast_le.mpr (card_le_card ?_)).trans (hc v hli hr ?_)
    · intro y hy
      obtain ⟨hy, x, hx, hz⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨hy, cross_of_pos hd hli (hY y hy) hx hz⟩
    · rintro i ⟨⟨j, hj⟩, k, hk⟩
      by_cases hi : p i
      · exact hk.not_ge (by simpa [hi] using hw k i)
      · exact hj.not_ge (by simpa [hi] using hw j i)

/-- Spend the remaining half of the slack exponent on the constants in the
zone estimate and the triangulations. -/
private lemma absorb (hn : 1 ≤ n) {A : ℝ} (hA : 0 < A) (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop,
      64 * ((n + 1).factorial * (A * ((m : ℝ) + 1) ^ ((n : ℝ) - 1 + δ / 2))) ≤
        (m : ℝ) ^ (n - 1) * (m : ℝ) ^ δ := by
  let r := (n : ℝ) - 1 + δ / 2
  have hr : 0 ≤ r := add_nonneg (sub_nonneg.mpr (by exact_mod_cast hn)) (half_pos hδ).le
  let K : ℝ := 64 * (n + 1).factorial * A * 2 ^ r
  have ht : Tendsto (fun m : ℕ => (m : ℝ) ^ (δ / 2)) atTop atTop :=
    (tendsto_rpow_atTop (half_pos hδ)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1 : ℕ), ht.eventually (eventually_ge_atTop K)] with m hm hK
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := zero_lt_one.trans_le hm1
  calc
    _ ≤ 64 * ((n + 1).factorial * (A * (2 * (m : ℝ)) ^ r)) := by
      gcongr
      linarith
    _ = K * (m : ℝ) ^ r := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hm0.le]
      unfold K
      ring
    _ ≤ (m : ℝ) ^ (δ / 2) * (m : ℝ) ^ r := mul_le_mul_of_nonneg_right hK (by positivity)
    _ = _ := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hm0, ← Real.rpow_add hm0, Nat.cast_sub hn,
        Nat.cast_one]
      congr 1
      unfold r
      ring

/-- Uniform cutting of the negative locus, with a good-cone count governed by
trace growth on the null quadric. -/
lemma covering {n : ℕ} (hn : 2 ≤ n) {C : ℝ} (hg : TraceGrowth n C) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in Filter.atTop, ∃ η : ℝ, 0 < η ∧ ∃ k : ℕ, Covering n m δ η k := by
  have hn' : 1 ≤ n := by omega
  obtain ⟨A, hA, hzone⟩ := Zone.zone_bound.{0} hn' C (half_pos hδ)
  filter_upwards [uniform_sampling n hδ, eventually_ge_atTop (n + 1), absorb hn' hA hδ]
    with m hs hm ha
  obtain ⟨η, hη, hsample⟩ := hs
  refine ⟨η, hη, toxicBudget n m, ?_⟩
  intro D _ _ _ hd B hsym hnd Y hY hne hlow
  obtain ⟨f, hfY, hf, hc⟩ := hsample hd Y hY hlow
  obtain ⟨G, T, hG, hrest⟩ := cover_of_sample hd hm B Y hne hfY hf hc
  refine ⟨G, T, ?_, hrest⟩
  have hz := hzone (signs f Set.univ) (signs f {x | B x x = 0})
    (geo_two hd hf _) (hg hd B hsym hnd f)
  rw [Fintype.card_fin] at hz
  apply le_trans _ ha
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (Nat.cast_le.mpr hG).trans ?_
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left hz (by positivity)

end Erdos1083.Cut
