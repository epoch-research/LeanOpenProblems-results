import Submission.E66Matching

/-! Split an indexed family of records into matching subfamilies, then use positive tilt on each.
This version uses the conflict counts of the concrete certificate. -/
noncomputable section
open Finset Real E66Product E66Chernoff MeasureTheory ProbabilityTheory
namespace E66Certificate

private lemma overlap_mono (h : Host) (n : ℕ) {s r : Finset ℕ} (hs : s ⊆ r) (a : ℕ) :
    overlap h n s a ≤ overlap h n r a := card_le_card (filter_subset_filter _ hs)

/-- A greedy coloring with one spare color. No balancing of the classes is required. -/
lemma color_overlap (h : Host) (n D : ℕ) (s : Finset ℕ)
    (hs : ∀ a ∈ s, overlap h n s a ≤ D) : ∃ k : ℕ → Fin (D+1), ∀ a ∈ s, ∀ b ∈ s,
      a ≠ b → k a = k b → Disjoint (h.support n a) (h.support n b) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ 0, by simp⟩
  | insert a s ha ih =>
    have hmono := fun b ↦ overlap_mono h n (subset_insert a s) b
    obtain ⟨k, hk⟩ := ih fun b hb ↦ (hmono b).trans (hs b (mem_insert_of_mem hb))
    let B := s.filter fun b ↦ ¬ Disjoint (h.support n a) (h.support n b)
    have hcard : (B.image k).card < (univ : Finset (Fin (D+1))).card := calc
      _ ≤ B.card := card_image_le
      _ ≤ D := (hmono a).trans (hs a (mem_insert_self a s))
      _ < _ := by simp
    obtain ⟨c, _, hc⟩ := exists_mem_notMem_of_card_lt_card hcard
    have hnew (b : ℕ) (hb : b ∈ s) (hbc : c = k b) : Disjoint (h.support n a) (h.support n b) := by
      by_contra hbad
      exact hc (mem_image.mpr ⟨b, mem_filter.mpr ⟨hb, hbad⟩, hbc.symm⟩)
    refine ⟨fun b ↦ if b = a then c else k b, ?_⟩
    intro b hb d hd hbd heq
    rcases mem_insert.mp hb with rfl | hbs
    · exact hnew d ((mem_insert.mp hd).resolve_left hbd.symm) (by simpa [hbd.symm] using heq)
    · have hba : b ≠ a := ne_of_mem_of_not_mem hbs ha
      rcases mem_insert.mp hd with rfl | hds
      · exact (hnew b hbs (by simpa [hba] using heq.symm)).symm
      · have hda : d ≠ a := ne_of_mem_of_not_mem hds ha
        exact hk b hbs d hds hbd (by simpa [hba, hda] using heq)

/-- Positive-tilt estimate for any matching of loopless records. -/
lemma matching_score_upper (h : Host) (n : ℕ) (s : Finset ℕ)
    (hne : ∀ a ∈ s, h.key a ≠ h.key (n-a)) (hdis : (s : Set ℕ).PairwiseDisjoint (h.support n))
    (u z : ℝ) (hz : 0 ≤ z) : (keyLaw h.bias).real {ω | u ≤ score h n s ω} ≤
      exp ((exp z - 1) * h.mass n s - z*u) := by
  let X (a : s) := keyQuery (h.key a) (h.key (n-a))
  have hi : iIndepFun X (keyLaw h.bias) := keyLaw_iIndepQuery h.bias _ _ fun a b hab ↦
    hdis a.property b.property (Subtype.val_injective.ne hab)
  have hM : meanSum (keyLaw h.bias) univ X = h.mass n s := by
    simp only [meanSum, X, keyLaw_integral_query _ (hne _ (Subtype.property _)), Host.mass]
    exact sum_coe_sort s (fun a ↦ (h.bias (h.key a) : ℝ) * (h.bias (h.key (n-a)) : ℝ))
  have hS (ω : Coins) : ∑ a, X a ω = score h n s ω :=
    sum_coe_sort s (fun a ↦ keyQuery (h.key a) (h.key (n-a)) ω)
  simpa only [hM, hS, mul_one, div_one] using measure_upper_le (I := univ) hi
    (fun _ ↦ (measurable_keyQuery _ _).aemeasurable)
    (fun _ _ ↦ Filter.Eventually.of_forall (keyQuery_mem_Icc _ _)) u hz

/-- The tilt is proportional to the number of colors, so that `exp(z)` cancels the loss in
the tiny mean, but `z` times the per-color threshold is still `4t`. -/
lemma sparse_score_upper (h : Host) (n : ℕ) (s : Finset ℕ) {ε : ℝ} {t D : ℕ}
    (hε : 0 < ε) (hD : 0 < D) (hDt : D ≤ t)
    (hne : ∀ a ∈ s, h.key a ≠ h.key (n-a)) (hdeg : ∀ a ∈ s, overlap h n s a ≤ D)
    (hm : h.mass n s ≤ t * exp (-(8/ε)*D)) :
    (keyLaw h.bias).real {ω | ε*t ≤ score h n s ω} ≤ exp (-(2:ℝ)*t) := by
  obtain ⟨k, hk⟩ := color_overlap h n D s hdeg
  let G (c : Fin (D+1)) := s.filter (fun a ↦ k a = c)
  let C : ℝ := D+1
  let z := (4/ε)*C
  let u := ε*t/C
  have hC : 0 < C := by dsimp [C]; positivity
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hD₁ : (1:ℝ) ≤ D := by exact_mod_cast hD
  have hze : z + (-(8/ε)*D) ≤ 0 := by
    dsimp only [z, C]; field_simp [hε]; linarith
  have hzu : z*u = 4*t := by dsimp [z, u]; field_simp
  let E (c : Fin (D+1)) := {ω | u ≤ score h n (G c) ω}
  have hE (c : Fin (D+1)) : (keyLaw h.bias).real (E c) ≤ exp (-(3:ℝ)*t) := by
    have hG : G c ⊆ s := filter_subset _ _
    have hdis : ((G c : Finset ℕ) : Set ℕ).PairwiseDisjoint (h.support n) := by
      intro a ha b hb hab
      exact hk a (hG ha) b (hG hb) hab ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
    have hnon (a : ℕ) : 0 ≤ (h.bias (h.key a) : ℝ) * (h.bias (h.key (n-a)) : ℝ) :=
      mul_nonneg (h.bias _).property.1 (h.bias _).property.1
    have hM : h.mass n (G c) ≤ t*exp (-(8/ε)*D) :=
      (sum_le_sum_of_subset_of_nonneg hG (fun a _ _ ↦ hnon a)).trans hm
    have hM₀ : 0 ≤ h.mass n (G c) := sum_nonneg (fun a _ ↦ hnon a)
    have hprod : (exp z - 1) * h.mass n (G c) ≤ (t:ℝ) := calc
      _ ≤ exp z * h.mass n (G c) := by gcongr; linarith
      _ ≤ exp z * (t*exp (-(8/ε)*D)) := mul_le_mul_of_nonneg_left hM (exp_nonneg _)
      _ = t * exp (z + (-(8/ε)*D)) := by rw [exp_add]; ring
      _ ≤ (t:ℝ) * 1 := mul_le_mul_of_nonneg_left (exp_le_one_iff.mpr hze) (Nat.cast_nonneg t)
      _ = _ := mul_one _
    exact (matching_score_upper h n (G c) (fun a ha ↦ hne a (hG ha)) hdis u z hz).trans
      (exp_le_exp.mpr (by rw [hzu]; linarith))
  have hsub : {ω | ε*t ≤ score h n s ω} ⊆ ⋃ c, E c := by
    intro ω hω
    have hwt : (univ : Finset (Fin (D+1))).card • u ≤ score h n s ω := by
      have he : C*u = ε*t := by dsimp [u]; field_simp
      simpa only [card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add_one] using he.le.trans hω
    obtain ⟨c, _, hc⟩ := exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum (w := fun a ↦ keyQuery (h.key a) (h.key (n-a)) ω)
      (fun a (_ : a ∈ s) ↦ mem_univ (k a)) univ_nonempty hwt
    exact Set.mem_iUnion.mpr ⟨c, hc⟩
  calc
    _ ≤ (keyLaw h.bias).real (⋃ c, E c) := measureReal_mono hsub
    _ ≤ ∑ c, (keyLaw h.bias).real (E c) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _c : Fin (D+1), exp (-(3:ℝ)*t) := sum_le_sum fun c _ ↦ hE c
    _ = C * exp (-(3:ℝ)*t) := by simp [C]
    _ ≤ exp t * exp (-(3:ℝ)*t) := by
      gcongr
      have : (D:ℝ) ≤ t := by exact_mod_cast hDt
      dsimp [C]; linarith [add_one_le_exp (t:ℝ)]
    _ = _ := by rw [← exp_add]; congr 1; ring

end E66Certificate
