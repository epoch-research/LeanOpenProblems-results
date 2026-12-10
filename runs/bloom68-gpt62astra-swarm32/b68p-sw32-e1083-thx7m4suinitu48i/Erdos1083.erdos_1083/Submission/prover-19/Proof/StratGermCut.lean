import Submission.Proof.StratGerm
import Submission.Proof.StratUniform

/-! .                                                

                                                                                       
                                                                                         
                                                                                          
                                                                                    
                                                                                         
-/

open Finset MvPolynomial Filter
open scoped Topology Classical
noncomputable section
namespace Erdos1083.Strat.Block

variable {σ B C : Type*} [CommRing B] [CommRing C]

/-- .                                               -/
def VanishAt (H : Finset (MvPolynomial σ B)) (μ : B →+* ℝ) (x : σ → ℝ) : Prop :=
  ∀ h ∈ H, eval x (MvPolynomial.map μ h) = 0

lemma vanishAt_image_iff (H : Finset (MvPolynomial σ B)) (μ : B →+* C) (ν : C →+* ℝ) (x : σ → ℝ) :
    VanishAt (H.image (MvPolynomial.map μ)) ν x ↔ VanishAt H (ν.comp μ) x := by
  simp only [VanishAt, forall_mem_image, MvPolynomial.map_map]

lemma zeroGerm_mapCoeff_iff (b : Block σ B) (H : Finset (MvPolynomial σ B))
    (μ : B →+* C) (ν : C →+* ℝ) (x : σ → ℝ) :
    (b.mapCoeff μ).ZeroGerm (H.image (MvPolynomial.map μ)) ν x ↔ b.ZeroGerm H (ν.comp μ) x := by
  simp only [ZeroGerm, mapCoeff_comp, forall_mem_image, MvPolynomial.map_map]

lemma range_eqn_subset_append (b : Block σ B) (i : σ) (q : MvPolynomial σ B) :
    Set.range b.eqn ⊆ Set.range (b.append i q).eqn := by
  rintro _ ⟨j, rfl⟩
  exact ⟨snocEquiv b.k (.inl j), by simp [append]⟩

lemma range_eqn_mapCoeff_subset {b c : Block σ B} (h : Set.range b.eqn ⊆ Set.range c.eqn)
    (μ : B →+* C) : Set.range (b.mapCoeff μ).eqn ⊆ Set.range (c.mapCoeff μ).eqn := by
  rintro _ ⟨j, rfl⟩
  obtain ⟨r, hr⟩ := h (Set.mem_range_self j)
  exact ⟨r, congrArg (MvPolynomial.map μ) hr⟩

lemma map_totalDegree_le (μ : B →+* C) (p : MvPolynomial σ B) :
    (MvPolynomial.map μ p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (MvPolynomial.support_map_subset μ p)

/-- .                                                                                    
                                                                      -/
def guardedComplexity (b : Block σ B) : ℕ := max b.complexity b.minor.totalDegree

lemma guardedComplexity_mapCoeff_le (b : Block σ B) (μ : B →+* C) :
    (b.mapCoeff μ).guardedComplexity ≤ b.guardedComplexity := by
  simp only [guardedComplexity, mapCoeff_minor]
  exact max_le_max (complexity_mapCoeff_le b μ) (map_totalDegree_le μ _)

variable [Fintype σ]

/-- .                                                                                
                                                                                          
                                                                                      -/
structure CutDescription (b : Block σ B) (H : Finset (MvPolynomial σ B)) (μ : B →+* ℝ)
    (D : ℕ) (Z : Finset (MvPolynomial σ B)) (L : List (Block σ B)) : Prop where
  test_card : Z.card ≤ D
  test_degree : ∀ q ∈ Z, q.totalDegree ≤ D
  length_le : L.length ≤ D
  rank : ∀ c ∈ L, b.k < c.k ∧ c.k ≤ Fintype.card σ
  inherits : ∀ c ∈ L, Set.range b.eqn ⊆ Set.range c.eqn
  child_complexity : ∀ c ∈ L, c.guardedComplexity ≤ D
  criterion : ∀ x, (b.mapCoeff μ).ValidAt (eval x) → (VanishAt Z μ x ↔ b.ZeroGerm H μ x)
  proper : ∀ x, (b.mapCoeff μ).ValidAt (eval x) → VanishAt H μ x → ¬ b.ZeroGerm H μ x →
    ∃ c ∈ L, (c.mapCoeff μ).ValidAt (eval x) ∧ c.ZeroGerm H μ x

variable {b : Block σ B} {H Z : Finset (MvPolynomial σ B)} {μ : B →+* ℝ} {D : ℕ} {L : List (Block σ B)}

/-- .                                                       -/
lemma CutDescription.mono (d : b.CutDescription H μ D Z L) {E : ℕ} (h : D ≤ E) :
    b.CutDescription H μ E Z L :=
  { d with
    test_card := d.test_card.trans h
    test_degree := fun q hq => (d.test_degree q hq).trans h
    length_le := d.length_le.trans h
    child_complexity := fun c hc => (d.child_complexity c hc).trans h }

/-- .                                                                                 
                                                             -/
theorem CutDescription.realized (d : b.CutDescription H μ D Z L) :
    ∃ L' : List (Block σ B), b.CutDescription H μ D Z L' ∧
      ∀ c ∈ L', ∃ x, (c.mapCoeff μ).ValidAt (eval x) := by
  let keep (c : Block σ B) := ∃ x, (c.mapCoeff μ).ValidAt (eval x)
  let L' := L.filter fun c => decide (keep c)
  have mem (c : Block σ B) : c ∈ L' ↔ c ∈ L ∧ keep c := by simp [L']
  refine ⟨L', ?_, fun c hc => ((mem c).mp hc).2⟩
  refine { d with
    length_le := (List.length_filter_le ..).trans d.length_le
    rank := fun c hc => d.rank c ((mem c).mp hc).1
    inherits := fun c hc => d.inherits c ((mem c).mp hc).1
    child_complexity := fun c hc => d.child_complexity c ((mem c).mp hc).1
    proper := ?_ }
  intro x hx hh hn
  obtain ⟨c, hc, hv, hg⟩ := d.proper x hx hh hn
  exact ⟨c, (mem c).mpr ⟨hc, x, hv⟩, hv, hg⟩

/-- .                                                                                    
                                                                                           -/
theorem CutDescription.isClopen_tests (d : b.CutDescription H μ D Z L) :
    IsClopen {x : (b.mapCoeff μ).regLocus | VanishAt Z μ x} := by
  constructor
  · have e : {x : (b.mapCoeff μ).regLocus | VanishAt Z μ x} =
        ⋂ p : Z, {x : (b.mapCoeff μ).regLocus | eval x.val (MvPolynomial.map μ p.val) = 0} := by
      ext x
      simp [VanishAt]
    rw [e]
    exact isClosed_iInter fun p => isClosed_eq ((MvPolynomial.map μ p.val).continuous_eval.comp
      continuous_subtype_val) continuous_const
  · apply isOpen_iff_eventually.mpr
    intro x hx
    have hg := (d.criterion x x.property).mp hx
    have hloc : ∀ᶠ y in 𝓝 x.val, b.ZeroGerm H μ y := eventually_nhds_nhdsWithin.mpr hg
    filter_upwards [continuous_subtype_val.continuousAt.tendsto.eventually hloc] with y hy
    exact (d.criterion y y.property).mpr hy

/-- .                                                                                    
                                                                                            -/
theorem CutDescription.child_eqLocus_subset (d : b.CutDescription H μ D Z L)
    {c : Block σ B} (hc : c ∈ L) : (c.mapCoeff μ).eqLocus ⊆ (b.mapCoeff μ).eqLocus := by
  intro x hx r
  obtain ⟨j, hj⟩ := range_eqn_mapCoeff_subset (d.inherits c hc) μ (Set.mem_range_self r)
  rw [← hj]
  exact hx j

/-- .                                                    -/
theorem CutDescription.dichotomy (d : b.CutDescription H μ D Z L)
    {x : σ → ℝ} (hx : (b.mapCoeff μ).ValidAt (eval x)) (hH : VanishAt H μ x) :
    b.ZeroGerm H μ x ∨ ∃ c ∈ L, b.k < c.k ∧ (c.mapCoeff μ).ValidAt (eval x) ∧ c.ZeroGerm H μ x := by
  by_cases h : b.ZeroGerm H μ x
  · exact Or.inl h
  · obtain ⟨c, hc, hv, hg⟩ := d.proper x hx hH h
    exact Or.inr ⟨c, hc, (d.rank c hc).1, hv, hg⟩

variable [IsNoetherianRing B]

/-- .                                                                                     -/
def germTests (b : Block σ B) (H : Finset (MvPolynomial σ B)) : Finset (MvPolynomial σ B) :=
  univ.image (b.cert H).Z

lemma vanishAt_germTests_iff (b : Block σ B) (H : Finset (MvPolynomial σ B)) (μ : B →+* ℝ)
    (x : σ → ℝ) : VanishAt (b.germTests H) μ x ↔ b.TestsZero H μ x := by
  simp [VanishAt, germTests, TestsZero]

/-- .                                                                                       
                                                                                        -/
theorem zeroGerm_or_immediate_child (b : Block σ B) (H : Finset (MvPolynomial σ B))
    (μ : B →+* ℝ) {x : σ → ℝ} (hx : (b.mapCoeff μ).ValidAt (eval x)) (hH : VanishAt H μ x) :
    b.ZeroGerm H μ x ∨ ∃ c ∈ (b.children H).toList, c.k = b.k + 1 ∧ (c.mapCoeff μ).ValidAt (eval x) := by
  rcases settled_or_child H b ((eval x).comp (MvPolynomial.map μ)) hH ((b.validAt_mapCoeff_iff μ x).mp hx)
    with h | ⟨c, hc, hk, hv⟩
  · exact Or.inl (h.zero_near μ x)
  · exact Or.inr ⟨c, mem_toList.mpr hc, hk, (c.validAt_mapCoeff_iff μ x).mpr hv⟩

/-- .                                                                                 
                                                     -/
theorem not_zeroGerm_iff_immediate_child (b : Block σ B) (H : Finset (MvPolynomial σ B))
    (μ : B →+* ℝ) {x : σ → ℝ} (hx : (b.mapCoeff μ).ValidAt (eval x)) (hH : VanishAt H μ x) :
    ¬ b.ZeroGerm H μ x ↔ ∃ c ∈ (b.children H).toList,
      c.k = b.k + 1 ∧ (c.mapCoeff μ).ValidAt (eval x) := by
  constructor
  · exact (b.zeroGerm_or_immediate_child H μ hx hH).resolve_left
  · rintro ⟨c, hc, _, hv⟩ h
    let Φ := (eval x).comp (MvPolynomial.map μ)
    have hz : ∀ j, Φ ((b.cert H).Z j) = 0 := (b.testsZero_iff_zeroGerm H μ hx).mpr h
    obtain ⟨ij, _, rfl⟩ := mem_image.mp (mem_toList.mp hc)
    apply ((validAt_mapCoeff_iff _ μ x).mp hv).2
    change Φ (b.V ij.1 ((b.cert H).Z ij.2)) = 0
    simp only [(b.cert H).closed, map_sum, map_mul, hz, mul_zero, sum_const_zero]

/-- .                                                                                      -/
lemma mem_tree_spec (H : Finset (MvPolynomial σ B)) {b c : Block σ B} {t : ℕ} (hc : c ∈ b.tree H t) :
    (c = b ∨ b.k < c.k) ∧ Set.range b.eqn ⊆ Set.range c.eqn := by
  induction t generalizing b with
  | zero =>
    have he : c = b := mem_singleton.mp hc
    subst b
    exact ⟨Or.inl rfl, Set.Subset.rfl⟩
  | succ t ih =>
    rcases mem_insert.mp hc with he | hm
    · subst b
      exact ⟨Or.inl rfl, Set.Subset.rfl⟩
    · obtain ⟨a, ha, hca⟩ := mem_biUnion.mp hm
      obtain ⟨hr, hi⟩ := ih hca
      obtain ⟨ij, _, rfl⟩ := mem_image.mp ha
      have hk : b.k < (b.append ij.1 ((b.cert H).Z ij.2)).k := Nat.lt_succ_self _
      refine ⟨Or.inr ?_, (b.range_eqn_subset_append ..).trans hi⟩
      rcases hr with rfl | hh
      · exact hk
      · exact hk.trans hh

/-- .                                                                                      
                                                                              -/
def properBlocks (b : Block σ B) (H : Finset (MvPolynomial σ B)) : Finset (Block σ B) :=
  (b.tree H (Fintype.card σ - b.k)).filter fun c => b.k < c.k ∧ c.k ≤ Fintype.card σ

/-- .                                                                              -/
theorem exists_settled_proper (b : Block σ B) (H : Finset (MvPolynomial σ B)) (μ : B →+* ℝ)
    {x : σ → ℝ} (hx : (b.mapCoeff μ).ValidAt (eval x)) (hH : VanishAt H μ x) (h : ¬ b.ZeroGerm H μ x) :
    ∃ c ∈ b.properBlocks H, c.SettledAt H ((eval x).comp (MvPolynomial.map μ)) := by
  obtain ⟨c, hc, hs⟩ := exists_settled H ((eval x).comp (MvPolynomial.map μ)) hH b
    ((b.validAt_mapCoeff_iff μ x).mp hx) (Fintype.card σ - b.k) (by omega)
  have hne : c ≠ b := by rintro rfl; exact h (hs.zero_near μ x)
  exact ⟨c, mem_filter.mpr ⟨hc, (mem_tree_spec H hc).1.resolve_left hne, hs.1.size_le⟩, hs⟩

/-- .                                                                                
                                                                                              -/
def cutBound (b : Block σ B) (H : Finset (MvPolynomial σ B)) : ℕ :=
  (b.cert H).m + (b.germTests H).sup totalDegree + (b.properBlocks H).card +
    (b.properBlocks H).sup guardedComplexity

/-- .                                                                                     
                                                                                          
                                                                                 -/
theorem specialize_cut (b : Block σ B) (H : Finset (MvPolynomial σ B)) (μ : B →+* C) (ν : C →+* ℝ) :
    (b.mapCoeff μ).CutDescription (H.image (MvPolynomial.map μ)) ν (b.cutBound H)
      ((b.germTests H).image (MvPolynomial.map μ)) ((b.properBlocks H).toList.map (mapCoeff μ)) := by
  let S := b.properBlocks H
  let T := b.germTests H
  have hT : T.card ≤ (b.cert H).m := card_image_le.trans (by simp)
  have hs (c : Block σ B) (hc : c ∈ S) : c.guardedComplexity ≤ S.sup guardedComplexity := le_sup hc
  change (b.mapCoeff μ).CutDescription _ _ ((b.cert H).m + T.sup totalDegree + S.card +
    S.sup guardedComplexity) (T.image _) (S.toList.map _)
  constructor
  · exact card_image_le.trans (by omega)
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    have hdeg : p.totalDegree ≤ T.sup totalDegree := le_sup hp
    exact (map_totalDegree_le μ p).trans (by omega)
  · simp only [List.length_map, length_toList]
    omega
  · intro c hc
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
    exact (mem_filter.mp (mem_toList.mp ha)).2
  · intro c hc
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
    exact range_eqn_mapCoeff_subset (mem_tree_spec H (mem_filter.mp (mem_toList.mp ha)).1).2 μ
  · intro c hc
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
    exact (guardedComplexity_mapCoeff_le a μ).trans ((hs a (mem_toList.mp ha)).trans (by omega))
  · intro x hx
    rw [mapCoeff_comp] at hx
    exact (vanishAt_image_iff T μ ν x).trans ((b.vanishAt_germTests_iff H (ν.comp μ) x).trans
      ((b.testsZero_iff_zeroGerm H (ν.comp μ) hx).trans (b.zeroGerm_mapCoeff_iff H μ ν x).symm))
  · intro x hx hH hn
    rw [mapCoeff_comp] at hx
    obtain ⟨a, ha, hv⟩ := b.exists_settled_proper H (ν.comp μ) hx ((vanishAt_image_iff H μ ν x).mp hH)
      (mt (b.zeroGerm_mapCoeff_iff H μ ν x).mpr hn)
    refine ⟨a.mapCoeff μ, List.mem_map.mpr ⟨a, mem_toList.mpr ha, rfl⟩, ?_,
      (a.zeroGerm_mapCoeff_iff H μ ν x).mpr (hv.zero_near (ν.comp μ) x)⟩
    rw [mapCoeff_comp]
    exact (a.validAt_mapCoeff_iff (ν.comp μ) x).mpr hv.1

end Erdos1083.Strat.Block
end
