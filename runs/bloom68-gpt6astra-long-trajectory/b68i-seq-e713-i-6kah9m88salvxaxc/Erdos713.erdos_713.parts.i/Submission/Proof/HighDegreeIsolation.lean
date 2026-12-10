import Submission.Proof.HighDegreeBasics

/-! Physical high-degree isolation from the ACTUAL F160 hereditary116 bound.
The nonsharp cost is 256*116^2/D. The finite-block proof avoids a probabilistic
oracle, and does not change the vertex carrier or discard isolated vertices. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Finset
open scoped BigOperators Classical
namespace F160Bridge.HighDegree
noncomputable section
variable {V : Type*} [Fintype V]

/-- This is exactly the hereditary bound on the induced graph, with the
cardinality of the chosen physical set (including its induced isolates). -/
theorem induced_edge_bound (G : SimpleGraph V) (hf : F160.graph.Free G) (U : Finset V) :
    ((G.induce (U : Set V)).edgeFinset.card : ℝ) ≤
      116 * (U.card : ℝ) * Real.sqrt (U.card : ℝ) := by
  have h := F160.induced_edges_le_116 G hf (U : Set V)
  have hc : Nat.card (U : Set V) = U.card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_coe U
  have he : Nat.card (G.induce (U : Set V)).edgeSet =
      (G.induce (U : Set V)).edgeFinset.card := by
    simp only [Nat.card_eq_fintype_card, SimpleGraph.edgeFinset_card]
  rw [hc, he, F160.Upper.rpow_three_halves (Nat.cast_nonneg _), ← mul_assoc] at h
  exact h

/-- A block of at most |S| vertices has at most 8*116 |S| sqrt(|S|)
ordered incidences with S. Overlap between the two sets is allowed. -/
theorem small_block_bound (G : SimpleGraph V) (hf : F160.graph.Free G)
    (S T : Finset V) (hT : T.card ≤ S.card) :
    incidence G T S ≤ 928 * (S.card : ℝ) * Real.sqrt (S.card : ℝ) := by
  let U := T ∪ S
  have hu : (U.card : ℝ) ≤ 2 * (S.card : ℝ) := by
    have h := card_union_le T S
    have : U.card ≤ 2*S.card := by dsimp [U]; omega
    exact_mod_cast this
  have hsq : Real.sqrt (U.card : ℝ) ≤ 2 * Real.sqrt (S.card : ℝ) := by
    have hs := Real.sq_sqrt (Nat.cast_nonneg S.card : (0 : ℝ) ≤ S.card)
    have hu' := Real.sq_sqrt (Nat.cast_nonneg U.card : (0 : ℝ) ≤ U.card)
    nlinarith [Real.sqrt_nonneg (U.card : ℝ), Real.sqrt_nonneg (S.card : ℝ)]
  calc
    incidence G T S ≤ incidence G U U :=
      incidence_mono G subset_union_left subset_union_right
    _ = 2 * ((G.induce (U : Set V)).edgeFinset.card : ℝ) := incidence_induce G U
    _ ≤ 2 * (116 * (U.card : ℝ) * Real.sqrt (U.card : ℝ)) := by
      gcongr
      exact induced_edge_bound G hf U
    _ ≤ 2 * (116 * (2 * (S.card : ℝ)) * (2 * Real.sqrt (S.card : ℝ))) := by
      gcongr
    _ = _ := by ring

/-- Uniform degree mass of ANY original vertex set, derived from hereditary116.
The block remainder is paid; no assumption about |S|≤n/2 is needed. -/
theorem degree_mass_bound (G : SimpleGraph V) (hf : F160.graph.Free G) (S : Finset V) :
    (∑ x ∈ S, (G.degree x : ℝ)) ≤
      1856 * (Fintype.card V : ℝ) * Real.sqrt (S.card : ℝ) := by
  by_cases hk : S.card = 0
  · have he : S = ∅ := card_eq_zero.mp hk
    simp [he]
  have hk0 : 0 < S.card := Nat.pos_of_ne_zero hk
  let f : V → ℝ := fun x => ∑ y ∈ S, if G.Adj x y then 1 else 0
  have hb (T : Finset V) (hT : T.card ≤ S.card) :
      ∑ x ∈ T, f x ≤ (928 * Real.sqrt (S.card : ℝ)) * S.card := by
    have h := small_block_bound G hf S T hT
    change incidence G T S ≤ _
    nlinarith only [h]
  have h := sum_le_of_small_blocks hk0
    (by positivity : 0 ≤ 928 * Real.sqrt (S.card : ℝ)) hb univ
  have hc : (S.card : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ S
  calc
    _ = incidence G univ S := by rw [incidence_comm, incidence_univ]
    _ ≤ (928 * Real.sqrt (S.card : ℝ)) * ((Fintype.card V : ℝ) + S.card) := by
      simpa only [card_univ, incidence, f] using h
    _ ≤ _ := by nlinarith [Real.sqrt_nonneg (S.card : ℝ)]

/-- The high set is defined using degrees in the ORIGINAL graph. -/
def highSet (G : SimpleGraph V) (D : ℝ) : Finset V :=
  univ.filter fun x => D * Real.sqrt (Fintype.card V : ℝ) < (G.degree x : ℝ)

@[simp] theorem mem_highSet (G : SimpleGraph V) (D : ℝ) (x : V) :
    x ∈ highSet G D ↔ D * Real.sqrt (Fintype.card V : ℝ) < (G.degree x : ℝ) := by
  simp [highSet]

/-- A nonsharp but explicit O(1/D) bill. Unlike a bounded-degree reduction with
an unspecified density window, this holds for every D>0 before any normal form. -/
theorem high_degree_mass (G : SimpleGraph V) (hf : F160.graph.Free G)
    {D : ℝ} (hD : 0 < D) (hn : 0 < Fintype.card V) :
    (∑ x ∈ highSet G D, (G.degree x : ℝ)) ≤
      (3444736 / D) * (Fintype.card V : ℝ) * Real.sqrt (Fintype.card V : ℝ) := by
  let S := highSet G D
  have hn0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
  have hs : 0 < Real.sqrt (Fintype.card V : ℝ) := Real.sqrt_pos.2 hn0
  have hs2 := Real.sq_sqrt hn0.le
  by_cases hk : S.card = 0
  · have he : S = ∅ := card_eq_zero.mp hk
    change (∑ x ∈ S, (G.degree x : ℝ)) ≤ _
    rw [he, sum_empty]
    positivity
  have hq : 0 < Real.sqrt (S.card : ℝ) := by
    apply Real.sqrt_pos.2
    exact_mod_cast Nat.pos_of_ne_zero hk
  have hq2 := Real.sq_sqrt (Nat.cast_nonneg S.card : (0 : ℝ) ≤ S.card)
  have hlow : D * Real.sqrt (Fintype.card V : ℝ) * (S.card : ℝ) ≤
      ∑ x ∈ S, (G.degree x : ℝ) := by
    calc
      _ = ∑ _x ∈ S, D * Real.sqrt (Fintype.card V : ℝ) := by simp; ring
      _ ≤ _ := sum_le_sum fun x hx => ((mem_highSet G D x).mp hx).le
  have hup := degree_mass_bound G hf S
  have hq1 : D * Real.sqrt (Fintype.card V : ℝ) * Real.sqrt (S.card : ℝ) ≤
      1856 * (Fintype.card V : ℝ) := by
    apply (mul_le_mul_iff_left₀ hq).mp
    calc
      _ = D * Real.sqrt (Fintype.card V : ℝ) * (Real.sqrt (S.card : ℝ))^2 := by ring
      _ = D * Real.sqrt (Fintype.card V : ℝ) * (S.card : ℝ) := by rw [hq2]
      _ ≤ _ := hlow.trans hup
  have hq3 : D * Real.sqrt (S.card : ℝ) ≤
      1856 * Real.sqrt (Fintype.card V : ℝ) := by
    apply (mul_le_mul_iff_right₀ hs).mp
    nlinarith only [hq1, hs2]
  have hq4 : Real.sqrt (S.card : ℝ) ≤
      (1856 / D) * Real.sqrt (Fintype.card V : ℝ) := by
    apply (mul_le_mul_iff_right₀ hD).mp
    calc
      _ ≤ 1856 * Real.sqrt (Fintype.card V : ℝ) := hq3
      _ = _ := by field_simp
  calc
    _ ≤ 1856 * (Fintype.card V : ℝ) * Real.sqrt (S.card : ℝ) := hup
    _ ≤ 1856 * (Fintype.card V : ℝ) *
        ((1856 / D) * Real.sqrt (Fintype.card V : ℝ)) := by gcongr
    _ = _ := by ring

omit [Fintype V] in
/-- Freeness passes through a genuine same-carrier edge deletion. -/
theorem free_mono {G J : SimpleGraph V} (hJG : J ≤ G)
    (hf : F160.graph.Free G) : F160.graph.Free J := by
  rintro ⟨f⟩
  exact hf ⟨(SimpleGraph.Copy.ofLE J G hJG).comp f⟩

/-- Honest physical high-degree isolation. H is the explicit induced-on-the-
complement edge restriction on V, not an induced graph with a reset order. -/
theorem isolate_high_degree (G : SimpleGraph V) (hf : F160.graph.Free G)
    {D : ℝ} (hD : 0 < D) (hn : 0 < Fintype.card V) :
    let H := isolate G (highSet G D)
    H ≤ G ∧ F160.graph.Free H ∧
      (∀ x, (H.degree x : ℝ) ≤ D * Real.sqrt (Fintype.card V : ℝ)) ∧
      (∀ x ∈ highSet G D, H.degree x = 0) ∧
      (G.edgeFinset.card : ℝ) - H.edgeFinset.card ≤
        (3444736 / D) * (Fintype.card V : ℝ) * Real.sqrt (Fintype.card V : ℝ) := by
  dsimp only
  refine ⟨isolate_le G _, free_mono (isolate_le G _) hf, ?_, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ highSet G D
    · rw [isolate_degree_zero G hx, Nat.cast_zero]
      positivity
    · have hd : (G.degree x : ℝ) ≤ D * Real.sqrt (Fintype.card V : ℝ) :=
        le_of_not_gt (mt (mem_highSet G D x).mpr hx)
      have hm : ((isolate G (highSet G D)).degree x : ℝ) ≤ G.degree x := by
        exact_mod_cast SimpleGraph.degree_le_of_le (isolate_le G (highSet G D)) (v := x)
      exact hm.trans hd
  · intro x hx
    exact isolate_degree_zero G hx
  · exact (isolate_edge_bill_real G _).trans (high_degree_mass G hf hD hn)

/-- Choose D from the requested loss BEFORE using any bounded normal form. -/
theorem degree_cut_window {t D : ℝ} (ht : 0 < t) (hD : 13778944/t ≤ D) :
    3444736/D ≤ t/4 := by
  have hp : (0 : ℝ) < 13778944/t := by positivity
  have hD0 := hp.trans_le hD
  apply (div_le_iff₀ hD0).mpr
  have hb := (div_le_iff₀ ht).mp hD
  nlinarith

end
end F160Bridge.HighDegree
