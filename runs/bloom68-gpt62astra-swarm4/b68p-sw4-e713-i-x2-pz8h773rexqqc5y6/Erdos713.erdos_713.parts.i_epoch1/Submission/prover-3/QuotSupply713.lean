import Submission.QuotDefs713

/-!
# Pruning dense block pairs with a uniform vertex supply

We prune the quotient, not the host graph. Each deletion isolates a vertex of
small current degree, charging both orientations of its incident edges. On the
surviving graph the total number of holes seen by a vertex is compared to the
average over its block; disjointness charges the near-twin error only once.
-/

namespace Erdos713.Quotient
open SimpleGraph Finset Stab FanGuest
open scoped Classical
variable {V : Type*} [Fintype V]

private theorem flags_eq_edges (H : SimpleGraph V) :
    flags H = 2 * (H.edgeFinset.card : ℝ) := by
  classical
  change (∑ v, (H.degree v : ℝ)) = _
  exact_mod_cast H.sum_degrees_eq_twice_card_edges

private theorem isolate_loss (H : SimpleGraph V) (v : V) :
    flags H - flags (H.deleteIncidenceSet v) = 2 * d H v := by
  classical
  have hc : (H.deleteIncidenceSet v).edgeFinset.card = H.edgeFinset.card - H.degree v := by
    convert! H.card_edgeFinset_deleteIncidenceSet v using 2
  rw [flags_eq_edges, flags_eq_edges]
  have hh : (2 : ℝ) * ((H.deleteIncidenceSet v).edgeFinset.card : ℝ) =
      2 * ((H.edgeFinset.card : ℝ) - H.degree v) := by
    rw [hc, Nat.cast_sub (H.degree_le_card_edgeFinset v)]
  convert_to 2 * (H.edgeFinset.card : ℝ) - 2 * ((H.deleteIncidenceSet v).edgeFinset.card : ℝ) = _ using 3
  · congr!
  rw [hh]
  change _ = 2 * (H.degree v : ℝ)
  ring

private noncomputable def supportSize (H : SimpleGraph V) : ℕ := Fintype.card H.support

private theorem supportSize_shrinks (H : SimpleGraph V) (v : V) (ha : H.degree v ≠ 0) :
    supportSize (H.deleteIncidenceSet v) < supportSize H := by
  classical
  have hs := (H.degree_pos_iff_mem_support v).mp (Nat.pos_of_ne_zero ha)
  have hm0 : 0 < supportSize H := Fintype.card_pos_iff.mpr ⟨⟨v,hs⟩⟩
  have hc : supportSize (H.deleteIncidenceSet v) ≤ supportSize H - 1 := by
    unfold supportSize
    convert! H.card_support_deleteIncidenceSet hs using 2
  omega

/-- Isolate low positive degrees until the cutoff is strict. The induction
budget is the size of the support, so no deleted vertex is ever charged twice. -/
private theorem prune_support (H : SimpleGraph V) {t : ℝ} (ht : 0 ≤ t) :
    ∃ F : SimpleGraph V, F ≤ H ∧
      flags H - flags F ≤ 2 * (supportSize H : ℝ) * t ∧
      ∀ b, F.degree b ≠ 0 → t < d F b := by
  classical
  generalize hm : supportSize H = m
  induction m using Nat.strong_induction_on generalizing H with
  | h m ih =>
    by_cases done_ : ∀ b, H.degree b ≠ 0 → t < d H b
    · exact ⟨H, le_rfl, by rw [sub_self]; positivity, done_⟩
    push Not at done_
    obtain ⟨v, ha, hv⟩ := done_
    have hlt := supportSize_shrinks H v ha
    rw [hm] at hlt
    obtain ⟨F,hle,hloss,hmin⟩ := ih _ hlt (H.deleteIncidenceSet v) rfl
    refine ⟨F, hle.trans (H.deleteIncidenceSet_le v), ?_, hmin⟩
    have hcnt : (supportSize (H.deleteIncidenceSet v) : ℝ) + 1 ≤ m := by
      exact_mod_cast Nat.succ_le_of_lt hlt
    linarith only [hloss, isolate_loss H v, hv, mul_le_mul_of_nonneg_right hcnt ht]

/-- Prune an arbitrary finite simple graph at a real degree cutoff, measuring
loss in ordered flags. The output has the same vertex type as the input. -/
theorem exists_degree_pruning (H : SimpleGraph V) {t : ℝ} (ht : 0 ≤ t) :
    ∃ F : SimpleGraph V, F ≤ H ∧
      flags H - flags F ≤ 2 * (Fintype.card V : ℝ) * t ∧
      ∀ b, F.degree b ≠ 0 → t < d F b := by
  obtain ⟨F, hF, hloss, hmin⟩ := prune_support H ht
  refine ⟨F, hF, hloss.trans ?_, hmin⟩
  gcongr
  exact Fintype.card_subtype_le _

private noncomputable def holes (G : SimpleGraph V) (W : Finset V) (x : V) : Finset V :=
  W.filter fun z => ¬ G.Adj x z

omit [Fintype V] in
private theorem sum_holes_eq_miss (G : SimpleGraph V) (U W : Finset V) :
    (∑ x ∈ U, ((holes G W x).card : ℝ)) = miss G U W := by
  classical
  rw [← Nat.cast_sum]
  congr 1
  simp [holes, FanLift.missing, card_filter, sum_product]

/-- Changing the source vertex costs at most one directed part of the twin
distance, regardless of how many disjoint target blocks have been combined. -/
private theorem holes_change (G : SimpleGraph V) (T : Finset V) (x y : V) :
    ((holes G T x).card : ℝ) ≤ (holes G T y).card + Stab.dist G x y := by
  classical
  have hs : holes G T x ⊆ holes G T y ∪ (N G y \ N G x) := by
    intro z hz
    obtain ⟨hzT,hxz⟩ := mem_filter.mp hz
    by_cases hyz : G.Adj y z
    · exact mem_union_right _ (mem_sdiff.mpr ⟨(G.mem_neighborFinset ..).mpr hyz,
        fun hm => hxz ((G.mem_neighborFinset ..).mp hm)⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hzT,hyz⟩)
  have hh : ((holes G T x).card : ℝ) ≤ (holes G T y).card + (N G y \ N G x).card := by
    exact_mod_cast (card_le_card hs).trans (card_union_le ..)
  linarith only [hh, Nat.cast_nonneg (α := ℝ) (N G x \ N G y).card]

omit [Fintype V] in
private theorem holes_on_union (G : SimpleGraph V) {B : Finset (Finset V)}
    (hd : (B : Set (Finset V)).PairwiseDisjoint id) (T : Finset ↥B) (x : V) :
    ((holes G (T.biUnion fun W => W.val) x).card : ℝ) = ∑ W ∈ T, ((holes G W.val x).card : ℝ) := by
  classical
  have hdis : (T : Set ↥B).PairwiseDisjoint (fun W => holes G W.val x) := by
    intro W _ Z _ hne
    exact (hd W.property Z.property (fun heq => hne (Subtype.ext heq))).mono
      (filter_subset ..) (filter_subset ..)
  change (((T.biUnion fun W => W.val).filter (fun z => ¬ G.Adj x z)).card : ℝ) = _
  rw [filter_biUnion]
  change ((T.biUnion fun W => holes G W.val x).card : ℝ) = _
  rw [card_biUnion hdis, Nat.cast_sum]

/-- Average the holes from the whole source block to its current neighbors,
then transfer to the specified source vertex across just one diameter. -/
private theorem row_holes_le (G : SimpleGraph V) {B : Finset (Finset V)} {F : SimpleGraph ↥B}
    {R D ε θ s : ℝ} (h : Stab.Blocks G B R D ε) (hF : F ≤ dense G B θ) (hθ : 0 ≤ θ)
    (hsize : ∀ W : ↥B, (W.val.card : ℝ) ≤ s) (b : ↥B) (x : V) (hx : x ∈ b.val) :
    ∑ W ∈ N F b, ((holes G W.val x).card : ℝ) ≤ θ * s * d F b + ε * D := by
  classical
  let T := N F b
  have avg : (∑ y ∈ b.val, ∑ W ∈ T, ((holes G W.val y).card : ℝ)) ≤
      ∑ _y ∈ b.val, θ * s * d F b := calc
    _ = ∑ W ∈ T, miss G b.val W.val := by
      rw [sum_comm]; exact sum_congr rfl fun W _ => sum_holes_eq_miss ..
    _ ≤ ∑ _W ∈ T, θ * (b.val.card : ℝ) * s := by
      apply sum_le_sum; intro W hW
      exact (hF ((F.mem_neighborFinset ..).mp hW)).2.trans
        (mul_le_mul_of_nonneg_left (hsize W) (mul_nonneg hθ (Nat.cast_nonneg _)))
    _ = _ := by simp only [sum_const, nsmul_eq_mul, d, T]; ring
  obtain ⟨y,hy,havg⟩ := exists_le_of_sum_le ⟨x,hx⟩ avg
  have hd := holes_change G (T.biUnion fun W => W.val) x y
  rw [holes_on_union G h.disjoint, holes_on_union G h.disjoint] at hd
  exact hd.trans (add_le_add havg (h.diameter _ b.property _ hx _ hy))

/-- The pruned degree amortizes the diameter term. The deliberately rounded
bound is one quarter of the minimum price (0.04 times the nominal size) of a bad block. -/
private theorem row_budget {r R D ε θ ℓ δ : ℝ} (hr : 0 ≤ r) (hR : 0 < R)
    (hR₁ : R ≤ 1.001 * r) (hD : 0 ≤ D) (hδ : 0 ≤ δ) (hθ : θ ≤ 0.001)
    (hε : ε ≤ ℓ / 1000) (hm : ℓ * D / R ≤ δ) :
    θ * (1.01 * r) * δ + ε * D ≤ 0.01 * r * δ := by
  have h₁ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hθ (show 0 ≤ 1.01 * r by positivity)) hδ
  have h₂ := mul_le_mul_of_nonneg_right hε hD
  have h₃ := (div_le_iff₀ hR).mp hm
  have h₄ := mul_le_mul_of_nonneg_left hR₁ hδ
  linarith only [h₁, h₂, h₃, h₄, mul_nonneg hr hδ]

omit [Fintype V] in
private theorem goodBlocks_three_quarters (G : SimpleGraph V) {B : Finset (Finset V)} (F : SimpleGraph ↥B)
    {k : ℕ} (hr : 0 < (fiberSize k : ℝ))
    (hlo : ∀ W : ↥B, 99 * fiberSize k ≤ 100 * W.val.card) (b : ↥B) (x : V)
    (hholes : ∑ W ∈ N F b, ((holes G W.val x).card : ℝ) ≤ 0.01 * (fiberSize k : ℝ) * d F b) :
    3 * d F b ≤ 4 * ((FanLift.goodBlocks F G (fun W : ↥B => W.val) k b x).card : ℝ) := by
  classical
  let T := N F b
  let good := FanLift.goodBlocks F G (fun W : ↥B => W.val) k b x
  let bad := T \ good
  have hg : good ⊆ T := filter_subset ..
  have price (W : ↥B) (hW : W ∈ bad) : 0.04 * (fiberSize k : ℝ) ≤ (holes G W.val x).card := by
    obtain ⟨hWT,hWg⟩ := mem_sdiff.mp hW
    have hn : ¬ 95 * fiberSize k ≤ 100 * (FanLift.nbrs G W.val x).card :=
      fun h => hWg (mem_filter.mpr ⟨hWT,h⟩)
    have splitW : (FanLift.nbrs G W.val x).card + (holes G W.val x).card = W.val.card :=
      card_filter_add_card_filter_not (G.Adj x)
    have hn' : 4 * fiberSize k ≤ 100 * (holes G W.val x).card := by have := hlo W; omega
    have hp : 4 * (fiberSize k : ℝ) ≤ 100 * ((holes G W.val x).card : ℝ) := by exact_mod_cast hn'
    linarith only [hp]
  have cost : (bad.card : ℝ) * (0.04 * (fiberSize k : ℝ)) ≤
      ∑ W ∈ T, ((holes G W.val x).card : ℝ) := calc
    _ = ∑ _W ∈ bad, 0.04 * (fiberSize k : ℝ) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ W ∈ bad, ((holes G W.val x).card : ℝ) := sum_le_sum price
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => Nat.cast_nonneg _
  have quarter : 4 * (bad.card : ℝ) ≤ d F b := by
    apply le_of_mul_le_mul_left (a := (fiberSize k : ℝ)) _ hr
    linarith only [cost.trans hholes]
  have part : (bad.card : ℝ) + good.card = d F b := by exact_mod_cast card_sdiff_add_card_eq_card hg
  change 3 * d F b ≤ 4 * (good.card : ℝ)
  linarith only [quarter, part]

private theorem mask_of_dense (G : SimpleGraph V) {B : Finset (Finset V)}
    {θ : ℝ} {k : ℕ} (hθ : θ ≤ 1 / 10000000000)
    (hhi : ∀ W : ↥B, (W.val.card : ℝ) ≤ 1.01 * (fiberSize k : ℝ))
    {U W : ↥B} (hUW : (dense G B θ).Adj U W) :
    100000000 * (FanLift.missing G U.val W.val).card ≤ (fiberSize k)^2 := by
  have r0 : 0 ≤ (fiberSize k : ℝ) := Nat.cast_nonneg _
  have hp : θ * (U.val.card : ℝ) * W.val.card ≤
      (1 / 10000000000) * (1.01 * (fiberSize k : ℝ)) * (1.01 * (fiberSize k : ℝ)) :=
    mul_le_mul (mul_le_mul hθ (hhi U) (Nat.cast_nonneg _) (by norm_num)) (hhi W)
      (Nat.cast_nonneg _) (by positivity)
  have hm : (100000000 : ℝ) * miss G U.val W.val ≤ (fiberSize k : ℝ)^2 := by
    linarith only [hUW.2.trans hp, sq_nonneg (fiberSize k : ℝ)]
  exact_mod_cast hm

private theorem enough_common (G : SimpleGraph V) {B : Finset (Finset V)}
    {k : ℕ} {R D ε : ℝ} (h : Stab.Blocks G B R D ε) (hε : ε ≤ 0.25) (hD : 0 ≤ D)
    (hbudget : 2 * ((FanLift.size k : ℝ) + 100) ≤ D)
    (b : ↥B) (x : V) (hx : x ∈ b.val) (y : V) (hy : y ∈ b.val) :
    FanLift.size k < Fintype.card (G.commonNeighbors x y) := by
  classical
  have hs : ((N G x \ N G y).card : ℝ) + codeg G x y = d G x := by
    exact_mod_cast card_sdiff_add_card_inter (N G x) (N G y)
  have hdist := h.diameter _ b.property _ hx _ hy
  have hc : (FanLift.size k : ℝ) < codeg G x y := by
    linarith only [hs, h.deg_lo _ b.property _ hx, hdist, Nat.cast_nonneg (α := ℝ) (N G y \ N G x).card,
      hbudget, mul_le_mul_of_nonneg_right hε hD]
  have heq : Fintype.card (G.commonNeighbors x y) = (N G x ∩ N G y).card :=
    Fintype.card_of_finset' _ fun z => by simp only [mem_inter, N, mem_neighborFinset, mem_commonNeighbors]
  rw [heq]; exact_mod_cast hc

/-- A pruned dense quotient with all six finite lifting premises. Here `ℓ` is
the pruning parameter; the single guest-size budget implies ambient degree
largeness as well as a supply of fresh neighbor blocks. Isolates are allowed. -/
theorem exists_pruned_blocks (G : SimpleGraph V) (B : Finset (Finset V))
    {k : ℕ} {R D ε θ ℓ : ℝ} (h : Stab.Blocks G B R D ε) (hk : 100 ≤ k)
    (hℓ : 0 < ℓ) (hℓ₁ : ℓ ≤ 0.001) (hε : 0 ≤ ε) (hε₁ : ε ≤ ℓ / 1000)
    (hθ : 0 ≤ θ) (hθ₁ : θ ≤ min (ℓ / 1000) (1 / 10000000000))
    (hR : (fiberSize k : ℝ) ≤ R) (hR₁ : R ≤ 1.001 * (fiberSize k : ℝ))
    (hbudget : 2 * ((FanLift.size k : ℝ) + 100) ≤ ℓ * D / R) :
    ∃ F : SimpleGraph ↥B, F ≤ dense G B θ ∧
      flags (dense G B θ) - flags F ≤ 2 * (Fintype.card ↥B : ℝ) * (ℓ * D / R) ∧
      (∀ b : ↥B, F.degree b ≠ 0 → ℓ * D / R < d F b) ∧
      FanLift.Blocks F G (fun b : ↥B => b.val) k := by
  classical
  have hk0 : 0 < k := by omega
  have hnat : 0 < fiberSize k := by unfold fiberSize; positivity
  have hr : 1 ≤ (fiberSize k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hnat
  have hr0 : 0 < (fiberSize k : ℝ) := zero_lt_one.trans_le hr
  have hR0 := hr0.trans_le hR
  have hcut : 0 < ℓ * D / R := by
    linarith only [hbudget, Nat.cast_nonneg (α := ℝ) (FanLift.size k)]
  have hD : 0 ≤ D := (pos_of_mul_pos_right (a := ℓ) (by
    simpa only [zero_mul] using (lt_div_iff₀ hR0).mp hcut) hℓ.le).le
  have hcutD : ℓ * D / R ≤ D := (div_le_iff₀ hR0).mpr (by
    rw [mul_comm D]; exact mul_le_mul_of_nonneg_right (by linarith only [hr,hR,hℓ₁]) hD)
  have he : ε ≤ 0.001 := by linarith only [hε₁,hℓ₁]
  have hlo (W : ↥B) : 99 * fiberSize k ≤ 100 * W.val.card := by
    have hl : 0.99 * (fiberSize k : ℝ) ≤ (1-ε) * R :=
      mul_le_mul (by linarith only [he]) hR hr0.le (by linarith only [he])
    have hl' : 99 * (fiberSize k : ℝ) ≤ 100 * (W.val.card : ℝ) := by
      linarith only [hl.trans (h.size_lo _ W.property)]
    exact_mod_cast hl'
  have hhi (W : ↥B) : (W.val.card : ℝ) ≤ 1.01 * (fiberSize k : ℝ) := calc
    _ ≤ (1+ε) * R := h.size_hi _ W.property
    _ ≤ (1+ε) * (1.001 * (fiberSize k : ℝ)) :=
      mul_le_mul_of_nonneg_left hR₁ (by linarith only [hε])
    _ ≤ 1.001 * (1.001 * (fiberSize k : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith only [he]) (by positivity)
    _ ≤ _ := by linarith only [hr0]
  obtain ⟨F,hF,hloss,hmin⟩ := exists_degree_pruning (dense G B θ) hcut.le
  refine ⟨F,hF,hloss,hmin, ?_⟩
  constructor
  · exact fun b c hne => h.disjoint b.property c.property (fun heq => hne (Subtype.ext heq))
  · exact hlo
  · intro b
    have hu : 100 * (b.val.card : ℝ) ≤ 101 * (fiberSize k : ℝ) := by linarith only [hhi b]
    exact_mod_cast hu
  · exact fun b c hbc => mask_of_dense G (hθ₁.trans (min_le_right ..)) hhi (hF hbc)
  · intro b hb x hx
    have hθ' : θ ≤ 0.001 := by linarith only [hθ₁.trans (min_le_left ..),hℓ₁]
    have rows := row_holes_le G h hF hθ hhi b x hx
    have cost := row_budget hr0.le hR0 hR₁ hD (Nat.cast_nonneg (N F b).card) hθ' hε₁ (hmin b hb).le
    have hg := goodBlocks_three_quarters G F hr0 hlo b x (rows.trans cost)
    have hs : (FanLift.size k : ℝ) + 100 ≤
        ((FanLift.goodBlocks F G (fun W : ↥B => W.val) k b x).card : ℝ) := by
      linarith only [hg,hbudget,hmin b hb,Nat.cast_nonneg (α := ℝ) (FanLift.size k)]
    exact_mod_cast hs
  · exact fun b x hx y hy _ => enough_common G h (by linarith only [he]) hD (hbudget.trans hcutD)
      b x hx y hy

end Erdos713.Quotient
