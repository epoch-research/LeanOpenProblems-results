import Submission.Seq

/-!
# Almost-regularization for polynomial edge density

Maximize the number of directed edges divided by `n ^ (1 + ε)` over induced
subgraphs. In the maximizing vertex set, vertices of more than `k` times the
average degree form a set `B` of size at most `n / k`. Partition the vertices
into `k` nearly equal parts. By maximality, each part together with `B` spans
few edges; summing bounds all edges incident to `B`. After removing `B`, a
linear vertex penalty gives a nonempty induced subgraph of large minimum degree.
-/

namespace E571

open Finset

namespace Regularization

variable {X : Type} (G : SimpleGraph X)

open scoped Classical in
/-- Directed edges from `S` to `T`, counted as a real to work with densities. -/
private noncomputable def arcs (S T : Finset X) : ℝ := (G.interedges S T).card

open scoped Classical in
private noncomputable def degIn (T : Finset X) (x : X) : ℕ := (T.filter (G.Adj x)).card

private lemma arcs_sum (S T : Finset X) :
    arcs G S T = ∑ x ∈ S, (degIn G T x : ℝ) := by
  classical
  simp only [arcs, SimpleGraph.interedges_def, degIn, Finset.card_filter, Finset.sum_product,
    Nat.cast_sum]

private lemma arcs_mono {S S' T T' : Finset X} (hs : S ⊆ S') (ht : T ⊆ T') :
    arcs G S T ≤ arcs G S' T' := by
  classical
  unfold arcs
  exact_mod_cast card_le_card (G.interedges_mono hs ht)

private lemma degIn_mono {S T : Finset X} (h : S ⊆ T) (x : X) :
    degIn G S x ≤ degIn G T x := by
  classical
  exact card_le_card (Finset.filter_subset_filter _ h)

open scoped Classical in
private lemma arcs_univ [Fintype X] :
    arcs G univ univ = 2 * (G.edgeFinset.card : ℝ) := by
  rw [arcs_sum]
  simpa [degIn, ← G.neighborFinset_eq_filter] using
    (show (∑ x, (G.degree x : ℝ)) = 2 * (G.edgeFinset.card : ℝ) by
      exact_mod_cast G.sum_degrees_eq_twice_card_edges)

private lemma degree_induce (T : Finset X) (v : (T : Set X))
    [Fintype ((G.induce (T : Set X)).neighborSet v)] :
    (G.induce (T : Set X)).degree v = degIn G T v := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  unfold degIn
  apply card_bij (fun (w : T) _ => w.val)
  · intro w hw
    exact mem_filter.2 ⟨w.2, ((G.induce (T : Set X)).mem_neighborFinset v w).1 hw⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro x hx
    obtain ⟨hv, hw⟩ := mem_filter.1 hx
    exact ⟨⟨x, hv⟩, ((G.induce (T : Set X)).mem_neighborFinset v _).2 hw, rfl⟩

open scoped Classical in
/-- Deleting `B` costs at most twice the number of directed edges from `B` into `S`. -/
private lemma arcs_delete (S B : Finset X) :
    arcs G S S ≤ arcs G (S \ B) (S \ B) + 2 * arcs G B S := by
  have hsub : G.interedges S S ⊆
      G.interedges (S \ B) (S \ B) ∪ G.interedges B S ∪ G.interedges S B := by
    rintro ⟨x, y⟩ h
    obtain ⟨hx, hy, hxy⟩ := G.mem_interedges_iff.1 h
    by_cases hxb : x ∈ B
    · exact mem_union_left _ (mem_union_right _ (G.mk_mem_interedges_iff.2 ⟨hxb, hy, hxy⟩))
    by_cases hyb : y ∈ B
    · exact mem_union_right _ (G.mk_mem_interedges_iff.2 ⟨hx, hyb, hxy⟩)
    exact mem_union_left _ (mem_union_left _ (G.mk_mem_interedges_iff.2
      ⟨mem_sdiff.2 ⟨hx, hxb⟩, mem_sdiff.2 ⟨hy, hyb⟩, hxy⟩))
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  have hc' := card_union_le (G.interedges (S \ B) (S \ B)) (G.interedges B S)
  have := G.symm
  have hsym : (G.interedges S B).card = (G.interedges B S).card :=
    Rel.card_interedges_comm S B
  unfold arcs
  exact_mod_cast (show (G.interedges S S).card ≤
    (G.interedges (S \ B) (S \ B)).card + 2 * (G.interedges B S).card by omega)

/-- Linear-penalty pruning. The maximizing set is nonempty since the initial
score is positive and the empty set has score zero. -/
private lemma prune (L : Finset X) (b : ℝ) (hL : 2 * b * L.card < arcs G L L) :
    ∃ T ⊆ L, T.Nonempty ∧ ∀ x ∈ T, b ≤ degIn G T x := by
  classical
  let score (U : Finset X) := arcs G U U - 2 * b * U.card
  obtain ⟨T, hT, hmax⟩ := L.powerset.exists_max_image score ⟨L, mem_powerset_self _⟩
  have hTL := mem_powerset.1 hT
  have hpos : 0 < score T := lt_of_lt_of_le (sub_pos.2 hL) (hmax L (mem_powerset_self _))
  have hne : T.Nonempty := by
    by_contra! hempty
    simp [hempty, score, arcs] at hpos
  refine ⟨T, hTL, hne, fun x hx => ?_⟩
  have hc := hmax (T.erase x) (mem_powerset.2 ((erase_subset _ _).trans hTL))
  have hdel := arcs_delete G T {x}
  rw [sdiff_singleton_eq_erase, arcs_sum G {x}, sum_singleton] at hdel
  have hcard : ((T.erase x).card : ℝ) + 1 = T.card := by exact_mod_cast card_erase_add_one hx
  dsimp only [score] at hc
  rw [← hcard] at hc
  linarith

/-- Choose the partition size independently of the graph and of its density constant. -/
private lemma exists_scale {ε : ℝ} (hpos : 0 < ε) (hlt : ε < 1) :
    ∃ k : ℕ, 0 < k ∧ 4 * (3 : ℝ) ^ (1 + ε) ≤ (k : ℝ) ^ ε := by
  obtain ⟨k, hk⟩ := exists_nat_gt ((36 : ℝ) ^ ε⁻¹)
  have hkpos : (0 : ℝ) < k := (Real.rpow_pos_of_pos (by norm_num) _).trans hk
  refine ⟨k, by exact_mod_cast hkpos, ?_⟩
  have h3 : (3 : ℝ) ^ (1 + ε) ≤ 9 := calc
    _ ≤ (3 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = _ := by norm_num
  calc
    4 * (3 : ℝ) ^ (1 + ε) ≤ 36 := by linarith
    _ = ((36 : ℝ) ^ ε⁻¹) ^ ε := (Real.rpow_inv_rpow (by norm_num) hpos.ne').symm
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hk.le hpos.le

private lemma scale_bound {ε k n D : ℝ} (hε : 0 < ε) (hk : 0 < k) (hn : 0 ≤ n)
    (hD : 0 ≤ D) (hscale : 4 * (3 : ℝ) ^ (1 + ε) ≤ k ^ ε) :
    k * (D * (3 * n / k) ^ (1 + ε)) ≤ D * n ^ (1 + ε) / 4 := by
  have hkpow := Real.rpow_pos_of_pos hk ε
  have hratio : (3 : ℝ) ^ (1 + ε) / k ^ ε ≤ 1 / 4 :=
    (div_le_iff₀ hkpow).2 (by linarith)
  calc
    k * (D * (3 * n / k) ^ (1 + ε)) =
        D * n ^ (1 + ε) * ((3 : ℝ) ^ (1 + ε) / k ^ ε) := by
      rw [Real.div_rpow (by positivity) hk.le, Real.mul_rpow (by norm_num) hn,
        Real.rpow_one_add' hk.le (by linarith : 1 + ε ≠ 0)]
      field_simp
    _ ≤ D * n ^ (1 + ε) * (1 / 4) := by gcongr
    _ = _ := by ring

/-- A small set of vertices cannot send many edges into `S`: apply the density
bound to its union with each part of an equipartition of `S`. -/
private lemma small_set_bound {S B : Finset X} {ε D : ℝ} {k : ℕ} (hpos : 0 < ε)
    (hk : 0 < k) (hscale : 4 * (3 : ℝ) ^ (1 + ε) ≤ (k : ℝ) ^ ε)
    (hD : 0 ≤ D) (hbound : ∀ U : Finset X, arcs G U U ≤ D * (U.card : ℝ) ^ (1 + ε))
    (hB : B.card * k ≤ S.card) : arcs G B S ≤ D * (S.card : ℝ) ^ (1 + ε) / 4 := by
  classical
  rcases B.eq_empty_or_nonempty with rfl | hne
  · simp [arcs]; positivity
  have hkn : k ≤ S.card := (Nat.le_mul_of_pos_left k hne.card_pos).trans hB
  obtain ⟨Q, hQ, hparts⟩ := Finpartition.exists_equipartition_card_eq S hk.ne' hkn
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hlocal (U : Finset X) (hU : U ∈ Q.parts) :
      arcs G B U ≤ D * (3 * (S.card : ℝ) / k) ^ (1 + ε) := by
    have hUcard := hQ.card_part_le_average_add_one hU
    rw [hparts] at hUcard
    have hUk := Nat.mul_le_mul_right k hUcard
    have hUk' := Nat.div_mul_le_self S.card k
    have hUk'' := Nat.mul_le_mul_right k (card_union_le B U)
    have hnat : (B ∪ U).card * k ≤ 3 * S.card := by nlinarith
    have hsize : ((B ∪ U).card : ℝ) ≤ 3 * (S.card : ℝ) / k :=
      (le_div_iff₀ hkr).2 (by exact_mod_cast hnat)
    calc
      arcs G B U ≤ arcs G (B ∪ U) (B ∪ U) := arcs_mono G subset_union_left subset_union_right
      _ ≤ _ := hbound _
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hsize (by positivity)) hD
  calc
    arcs G B S = ∑ U ∈ Q.parts, arcs G B U := by
      unfold arcs SimpleGraph.interedges
      exact_mod_cast Rel.card_interedges_finpartition_right G.Adj B Q
    _ ≤ ∑ _U ∈ Q.parts, D * (3 * (S.card : ℝ) / k) ^ (1 + ε) := sum_le_sum hlocal
    _ = (k : ℝ) * (D * (3 * (S.card : ℝ) / k) ^ (1 + ε)) := by simp [hparts]
    _ ≤ _ := scale_bound hpos hkr (by positivity) hD hscale

/-- Choose an induced subgraph attaining the maximum normalized edge count. -/
private lemma density_max [Fintype X] {ε C : ℝ} (hε : 0 < ε) (hC : 0 < C)
    (he : C * (Fintype.card X : ℝ) ^ (1 + ε) < edgeCount G) :
    ∃ (S : Finset X) (D : ℝ), S.Nonempty ∧ C < D ∧
      arcs G S S = D * (S.card : ℝ) ^ (1 + ε) ∧
      ∀ U : Finset X, arcs G U U ≤ D * (U.card : ℝ) ^ (1 + ε) := by
  classical
  let f (U : Finset X) := arcs G U U / (U.card : ℝ) ^ (1 + ε)
  obtain ⟨S, _, hmax⟩ := (univ : Finset (Finset X)).exists_max_image f univ_nonempty
  have hfull : C * ((univ : Finset X).card : ℝ) ^ (1 + ε) < arcs G univ univ := by
    rw [card_univ, arcs_univ]
    exact he.trans_le (by
      change (G.edgeFinset.card : ℝ) ≤ 2 * G.edgeFinset.card
      linarith [Nat.cast_nonneg (α := ℝ) G.edgeFinset.card])
  have hn : (univ : Finset X).Nonempty := by
    have ha : 0 < arcs G univ univ := lt_of_le_of_lt (by positivity) hfull
    by_contra! h
    simp [h, arcs] at ha
  have hD : C < f S := ((lt_div_iff₀ (Real.rpow_pos_of_pos (Nat.cast_pos.2 hn.card_pos) _)).2
    hfull).trans_le (hmax univ (mem_univ _))
  have hS : S.Nonempty := by
    by_contra! h
    simp [h, f, arcs] at hD
    linarith
  refine ⟨S, f S, hS, hD, (div_mul_cancel₀ _ (Real.rpow_pos_of_pos
    (Nat.cast_pos.2 hS.card_pos) _).ne').symm, fun U => ?_⟩
  rcases U.eq_empty_or_nonempty with rfl | hU
  · simp [arcs, Real.zero_rpow (by linarith : 1 + ε ≠ 0)]
  exact (div_le_iff₀ (Real.rpow_pos_of_pos (Nat.cast_pos.2 hU.card_pos) _)).1
    (hmax U (mem_univ _))

/-- Remove the high-degree vertices, then prune the low-degree vertices. -/
private lemma trim {S : Finset X} {k : ℕ} {a : ℝ} (hS : S.Nonempty) (ha : 0 < a)
    (havg : arcs G S S = a * S.card)
    (hsmall : ∀ B : Finset X, B.card * k ≤ S.card → arcs G B S ≤ arcs G S S / 4) :
    ∃ T ⊆ S, T.Nonempty ∧ ∀ x ∈ T, a / 8 ≤ degIn G T x ∧ (degIn G T x : ℝ) ≤ k * a := by
  classical
  let B := S.filter fun x => (k : ℝ) * a < degIn G S x
  have hBS : B ⊆ S := filter_subset _ _
  have hBsize : (B.card : ℝ) * ((k : ℝ) * a) ≤ a * S.card := calc
    _ = ∑ _x ∈ B, (k : ℝ) * a := by simp
    _ ≤ ∑ x ∈ B, (degIn G S x : ℝ) := sum_le_sum fun x hx => (mem_filter.1 hx).2.le
    _ = arcs G B S := (arcs_sum G B S).symm
    _ ≤ arcs G S S := arcs_mono G hBS Subset.rfl
    _ = _ := havg
  rw [← mul_assoc, mul_comm a] at hBsize
  have hB : B.card * k ≤ S.card := by exact_mod_cast le_of_mul_le_mul_right hBsize ha
  have hfew := hsmall B hB
  let L := S \ B
  have hLS : L ⊆ S := sdiff_subset
  have hcard : (L.card : ℝ) ≤ S.card := by exact_mod_cast card_le_card hLS
  have hloss : arcs G S S ≤ arcs G L L + 2 * arcs G B S := arcs_delete G S B
  have hpos : 0 < a * S.card := mul_pos ha (Nat.cast_pos.2 hS.card_pos)
  have hL : 2 * (a / 8) * L.card < arcs G L L := by
    linarith only [mul_le_mul_of_nonneg_left hcard ha.le, hpos, hloss, hfew, havg]
  obtain ⟨T, hTL, hT, hm⟩ := prune G L (a / 8) hL
  have hTS := hTL.trans hLS
  refine ⟨T, hTS, hT, fun x hx => ⟨hm x hx, ?_⟩⟩
  have hxL := mem_sdiff.1 (hTL hx)
  have hdeg : (degIn G S x : ℝ) ≤ k * a := le_of_not_gt fun h =>
    hxL.2 (mem_filter.2 ⟨hxL.1, h⟩)
  exact (Nat.cast_le.2 (degIn_mono G hTS x)).trans hdeg

end Regularization

open Regularization in
/-- Erdős–Simonovits almost-regularization. The ratio `K` depends only on `ε`.
The extracted induced graph is nonempty and its degree scale is compared to
its own order, not to the order of the original graph. -/
theorem exists_almost_regular {ε : ℝ} (hpos : 0 < ε) (hlt : ε < 1) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ {X : Type} [Fintype X] (G : SimpleGraph X) (C : ℝ),
      0 < C → 8 * C * (Fintype.card X : ℝ) ^ (1 + ε) < edgeCount G →
      ∃ (T : Finset X) (d : ℕ), T.Nonempty ∧ Degrees (G.induce (T : Set X)) d (K * d) ∧
        C * (T.card : ℝ) ^ ε < d := by
  classical
  obtain ⟨k, hk, hscale⟩ := exists_scale hpos hlt
  refine ⟨8 * k, by omega, ?_⟩
  intro X _ G C hC he
  obtain ⟨S, D, hS, hCD, hDS, hmax⟩ := density_max G hpos (by positivity : 0 < 8 * C) he
  have hD : 0 < D := lt_trans (by positivity) hCD
  have hn : (0 : ℝ) < S.card := Nat.cast_pos.2 hS.card_pos
  let a := D * (S.card : ℝ) ^ ε
  have ha : 0 < a := mul_pos hD (Real.rpow_pos_of_pos hn ε)
  have havg : arcs G S S = a * S.card := by
    rw [hDS, Real.rpow_one_add' hn.le (by linarith : 1 + ε ≠ 0)]
    dsimp [a]; ring
  obtain ⟨T, hTS, hTne, hT⟩ := trim G (k := k) hS ha havg (fun B hB => by
    rw [hDS]; exact small_set_bound G hpos hk hscale hD.le hmax hB)
  refine ⟨T, ⌈a / 8⌉₊, hTne, ?_, ?_⟩
  · intro x
    rw [@degree_induce X G T x]
    obtain ⟨hm, hM⟩ := hT ↑x x.property
    refine ⟨Nat.ceil_le.2 hm, ?_⟩
    have hround : a ≤ 8 * (⌈a / 8⌉₊ : ℝ) := by linarith [Nat.le_ceil (a / 8)]
    have hkd : (degIn G T x : ℝ) ≤ 8 * (k : ℝ) * (⌈a / 8⌉₊ : ℝ) := by
      linarith only [hM, mul_le_mul_of_nonneg_left hround (Nat.cast_nonneg (α := ℝ) k)]
    exact_mod_cast hkd
  · refine lt_of_lt_of_le ?_ (Nat.le_ceil _)
    calc
      C * (T.card : ℝ) ^ ε ≤ C * (S.card : ℝ) ^ ε := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (Nat.cast_le.2 (card_le_card hTS)) hpos.le) hC.le
      _ < a / 8 := by
        dsimp [a]
        linarith only [mul_lt_mul_of_pos_right hCD (Real.rpow_pos_of_pos hn ε)]

/-- It suffices to prove the upper bound on **nonempty** almost-regular hosts. -/
theorem Pat.upper_of_regular_nonempty (P : Pat) {ε : ℝ} (hpos : 0 < ε) (hlt : ε < 1)
    (H : ∀ K : ℕ, 1 ≤ K → ∃ C : ℝ, 0 < C ∧
      ∀ (X : Type) [Fintype X] [Nonempty X] (G : SimpleGraph X) (s : X → Bool) (d : ℕ),
        (∀ ⦃x y⦄, G.Adj x y → s x ≠ s y) → Degrees G d (K * d) →
        C * (Fintype.card X : ℝ) ^ ε < d → P.Fits G s) : P.Upper (1 + ε) := by
  classical
  obtain ⟨K, hK, hreg⟩ := exists_almost_regular hpos hlt
  obtain ⟨C, hC, hfit⟩ := H K hK
  refine ⟨8 * C, by positivity, ?_⟩
  intro X _ G s hs he
  obtain ⟨T, d, hT, hd, hdense⟩ := hreg G C hC he
  have : Nonempty T := hT.to_subtype
  obtain ⟨f, hf, hcol⟩ := hfit T (G.induce (T : Set X)) (fun x => s x.val) d
    (fun {_ _} h => hs h) hd (by simpa only [Fintype.card_coe] using hdense)
  exact ⟨f.trans (Function.Embedding.subtype _), hf, hcol⟩

/-- The upper bound for almost-regular hosts implies the unrestricted upper bound. -/
theorem Pat.upper_of_regular (P : Pat) {ε : ℝ} (hpos : 0 < ε) (hlt : ε < 1)
    (H : ∀ K : ℕ, 1 ≤ K → ∃ C : ℝ, 0 < C ∧
      ∀ (X : Type) [Fintype X] (G : SimpleGraph X) (s : X → Bool) (d : ℕ),
        (∀ ⦃x y⦄, G.Adj x y → s x ≠ s y) → Degrees G d (K * d) →
        C * (Fintype.card X : ℝ) ^ ε < d → P.Fits G s) : P.Upper (1 + ε) := by
  apply P.upper_of_regular_nonempty hpos hlt
  intro K hK
  obtain ⟨C, hC, h⟩ := H K hK
  exact ⟨C, hC, fun X _ _ => h X⟩

end E571
