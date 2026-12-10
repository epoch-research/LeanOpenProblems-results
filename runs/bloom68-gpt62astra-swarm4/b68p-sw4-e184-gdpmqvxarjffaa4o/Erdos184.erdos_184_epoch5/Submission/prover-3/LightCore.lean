import FormalConjecturesUtil

/-!
# An induced core from a light degree sum

We count each internal edge twice. Maximizing this count minus a fixed price per
vertex gives both a lower bound on the degrees that remain and an upper bound
on the sum of the degrees in `M` of the vertices that were removed.
-/

open SimpleGraph

namespace Erdos184.Core

variable {V : Type*}

open scoped Classical in
/-- The number of neighbors of `v` in `A`, even when `v` does not belong to `A`. -/
private noncomputable def degIn (G : SimpleGraph V) (A : Finset V) (v : V) : ℝ :=
  ∑ w ∈ A, if G.Adj v w then 1 else 0

private theorem degIn_nonneg (G : SimpleGraph V) (A : Finset V) (v : V) :
    0 ≤ degIn G A v :=
  Finset.sum_nonneg fun _ _ ↦ by split <;> norm_num

private theorem degIn_mono (G : SimpleGraph V) {A B : Finset V} (h : A ⊆ B) (v : V) :
    degIn G A v ≤ degIn G B v :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ ↦ by split <;> norm_num

open scoped Classical in
private theorem degIn_eq_degree_induce [Fintype V] (G : SimpleGraph V) (A : Finset V) (v : A) :
    degIn G A v = ((G.induce (A : Set V)).degree v : ℝ) := by
  have he := congrArg Finset.card (map_neighborFinset_induce (G := G) (s := (A : Set V)) v)
  simp only [Finset.card_map, card_neighborFinset_eq_degree, Finset.toFinset_coe] at he
  have hf : A.filter (G.Adj v) = G.neighborFinset v ∩ A := by
    ext w; simp [and_comm]
  rw [degIn, Finset.sum_boole, hf, ← he]
  congr!

open scoped Classical in
private theorem degIn_eq_degree_of_neighbors [Fintype V] (G : SimpleGraph V) (M : Finset V)
    {v : V} (hn : ∀ w, G.Adj v w → w ∈ M) : degIn G M v = (G.degree v : ℝ) := by
  have hs : M.filter (G.Adj v) = G.neighborFinset v := by
    ext w
    rw [Finset.mem_filter, G.mem_neighborFinset]
    exact ⟨And.right, fun h ↦ ⟨hn w h, h⟩⟩
  rw [degIn, Finset.sum_boole, hs, G.card_neighborFinset_eq_degree]

private noncomputable def twiceEdges (G : SimpleGraph V) (A : Finset V) : ℝ :=
  ∑ v ∈ A, degIn G A v

open scoped Classical in
/-- Removing `v` loses one copy in each orientation of every edge incident with `v`. -/
private theorem twiceEdges_erase (G : SimpleGraph V) (A : Finset V) {v : V} (hv : v ∈ A) :
    twiceEdges G (A.erase v) + 2 * degIn G A v = twiceEdges G A := by
  have row (x : V) : degIn G (A.erase v) x + (if G.Adj v x then 1 else 0) = degIn G A x := by
    rw [G.adj_comm v x]
    exact Finset.sum_erase_add A (fun y ↦ if G.Adj x y then (1 : ℝ) else 0) hv
  have hrows : twiceEdges G (A.erase v) + degIn G (A.erase v) v =
      ∑ x ∈ A.erase v, degIn G A x := by
    change (∑ x ∈ A.erase v, degIn G (A.erase v) x) +
      (∑ x ∈ A.erase v, if G.Adj v x then (1 : ℝ) else 0) = _
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ row x
  have hself : degIn G (A.erase v) v = degIn G A v := by simpa using row v
  rw [hself] at hrows
  have hcols := Finset.sum_erase_add A (degIn G A) hv
  change _ = twiceEdges G A at hcols
  linarith only [hrows, hcols]

open scoped Classical in
/-- Price a vertex at `2 * a` oriented edges. Compare a maximizer first with a
one-vertex deletion, then with all of `M`. -/
private theorem priced_core [Fintype V] (G : SimpleGraph V) (M : Finset V) {a : ℝ} (ha : 0 ≤ a) :
    ∃ H ⊆ M, (∀ v : H, a ≤ ((G.induce (H : Set V)).degree v : ℝ)) ∧
      ∑ v ∈ M \ H, degIn G M v ≤ 2 * a * (M.card : ℝ) := by
  let score (A : Finset V) : ℝ := twiceEdges G A - 2 * a * A.card
  obtain ⟨H, hH, hmax⟩ := M.powerset.exists_max_image score M.powerset_nonempty
  have hHM := Finset.mem_powerset.mp hH
  refine ⟨H, hHM, ?_, ?_⟩
  · intro v
    have he := hmax (H.erase (v : V))
      (Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hHM))
    have hc : ((H.erase (v : V)).card : ℝ) + 1 = H.card := by
      exact_mod_cast Finset.card_erase_add_one v.property
    dsimp only [score] at he
    rw [← hc] at he
    rw [← degIn_eq_degree_induce]
    linarith only [he, twiceEdges_erase G H v.property]
  · have he := hmax M (Finset.mem_powerset.mpr (by rfl))
    dsimp only [score] at he
    have hpart := Finset.sum_sdiff (f := degIn G M) hHM
    change _ = twiceEdges G M at hpart
    have hmono : twiceEdges G H ≤ ∑ v ∈ H, degIn G M v :=
      Finset.sum_le_sum fun v _ ↦ degIn_mono G hHM v
    have hprice : 0 ≤ 2 * a * (H.card : ℝ) := by positivity
    linarith only [he, hpart, hmono, hprice]

open scoped Classical in
/-- At most `|M| / 50` vertices of degree in `M` at least `100 * a` can be lost. -/
private theorem retain_high [Fintype V] (G : SimpleGraph V) (M B : Finset V) (hB : B ⊆ M)
    {a : ℝ} (ha : 0 < a) (hh : ∀ v ∈ B, 100 * a ≤ degIn G M v) :
    ∃ H ⊆ M, (∀ v : H, a ≤ ((G.induce (H : Set V)).degree v : ℝ)) ∧
      50 * (B \ H).card ≤ M.card := by
  obtain ⟨H, hHM, hcore, hrem⟩ := priced_core G M ha.le
  refine ⟨H, hHM, hcore, ?_⟩
  have hsub : B \ H ⊆ M \ H := fun v hv ↦ Finset.mem_sdiff.mpr
    ⟨hB (Finset.mem_sdiff.mp hv).1, (Finset.mem_sdiff.mp hv).2⟩
  have hbound : ((B \ H).card : ℝ) * (100 * a) ≤ 2 * a * M.card := calc
    _ = ∑ _v ∈ B \ H, 100 * a := by simp [nsmul_eq_mul]
    _ ≤ ∑ v ∈ B \ H, degIn G M v :=
      Finset.sum_le_sum fun v hv ↦ hh v (Finset.mem_sdiff.mp hv).1
    _ ≤ ∑ v ∈ M \ H, degIn G M v :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ ↦ degIn_nonneg G M v
    _ ≤ _ := hrem
  have hc : (50 * ((B \ H).card : ℝ)) * a ≤ (M.card : ℝ) * a := by linarith only [hbound]
  exact_mod_cast le_of_mul_le_mul_right hc ha

/-- With `a = m^(999/1000)`, the weight of `100 * a` eventually exceeds `6/m`.
The exponent in the growth estimate is `1 - (999/1000) * (10001/10000) > 0`. -/
private theorem exists_light_scale : ∃ m₀ : ℕ, ∀ m ≥ m₀, 0 < m ∧
    6 ≤ (m : ℝ) * (100 * (m : ℝ) ^ ((999 : ℝ) / 1000)) ^ (-(10001 : ℝ) / 10000) := by
  let b : ℝ := 999 / 1000
  let p : ℝ := -(10001 : ℝ) / 10000
  let c : ℝ := 100 ^ p
  have hc : 0 < c := Real.rpow_pos_of_pos (by norm_num) _
  have he : 0 < 1 + b * p := by norm_num [b, p]
  have hg : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 + b * p)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop
  obtain ⟨k, hk⟩ := Filter.tendsto_atTop_atTop.mp hg (6 / c)
  refine ⟨max k 1, fun m hm ↦ ?_⟩
  have hmpos : 0 < m := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right k 1).trans hm)
  have hmr : 0 < (m : ℝ) := Nat.cast_pos.mpr hmpos
  refine ⟨hmpos, ?_⟩
  change 6 ≤ (m : ℝ) * (100 * (m : ℝ) ^ b) ^ p
  calc
    6 ≤ (m : ℝ) ^ (1 + b * p) * c := (div_le_iff₀ hc).mp (hk m ((le_max_left k 1).trans hm))
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : 0 ≤ (100 : ℝ)) (Real.rpow_nonneg hmr.le b),
        ← Real.rpow_mul hmr.le, Real.rpow_add hmr, Real.rpow_one]
      dsimp only [c]; ring

/-- A vertex below `D` has weight at least `D ^ p` because `p ≤ 0`. -/
private theorem few_low (S : Finset V) (d : V → ℕ) {D p : ℝ} {m : ℕ} (hp : p ≤ 0)
    (hD : 0 ≤ D) (hscale : 6 ≤ (m : ℝ) * D ^ p) (hpos : ∀ v ∈ S, 0 < d v)
    (hlight : ∑ v ∈ S, (d v : ℝ) ^ p < 1) :
    6 * (S.filter fun v ↦ (d v : ℝ) < D).card < m := by
  let L := S.filter fun v ↦ (d v : ℝ) < D
  have hsub : L ⊆ S := Finset.filter_subset _ _
  have hsum : (L.card : ℝ) * D ^ p ≤ ∑ v ∈ S, (d v : ℝ) ^ p := calc
    _ = ∑ _v ∈ L, D ^ p := by simp [nsmul_eq_mul]
    _ ≤ ∑ v ∈ L, (d v : ℝ) ^ p := Finset.sum_le_sum fun v hv ↦
      Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr (hpos v (hsub hv)))
        (Finset.mem_filter.mp hv).2.le hp
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ ↦
      Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h : (6 * (L.card : ℝ)) * D ^ p < (m : ℝ) * D ^ p := by
    linarith only [hsum.trans_lt hlight, hscale]
  exact_mod_cast lt_of_mul_lt_mul_right h (Real.rpow_nonneg hD _)

/-- A single absolute cutoff; its definition does not involve a graph or a vertex type. -/
noncomputable def lightCoreThreshold : ℕ := Classical.choose exists_light_scale

open scoped Classical in
/-- In a sufficiently large `M` containing `S` and its neighbors, a light sum on `S`
forces an induced core with minimum degree at least `|M|^(999/1000)`. It retains a
set `T` of vertices of `S` with `|M| ≤ 20 |T|`. -/
theorem light_core [Fintype V] (G : SimpleGraph V) (S M : Finset V) (hSM : S ⊆ M)
    (hcard : M.card ≤ 3 * S.card) (hn : ∀ v ∈ S, ∀ w, G.Adj v w → w ∈ M)
    (hdeg : ∀ v, 2 ≤ G.degree v)
    (hlight : ∑ v ∈ S, (G.degree v : ℝ) ^ (-(10001 : ℝ) / 10000) < 1)
    (hm : lightCoreThreshold ≤ M.card) :
    ∃ H T : Finset V, H ⊆ M ∧ T.Nonempty ∧ T ⊆ S ∧ T ⊆ H ∧ M.card ≤ 20 * T.card ∧
      ∀ v : H, (M.card : ℝ) ^ ((999 : ℝ) / 1000) ≤ ((G.induce (H : Set V)).degree v : ℝ) := by
  obtain ⟨hmpos, hscale⟩ := Classical.choose_spec exists_light_scale M.card hm
  let a := (M.card : ℝ) ^ ((999 : ℝ) / 1000)
  have ha : 0 < a := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hmpos) _
  let L := S.filter fun v ↦ (G.degree v : ℝ) < 100 * a
  let B := S \ L
  have hlow : 6 * L.card < M.card := few_low S (fun v ↦ G.degree v) (by norm_num)
    (mul_nonneg (by norm_num) ha.le) hscale
    (fun v _ ↦ lt_of_lt_of_le (by decide : 0 < 2) (hdeg v)) hlight
  have hBS : B ⊆ S := Finset.sdiff_subset
  have hhigh (v : V) (hv : v ∈ B) : 100 * a ≤ degIn G M v := by
    rw [degIn_eq_degree_of_neighbors G M (hn v (hBS hv))]
    exact le_of_not_gt fun h ↦ (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨hBS hv, h⟩)
  obtain ⟨H, hHM, hcore, hlost⟩ := retain_high G M B (hBS.trans hSM) ha hhigh
  have hpartition : B.card + L.card = S.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have hsurv := Finset.card_sdiff_add_card_inter B H
  have hsize : M.card ≤ 20 * (B ∩ H).card := by omega
  exact ⟨H, B ∩ H, hHM, Finset.card_pos.mp (by omega), Finset.inter_subset_left.trans hBS,
    Finset.inter_subset_right, hsize, hcore⟩

open scoped Classical in
/-- Universe-polymorphic existential version of `light_core`, witnessed in every
universe by the same natural number `lightCoreThreshold`. -/
theorem exists_light_core_threshold :
    ∃ m₀ : ℕ, ∀ {W : Type*} [Fintype W] (G : SimpleGraph W) (S M : Finset W),
      S ⊆ M → M.card ≤ 3 * S.card → (∀ v ∈ S, ∀ w, G.Adj v w → w ∈ M) →
      (∀ v, 2 ≤ G.degree v) →
      (∑ v ∈ S, (G.degree v : ℝ) ^ (-(10001 : ℝ) / 10000) < 1) → m₀ ≤ M.card →
      ∃ H T : Finset W, H ⊆ M ∧ T.Nonempty ∧ T ⊆ S ∧ T ⊆ H ∧ M.card ≤ 20 * T.card ∧
        ∀ v : H, (M.card : ℝ) ^ ((999 : ℝ) / 1000) ≤ ((G.induce (H : Set W)).degree v : ℝ) :=
  ⟨lightCoreThreshold, fun G S M ↦ light_core G S M⟩

end Erdos184.Core
