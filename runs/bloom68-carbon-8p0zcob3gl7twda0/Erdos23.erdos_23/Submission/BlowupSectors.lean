import Submission.SectorModels

/-!
# Blowup Invariance and Fiber-Omission Lemmas Across All 6 Sectors

This module proves the exact blowup-invariance and `< k` fiber-omission lemmas connecting a
vertex-minimal counterexample `(G, w)` on `Fin k` (`k ≥ 1`) to its uniform `M`-blowup
`(blowupGraph G M, blowupWeight w M)` (`M ≥ 1`):

1. **`edgeDensity_blowup`**: `edgeDensity (blowupGraph G M) (blowupWeight w M) = edgeDensity G w`.
2. **`exists_nbr_of_pos_weightedDeg` & `exists_both_sides_of_min_cut`**:
   Positivity `weightedDeg G w x > 4 / 25 > 0` guarantees every vertex has a neighbor in `G` and
   every optimal cut `c` on `(G, w)` takes both values `true` and `false`.
3. **Universal Fiber-Omission Witnesses (`fiber_omitted_of_...`)**:
   Certifies the `∃ x₀ : Fin k, ∀ a : Fin M, (x₀, a) ∉ Z` hypothesis of
   `exists_cut_le_of_fiber_omitted` for every forbid-mask type used across `T6_8`, `T5_7`, `T3_6c`,
   `T3_5`, `T2_m`, and `T2_b`:
   - `fiber_omitted_of_forbid_fiber_pred` (any fiber-invariant predicate satisfied by an anchor vertex,
     including exact anchor adjacency + global cut sign + `A / B / R` membership),
   - `fiber_omitted_of_forbid_nbr` (forbidding `N_H(r)` omits `{y₀} × Fin M` for `G.Adj r.1 y₀`),
   - `fiber_omitted_of_forbid_cut_side` (forbidding `V_+` or `V_-` of a lifted KKT cut),
   - `fiber_omitted_of_forbid_partA` and `fiber_omitted_of_forbid_partB` (forbidding `A = N_H(u)` or
     `B = N_H(v)` of a base edge `H.Adj u v`).
-/

open SimpleGraph BigOperators

namespace Erdos23

section BlowupMoments

/-- `edgeDensity` is strictly invariant under uniform `M`-blowups (`M ≥ 1`). -/
lemma edgeDensity_blowup {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V → ℝ)
    {M : ℕ} (hM : 1 ≤ M) :
    edgeDensity (blowupGraph G M) (blowupWeight w M) = edgeDensity G w := by
  rw [edgeDensity_eq_sum_weightedDeg, edgeDensity_eq_sum_weightedDeg]
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hrow : ∀ a : Fin M,
      blowupWeight w M (x, a) * weightedDeg (blowupGraph G M) (blowupWeight w M) (x, a) =
      (w x / (M : ℝ)) * weightedDeg G w x := fun a => by
    rw [weightedDeg_blowup G w hM (x, a)]
    rfl
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- Any general `n`-tuple observable on `blowupGraph G M` that depends only on the base coordinates
`Fin.map Prod.fst` has the exact same `tupleExpect` under `blowupWeight w M` as under `w`! -/
lemma tupleExpect_blowup_fst {V : Type*} [Fintype V] (w : V → ℝ) {M n : ℕ} (hM : 1 ≤ M)
    (F : (Fin n → V) → ℝ) :
    tupleExpect (blowupWeight w M) (fun t : Fin n → V × Fin M => F (fun i => (t i).1)) =
      tupleExpect w F := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
  unfold tupleExpect tupleWeight blowupWeight
  let e_prod : ((Fin n → V) × (Fin n → Fin M)) ≃ (Fin n → V × Fin M) :=
    { toFun := fun p i => (p.1 i, p.2 i)
      invFun := fun t => (fun i => (t i).1, fun i => (t i).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp e_prod, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun tV _ => ?_
  change (∑ tM : Fin n → Fin M, (∏ i : Fin n, w (tV i) / (M : ℝ)) * F tV) = _
  simp [Finset.prod_div_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
    Fintype.card_fin, Finset.prod_const, nsmul_eq_mul]
  have hpow_ne : ((M : ℝ) ^ n) ≠ 0 := pow_ne_zero n hM_ne
  field_simp

/-- `c5TriggerKernel` expectation is strictly invariant under uniform `M`-blowups (`M ≥ 1`). -/
lemma tupleExpect_c5TriggerKernel_blowup {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → ℝ) {M : ℕ} (hM : 1 ≤ M) :
    tupleExpect (blowupWeight w M) (c5TriggerKernel (blowupGraph G M)) =
      tupleExpect w (c5TriggerKernel G) := by
  classical
  have h_eq : c5TriggerKernel (blowupGraph G M) =
      (fun t : Fin 8 → V × Fin M => c5TriggerKernel G (fun i => (t i).1)) := by
    ext t
    simp only [c5TriggerKernel, isC5Walk, inW, tupleCycle, blowupGraph]
    congr! 1
  rw [h_eq]
  exact tupleExpect_blowup_fst w hM (c5TriggerKernel G)

end BlowupMoments

section FiberOmission

/-- If `0 < weightedDeg G w x` and `∀ y, 0 ≤ w y`, then `x` has at least one neighbor in `G`. -/
lemma exists_nbr_of_pos_weightedDeg {V : Type*} [Fintype V] (G : SimpleGraph V)
    {w : V → ℝ} {x : V} (hpos : 0 < weightedDeg G w x) :
    ∃ y : V, G.Adj x y := by
  classical
  by_contra! hno
  unfold weightedDeg at hpos
  have hz : (∑ y : V, if G.Adj x y then w y else 0) = 0 :=
    Finset.sum_eq_zero fun y _ => if_neg (hno y)
  linarith

/-- On a counterexample where `k ≥ 1`, `∀ x, 0 < w x`, `∀ x, 0 < weightedDeg G w x`, and `c`
achieves `minMonoWeight G w`, `c` takes BOTH boolean values `true` and `false`! -/
lemma exists_both_sides_of_min_cut {k : ℕ} (hk : 1 ≤ k) (G : SimpleGraph (Fin k))
    {w : Fin k → ℝ} (hw_pos : ∀ x, 0 < w x) (hdeg_pos : ∀ x, 0 < weightedDeg G w x)
    {c : Fin k → Bool} (hc_min : monoWeight G w c = minMonoWeight G w) (b : Bool) :
    ∃ x₀ : Fin k, c x₀ = b := by
  by_contra! hall
  let z₀ : Fin k := ⟨0, by omega⟩
  have hconst : ∀ y : Fin k, c y = !b := fun y => Bool.eq_not_iff.mpr (hall y)
  have hmono_eq : monoDeg G w c z₀ = weightedDeg G w z₀ := by
    classical
    unfold monoDeg weightedDeg
    refine Finset.sum_congr rfl fun y _ => ?_
    simp [hconst z₀, hconst y]
  have hhalf := monoDeg_le_half_weightedDeg_of_min G w c hc_min z₀ (hw_pos z₀)
  have hd := hdeg_pos z₀
  linarith

/-- **Universal Fiber-Predicate Omission**: If `P : Fin k → Prop` holds at `x₀` and no element of
`Z : Finset (Fin k × Fin M)` satisfies `P z.1`, then `Z` omits the entire fiber `{x₀} × Fin M`. -/
lemma fiber_omitted_of_forbid_fiber_pred {k M : ℕ} {Z : Finset (Fin k × Fin M)}
    (P : Fin k → Prop) {x₀ : Fin k} (hx₀ : P x₀) (hforb : ∀ z ∈ Z, ¬ P z.1) :
    ∃ y₀ : Fin k, ∀ a : Fin M, (y₀, a) ∉ Z :=
  ⟨x₀, fun a hmem => hforb (x₀, a) hmem hx₀⟩

/-- **Anchor Neighborhood Omission**: If `Z` forbids neighbors of `r : Fin k × Fin M` and
`0 < weightedDeg G w r.1`, then `Z` omits `{y₀} × Fin M` for some neighbor `G.Adj r.1 y₀`. -/
lemma fiber_omitted_of_forbid_nbr {k M : ℕ} {G : SimpleGraph (Fin k)} {w : Fin k → ℝ}
    {r : Fin k × Fin M} (hdeg : 0 < weightedDeg G w r.1)
    {Z : Finset (Fin k × Fin M)} (hforb : ∀ z ∈ Z, ¬ (blowupGraph G M).Adj r z) :
    ∃ y₀ : Fin k, ∀ a : Fin M, (y₀, a) ∉ Z := by
  obtain ⟨y₀, hy₀⟩ := exists_nbr_of_pos_weightedDeg G hdeg
  exact ⟨y₀, fun a hmem => hforb (y₀, a) hmem hy₀⟩

/-- **Global Cut Side Omission**: If `Z` forbids side `b : Bool` of a lifted optimal cut `liftCut M c`,
then `Z` omits `{x₀} × Fin M` for some `c x₀ = b`. -/
lemma fiber_omitted_of_forbid_cut_side {k M : ℕ} (hk : 1 ≤ k) {G : SimpleGraph (Fin k)}
    {w : Fin k → ℝ} (hw_pos : ∀ x, 0 < w x) (hdeg_pos : ∀ x, 0 < weightedDeg G w x)
    {c : Fin k → Bool} (hc_min : monoWeight G w c = minMonoWeight G w) (b : Bool)
    {Z : Finset (Fin k × Fin M)} (hforb : ∀ z ∈ Z, liftCut M c z ≠ b) :
    ∃ x₀ : Fin k, ∀ a : Fin M, (x₀, a) ∉ Z := by
  obtain ⟨x₀, hx₀⟩ := exists_both_sides_of_min_cut hk G hw_pos hdeg_pos hc_min b
  exact ⟨x₀, fun a hmem => hforb (x₀, a) hmem hx₀⟩

/-- **Base-Edge `A = N_H(u)` Omission**: For any base edge `(blowupGraph G M).Adj u v`, forbidding
`edgeFramePart = 0` (`A = N_H(u)`) omits `{v.1} × Fin M`. -/
lemma fiber_omitted_of_forbid_partA {k M : ℕ} {G : SimpleGraph (Fin k)}
    (bw : Fin k × Fin M → ℝ) {u v : Fin k × Fin M} (huv : (blowupGraph G M).Adj u v)
    {Z : Finset (Fin k × Fin M)}
    (hforb : ∀ z ∈ Z, edgeFramePart (blowupGraph G M) bw u v z ≠ 0) :
    ∃ y₀ : Fin k, ∀ a : Fin M, (y₀, a) ∉ Z := by
  refine ⟨v.1, fun a hmem => hforb (v.1, a) hmem ?_⟩
  have hadj : (blowupGraph G M).Adj u (v.1, a) := huv
  simp [edgeFramePart, hadj]

/-- **Base-Edge `B = N_H(v)` Omission**: For any base edge `(blowupGraph G M).Adj u v` in a
triangle-free blowup, forbidding `edgeFramePart = 1` (`B = N_H(v)`) omits `{u.1} × Fin M`. -/
lemma fiber_omitted_of_forbid_partB {k M : ℕ} {G : SimpleGraph (Fin k)}
    (bw : Fin k × Fin M → ℝ) {u v : Fin k × Fin M} (huv : (blowupGraph G M).Adj u v)
    {Z : Finset (Fin k × Fin M)}
    (hforb : ∀ z ∈ Z, edgeFramePart (blowupGraph G M) bw u v z ≠ 1) :
    ∃ y₀ : Fin k, ∀ a : Fin M, (y₀, a) ∉ Z := by
  refine ⟨u.1, fun a hmem => hforb (u.1, a) hmem ?_⟩
  have hn_uu : ¬ (blowupGraph G M).Adj u (u.1, a) := G.loopless.irrefl u.1
  have hadj_vu : (blowupGraph G M).Adj v (u.1, a) := huv.symm
  simp [edgeFramePart, hn_uu, hadj_vu]

end FiberOmission

end Erdos23
