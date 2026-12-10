import Submission.EG.Contracts
import Submission.EG.Scales
import Submission.EG.Sparse

/-! # Linear induction from the three local contracts

The sparse graph is the initial remainder in the small branch and the compressed
shell in the stopped branch. In both cases the edge budget is at the initial
scale. Cleanup at a stop uses the supplies left by a lift of the *whole* shell
partition, not supplies fixed before the recursive covers are known.
-/

namespace EG
open Cores Scales

/-- Restore the individual core interiors alongside a partition of the initial
remainder. In particular, inter-core edges are in the remainder, not billed here. -/
private theorem initial_lift {S E C h a} (single : SingleBound a) (onE : On S E)
    (cores : Family S E h C) (rate : (S.card : ℝ)^(94/100 : ℝ) ≤ h)
    (β : ℝ) (paid : Cover (remainder E C) β) : Cover E (a*(support C).card + β) := by
  classical
  let parts : List Sparse.Part := C.toList.map fun B => (B, inside E B)
  let costs := C.toList.map fun B => a * (B.card : ℝ)
  have covers : List.Forall₂ (fun (H : Sparse.Part) t => Cover H.2 t) parts costs := by
    apply List.forall₂_map_left_iff.mpr <| List.forall₂_map_right_iff.mpr <| List.forall₂_same.mpr ?_
    intro B hB
    have hb := Finset.mem_toList.mp hB
    obtain ⟨onB, expB⟩ := cores.interior_supplies onE hb
    exact single B _ onB (expands_mono expB ((Real.rpow_le_rpow (Nat.cast_nonneg _)
      (Nat.cast_le.mpr (Finset.card_le_card (cores.sub B hb))) (by norm_num)).trans rate))
  have edges : (remainder E C).val + Sparse.edgeSum parts = E.val := by
    simpa only [parts, Sparse.edgeSum, List.map_map, Function.comp_def, Finset.sum_map_toList,
      Finset.sum, Multiset.bind, Multiset.join] using cores.partition_edges
  have price : costs.sum = a*(support C).card := by
    rw [cores.card_support, Nat.cast_sum, Finset.mul_sum]
    exact Finset.sum_map_toList ..
  simpa only [price, add_comm β] using Sparse.combine edges paid covers

/-- After a lift spends `U`, the saved affiliations promote the cores on the
actual residual graph. Its *own* order determines the exponent for `UnionBound`. -/
private theorem retired_cover {S E C h H f U j rMin c₀ u} (union : UnionBound u)
    (onE : On S E) (cores : Family S E h C) (hs : 1 ≤ (S.card : ℝ))
    (stop : StopBounds S.card 100 104 j rMin c₀ (1/2))
    (aff : Affiliation S E C H (S.card/(radius S.card 104 j)^100) f)
    (remaining : ∀ B ∈ C, Expands (inside E B \ U) B (S.card/(2*radius S.card 104 j))) :
    Cover (cleanup E (support C) H U) (u*(support C ∪ H).card) := by
  have rate : ∀ B ∈ C, Expands (inside E B \ U) B ((1/2 : ℝ)*S.card/radius S.card 104 j) := by
    rw [mul_comm (1/2 : ℝ), ← div_eq_mul_one_div, div_div]
    exact remaining
  have promoted := aff.cleanup_family cores (zero_lt_one.trans_le hs) le_rfl
    stop.supply_range.1 stop.supply_range.2 stop.contact_range.1 stop.contact_range.2 rate
  have sub : support C ∪ H ⊆ S :=
    Finset.union_subset cores.support_subset (aff.exterior.trans Finset.sdiff_subset)
  apply union _ _ _ (cleanup_on onE) _ aff.support_promoted
  exact promoted.weaken (stop.retired_expansion hs (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (Finset.card_le_card sub)))

/-- Join two covers using an exact allocation, including the multiplicity of each edge. -/
private theorem cover_allocation {E F G : Edges} {b c : ℝ} (edges : F.val + G.val = E.val)
    (left : Cover F b) (right : Cover G c) : Cover E (b + c) := by
  obtain ⟨P, hp, ep, cp⟩ := left
  obtain ⟨Q, hq, eq, cq⟩ := right
  exact ⟨P + Q, fun A hA => (Multiset.mem_add.mp hA).elim (hp A) (hq A),
    by rw [Multiset.add_bind, ep, eq, edges], by simpa using add_le_add cp cq⟩

/-- First assemble the long cycles and *all* recursive covers on the sparse graph `J`.
Only this whole partition is passed to `liftJ`. -/
private theorem reduce_sparse {s : ℕ} {T : VSet} {J E : Edges} {w : ℝ}
    (sc : Rounded s) (onJ : On T J) (v : T.card ≤ s)
    (liftJ : ∀ β : ℝ, Cover J β → Cover E (w + β)) :
    ∃ L : List Sparse.Part, (∀ H ∈ L, H.1.card ≤ b s) ∧
      Sparse.orderSum L ≤ T.card + 8*s*q s / b s ∧
      CoverLift E L (w + (J.card : ℝ)/((q s : ℝ)+1)) := by
  obtain ⟨_, L, _, parts, orders, _, whole⟩ :=
    sparse_order_reduction onJ v (le_refl (J.card : ℝ)) sc.two_le sc.eight_mul
  refine ⟨L, fun H hH => (parts H hH).2.2, orders, fun H hH => (parts H hH).2.1, ?_⟩
  intro costs covers
  rw [add_assoc]
  exact liftJ _ (whole costs covers)

/-- The single-core, core-union and low-compression contracts suffice for a uniform
linear bound on arbitrary edge sets. No sign assumption on the cutoff `rMin` is needed. -/
theorem linear_of_local {a u rMin c₀ : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u) (hc₀ : 0 ≤ c₀)
    (single : SingleBound a) (union : UnionBound u) (compress : LowCompression rMin c₀) :
    ∃ K ≥ (0 : ℝ), ∀ (S : VSet) (E : Edges), On S E → Cover E (K*S.card) := by
  classical
  obtain ⟨N, initialRate⟩ := Filter.eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually
    (eventually_initial_expansion (by norm_num : (94/100 : ℝ) < 1)))
  apply cover_linear_of_parameters (K := 100) (P := 104) (N := N) (Y := 1)
    (rStar := rMin) (c₀ := c₀) (c₁ := 1/2) (by decide) (by norm_num) ha hu
  intro S E hn sc onE
  have hs : 0 < (S.card : ℝ) := zero_lt_one.trans sc.ambient
  obtain ⟨C₀, initial, count₀, edges₀, j, C, st⟩ :=
    initial_stop104 (M := (104 : ℝ)^8) onE hs le_rfl sc.initial_large (by positivity)
  have sparse₀ := edges₀.trans (initial_edge_budget (Nat.cast_pos.mp hs))
  by_cases small : ((support C₀).card : ℝ) ≤ err S.card
  · let R := remainder E C₀
    have onR : On S R := fun _ _ he => onE (Finset.sdiff_subset he)
    obtain ⟨L, child, orders, up⟩ := reduce_sparse sc.toRounded onR le_rfl
      (initial_lift single onE initial (initialRate S.card hn))
    exact ⟨L, _, S.card, R.card,
      ⟨by positivity, sparse₀, child, orders, .inl ⟨_, small, le_rfl, le_rfl⟩⟩, up⟩
  · let r := radius S.card 104 j
    let A := support C
    let H := high S E C (S.card/r^100)
    let fee := c₀*S.card/r^2
    have large : err S.card ≤ ((support C₀).card : ℝ) := le_of_not_ge small
    have stop := sc.stop j _ large (st.power_growth (by positivity) (le_add_of_nonneg_left zero_le_one))
    have count : (C.card : ℝ) ≤ r := by rw [st.count]; exact count₀.trans stop.initial_le
    obtain ⟨T, J, onJ, edgesJ, orderT, liftJ⟩ :=
      compress S E C r stop.lc_lower stop.lc_upper onE st.family count
    have edges : (J.card : ℝ) ≤ m₀ S.card := (Nat.cast_le.mpr edgesJ).trans (st.shell_bound sparse₀)
    have proxies : fee ≤ (A.card : ℝ)/2 := sc.proxy_of_mass stop
      (large.trans (Nat.cast_le.mpr (Finset.card_le_card st.contains)))
    change (T.card : ℝ) ≤ S.card - A.card + fee at orderT
    have v : T.card ≤ S.card := (Nat.cast_le (α := ℝ)).mp (by
      linarith only [orderT, proxies, Nat.cast_nonneg (α := ℝ) A.card])
    obtain ⟨f, aff⟩ := st.contacts.2
    have lift (β : ℝ) (cov : Cover J β) : Cover E (u*(A ∪ H).card + fee + β) := by
      obtain ⟨U, used, remaining, shellPaid⟩ := liftJ β cov
      have cleanPaid := retired_cover union onE st.family sc.ambient.le stop aff remaining
      have full : Cover E ((β + fee) + u*(A ∪ H).card) :=
        cover_allocation (allocation_val onE aff.exterior used) shellPaid cleanPaid
      simpa only [add_assoc, add_comm, add_left_comm] using full
    obtain ⟨L, child, orders, up⟩ := reduce_sparse sc.toRounded onJ v lift
    refine ⟨L, _, T.card, J.card, ⟨?_, edges, child, orders, .inr ?_⟩, up⟩
    · dsimp only [fee]; positivity
    · exact ⟨A.card, fee, (A ∪ H).card, Nat.cast_nonneg _, proxies, orderT, st.retired_order, le_rfl⟩

end EG
