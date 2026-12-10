import FormalConjecturesUtil

/-!
# A coherent three-anchor seed in a dense C₄-free graph

`Mid713.planeSeed_of_density` is a uniform, finite ε–δ statement. Its three
anchors are neighbors of the *same* center in the original graph. Each has
few partners with no common neighbor, and the center itself has degree at
most `2 * √n`. Only the off-diagonal codegree bound is needed at this step.
-/

open Finset SimpleGraph

namespace Mid713

noncomputable section

universe u

variable {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- All partners having codegree zero with `v` (no off-diagonal restriction). -/
def planeMissing (v : V) : Finset V :=
  univ.filter fun w => Fintype.card (G.commonNeighbors v w) = 0

@[simp] theorem mem_planeMissing {v w : V} :
    w ∈ planeMissing G v ↔ Fintype.card (G.commonNeighbors v w) = 0 := by
  simp [planeMissing]

/-- The estimates on an individual anchor, with `n = Fintype.card V`. -/
structure PlaneSeedGood (ε : ℝ) (v : V) : Prop where
  degree_lower : (1 - ε) * Real.sqrt (Fintype.card V : ℝ) ≤ (G.degree v : ℝ)
  degree_upper : (G.degree v : ℝ) ≤ (1 + ε) * Real.sqrt (Fintype.card V : ℝ)
  missing_le : ((planeMissing G v).card : ℝ) ≤ ε * (Fintype.card V : ℝ)

/-- One simultaneous choice of a center `l` and three independent good anchors. -/
structure PlaneSeed (ε : ℝ) (l x y z : V) : Prop where
  degree_center : (G.degree l : ℝ) ≤ 2 * Real.sqrt (Fintype.card V : ℝ)
  adj_x : G.Adj l x
  adj_y : G.Adj l y
  adj_z : G.Adj l z
  ne_xy : x ≠ y
  ne_xz : x ≠ z
  ne_yz : y ≠ z
  nonadj_xy : ¬ G.Adj x y
  nonadj_xz : ¬ G.Adj x z
  nonadj_yz : ¬ G.Adj y z
  codeg_xy : Fintype.card (G.commonNeighbors x y) = 1
  codeg_xz : Fintype.card (G.commonNeighbors x z) = 1
  codeg_yz : Fintype.card (G.commonNeighbors y z) = 1
  good_x : PlaneSeedGood G ε x
  good_y : PlaneSeedGood G ε y
  good_z : PlaneSeedGood G ε z

variable {G} in
/-- A larger tolerance preserves the three anchor estimates. -/
theorem PlaneSeedGood.mono {t ε : ℝ} {v : V} (h : PlaneSeedGood G t v) (hte : t ≤ ε) :
    PlaneSeedGood G ε v :=
  ⟨(mul_le_mul_of_nonneg_right (sub_le_sub_left hte 1) (Real.sqrt_nonneg _)).trans h.degree_lower,
   h.degree_upper.trans (mul_le_mul_of_nonneg_right (add_le_add_right hte 1) (Real.sqrt_nonneg _)),
   h.missing_le.trans (mul_le_mul_of_nonneg_right hte (Nat.cast_nonneg _))⟩

variable {G} in
/-- Relax the tolerance without changing any of the four labels. -/
theorem PlaneSeed.mono {t ε : ℝ} {l x y z : V} (h : PlaneSeed G t l x y z) (hte : t ≤ ε) :
    PlaneSeed G ε l x y z :=
  { h with good_x := h.good_x.mono hte, good_y := h.good_y.mono hte, good_z := h.good_z.mono hte }

/-- The ordered walks of length two may be counted either by their center `z`
or by their ordered pair of endpoints `(x,y)`, including `x = y`. -/
private theorem sum_sq_degree_eq_sum_commonNeighbors :
    (∑ z, G.degree z ^ 2) = ∑ x, ∑ y, Fintype.card (G.commonNeighbors x y) := by
  classical
  let A (z x : V) : ℕ := if G.Adj z x then 1 else 0
  have hd (z : V) : G.degree z = ∑ x, A z x := G.degree_eq_sum_if_adj (R := ℕ) z
  have hc (x y : V) : (∑ z, A z x * A z y) = Fintype.card (G.commonNeighbors x y) := by
    calc
      _ = ∑ z : V, if z ∈ G.commonNeighbors x y then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro z _
        by_cases p : G.Adj z x <;> by_cases q : G.Adj z y <;>
          simp [A, G.mem_commonNeighbors, G.adj_comm x z, G.adj_comm y z, p, q]
      _ = _ := by
        simp only [sum_boole, Nat.cast_id, Set.filter_mem_univ_eq_toFinset, Set.toFinset_card]
  calc
    _ = ∑ z, ∑ x, ∑ y, A z x * A z y := by simp_rw [sq, hd, Fintype.sum_mul_sum]
    _ = ∑ x, ∑ z, ∑ y, A z x * A z y := Finset.sum_comm
    _ = ∑ x, ∑ y, ∑ z, A z x * A z y := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = _ := by simp only [hc]

/-- The deficit charged to a vertex. The two terms have the same scale. -/
private def seedDefect (k : ℝ) (v : V) : ℝ :=
  ((G.degree v : ℝ) - k) ^ 2 + (planeMissing G v).card

private theorem seedDefect_nonneg (k : ℝ) (v : V) : 0 ≤ seedDefect G k v := by
  unfold seedDefect
  positivity

/-- Off the diagonal, codegree plus its zero indicator is exactly one.
On the diagonal, the possible excess is at most the degree. -/
private theorem sq_degree_add_missing_le
    (hc : ∀ ⦃x y : V⦄, x ≠ y → Fintype.card (G.commonNeighbors x y) ≤ 1) :
    (∑ v, G.degree v ^ 2) + (∑ v, (planeMissing G v).card) ≤
      Fintype.card V ^ 2 + ∑ v, G.degree v := by
  classical
  have hentry (x y : V) : Fintype.card (G.commonNeighbors x y) +
      (if Fintype.card (G.commonNeighbors x y) = 0 then 1 else 0) ≤
      1 + (if y = x then G.degree x else 0) := by
    by_cases hy : y = x
    · subst y
      have := G.card_commonNeighbors_le_degree_left x x
      rw [if_pos rfl]
      split_ifs <;> omega
    · have := hc (Ne.symm hy)
      rw [if_neg hy, add_zero]
      split_ifs <;> omega
  have row (x : V) : (∑ y, Fintype.card (G.commonNeighbors x y)) +
      (planeMissing G x).card ≤ Fintype.card V + G.degree x := by
    rw [planeMissing, card_filter, ← sum_add_distrib]
    calc
      _ ≤ ∑ y : V, (1 + (if y = x then G.degree x else 0)) :=
        sum_le_sum fun y _ => hentry x y
      _ = _ := by simp [sum_add_distrib]
  rw [sum_sq_degree_eq_sum_commonNeighbors G, ← sum_add_distrib]
  calc
    _ ≤ ∑ x : V, (Fintype.card V + G.degree x) := sum_le_sum fun x _ => row x
    _ = _ := by simp [sum_add_distrib, sq]

private theorem seedDefect_budget {k : ℝ} (hk : k ^ 2 = (Fintype.card V : ℝ))
    (hc : ∀ ⦃x y : V⦄, x ≠ y → Fintype.card (G.commonNeighbors x y) ≤ 1) :
    (∑ v, seedDefect G k v) ≤ 2 * k ^ 4 - (2 * k - 1) * ∑ v, (G.degree v : ℝ) := by
  classical
  have hsq : (∑ v, (G.degree v : ℝ) ^ 2) + (∑ v, ((planeMissing G v).card : ℝ)) ≤
      (Fintype.card V : ℝ) ^ 2 + ∑ v, (G.degree v : ℝ) := by
    exact_mod_cast sq_degree_add_missing_le G hc
  have hexp : (∑ v, seedDefect G k v) =
      (∑ v, (G.degree v : ℝ) ^ 2) + (∑ v, ((planeMissing G v).card : ℝ)) -
      (2 * k) * (∑ v, (G.degree v : ℝ)) + (Fintype.card V : ℝ) * k ^ 2 := by
    calc
      _ = ∑ v, (((G.degree v : ℝ) ^ 2 + (planeMissing G v).card) -
                  (2 * k) * (G.degree v : ℝ) + k ^ 2) := by
        apply sum_congr rfl
        intro v _
        unfold seedDefect
        ring
      _ = _ := by simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const,
                             card_univ, nsmul_eq_mul]
  rw [hexp, ← hk]
  rw [← hk] at hsq
  linarith only [hsq]

/-- Near the extremal edge threshold the total deficit is small. Here `a`
will be the square of the (clamped) relative tolerance. -/
private theorem seedDefect_small {a k : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1)
    (hk : k ^ 2 = (Fintype.card V : ℝ)) (hk₀ : 0 ≤ k) (hlarge : 100 ≤ a * k)
    (hc : ∀ ⦃x y : V⦄, x ≠ y → Fintype.card (G.commonNeighbors x y) ≤ 1)
    (hd : (1 - a / 50) * k ^ 3 ≤ ∑ v, (G.degree v : ℝ)) :
    (∑ v, seedDefect G k v) ≤ a * k ^ 4 / 20 := by
  have hk₁ : 100 ≤ k := hlarge.trans (by simpa using mul_le_mul_of_nonneg_right ha₁ hk₀)
  have hfac : 0 ≤ 2 * k - 1 := by linarith
  calc
    _ ≤ 2 * k ^ 4 - (2 * k - 1) * ∑ v, (G.degree v : ℝ) := seedDefect_budget G hk hc
    _ ≤ 2 * k ^ 4 - (2 * k - 1) * ((1 - a / 50) * k ^ 3) := by gcongr
    _ ≤ _ := by
      nlinarith only [mul_le_mul_of_nonneg_right hlarge (pow_nonneg hk₀ 3),
                     mul_nonneg ha.le (pow_nonneg hk₀ 3)]

/-- A bad vertex may have high degree. Charging its degree to its deficit
controls *incidences* at omitted vertices, not just their number. -/
private theorem outside_degree_le {a k : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) (hk : 0 < k)
    (S : Finset V) (hS : ∀ v ∉ S, a * k ^ 2 ≤ seedDefect G k v)
    (hbudget : (∑ v, seedDefect G k v) ≤ a * k ^ 4 / 20) [DecidableEq V] :
    (∑ v ∈ Sᶜ, (G.degree v : ℝ)) ≤ 3 * k ^ 3 / 20 := by
  classical
  have hpoint (v : V) (hv : v ∈ Sᶜ) :
      a * k * (G.degree v : ℝ) ≤ 3 * seedDefect G k v := by
    have hbad := hS v (mem_compl.mp hv)
    have hvar : ((G.degree v : ℝ) - k) ^ 2 ≤ seedDefect G k v := by
      unfold seedDefect
      exact le_add_of_nonneg_right (Nat.cast_nonneg _)
    have hkd : k * (G.degree v : ℝ) ≤ 2 * k ^ 2 + ((G.degree v : ℝ) - k) ^ 2 := by
      nlinarith only [sq_nonneg (2 * (G.degree v : ℝ) - 3 * k), sq_nonneg k]
    nlinarith only [mul_le_mul_of_nonneg_left hkd ha.le, hbad, hvar,
      mul_le_mul_of_nonneg_right ha₁ (sq_nonneg ((G.degree v : ℝ) - k))]
  have hmass : (a * k) * (∑ v ∈ Sᶜ, (G.degree v : ℝ)) ≤ 3 * (∑ v, seedDefect G k v) := by
    calc
      _ = ∑ v ∈ Sᶜ, a * k * (G.degree v : ℝ) := mul_sum ..
      _ ≤ ∑ v ∈ Sᶜ, 3 * seedDefect G k v := sum_le_sum hpoint
      _ = 3 * (∑ v ∈ Sᶜ, seedDefect G k v) := (mul_sum ..).symm
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_left (sum_le_univ_sum_of_nonneg (seedDefect_nonneg G k))
          (by norm_num)
  apply le_of_mul_le_mul_left (a := a * k) _ (mul_pos ha hk)
  nlinarith only [hmass, hbudget]

/-- Double-count all incidences ending in `S`. If at most seven of them
per center stay inside `S`, the omitted degree must be large. -/
private theorem exists_many_neighbors [DecidableEq V] (S : Finset V)
    (hm : 2 * (∑ v ∈ Sᶜ, G.degree v) + 7 * Fintype.card V < ∑ v, G.degree v) :
    ∃ l ∈ S, 8 ≤ #(S.filter (G.Adj l)) := by
  classical
  let c (l : V) := #(S.filter (G.Adj l))
  have hflip : (∑ l, c l) = ∑ v ∈ S, G.degree v := by
    calc
      _ = ∑ l, ∑ v ∈ S, if G.Adj l v then 1 else 0 := by simp only [c, card_filter]
      _ = ∑ v ∈ S, ∑ l, if G.Adj l v then 1 else 0 := sum_comm
      _ = _ := by
        apply sum_congr rfl
        intro v _
        simp_rw [G.adj_comm _ v]
        exact (G.degree_eq_sum_if_adj (R := ℕ) v).symm
  have hle (l : V) : c l ≤ G.degree l := by
    change #(S.filter (G.Adj l)) ≤ #(G.neighborFinset l)
    exact card_le_card fun v hv => (G.mem_neighborFinset l v).mpr (mem_filter.mp hv).2
  by_contra! h
  have hinside : (∑ l ∈ S, c l) ≤ 7 * Fintype.card V := by
    calc
      _ ≤ ∑ _l ∈ S, 7 := sum_le_sum fun l hl => Nat.le_of_lt_succ (h l hl)
      _ = 7 * #S := by simp [mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left 7 (card_le_univ S)
  have hout : (∑ l ∈ Sᶜ, c l) ≤ ∑ l ∈ Sᶜ, G.degree l := sum_le_sum fun l _ => hle l
  have hsplit₁ := sum_add_sum_compl S c
  have hsplit₂ := sum_add_sum_compl S (G.degree ·)
  omega

/-- From any pencil subset, a greedy choice `x` rules out at most two labels:
`x` itself and the at most one common neighbor of `l` and `x`. -/
private theorem peel_neighbors
    (hc : ∀ ⦃x y : V⦄, x ≠ y → Fintype.card (G.commonNeighbors x y) ≤ 1)
    (l x : V) (hx : G.Adj l x) (T : Finset V) (hT : ∀ v ∈ T, G.Adj l v) :
    ∃ U : Finset V, #T ≤ #U + 2 ∧ U ⊆ T ∧ ∀ v ∈ U, x ≠ v ∧ ¬ G.Adj x v := by
  classical
  let B := insert x (G.commonNeighbors l x).toFinset
  have hB : #B ≤ 2 := by
    calc
      _ ≤ #(G.commonNeighbors l x).toFinset + 1 := card_insert_le ..
      _ ≤ 2 := by rw [Set.toFinset_card]; exact Nat.succ_le_succ (hc hx.ne)
  refine ⟨T \ B, (card_le_card_sdiff_add_card (s := T) (t := B)).trans
      (Nat.add_le_add_left hB _), sdiff_subset, ?_⟩
  intro v hv
  obtain ⟨hvT, hvB⟩ := mem_sdiff.mp hv
  refine ⟨?_, ?_⟩
  · rintro rfl
    exact hvB (mem_insert_self ..)
  · intro hxv
    exact hvB (mem_insert_of_mem (Set.mem_toFinset.mpr (G.mem_commonNeighbors.mpr ⟨hT v hvT, hxv⟩)))

private theorem independent_three
    (hc : ∀ ⦃x y : V⦄, x ≠ y → Fintype.card (G.commonNeighbors x y) ≤ 1)
    (l : V) (T : Finset V) (hT : ∀ v ∈ T, G.Adj l v) (hsize : 5 ≤ #T) :
    ∃ x ∈ T, ∃ y ∈ T, ∃ z ∈ T, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      ¬ G.Adj x y ∧ ¬ G.Adj x z ∧ ¬ G.Adj y z := by
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < #T by omega)
  obtain ⟨U, hUcard, hUT, hxU⟩ := peel_neighbors G hc l x (hT _ hx) T hT
  obtain ⟨y, hy⟩ := card_pos.mp (show 0 < #U by omega)
  obtain ⟨W, hWcard, hWU, hyW⟩ := peel_neighbors G hc l y (hT _ (hUT hy)) U
    (fun v hv => hT v (hUT hv))
  obtain ⟨z, hz⟩ := card_pos.mp (show 0 < #W by omega)
  exact ⟨x, hx, y, hUT hy, z, hUT (hWU hz), (hxU _ hy).1, (hxU _ (hWU hz)).1,
    (hyW _ hz).1, (hxU _ hy).2, (hxU _ (hWU hz)).2, (hyW _ hz).2⟩

/-- Explicit threshold: for `0 < t ≤ 1` one can take edge loss `t² / 100`
and it suffices that `t² * √n ≥ 100`. The three pair codegrees are one,
witnessed in each case by `l` itself. -/
theorem planeSeed_explicit (t : ℝ) (ht : 0 < t) (ht₁ : t ≤ 1)
    (hlarge : 100 ≤ t ^ 2 * Real.sqrt (Fintype.card V : ℝ))
    (hc : ∀ ⦃x y : V⦄, x ≠ y → Fintype.card (G.commonNeighbors x y) ≤ 1)
    (he : (1 / 2 - t ^ 2 / 100) * (Fintype.card V : ℝ) ^ (3 / 2 : ℝ) ≤
      (G.edgeFinset.card : ℝ)) : ∃ l x y z : V, PlaneSeed G t l x y z := by
  classical
  let k := Real.sqrt (Fintype.card V : ℝ)
  have hk₂ : k ^ 2 = (Fintype.card V : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hk₀ : 0 ≤ k := Real.sqrt_nonneg _
  have ha : 0 < t ^ 2 := sq_pos_of_pos ht
  have ha₁ : t ^ 2 ≤ 1 := pow_le_one₀ ht.le ht₁
  change 100 ≤ t ^ 2 * k at hlarge
  have hk₁ : 100 ≤ k := hlarge.trans (by simpa using mul_le_mul_of_nonneg_right ha₁ hk₀)
  have hkpos : 0 < k := by linarith only [hk₁]
  have hn32 : (Fintype.card V : ℝ) ^ (3 / 2 : ℝ) = k ^ 3 := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
        Real.rpow_one_add' (Nat.cast_nonneg _) (by norm_num), ← Real.sqrt_eq_rpow]
    change (Fintype.card V : ℝ) * k = k ^ 3
    rw [← hk₂]
    ring
  rw [hn32] at he
  have hsum : (∑ v, (G.degree v : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hd : (1 - t ^ 2 / 50) * k ^ 3 ≤ ∑ v, (G.degree v : ℝ) := by
    rw [hsum]
    linarith only [he]
  let S := univ.filter fun v : V => seedDefect G k v ≤ t ^ 2 * k ^ 2
  have hbudget := seedDefect_small G ha ha₁ hk₂ hk₀ hlarge hc hd
  have hout : (∑ v ∈ Sᶜ, (G.degree v : ℝ)) ≤ 3 * k ^ 3 / 20 := by
    apply outside_degree_le G ha ha₁ hkpos S _ hbudget
    intro v hv
    exact le_of_lt (lt_of_not_ge (fun h => hv (mem_filter.mpr ⟨mem_univ _, h⟩)))
  have hmR : 2 * (∑ v ∈ Sᶜ, (G.degree v : ℝ)) + 7 * (Fintype.card V : ℝ) <
      ∑ v, (G.degree v : ℝ) := by
    rw [← hk₂]
    nlinarith only [hout, hd, mul_le_mul_of_nonneg_right hk₁ (sq_nonneg k),
      mul_le_mul_of_nonneg_right ha₁ (pow_nonneg hk₀ 3), pow_pos hkpos 3]
  have hm : 2 * (∑ v ∈ Sᶜ, G.degree v) + 7 * Fintype.card V < ∑ v, G.degree v := by
    exact_mod_cast hmR
  obtain ⟨l, hl, hmany⟩ := exists_many_neighbors G S hm
  let T := S.filter (G.Adj l)
  have hT (v : V) (hv : v ∈ T) : G.Adj l v := (mem_filter.mp hv).2
  have hTS : T ⊆ S := filter_subset ..
  obtain ⟨x, hx, y, hy, z, hz, nxy, nxz, nyz, axy, axz, ayz⟩ :=
    independent_three G hc l T hT (le_trans (by decide : 5 ≤ 8) hmany)
  have good (v : V) (hv : v ∈ S) : PlaneSeedGood G t v := by
    have hdef : seedDefect G k v ≤ t ^ 2 * k ^ 2 := (mem_filter.mp hv).2
    have hvar : ((G.degree v : ℝ) - k) ^ 2 ≤ seedDefect G k v :=
      le_add_of_nonneg_right (Nat.cast_nonneg _)
    have habs := abs_le.mp (abs_le_of_sq_le_sq
      ((hvar.trans hdef).trans_eq (mul_pow t k 2).symm) (mul_nonneg ht.le hk₀))
    constructor
    · change (1 - t) * k ≤ _
      linarith only [habs.1]
    · change _ ≤ (1 + t) * k
      linarith only [habs.2]
    · have hmiss : ((planeMissing G v).card : ℝ) ≤ seedDefect G k v :=
        le_add_of_nonneg_left (sq_nonneg _)
      calc
        _ ≤ t ^ 2 * k ^ 2 := hmiss.trans hdef
        _ ≤ t * k ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg k)
          nlinarith only [mul_le_mul_of_nonneg_right ht₁ ht.le]
        _ = _ := by rw [hk₂]
  have pair (v w : V) (hvw : v ≠ w) (hv : G.Adj l v) (hw : G.Adj l w) :
      Fintype.card (G.commonNeighbors v w) = 1 :=
    Nat.le_antisymm (hc hvw) (Fintype.card_pos_iff.mpr
      ⟨⟨l, G.mem_commonNeighbors.mpr ⟨hv.symm, hw.symm⟩⟩⟩)
  exact ⟨l, x, y, z, {
    degree_center := (good l hl).degree_upper.trans
      (mul_le_mul_of_nonneg_right (by linarith only [ht₁]) hk₀)
    adj_x := hT _ hx, adj_y := hT _ hy, adj_z := hT _ hz
    ne_xy := nxy, ne_xz := nxz, ne_yz := nyz
    nonadj_xy := axy, nonadj_xz := axz, nonadj_yz := ayz
    codeg_xy := pair _ _ nxy (hT _ hx) (hT _ hy)
    codeg_xz := pair _ _ nxz (hT _ hx) (hT _ hz)
    codeg_yz := pair _ _ nyz (hT _ hy) (hT _ hz)
    good_x := good _ (hTS hx), good_y := good _ (hTS hy), good_z := good _ (hTS hz) }⟩

/-- Uniform deterministic seed theorem, in particular applicable along midpoint
orders tending to infinity. No forbidden pattern other than the off-diagonal
codegree bound is used; the `F`-free assumption is for the subsequent table. -/
theorem planeSeed_of_density (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N ≤ Fintype.card V →
      (∀ ⦃x y : V⦄, x ≠ y → Fintype.card (G.commonNeighbors x y) ≤ 1) →
      (1 / 2 - δ) * (Fintype.card V : ℝ) ^ (3 / 2 : ℝ) ≤ (G.edgeFinset.card : ℝ) →
      ∃ l x y z : V, PlaneSeed G ε l x y z := by
  let t := min ε 1
  have ht : 0 < t := lt_min hε zero_lt_one
  have ht₁ : t ≤ 1 := min_le_right ..
  have hte : t ≤ ε := min_le_left ..
  obtain ⟨N, hN⟩ := exists_nat_ge ((100 / t ^ 2 : ℝ) ^ 2)
  refine ⟨t ^ 2 / 100, by positivity, N, ?_⟩
  intro V _ G _ hn hc he
  have hnR : (N : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
  have hlarge := (div_le_iff₀ (sq_pos_of_pos ht)).mp (Real.le_sqrt_of_sq_le (hN.trans hnR))
  obtain ⟨l, x, y, z, hs⟩ := planeSeed_explicit G t ht ht₁ (by simpa [mul_comm] using hlarge) hc he
  exact ⟨l, x, y, z, hs.mono hte⟩

end

end Mid713
