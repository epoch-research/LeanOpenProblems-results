import Submission.PackConversion
import Submission.DegreePotential

/-!
# Outer induction for the Erdős–Gallai decomposition bound

A heavy cycle pays for its packet by a drop in degree potential. In the other
alternative we cover all the incidences of a set of nonisolated vertices and
charge the packets to vertices leaving the support. Both steps recurse on a
strictly smaller edge set, without changing the ambient vertex type.
-/

open Filter SimpleGraph

namespace EG

universe u

open scoped Classical in
/-- Either there is a cycle of weight at least one, or there is a light set of
nonisolated vertices whose neighborhoods lie in a small common set. -/
def WeightedDichotomy {V : Type u} [Fintype V] (G : SimpleGraph V) : Prop :=
  (∃ (v : V) (p : G.Walk v v), p.IsCycle ∧
    1 ≤ ∑ x ∈ p.support.toFinset, weight (G.degree x)) ∨
  (∃ X W : Finset V, X.Nonempty ∧ X ⊆ W ∧ W.card ≤ 3 * X.card ∧
    (∑ x ∈ X, weight (G.degree x)) ≤ 3 ∧
    (∀ x ∈ X, G.neighborSet x ⊆ (W : Set V)) ∧ (∀ x ∈ X, 0 < G.degree x))

variable {V : Type u} [Fintype V]

-- Fix the classical finite presentations before substituting a residual graph:
-- `deleteEdges` also has its own computational decidability instances.
open scoped Classical in
private noncomputable def active (G : SimpleGraph V) : Finset V := G.support.toFinset

open scoped Classical in
private noncomputable def degreeAt (G : SimpleGraph V) (x : V) : ℕ := G.degree x

open scoped Classical in
private noncomputable def edgeCount (G : SimpleGraph V) : ℕ := G.edgeFinset.card

open scoped Classical in
private theorem mem_active {G : SimpleGraph V} {x : V} : x ∈ active G ↔ x ∈ G.support :=
  Set.mem_toFinset

open scoped Classical in
private theorem edgeCount_lt {H G : SimpleGraph V} (h : H < G) : edgeCount H < edgeCount G :=
  Finset.card_lt_card (edgeFinset_strict_mono h)

open scoped Classical in
private theorem degreeAt_le {H G : SimpleGraph V} (h : H ≤ G) (x : V) :
    degreeAt H x ≤ degreeAt G x := degree_le_of_le h

private noncomputable def totalPotential (G : SimpleGraph V) : ℝ :=
  ∑ x : V, potential (degreeAt G x)

private noncomputable def budget (K : ℕ) (G : SimpleGraph V) : ℝ :=
  (K : ℝ) * (active G).card + totalPotential G

open scoped Classical in
private theorem active_mono {H G : SimpleGraph V} (h : H ≤ G) :
    active H ⊆ active G :=
  Set.toFinset_subset_toFinset.mpr (support_mono h)

private theorem totalPotential_mono {H G : SimpleGraph V} (h : H ≤ G) :
    totalPotential H ≤ totalPotential G :=
  Finset.sum_le_sum fun x _ ↦ potential_mono (degreeAt_le h x)

/-- A strict drop at each vertex of `S` pays all its old weights, even if no
vertex leaves the support. -/
private theorem totalPotential_pay {H G : SimpleGraph V} (h : H ≤ G) (S : Finset V)
    (hdrop : ∀ x ∈ S, degreeAt H x < degreeAt G x) :
    totalPotential H + (∑ x ∈ S, weight (degreeAt G x)) ≤ totalPotential G := by
  classical
  calc
    _ = ∑ x : V, (potential (degreeAt H x) + if x ∈ S then weight (degreeAt G x) else 0) := by
      simp only [totalPotential, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]
    _ ≤ totalPotential G := by
      apply Finset.sum_le_sum
      intro x _
      by_cases hx : x ∈ S
      · simpa only [if_pos hx] using potential_drop (hdrop x hx)
      · simpa only [if_neg hx, add_zero] using potential_mono (degreeAt_le h x)

private theorem degreeAt_lt_of_missing {H G : SimpleGraph V} (h : H ≤ G) {x y : V}
    (hxy : G.Adj x y) (hmissing : ¬ H.Adj x y) : degreeAt H x < degreeAt G x := by
  classical
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset ?_).mpr
  · exact ⟨y, (G.mem_neighborFinset x y).mpr hxy,
      fun hy ↦ hmissing ((H.mem_neighborFinset x y).mp hy)⟩
  · intro z hz
    exact (G.mem_neighborFinset x z).mpr (h ((H.mem_neighborFinset x z).mp hz))

/-- A partial packing with a strictly smaller residual and enough credit to append
any complete packing of that residual within the old budget. -/
private def PaidStep (K : ℕ) (G : SimpleGraph V) : Prop :=
  ∃ P : Finset (Finset (Sym2 V)), IsPacking G P ∧
    edgeCount (G.deleteEdges (packed P)) < edgeCount G ∧
    (P.card : ℝ) + budget K (G.deleteEdges (packed P)) ≤ budget K G

open scoped Classical in
private theorem heavy_step (K : ℕ) {G : SimpleGraph V} {v : V} (p : G.Walk v v)
    (hp : p.IsCycle) (heavy : 1 ≤ ∑ x ∈ p.support.toFinset, weight (G.degree x)) :
    PaidStep K G := by
  let E := p.edges.toFinset
  let P : Finset (Finset (Sym2 V)) := {E}
  let H := G.deleteEdges (packed P)
  have hHG : H ≤ G := deleteEdges_le _
  have hpacked : packed P = E := by simp [P, packed]
  have hP : IsPacking G P := by
    constructor
    · intro A hA
      obtain rfl := Finset.mem_singleton.mp hA
      refine ⟨Or.inr ⟨v, p.mapLe le_top, hp.mapLe le_top, ?_⟩, ?_⟩
      · rw [Walk.edges_mapLe_eq_edges]
      · exact fun _ he ↦ p.edges_subset_edgeSet (List.mem_toFinset.mp he)
    · simpa only [P, Finset.coe_singleton] using Set.pairwiseDisjoint_singleton E id
  have hdrop (x : V) (hx : x ∈ p.support.toFinset) : degreeAt H x < degreeAt G x := by
    obtain ⟨e, he, hxe⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hp.not_nil).mp
      (List.mem_toFinset.mp hx)
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hxe
    apply degreeAt_lt_of_missing hHG (p.adj_of_mem_edges he)
    intro hxy
    apply (deleteEdges_adj.mp hxy).2
    rw [Finset.mem_coe, hpacked]
    exact List.mem_toFinset.mpr he
  have hlt : H < G := lt_of_le_not_ge hHG fun hGH ↦
    (not_le_of_gt (hdrop v (List.mem_toFinset.mpr p.start_mem_support))) (degreeAt_le hGH v)
  refine ⟨P, hP, edgeCount_lt hlt, ?_⟩
  have hs : (K : ℝ) * (active H).card ≤ (K : ℝ) * (active G).card :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card (active_mono hHG)))
      (Nat.cast_nonneg K)
  have hpay : totalPotential H + (∑ x ∈ p.support.toFinset, weight (G.degree x)) ≤ totalPotential G :=
    totalPotential_pay hHG p.support.toFinset hdrop
  change (P.card : ℝ) + ((K : ℝ) * (active H).card + totalPotential H) ≤
    (K : ℝ) * (active G).card + totalPotential G
  simp only [P, Finset.card_singleton, Nat.cast_one]
  linarith only [hs, hpay, heavy]

open scoped Classical in
/-- Covering every incidence of `S` makes `S` disjoint from the new support.
Each of these vertices was in the old support, releasing `K` units of credit. -/
private theorem covered_step (K : ℕ) {G : SimpleGraph V} {S : Finset V}
    {P : Finset (Finset (Sym2 V))} (hP : IsPacking G P) (hne : S.Nonempty)
    (hpos : ∀ x ∈ S, 0 < G.degree x) (hcost : P.card ≤ K * S.card)
    (hcover : ∀ x ∈ S, ∀ y, G.Adj x y → s(x, y) ∈ packed P) : PaidStep K G := by
  let H := G.deleteEdges (packed P)
  have hHG : H ≤ G := deleteEdges_le _
  have hS : S ⊆ active G := fun x hx ↦
    mem_active.mpr ((G.degree_pos_iff_mem_support x).mp (hpos x hx))
  have hd : Disjoint S (active H) := by
    apply Finset.disjoint_left.mpr
    intro x hx hxH
    obtain ⟨y, hxy⟩ := H.mem_support.mp (mem_active.mp hxH)
    exact (deleteEdges_adj.mp hxy).2 (hcover x hx y (hHG hxy))
  have hlt : H < G := lt_of_le_not_ge hHG fun hGH ↦ by
    obtain ⟨x, hx⟩ := hne
    exact Finset.disjoint_left.mp hd hx ((active_mono hGH) (hS hx))
  refine ⟨P, hP, edgeCount_lt hlt, ?_⟩
  have hs : S.card + (active H).card ≤ (active G).card := by
    rw [← Finset.card_union_of_disjoint hd]
    exact Finset.card_le_card (Finset.union_subset hS (active_mono hHG))
  have hsum : P.card + K * (active H).card ≤ K * (active G).card := calc
    _ ≤ K * S.card + K * (active H).card := Nat.add_le_add_right hcost _
    _ = K * (S.card + (active H).card) := (Nat.mul_add ..).symm
    _ ≤ _ := Nat.mul_le_mul_left K hs
  have hcredit : (P.card : ℝ) + (K : ℝ) * (active H).card ≤
      (K : ℝ) * (active G).card := by exact_mod_cast hsum
  change (P.card : ℝ) + ((K : ℝ) * (active H).card + totalPotential H) ≤
    (K : ℝ) * (active G).card + totalPotential G
  linarith only [hcredit, totalPotential_mono hHG]

open scoped Classical in
/-- At small scales isolate just one vertex, using its incident edges as singleton packets. -/
private theorem small_step (K : ℕ) {G : SimpleGraph V} {x : V} (hx : 0 < G.degree x)
    (hdeg : G.degree x ≤ K) : PaidStep K G := by
  let P : Finset (Finset (Sym2 V)) := (G.incidenceFinset x).image fun e ↦ {e}
  have hP : IsPacking G P := by
    constructor
    · intro A hA
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hA
      refine ⟨Or.inl (Finset.card_singleton e), ?_⟩
      intro d hd
      have heq : d = e := Finset.mem_singleton.mp hd
      subst d
      exact G.incidenceSet_subset x ((G.mem_incidenceFinset x e).mp he)
    · intro A hA B hB hne
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hB
      exact Finset.disjoint_singleton.mpr fun h ↦ hne (congrArg _ h)
  have hcost : P.card ≤ K :=
    Finset.card_image_le.trans ((G.card_incidenceFinset_eq_degree x).le.trans hdeg)
  apply covered_step K hP (Finset.singleton_nonempty x)
  · simpa only [Finset.mem_singleton, forall_eq] using hx
  · simpa only [Finset.card_singleton, mul_one] using hcost
  · intro z hz y hzy
    have heq : z = x := Finset.mem_singleton.mp hz
    subst z
    have he := (G.mem_incidenceFinset x s(x, y)).mpr ((G.mem_incidenceSet x y).mpr hzy)
    have hpacket : ({s(x, y)} : Finset (Sym2 V)) ∈ P := by
      exact Finset.mem_image.mpr ⟨s(x, y), he, rfl⟩
    exact subset_packed hpacket (Finset.mem_singleton_self _)

private theorem step_of_dichotomy {C threshold K : ℕ} (hLocal : LocalElim.{u} C threshold)
    (hC : C ^ 2 ≤ K) (hcut : max threshold highSetThreshold ≤ K) {G : SimpleGraph V}
    (hD : WeightedDichotomy G) : PaidStep K G := by
  classical
  rcases hD with ⟨v, p, hp, heavy⟩ | ⟨X, W, hX, hXW, hcard, hsum, hclosed, hpos⟩
  · exact heavy_step K p hp heavy
  by_cases hlarge : max threshold highSetThreshold ≤ W.card
  · let d : V → ℕ := fun x ↦ G.degree x
    let F := highSet W.card X d
    have hFX : F ⊆ X := highSet_subset ..
    have hfrac : W.card ≤ 4 * F.card :=
      highSet_card X d ((le_max_right ..).trans hlarge) hcard hsum
    obtain ⟨S, P, hSF, hsize, hnum, hP, hcover⟩ := hLocal.onInduce_of_closed G W F
      (hFX.trans hXW) ((le_max_left ..).trans hlarge) hfrac
      (fun x hx ↦ hclosed x (hFX hx)) (fun _ hx ↦ (mem_highSet.mp hx).2)
    have hWpos : 0 < W.card := Finset.card_pos.mpr (hX.mono hXW)
    have hS : S.Nonempty := Finset.card_pos.mp (Nat.pos_of_mul_pos_left (hWpos.trans_le hsize))
    refine covered_step K hP hS (fun x hx ↦ hpos x (hFX (hSF hx))) ?_ hcover
    calc
      P.card ≤ C * W.card := hnum
      _ ≤ C * (C * S.card) := Nat.mul_le_mul_left C hsize
      _ = C ^ 2 * S.card := by rw [sq, mul_assoc]
      _ ≤ K * S.card := Nat.mul_le_mul_right _ hC
  · obtain ⟨x, hx⟩ := hX
    apply small_step K (hpos x hx)
    have hN : G.neighborFinset x ⊆ W := fun y hy ↦ hclosed x hx ((G.mem_neighborFinset x y).mp hy)
    exact (Finset.card_le_card hN).trans ((le_of_not_ge hlarge).trans hcut)

private theorem budget_nonneg (K : ℕ) (G : SimpleGraph V) : 0 ≤ budget K G :=
  add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun x _ ↦ potential_nonneg (degreeAt G x))

/-- Strong induction on the number of edges, keeping the vertex type fixed. -/
private theorem complete_of_steps (K : ℕ)
    (step : ∀ G : SimpleGraph V, G ≠ ⊥ → PaidStep K G) (G : SimpleGraph V) :
    ∃ P : Finset (Finset (Sym2 V)), IsPacking G P ∧ (packed P : Set (Sym2 V)) = G.edgeSet ∧
      (P.card : ℝ) ≤ budget K G := by
  classical
  induction hn : edgeCount G using Nat.strong_induction_on generalizing G with
  | h n ih =>
    by_cases hbot : G = ⊥
    · subst G
      refine ⟨∅, by simp [IsPacking], by simp [packed], ?_⟩
      simpa only [Finset.card_empty, Nat.cast_zero] using budget_nonneg K (⊥ : SimpleGraph V)
    · obtain ⟨P, hP, hlt, hpay⟩ := step G hbot
      obtain ⟨Q, hQ, hfull, hcost⟩ := ih _ (hlt.trans_le hn.le) (G.deleteEdges (packed P)) rfl
      obtain ⟨R, hR, hRfull, hnum⟩ := hP.append_complete_deleteEdges hQ hfull
      refine ⟨R, hR, hRfull, ?_⟩
      calc
        (R.card : ℝ) ≤ (P.card : ℝ) + Q.card := by exact_mod_cast hnum
        _ ≤ (P.card : ℝ) + budget K (G.deleteEdges (packed P)) := add_le_add le_rfl hcost
        _ ≤ budget K G := hpay

private theorem budget_le_linear (K : ℕ) (G : SimpleGraph V) :
    budget K G ≤ ((K : ℝ) + potentialBound) * Fintype.card V := by
  have hpot : totalPotential G ≤ (Fintype.card V : ℝ) * potentialBound := calc
    _ ≤ ∑ _x : V, potentialBound := Finset.sum_le_sum fun x _ ↦ potential_le_bound (degreeAt G x)
    _ = _ := by simp [nsmul_eq_mul]
  calc
    budget K G ≤ (K : ℝ) * Fintype.card V + (Fintype.card V : ℝ) * potentialBound :=
      add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_univ (active G)))
        (Nat.cast_nonneg K)) hpot
    _ = _ := by ring

open scoped Classical in
/-- Local elimination and the weighted dichotomy on nonempty graphs imply the
linear cycle-or-edge decomposition bound, uniformly in the finite vertex type. -/
theorem outer_linear {C threshold : ℕ} (hLocal : LocalElim.{u} C threshold)
    (hDich : ∀ {V : Type u} [Fintype V] (G : SimpleGraph V), G ≠ ⊥ → WeightedDichotomy G) :
    ∃ f : ℕ → ℝ, (f =O[atTop] fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      ∃ D : Finset G.Subgraph, (∀ H ∈ D, IsCycleOrEdge H.coe) ∧ G.IsDecomposition D ∧
        (D.card : ℝ) ≤ f (Fintype.card V) := by
  let K := max (C ^ 2) (max threshold highSetThreshold)
  refine ⟨fun n ↦ ((K : ℝ) + potentialBound) * (n : ℝ),
    Asymptotics.isBigO_const_mul_self _ (fun n : ℕ ↦ (n : ℝ)) atTop, ?_⟩
  intro V _ _ G
  obtain ⟨P, hP, hfull, hcost⟩ := complete_of_steps K
    (fun H hH ↦ step_of_dichotomy hLocal (le_max_left ..) (le_max_right ..) (hDich H hH)) G
  obtain ⟨D, hgood, hdec, hcard⟩ := hP.exists_decomposition hfull
  exact ⟨D, hgood, hdec, (Nat.cast_le.mpr hcard).trans (hcost.trans (budget_le_linear K G))⟩

end EG
