import FormalConjecturesUtil

/-!
# Short paths after bounded local losses

The disjoint neighborhoods at every third vertex of a shortest path give a
local diameter bound, requiring a degree lower bound only in its component.
-/

set_option linter.unusedSectionVars false

namespace Erdos184.Routing

open Finset SimpleGraph

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

open scoped Classical in
theorem short_path_of_local_degrees {x y : V} {d : ℕ} (hxy : G.Reachable x y)
    (hdeg : ∀ z, G.Reachable x z → d ≤ G.degree z) :
    ∃ p : G.Walk x y, p.IsPath ∧ p.length * d ≤ 3 * Fintype.card V := by
  classical
  obtain ⟨p, hp, hplen⟩ := hxy.exists_path_of_dist
  refine ⟨p, hp, ?_⟩
  let I := range (p.length / 3 + 1)
  let z := fun i : ℕ ↦ p.getVert (3*i)
  have hd (i : ℕ) (hi : i ∈ I) : G.dist x (z i) = 3*i := by
    have hle : 3*i ≤ p.length := by
      have h : i < p.length / 3 + 1 := Finset.mem_range.mp hi
      omega
    have H := length_eq_dist_of_subwalk hplen (p.isSubwalk_take (3*i))
    simpa [z, Nat.min_eq_left hle] using H.symm
  have Hdis : Set.PairwiseDisjoint (↑I : Set ℕ) (fun i ↦ G.neighborFinset (z i)) := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro v hvi hvj
    have H₁ : G.Adj (z i) v := by simpa using hvi
    have H₂ : G.Adj (z j) v := by simpa using hvj
    have T₁ := H₁.diff_dist_adj (u := x)
    have T₂ := H₂.diff_dist_adj (u := x)
    rw [hd i hi] at T₁
    rw [hd j hj] at T₂
    omega
  have hdall (i : ℕ) (_hi : i ∈ I) : d ≤ (G.neighborFinset (z i)).card :=
    hdeg _ (p.take (3*i)).reachable
  have hbound : I.card * d ≤ Fintype.card V := calc
    I.card * d = ∑ _i ∈ I, d := by simp
    _ ≤ ∑ i ∈ I, (G.neighborFinset (z i)).card := Finset.sum_le_sum hdall
    _ = (I.biUnion (fun i ↦ G.neighborFinset (z i))).card := (Finset.card_biUnion Hdis).symm
    _ ≤ Fintype.card V := Finset.card_le_univ _
  have hlen : p.length ≤ 3 * I.card := by simp [I]; omega
  calc p.length * d ≤ (3 * I.card) * d := Nat.mul_le_mul_right _ hlen
       _ = 3 * (I.card * d) := Nat.mul_assoc ..
       _ ≤ 3 * Fintype.card V := Nat.mul_le_mul_left _ hbound


/- A small cut is counted from its small side. -/

open scoped Classical in
def Expands (G : SimpleGraph V) (Q : Finset V) (k : ℕ) : Prop :=
  ∀ X ⊆ Q, 2 * X.card ≤ Q.card → k * X.card ≤ ∑ z ∈ X, ((Q \ X).filter (G.Adj z)).card

/-- Restriction to a vertex set without changing the ambient vertex type. -/
protected def trim (H : SimpleGraph V) (S : Finset V) : SimpleGraph V where
  Adj z w := H.Adj z w ∧ z ∈ S ∧ w ∈ S
  symm.symm _ _ h := ⟨h.1.symm, h.2.2, h.2.1⟩
  loopless.irrefl _ h := h.1.ne rfl

omit [Fintype V] in
private theorem trim_walk_inside {H : SimpleGraph V} {S : Finset V} {x y : V}
    (p : (Routing.trim H S).Walk x y) (hx : x ∈ S) : ∀ z ∈ p.support, z ∈ S := by
  induction p with
  | nil => simpa using hx
  | cons e q ih =>
    intro z hz
    rw [Walk.support_cons, List.mem_cons] at hz
    exact hz.elim (fun h ↦ h ▸ hx) (ih e.2.2 z)

open scoped Classical in
private theorem reachable_after_loss_aux {H : SimpleGraph V} {Q S : Finset V}
    {k t : ℕ} (hS : S ⊆ Q) (hcut : Expands G Q k) (ht : t < k)
    (hloss : ∀ z ∈ S, ((Q.filter (G.Adj z)) \ (S.filter (H.Adj z))).card ≤ t)
    {x y : V} (hx : x ∈ S) (hy : y ∈ S) : (Routing.trim H S).Reachable x y := by
  classical
  let T := Routing.trim H S
  let A := S.filter (T.Reachable x)
  let B := S \ A
  have hAS : A ⊆ S := Finset.filter_subset _ _
  have hBS : B ⊆ S := Finset.sdiff_subset
  have hxA : x ∈ A := Finset.mem_filter.mpr ⟨hx, Reachable.refl x⟩
  by_contra hxy
  have hyB : y ∈ B := Finset.mem_sdiff.mpr ⟨hy, fun h ↦ hxy (Finset.mem_filter.mp (show y ∈ A from h)).2⟩
  have hAB : ∀ z ∈ A, ∀ w ∈ B, ¬ H.Adj z w := by
    intro z hz w hw hzw
    have hz' := Finset.mem_filter.mp (show z ∈ A from hz)
    have hw' := Finset.mem_sdiff.mp (show w ∈ B from hw)
    have ha : T.Adj z w := ⟨hzw, hz'.1, hw'.1⟩
    exact hw'.2 (Finset.mem_filter.mpr ⟨hw'.1, hz'.2.trans ha.reachable⟩)
  have hbad (X : Finset V) (hXS : X ⊆ S) (hX0 : X.Nonempty) (hsmall : 2 * X.card ≤ Q.card)
      (hsep : ∀ z ∈ X, ∀ w ∈ S \ X, ¬ H.Adj z w) : False := by
    have hsum := hcut X (hXS.trans hS) hsmall
    have hu : ∀ z ∈ X, ((Q \ X).filter (G.Adj z)).card ≤ t := by
      intro z hz
      refine le_trans (Finset.card_le_card ?_) (hloss z (hXS hz))
      intro w hw
      obtain ⟨hw', haz⟩ := Finset.mem_filter.mp hw
      obtain ⟨hwQ, hwX⟩ := Finset.mem_sdiff.mp hw'
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hwQ, haz⟩, fun h ↦
        (hsep z hz w (Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp h).1, hwX⟩))
          (Finset.mem_filter.mp h).2⟩
    have hsum' := Finset.sum_le_sum hu
    simp only [Finset.sum_const, smul_eq_mul] at hsum'
    have := Nat.mul_lt_mul_of_pos_left ht hX0.card_pos
    rw [mul_comm k] at hsum
    omega
  have htot : B.card + A.card = S.card := Finset.card_sdiff_add_card_eq_card hAS
  have htot' := Finset.card_le_card hS
  by_cases ha : A.card ≤ B.card
  · exact hbad A hAS ⟨x,hxA⟩ (by omega) hAB
  · apply hbad B hBS ⟨y,hyB⟩ (by omega)
    intro z hz w hw hzw
    have hwS := (Finset.mem_sdiff.mp hw).1
    have hwA : w ∈ A := by
      by_contra hn
      exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_sdiff.mpr ⟨hwS, hn⟩)
    exact hAB w hwA z hz hzw.symm

open scoped Classical in
/-- A region that expands in the original graph has short paths left in any
retained graph whose vertices have lost fewer neighbors than the expansion
parameter.  `t` includes both forbidden neighboring vertices and deleted
incident edges. -/
theorem short_path_after_losses {H : SimpleGraph V} {Q S : Finset V} {k t d : ℕ}
    (hS : S ⊆ Q) (hcut : Expands G Q k) (ht : t < k)
    (hdeg : ∀ z ∈ S, d + t ≤ (Q.filter (G.Adj z)).card)
    (hloss : ∀ z ∈ S, ((Q.filter (G.Adj z)) \ (S.filter (H.Adj z))).card ≤ t)
    {x y : V} (hx : x ∈ S) (hy : y ∈ S) :
    ∃ p : H.Walk x y, p.IsPath ∧ p.length*d ≤ 3*Fintype.card V ∧ ∀ z ∈ p.support, z ∈ S := by
  classical
  let T := Routing.trim H S
  have hr : T.Reachable x y := reachable_after_loss_aux hS hcut ht hloss hx hy
  have hdeg' : ∀ z, T.Reachable x z → d ≤ T.degree z := by
    rintro z ⟨q⟩
    have hz : z ∈ S := trim_walk_inside q hx z q.end_mem_support
    have heq : T.neighborFinset z = S.filter (H.Adj z) := by
      ext w
      rw [T.mem_neighborFinset]
      simp [T, Routing.trim, hz, and_comm]
    have h1 := hdeg z hz
    have h2 := hloss z hz
    have h3 : (Q.filter (G.Adj z)).card ≤ ((Q.filter (G.Adj z)) \ (S.filter (H.Adj z))).card +
          (S.filter (H.Adj z)).card := Finset.card_le_card_sdiff_add_card
    rw [← card_neighborFinset_eq_degree, heq]
    omega
  obtain ⟨p, hp, hlen⟩ := short_path_of_local_degrees hr hdeg'
  have hle : T ≤ H := fun _ _ h ↦ h.1
  refine ⟨p.mapLe hle, hp.mapLe hle, ?_, ?_⟩
  · simpa using hlen
  · simpa using trim_walk_inside p hx


open scoped Classical in
theorem card_interedges_eq_cutSum (G : SimpleGraph V) (X Y : Finset V) :
    (G.interedges X Y).card = ∑ z ∈ X, (Y.filter (G.Adj z)).card := by
  classical
  rw [SimpleGraph.interedges, Rel.interedges_eq_biUnion, Finset.card_biUnion]
  · simp
  · intro z hz w hw hzw
    apply Finset.disjoint_left.mpr
    intro e he he'
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp he
    obtain ⟨b, _, hh⟩ := Finset.mem_map.mp he'
    exact hzw (congrArg Prod.fst hh).symm

open scoped Classical in
theorem expands_iff_interedges {Q : Finset V} {k : ℕ} : Expands G Q k ↔
    ∀ X ⊆ Q, 2 * X.card ≤ Q.card → k * X.card ≤ (G.interedges X (Q \ X)).card := by
  simp [Expands, card_interedges_eq_cutSum]

open scoped Classical in
theorem degree_bound_of_expands {Q : Finset V} {k : ℕ} (hcut : Expands G Q k)
    (hsize : 2 ≤ Q.card) {z : V} (hz : z ∈ Q) : k ≤ (Q.filter (G.Adj z)).card := by
  classical
  have h1 := hcut {z} (Finset.singleton_subset_iff.mpr hz) (by simpa using hsize)
  simp only [Finset.card_singleton, mul_one, Finset.sum_singleton] at h1
  exact h1.trans <| Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)

open scoped Classical in
/-- For each surviving vertex the total neighbor loss is at most the number
of deleted vertices plus the number of deleted edges at that vertex. -/
theorem total_loss_le {G H : SimpleGraph V} {Q S : Finset V} {e f : ℕ}
    (hvs : (Q \ S).card ≤ f)
    (he : ∀ z ∈ S, ((Q.filter (G.Adj z)) \ (Q.filter (H.Adj z))).card ≤ e) :
    ∀ z ∈ S, ((Q.filter (G.Adj z)) \ (S.filter (H.Adj z))).card ≤ e + f := by
  classical
  intro z hz
  have hsub : Q.filter (G.Adj z) \ S.filter (H.Adj z) ⊆
      (Q.filter (G.Adj z) \ Q.filter (H.Adj z)) ∪ (Q \ S) := by
    intro w hw
    simp_all only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
    tauto
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_union_le ..).trans (Nat.add_le_add (he z hz) hvs))

open scoped Classical in
/-- Expansion drops by at most the worst per-vertex neighbor loss, including
neighbors lost due to the removal of vertices. -/
theorem expands_after_losses {G H : SimpleGraph V} {Q S : Finset V} {k t : ℕ}
    (hS : S ⊆ Q) (hcut : Expands G Q k)
    (hloss : ∀ z ∈ S, ((Q.filter (G.Adj z)) \ (S.filter (H.Adj z))).card ≤ t) :
    Expands H S (k - t) := by
  classical
  intro X hXS hsm
  have hcg := hcut X (hXS.trans hS) (hsm.trans (Finset.card_le_card hS))
  have h1 (z) (hz : z ∈ X) : ((Q \ X).filter (G.Adj z)).card ≤
      t + ((S \ X).filter (H.Adj z)).card := by
    have hsub : (Q \ X).filter (G.Adj z) \ (S \ X).filter (H.Adj z) ⊆
        Q.filter (G.Adj z) \ S.filter (H.Adj z) := by
      intro w h
      simp only [Finset.mem_sdiff, Finset.mem_filter] at h ⊢
      tauto
    have := Finset.card_le_card_sdiff_add_card (s := (Q \ X).filter (G.Adj z))
      (t := (S \ X).filter (H.Adj z))
    have := (Finset.card_le_card hsub).trans (hloss z (hXS hz))
    omega
  have hsum := Finset.sum_le_sum h1
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hsum
  by_cases hle : t ≤ k
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [add_mul] at hcg
    rw [Nat.add_sub_cancel_left]
    rw [mul_comm X.card t] at hsum
    omega
  · simp [Nat.sub_eq_zero_of_le (by omega : k ≤ t)]

open scoped Classical in
/-- A cut-expander on at least two points still routes bounded-length simple
paths avoiding any prescribed vertices (`Q \ S`) and all locally deleted
edges (`G` versus `H`).  Every vertex of the path lies in `S`. -/
theorem short_path_after_deletions {G H : SimpleGraph V} {Q S : Finset V} {k e f : ℕ}
    (hS : S ⊆ Q) (hQ : 2 ≤ Q.card) (hcut : Expands G Q k) (ht : e + f < k)
    (hvs : (Q \ S).card ≤ f)
    (he : ∀ z ∈ S, ((Q.filter (G.Adj z)) \ (Q.filter (H.Adj z))).card ≤ e)
    {x y : V} (hx : x ∈ S) (hy : y ∈ S) :
    ∃ p : H.Walk x y, p.IsPath ∧ p.length*(k - (e+f)) ≤ 3*Fintype.card V ∧
      ∀ z ∈ p.support, z ∈ S := by
  refine short_path_after_losses (G := G) hS hcut ht ?_ (total_loss_le hvs he) hx hy
  intro z hz
  rw [Nat.sub_add_cancel ht.le]
  exact degree_bound_of_expands hcut hQ (hS hz)

end Erdos184.Routing
