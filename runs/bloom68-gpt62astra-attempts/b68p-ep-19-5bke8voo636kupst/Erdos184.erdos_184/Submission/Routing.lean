import Submission.Graph

/-! # Short, low-congestion routing in a cut-dense cluster

Only incidences in the cluster `S` matter. Neither deleted edges nor the ambient
edge set are required to be on `S`. Length bounds count **edges**, so the vertex
list in `RoutePath` has length at most `L + 1`.

* `route_one`: if `CutDense E S a`, `0 < a`, and the maximum deleted degree
  `d` on `S` plus `W.card` is at most `a * S.card / 4`, any two labels in
  `S \ W` have a `RoutePath (E \ D) (S \ W) (routingLength a)`. The underlying
  small-cut, reachability and minimum-degree results are `routing_residual_cut`
  and `routing_residual`.
* `route_adaptive`: for `u v : Fin t → ℕ`, one obtains a family `p` respecting
  the indexed, history-dependent bans, and `RouteUsage p (a * S.card)`.
* `route_packets`: static sets covering `routeOtherEnds` plus the common ban
  `H`; returns `RouteSeparation` as well. `route_packets_standard` makes the
  minimal static sets automatically. Packet labels may belong to any type
  with decidable equality, and requests in a packet need not be consecutive.
-/

namespace EG

open Finset SimpleGraph

/-- The length allowance used in the routing budget. -/
noncomputable def routingLength (a : ℝ) : ℕ := ⌈20 / a⌉₊

/-- Certificate for a single connector, including the coincident-end case `[u]`. -/
structure RoutePath (F : Edges) (T : Vert) (L u v : ℕ) (l : List ℕ) : Prop where
  head_eq : l.head? = some u
  last_eq : l.getLast? = some v
  nodup : l.Nodup
  vertices : ∀ x ∈ l, x ∈ T
  edges : pathE l ⊆ F
  length_le : l.length ≤ L + 1

theorem RoutePath.mono {F F' : Edges} {T T' : Vert} {L u v : ℕ} {l : List ℕ}
    (p : RoutePath F T L u v l) (hF : F ⊆ F') (hT : T ⊆ T') : RoutePath F' T' L u v l :=
  { p with vertices := fun x hx => hT (p.vertices x hx), edges := p.edges.trans hF }

/-- A certificate with coincident ends is necessarily the one-vertex list. -/
theorem RoutePath.eq_singleton {F : Edges} {T : Vert} {L u : ℕ} {l : List ℕ}
    (p : RoutePath F T L u u l) : l = [u] := by
  obtain ⟨as, rfl⟩ := List.head?_eq_some_iff.mp p.head_eq
  cases as with
  | nil => rfl
  | cons b bs =>
    have h : (b :: bs).getLast? = some u := by simpa using p.last_eq
    exact False.elim ((List.nodup_cons.mp p.nodup).1 (List.mem_of_getLast? h))

/-- The edges of the certificate are simple and have all their labels in `T`,
regardless of the behavior of `F` away from `T`. -/
theorem RoutePath.on_edges {F : Edges} {T : Vert} {L u v : ℕ} {l : List ℕ}
    (p : RoutePath F T L u v l) : On T (pathE l) := by
  have aux {a : ℕ} {xs : List ℕ} (hn : (a :: xs).Nodup) (hs : ∀ y ∈ a :: xs, y ∈ T) :
      ∀ e ∈ steps a xs, ¬e.IsDiag ∧ ∀ y ∈ e, y ∈ T := by
    induction xs generalizing a with
    | nil => simp [steps]
    | cons b xs ih =>
      refine List.forall_mem_cons.mpr ⟨⟨?_, ?_⟩, ih hn.tail (List.forall_mem_cons.mp hs).2⟩
      · exact fun hd => (List.nodup_cons.mp hn).1 (by simp [Sym2.mk_isDiag_iff.mp hd])
      · intro y hy
        rcases Sym2.mem_iff.mp hy with rfl | rfl <;> exact hs _ (by simp)
  obtain ⟨as, rfl⟩ := List.head?_eq_some_iff.mp p.head_eq
  exact fun e he => aux p.nodup p.vertices e (List.mem_toFinset.mp he)

/-- In particular one can charge the path entirely to the induced edge set. -/
theorem RoutePath.edges_inside {F : Edges} {T : Vert} {L u v : ℕ} {l : List ℕ}
    (p : RoutePath F T L u v l) : pathE l ⊆ inside F T := by
  classical
  exact fun e he => mem_filter.mpr ⟨p.edges he, (p.on_edges e he).2⟩

/-- Number of edges, as opposed to the length of the vertex list. -/
theorem RoutePath.card_edges_le {F : Edges} {T : Vert} {L u v : ℕ} {l : List ℕ}
    (p : RoutePath F T L u v l) : (pathE l).card ≤ L := by
  have len (a : ℕ) (xs : List ℕ) : (steps a xs).length = xs.length := by
    induction xs generalizing a with
    | nil => rfl
    | cons b xs ih => simp [steps, ih]
  obtain ⟨as, rfl⟩ := List.head?_eq_some_iff.mp p.head_eq
  exact ((steps u as).toFinset_card_le.trans_eq (len u as)).trans (by simpa using p.length_le)

/-- Graph on natural labels, with all vertices outside `T` isolated. Diagonals
are ignored even if the ambient edge data contain them. -/
def routeGraph (F : Edges) (T : Vert) : SimpleGraph ℕ where
  Adj x y := x ∈ T ∧ y ∈ T ∧ x ≠ y ∧ s(x,y) ∈ F
  symm := ⟨fun x y h => ⟨h.2.1, h.1, h.2.2.1.symm, by rw [Sym2.eq_swap]; exact h.2.2.2⟩⟩
  loopless := ⟨fun _ h => h.2.2.1 rfl⟩

/-- On a small side of a residual cut, each vertex loses at most `|W| + d`
crossing incidences. Consequently at least `P/4` per vertex remain on average. -/
theorem routing_residual_cut {E D : Edges} {S W X : Vert} {a : ℝ} {d : ℕ}
    (hdense : CutDense E S a) (ha : 0 ≤ a)
    (hdeg : ∀ x ∈ S, (nb D S x).card ≤ d) (hbudget : (W.card : ℝ) + d ≤ a * S.card / 4)
    (hX : X ⊆ S \ W) (hsmall : 2 * X.card ≤ S.card) :
    a * S.card / 4 * X.card ≤ (ec (E \ D) X ((S \ W) \ X) : ℝ) := by
  have hXS : X ⊆ S := hX.trans sdiff_subset
  have horig := hdense X hXS
  have hc : (S.card : ℝ) = (S \ X).card + (X.card : ℝ) := by
    exact_mod_cast (card_sdiff_add_card_eq_card hXS).symm
  have hs : 2 * (X.card : ℝ) ≤ S.card := by exact_mod_cast hsmall
  have hlo := mul_le_mul_of_nonneg_left (by linarith : (S.card : ℝ) / 2 ≤ (S \ X).card)
    (show 0 ≤ a * X.card by positivity)
  have hloss (x : ℕ) (hx : x ∈ X) : (nb E (S \ X) x).card ≤
      (nb (E \ D) ((S \ W) \ X) x).card + (W.card + d) := by
    have hsub : nb E (S \ X) x ⊆ nb (E \ D) ((S \ W) \ X) x ∪ (W ∪ nb D S x) := by
      intro y hy
      obtain ⟨⟨hyS, hyX⟩, he⟩ := (show y ∈ S \ X ∧ s(x,y) ∈ E from mem_filter.mp hy).imp_left mem_sdiff.mp
      by_cases hyW : y ∈ W
      · exact mem_union_right _ (mem_union_left _ hyW)
      by_cases hf : s(x,y) ∈ D
      · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hyS, hf⟩))
      exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hyS, hyW⟩, hyX⟩,
        mem_sdiff.mpr ⟨he, hf⟩⟩)
    exact (card_le_card hsub).trans <| (card_union_le ..).trans <| Nat.add_le_add_left
      ((card_union_le ..).trans <| Nat.add_le_add_left (hdeg x (hXS hx)) _) _
  have hl : ec E X (S \ X) ≤ ec (E \ D) X ((S \ W) \ X) + X.card * (W.card + d) := by
    simpa [ec, sum_add_distrib] using sum_le_sum hloss
  have hl' : (ec E X (S \ X) : ℝ) ≤ ec (E \ D) X ((S \ W) \ X) + X.card * ((W.card : ℝ) + d) :=
    by exact_mod_cast hl
  have hb := mul_le_mul_of_nonneg_left hbudget (Nat.cast_nonneg (α := ℝ) X.card)
  linarith only [horig, hlo, hl', hb]

/-- Residual connectivity (on `S \ W`, possibly empty), and the minimum open
neighborhood bound when the original cluster has at least two vertices. -/
theorem routing_residual {E D : Edges} {S W : Vert} {a : ℝ} {d : ℕ}
    (hdense : CutDense E S a) (ha : 0 < a)
    (hdeg : ∀ x ∈ S, (nb D S x).card ≤ d) (hbudget : (W.card : ℝ) + d ≤ a * S.card / 4) :
    (∀ u ∈ S \ W, ∀ v ∈ S \ W, (routeGraph (E \ D) (S \ W)).Reachable u v) ∧
    (2 ≤ S.card → ∀ x ∈ S \ W, a * S.card / 4 ≤ ((nb (E \ D) ((S \ W) \ {x}) x).card : ℝ)) := by
  classical
  let T := S \ W
  let F := E \ D
  let G := routeGraph F T
  have hcut {X : Vert} (hX : X ⊆ T) (hs : 2 * X.card ≤ S.card) :=
    routing_residual_cut hdense ha.le hdeg hbudget hX hs
  constructor
  · intro u hu v hv
    let A := T.filter (G.Reachable u)
    have hA : A ⊆ T := filter_subset ..
    have huA : u ∈ A := mem_filter.mpr ⟨hu, Reachable.rfl⟩
    by_contra hnot
    have hvB : v ∈ T \ A := mem_sdiff.mpr ⟨hv, fun hvA => hnot (mem_filter.mp hvA).2⟩
    have cross {X : Vert} (hX : X ⊆ T) (hx : X.Nonempty) (hs : 2 * X.card ≤ S.card) :
        ∃ x ∈ X, ∃ y ∈ T \ X, G.Adj x y := by
      by_contra! h
      have hz : ec F X (T \ X) = 0 := by
        apply sum_eq_zero
        intro x hx'
        apply card_eq_zero.mpr
        apply eq_empty_iff_forall_notMem.mpr
        intro y hy
        obtain ⟨hy', he⟩ := mem_filter.mp hy
        exact h x hx' y hy' ⟨hX hx', (mem_sdiff.mp hy').1,
          fun hxy => (mem_sdiff.mp hy').2 (hxy ▸ hx'), he⟩
      have hSc : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr ⟨u, (mem_sdiff.mp hu).1⟩
      have hXc : 0 < (X.card : ℝ) := by exact_mod_cast card_pos.mpr hx
      have hh : a * S.card / 4 * X.card ≤ (ec F X (T \ X) : ℝ) := hcut hX hs
      rw [hz, Nat.cast_zero] at hh
      exact (not_lt_of_ge hh) (by positivity)
    have hc := card_sdiff_add_card_eq_card hA
    have hcT : T.card ≤ S.card := card_le_card sdiff_subset
    rcases le_total A.card (T \ A).card with h | h
    · obtain ⟨x, hx, y, hy, hxy⟩ := cross hA ⟨u, huA⟩ (by omega)
      exact (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨(mem_sdiff.mp hy).1,
        ((mem_filter.mp hx).2).trans hxy.reachable⟩)
    · obtain ⟨y, hy, x, hx, hyx⟩ := cross (X := T \ A) sdiff_subset ⟨v, hvB⟩ (by omega)
      rw [Finset.sdiff_sdiff_eq_self hA] at hx
      exact (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨(mem_sdiff.mp hy).1,
        ((mem_filter.mp hx).2).trans hyx.symm.reachable⟩)
  · intro hs x hx
    simpa [ec] using hcut (singleton_subset_iff.mpr hx) (by simpa using hs)

private theorem route_walk_stays {F : Edges} {T : Vert} {u v : ℕ}
    (p : (routeGraph F T).Walk u v) (hu : u ∈ T) : ∀ x ∈ p.support, x ∈ T := by
  induction p with
  | nil => simpa using hu
  | cons h _ ih => exact List.forall_mem_cons.mpr ⟨hu, ih h.2.1⟩

private theorem route_walk_edges {F : Edges} {T : Vert} {u v : ℕ}
    (p : (routeGraph F T).Walk u v) : pathE p.support ⊆ F := by
  have aux {x : ℕ} {xs : List ℕ} (hc : (x :: xs).IsChain (routeGraph F T).Adj) :
      ∀ e ∈ steps x xs, e ∈ F := by
    induction xs generalizing x with
    | nil => simp [steps]
    | cons y ys ih => exact List.forall_mem_cons.mpr ⟨hc.rel.2.2.2, ih hc.tail⟩
  have hc := p.isChain_adj_support
  cases he : p.support with
  | nil => simp [pathE]
  | cons x xs => exact fun _ hm => aux (he ▸ hc) _ (List.mem_toFinset.mp hm)

/-- Packing the closed neighborhoods of vertices at distances `0,3,6,...`
along a geodesic. Open degrees are enough for the lower bounds on their sizes. -/
private theorem geodesic_packing {F : Edges} {T : Vert} {u v : ℕ} {b : ℝ}
    (p : (routeGraph F T).Walk u v) (hp : p.length = (routeGraph F T).dist u v)
    (hu : u ∈ T) (hb : 0 ≤ b)
    (hdeg : ∀ x ∈ T, b ≤ ((nb F (T \ {x}) x).card : ℝ)) :
    b * p.length ≤ 3 * T.card := by
  classical
  let G := routeGraph F T
  let I := range (p.length / 3 + 1)
  let c (i : ℕ) := p.getVert (3 * i)
  let N (i : ℕ) := insert (c i) (nb F (T \ {c i}) (c i))
  have hc (i : ℕ) : c i ∈ T := route_walk_stays p hu _ (p.getVert_mem_support _)
  have hd (i : ℕ) (hi : i ∈ I) : G.dist u (c i) = 3 * i := by
    have hi' := mem_range.mp hi
    have h := (length_eq_dist_of_subwalk hp (p.isSubwalk_take (3*i))).symm
    simpa [Walk.take_length, Nat.min_eq_left (by omega : 3*i ≤ p.length)] using h
  have hN (i : ℕ) (y : ℕ) (hy : y ∈ N i) : y ∈ T ∧ (y = c i ∨ G.Adj (c i) y) := by
    rcases mem_insert.mp hy with rfl | hy
    · exact ⟨hc i, Or.inl rfl⟩
    obtain ⟨ht, he⟩ := mem_filter.mp hy
    obtain ⟨hyT, hne⟩ := mem_sdiff.mp ht
    exact ⟨hyT, Or.inr ⟨hc i, hyT, fun h => hne (mem_singleton.mpr h.symm), he⟩⟩
  have close (i : ℕ) (hi : i ∈ I) (y : ℕ) (hy : y ∈ N i) :
      G.dist u y ≤ 3*i+1 ∧ 3*i ≤ G.dist u y+1 := by
    rcases (hN i y hy).2 with rfl | h
    · rw [hd i hi]; omega
    · have hh := h.diff_dist_adj (u := u)
      rw [hd i hi] at hh
      omega
  have dis : (I : Set ℕ).PairwiseDisjoint N := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro y hyi hyj
    have hi' := close i hi y hyi
    have hj' := close j hj y hyj
    omega
  have hn : I.biUnion N ⊆ T := by
    intro y hy
    obtain ⟨i, _, hy⟩ := mem_biUnion.mp hy
    exact (hN i y hy).1
  have hsize : (I.card : ℝ) * b ≤ T.card := calc
    _ = ∑ _i ∈ I, b := by simp
    _ ≤ ∑ i ∈ I, ((N i).card : ℝ) := sum_le_sum fun i _ => (hdeg _ (hc i)).trans
      (by exact_mod_cast card_le_card (subset_insert (c i) (nb F (T \ {c i}) (c i))))
    _ = ((I.biUnion N).card : ℝ) := by rw [card_biUnion dis, Nat.cast_sum]
    _ ≤ _ := by exact_mod_cast card_le_card hn
  have hlen : p.length ≤ 3 * I.card := by simp [I]; omega
  have hh := mul_le_mul_of_nonneg_left (show (p.length : ℝ) ≤ 3 * I.card by exact_mod_cast hlen) hb
  linarith only [hsize, hh]

/-- A residual connector of at most `⌈20/a⌉` edges. `D` is the set of deleted
edges (degree tested only on `S`); `W` is the set of forbidden vertices. -/
theorem route_one {E D : Edges} {S W : Vert} {a : ℝ} {d u v : ℕ}
    (hdense : CutDense E S a) (ha : 0 < a)
    (hdeg : ∀ x ∈ S, (nb D S x).card ≤ d) (hbudget : (W.card : ℝ) + d ≤ a * S.card / 4)
    (hu : u ∈ S \ W) (hv : v ∈ S \ W) :
    ∃ l, RoutePath (E \ D) (S \ W) (routingLength a) u v l := by
  by_cases heq : u = v
  · subst v
    exact ⟨[u], rfl, rfl, by simp, by simpa using hu, by simp [pathE, steps], by simp⟩
  have hs : 2 ≤ S.card := one_lt_card.mpr ⟨u, (mem_sdiff.mp hu).1, v, (mem_sdiff.mp hv).1, heq⟩
  obtain ⟨hconn, hmin⟩ := routing_residual hdense ha hdeg hbudget
  obtain ⟨p, hpath, hp⟩ := (hconn u hu v hv).exists_path_of_dist
  have hpack := geodesic_packing p hp hu (by positivity) (hmin hs)
  have hsize : ((S \ W).card : ℝ) ≤ S.card := by exact_mod_cast card_le_card sdiff_subset
  have hpos : 0 < (S.card : ℝ) := by exact_mod_cast (by omega : 0 < S.card)
  have hm : a * (p.length : ℝ) * S.card ≤ 12 * S.card := by linarith only [hpack, hsize]
  have hh := (mul_le_mul_iff_left₀ hpos).mp hm
  have hlen : p.length ≤ routingLength a := by
    suffices hr : (p.length : ℝ) ≤ (routingLength a : ℝ) by exact_mod_cast hr
    apply le_trans _ (Nat.le_ceil (20/a))
    apply (le_div_iff₀ ha).mpr
    linarith only [hh]
  exact ⟨p.support, by rw [List.head?_eq_some_head p.support_ne_nil, p.head_support],
    by rw [List.getLast?_eq_some_getLast p.support_ne_nil, p.getLast_support], hpath.support_nodup,
    route_walk_stays p hu, route_walk_edges p, by simpa using hlen⟩

/-- Internal vertices, not counting either prescribed end. -/
def routeInterior (u v : ℕ) (l : List ℕ) : Vert := l.toFinset \ {u, v}

@[simp] theorem mem_routeInterior {u v x : ℕ} {l : List ℕ} :
    x ∈ routeInterior u v l ↔ x ∈ l ∧ x ≠ u ∧ x ≠ v := by
  simp [routeInterior, not_or]

theorem RoutePath.card_interior_le {F : Edges} {T : Vert} {L u v : ℕ} {l : List ℕ}
    (p : RoutePath F T L u v l) : (routeInterior u v l).card ≤ L := by
  have sub : routeInterior u v l ⊆ l.toFinset.erase u := fun x hx => mem_erase.mpr
    ⟨(mem_routeInterior.mp hx).2.1, List.mem_toFinset.mpr (mem_routeInterior.mp hx).1⟩
  have h := card_erase_add_one (List.mem_toFinset.mpr (List.mem_of_head? p.head_eq))
  have := card_le_card sub
  have := l.toFinset_card_le
  have := p.length_le
  omega

/-- Union of the edges used by the listed requests. -/
def routeUsed {ι : Type*} (J : Finset ι) (p : ι → List ℕ) : Edges := J.biUnion (fun i => pathE (p i))

/-- All edges of any subfamily lie in `inside F T`; useful for lifting and deletion. -/
theorem routeUsed_subset_inside {ι : Type*} {J : Finset ι} {F : Edges} {T : Vert} {L : ℕ}
    {u v : ι → ℕ} {p : ι → List ℕ} (paths : ∀ i ∈ J, RoutePath F T L (u i) (v i) (p i)) :
    routeUsed J p ⊆ inside F T := by
  intro e he
  obtain ⟨i, hi, h⟩ := mem_biUnion.mp he
  exact (paths i hi).edges_inside h

/-- Number of endpoint occurrences in the given requests. A coincident pair
is charged twice, though its route uses no edges. -/
def routeOccurrences {ι : Type*} (J : Finset ι) (u v : ι → ℕ) (x : ℕ) : ℕ :=
  ∑ i ∈ J, ((if x = u i then 1 else 0) + (if x = v i then 1 else 0))

private def intLoad {ι : Type*} (J : Finset ι) (u v : ι → ℕ) (p : ι → List ℕ) (x : ℕ) : ℕ :=
  ∑ i ∈ J, if x ∈ routeInterior (u i) (v i) (p i) then 1 else 0

private theorem nb_union_le (F D : Edges) (T : Vert) (x : ℕ) :
    (nb (F ∪ D) T x).card ≤ (nb F T x).card + (nb D T x).card := by
  have he : nb (F ∪ D) T x = nb F T x ∪ nb D T x := by ext; simp [nb, and_or_left]
  rw [he]; apply card_union_le

private theorem nb_edge_le (a b x : ℕ) (T : Vert) :
    (nb {s(a,b)} T x).card ≤ (if x = a then 1 else 0) + (if x = b then 1 else 0) := by
  let A : Vert := if x = a then {b} else ∅
  let B : Vert := if x = b then {a} else ∅
  have h : nb {s(a,b)} T x ⊆ A ∪ B := by
    intro y hy
    rcases Sym2.eq_iff.mp (mem_singleton.mp (mem_filter.mp hy).2) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact mem_union_left _ (by simp [A, h₁, h₂])
    · exact mem_union_right _ (by simp [B, h₁, h₂])
  have hh := (card_le_card h).trans (card_union_le A B)
  have hA : A.card = (if x = a then 1 else 0) := by dsimp [A]; split <;> simp
  have hB : B.card = (if x = b then 1 else 0) := by dsimp [B]; split <;> simp
  rwa [hA, hB] at hh

private theorem list_degree_aux (T : Vert) (x a : ℕ) (l : List ℕ) :
    (nb (pathE (a :: l)) T x).card + (if x = a then 1 else 0) +
      (if (a :: l).getLast? = some x then 1 else 0) ≤ 2 * (a :: l).count x := by
  induction l generalizing a with
  | nil => by_cases hx : a = x <;> simp [pathE, steps, nb, hx, Ne.symm, eq_comm]
  | cons b l ih =>
    have he : pathE (a :: b :: l) = {s(a,b)} ∪ pathE (b :: l) := by simp [pathE, steps]
    have h := nb_union_le {s(a,b)} (pathE (b :: l)) T x
    have h' := nb_edge_le a b x T
    have h'' := ih b
    rw [he, List.getLast?_cons_cons]
    have hc : (a :: b :: l).count x = (b :: l).count x + (if x = a then 1 else 0) := by
      rw [List.count_cons]; simp only [beq_iff_eq, eq_comm (a := a)]
    rw [hc]
    omega

/-- An internal visit costs at most two neighbors; each endpoint occurrence
costs at most one. This is true with *any* vertex test set `A`. -/
theorem RoutePath.degree_le {F : Edges} {T : Vert} {L u v : ℕ} {l : List ℕ}
    (p : RoutePath F T L u v l) (A : Vert) (x : ℕ) :
    (nb (pathE l) A x).card ≤ 2 * (if x ∈ routeInterior u v l then 1 else 0) +
      ((if x = u then 1 else 0) + (if x = v then 1 else 0)) := by
  obtain ⟨as, rfl⟩ := List.head?_eq_some_iff.mp p.head_eq
  have h := list_degree_aux A x u as
  rw [p.last_eq] at h
  simp only [Option.some.injEq, eq_comm (a := v) (b := x)] at h
  have hn := List.nodup_iff_count_le_one.mp p.nodup x
  by_cases hm : x ∈ u :: as
  · by_cases hi : x ∈ routeInterior u v (u :: as)
    · rw [if_pos hi]; omega
    rw [if_neg hi]
    by_cases hu : x = u
    · rw [if_pos hu] at h ⊢; omega
    have hv : x = v := by_contra fun hn => hi (mem_routeInterior.mpr ⟨hm, hu, hn⟩)
    rw [if_pos hv] at h ⊢; omega
  · rw [List.count_eq_zero_of_not_mem hm] at h
    omega

private theorem used_degree_le {ι : Type*} {J : Finset ι} {F : Edges} {T : Vert} {L : ℕ}
    {u v : ι → ℕ} {p : ι → List ℕ} (paths : ∀ i ∈ J, RoutePath F T L (u i) (v i) (p i))
    (A : Vert) (x : ℕ) : (nb (routeUsed J p) A x).card ≤
    2 * intLoad J u v p x + routeOccurrences J u v x := by
  have hsub : nb (routeUsed J p) A x ⊆ J.biUnion fun i => nb (pathE (p i)) A x := by
    intro y hy
    obtain ⟨hyA, he⟩ := mem_filter.mp hy
    obtain ⟨i, hi, hxy⟩ := mem_biUnion.mp he
    exact mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨hyA, hxy⟩⟩
  have hh := (card_le_card hsub).trans card_biUnion_le
  exact hh.trans <| (sum_le_sum fun i hi => (paths i hi).degree_le A x).trans_eq
    (by rw [sum_add_distrib, intLoad, Finset.mul_sum]; rfl)

private theorem saturated_volume {ι : Type*} {J : Finset ι} {F : Edges} {S : Vert} {L : ℕ}
    {u v : ι → ℕ} {p : ι → List ℕ} (paths : ∀ i ∈ J, RoutePath F S L (u i) (v i) (p i))
    (h : ℕ) : (S.filter fun x => h ≤ intLoad J u v p x).card * h ≤ J.card * L := by
  let A := S.filter fun x => h ≤ intLoad J u v p x
  calc
    A.card * h = ∑ _x ∈ A, h := by simp
    _ ≤ ∑ x ∈ A, intLoad J u v p x := sum_le_sum fun _ hx => (mem_filter.mp hx).2
    _ ≤ ∑ x ∈ S, intLoad J u v p x := sum_le_sum_of_subset (filter_subset ..)
    _ = ∑ i ∈ J, ∑ x ∈ S, if x ∈ routeInterior (u i) (v i) (p i) then 1 else 0 := sum_comm
    _ ≤ ∑ _i ∈ J, L := by
      apply sum_le_sum
      intro i hi
      rw [sum_boole, Nat.cast_id]
      exact (card_le_card fun _ hx => (mem_filter.mp hx).2).trans (paths i hi).card_interior_le
    _ = _ := by simp

/-- Global guarantees for a routing. The degree bound even allows the test
set `A` to be larger than the cluster, which is useful when deleting the
connector edges from an ambient graph. -/
structure RouteUsage {ι : Type*} [Fintype ι] (p : ι → List ℕ) (P : ℝ) : Prop where
  disjoint : Pairwise (fun i j => Disjoint (pathE (p i)) (pathE (p j)))
  degree_le : ∀ A x, ((nb (routeUsed univ p) A x).card : ℝ) ≤ P / 10

/-- Adaptive routing, with requests in `Fin t` order. `forbid i p` may read
`p j` for `j < i` only (`hlocal`). Its size and endpoint conditions need only
hold when those earlier entries are valid short paths. `r` counts *both* ends
by `routeOccurrences`. The two numerical budgets are exactly (R).

For static forbidden sets take `forbid i _ := fixed i`; for disjoint packet
interiors see `route_packets` below. -/
theorem route_adaptive {E : Edges} {S : Vert} {a : ℝ} {t r w : ℕ}
    (hdense : CutDense E S a) (ha : 0 < a) (hP : 2000 ≤ a * S.card)
    (u v : Fin t → ℕ) (hends : ∀ i, u i ∈ S ∧ v i ∈ S)
    (hocc : ∀ x, routeOccurrences univ u v x ≤ r)
    (forbid : Fin t → (Fin t → List ℕ) → Vert)
    (hlocal : ∀ i p q, (∀ j < i, p j = q j) → forbid i p = forbid i q)
    (hforbid : ∀ i p, (∀ j < i, RoutePath E S (routingLength a) (u j) (v j) (p j)) →
      (forbid i p).card ≤ w ∧ u i ∉ forbid i p ∧ v i ∉ forbid i p)
    (hrw : (r : ℝ) + w ≤ a * S.card / 16)
    (ht : (t : ℝ) * routingLength a ≤ (a * S.card) ^ 2 / 100000) :
    ∃ p : Fin t → List ℕ,
      (∀ i, RoutePath E (S \ forbid i p) (routingLength a) (u i) (v i) (p i)) ∧
      RouteUsage p (a * S.card) := by
  classical
  let P := a * S.card
  let L := routingLength a
  let h := ⌊P / 100⌋₊
  let d := 2*h + r
  change 2000 ≤ P at hP
  change (r : ℝ) + w ≤ P / 16 at hrw
  change (t : ℝ) * L ≤ P ^ 2 / 100000 at ht
  have hpos : 0 < P := by linarith
  have hhi : (h : ℝ) ≤ P / 100 := Nat.floor_le (by positivity)
  have hlo : P / 200 ≤ (h : ℝ) := by
    have := Nat.lt_floor_add_one (P / 100)
    change P / 100 < (h : ℝ) + 1 at this
    linarith
  have hd : (d : ℝ) = 2 * (h : ℝ) + r := by simp [d]
  have hdegree : (d : ℝ) ≤ P / 10 := by linarith [Nat.cast_nonneg (α := ℝ) w]
  let prev (k : ℕ) := univ.filter (fun i : Fin t => i.val < k)
  have hprev (k : ℕ) (j : Fin t) : j ∈ prev k ↔ j.val < k := by simp [prev]
  have degree {J : Finset (Fin t)} {p : Fin t → List ℕ}
      (paths : ∀ i ∈ J, RoutePath E S L (u i) (v i) (p i))
      (cap : ∀ x, intLoad J u v p x ≤ h) (A : Vert) (x : ℕ) :
      (nb (routeUsed J p) A x).card ≤ d := by
    have ho : routeOccurrences J u v x ≤ routeOccurrences univ u v x :=
      sum_le_sum_of_subset (subset_univ J)
    exact (used_degree_le paths A x).trans <| Nat.add_le_add (Nat.mul_le_mul_left 2 (cap x))
      (ho.trans (hocc x))
  have build (k : ℕ) (hk : k ≤ t) : ∃ p : Fin t → List ℕ,
      (∀ i ∈ prev k, RoutePath E (S \ forbid i p) L (u i) (v i) (p i)) ∧
      ((prev k : Finset (Fin t)) : Set (Fin t)).PairwiseDisjoint (fun i => pathE (p i)) ∧
      ∀ x, intLoad (prev k) u v p x ≤ h := by
    induction k with
    | zero => exact ⟨fun _ => [], by simp [prev], by simp [prev], by simp [prev, intLoad]⟩
    | succ k ih =>
      obtain ⟨p, paths, hdis, cap⟩ := ih (by omega)
      let i : Fin t := ⟨k, by omega⟩
      let J := prev k
      have hJ (j : Fin t) : j ∈ J ↔ j < i := hprev k j
      have hiJ : i ∉ J := (hJ i).not.mpr (lt_irrefl i)
      have old (j : Fin t) (hj : j ∈ J) : RoutePath E S L (u j) (v j) (p j) :=
        (paths j hj).mono (Subset.rfl) sdiff_subset
      obtain ⟨hw, hu, hv⟩ := hforbid i p fun j hj => old j ((hJ j).mpr hj)
      let Sat := S.filter fun x => h ≤ intLoad J u v p x
      have hsat : (Sat.card : ℝ) ≤ P / 500 := by
        have hvol := saturated_volume old h
        have hJcard : J.card ≤ t := (card_le_univ J).trans_eq (Fintype.card_fin t)
        have hh : Sat.card * h ≤ t * L := hvol.trans (Nat.mul_le_mul_right L hJcard)
        have hr : (Sat.card : ℝ) * h ≤ t * (L : ℝ) := by exact_mod_cast hh
        apply (mul_le_mul_iff_left₀ hpos).mp
        have hlow := mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg (α := ℝ) Sat.card)
        linarith only [ht, hr, hlow]
      let W := forbid i p ∪ (Sat \ {u i, v i})
      have huW : u i ∉ W := by simp [W, hu]
      have hvW : v i ∉ W := by simp [W, hv]
      have hbudget : (W.card : ℝ) + d ≤ P / 4 := by
        have hh : W.card ≤ w + Sat.card := (card_union_le ..).trans
          (Nat.add_le_add hw (card_le_card sdiff_subset))
        have hh' : (W.card : ℝ) ≤ w + (Sat.card : ℝ) := by exact_mod_cast hh
        linarith only [hh', hsat, hhi, hrw, hd, hpos]
      obtain ⟨l, hl⟩ := route_one hdense ha (fun x _ => degree old cap S x) hbudget
        (mem_sdiff.mpr ⟨(hends i).1, huW⟩) (mem_sdiff.mpr ⟨(hends i).2, hvW⟩)
      let q := Function.update p i l
      have qi : q i = l := Function.update_self ..
      have qprev (j : Fin t) (hj : j ∈ J) : q j = p j :=
        Function.update_of_ne ((hJ j).mp hj).ne ..
      have ban_eq (j : Fin t) (hj : j ≤ i) : forbid j q = forbid j p :=
        hlocal j q p fun z hz => qprev z ((hJ z).mpr (hz.trans_le hj))
      have hins : prev (k+1) = insert i J := by
        ext j
        rw [hprev, mem_insert, hJ, Fin.ext_iff, Fin.lt_def]
        change j.val < k + 1 ↔ j.val = k ∨ j.val < k
        omega
      rw [hins]
      refine ⟨q, ?_, ?_, ?_⟩
      · intro j hj
        rcases mem_insert.mp hj with rfl | hj
        · rw [qi, ban_eq _ le_rfl]
          exact hl.mono sdiff_subset (sdiff_subset_sdiff (Subset.rfl) subset_union_left)
        · rw [qprev j hj, ban_eq j ((hJ j).mp hj).le]
          exact paths j hj
      · rw [coe_insert, Set.pairwiseDisjoint_insert]
        constructor
        · intro j hj z hz hjz
          change Disjoint (pathE (q j)) (pathE (q z))
          rw [qprev j hj, qprev z hz]
          exact hdis hj hz hjz
        · intro j hj _
          rw [qi, qprev j hj]
          refine Finset.disjoint_left.mpr fun e hel hej => ?_
          exact (mem_sdiff.mp (hl.edges hel)).2 (mem_biUnion.mpr ⟨j, hj, hej⟩)
      · intro x
        rw [intLoad, sum_insert hiJ, qi]
        have hsum : (∑ j ∈ J, if x ∈ routeInterior (u j) (v j) (q j) then 1 else 0) =
            intLoad J u v p x := sum_congr rfl (fun j hj => by rw [qprev j hj])
        rw [hsum]
        by_cases hx : x ∈ routeInterior (u i) (v i) l
        · obtain ⟨hxl, hxu, hxv⟩ := mem_routeInterior.mp hx
          obtain ⟨hxS, hxW⟩ := mem_sdiff.mp (hl.vertices x hxl)
          have hlt : ¬ h ≤ intLoad J u v p x := fun hfull => hxW (mem_union_right _
            (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hxS, hfull⟩, by simp [hxu, hxv]⟩))
          rw [if_pos hx]; omega
        · rw [if_neg hx, zero_add]; exact cap x
  obtain ⟨p, paths, hdis, cap⟩ := build t le_rfl
  have huniv : prev t = univ := by ext j; simp [prev]
  rw [huniv] at paths hdis cap
  refine ⟨p, fun i => paths i (mem_univ i), ⟨fun i j hij => hdis (mem_univ i) (mem_univ j) hij, ?_⟩⟩
  intro A x
  have hh := degree (fun j hj => (paths j hj).mono (Subset.rfl) sdiff_subset) cap A x
  exact (show ((nb (routeUsed univ p) A x).card : ℝ) ≤ d by exact_mod_cast hh).trans hdegree

/-- Requests in the same packet as request `i`. -/
def routePacket {t : ℕ} {κ : Type*} [DecidableEq κ] (packet : Fin t → κ) (i : Fin t) : Finset (Fin t) :=
  univ.filter fun j => packet j = packet i

/-- All packet ends other than the two ends of this request. These are the
minimal static exclusions used for a matching packet. -/
def routeOtherEnds {t : ℕ} {κ : Type*} [DecidableEq κ] (packet : Fin t → κ)
    (u v : Fin t → ℕ) (i : Fin t) : Vert :=
  ((routePacket packet i).biUnion fun j => {u j, v j}) \ {u i, v i}

theorem card_routeOtherEnds_le {t : ℕ} {κ : Type*} [DecidableEq κ] (packet : Fin t → κ)
    (u v : Fin t → ℕ) (i : Fin t) : (routeOtherEnds packet u v i).card ≤ 2 * (routePacket packet i).card :=
  calc
    _ ≤ _ := card_le_card (sdiff_subset (s := (routePacket packet i).biUnion (fun j => {u j, v j})))
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _j ∈ routePacket packet i, 2 := sum_le_sum fun _ _ => card_le_two
    _ = _ := by simp [Nat.mul_comm]

/-- Within a packet interiors are disjoint, and avoid *all* fixed ends of the
packet, not just those belonging to earlier requests. Ends themselves may
coincide; in particular quotient requests can use one-vertex paths. -/
structure RouteSeparation {t : ℕ} {κ : Type*} (packet : Fin t → κ) (u v : Fin t → ℕ)
    (p : Fin t → List ℕ) : Prop where
  interiors : ∀ i j, i ≠ j → packet i = packet j →
    Disjoint (routeInterior (u i) (v i) (p i)) (routeInterior (u j) (v j) (p j))
  ends : ∀ i j, packet i = packet j → Disjoint (routeInterior (u i) (v i) (p i)) {u j, v j}

theorem RouteSeparation.interior_disjoint_vertices {t : ℕ} {κ : Type*} {packet : Fin t → κ}
    {u v : Fin t → ℕ} {p : Fin t → List ℕ} (h : RouteSeparation packet u v p)
    {i j : Fin t} (hne : i ≠ j) (hs : packet i = packet j) :
    Disjoint (routeInterior (u i) (v i) (p i)) (p j).toFinset := by
  refine Finset.disjoint_left.mpr fun x hxi hxj => ?_
  by_cases he : x ∈ ({u j, v j} : Vert)
  · exact Finset.disjoint_left.mp (h.ends i j hs) hxi he
  · exact Finset.disjoint_left.mp (h.interiors i j hne hs) hxi (mem_sdiff.mpr ⟨hxj, he⟩)

/-- For matching requests, the whole lists in a packet are vertex-disjoint. -/
theorem RouteSeparation.disjoint_of_disjoint_ends {t : ℕ} {κ : Type*} {packet : Fin t → κ}
    {u v : Fin t → ℕ} {p : Fin t → List ℕ} (h : RouteSeparation packet u v p)
    {i j : Fin t} (hne : i ≠ j) (hs : packet i = packet j) (he : Disjoint ({u i,v i} : Vert) {u j,v j}) :
    Disjoint (p i).toFinset (p j).toFinset := by
  refine Finset.disjoint_left.mpr fun x hxi hxj => ?_
  by_cases hi : x ∈ ({u i,v i} : Vert)
  · exact Finset.disjoint_left.mp (h.interior_disjoint_vertices hne.symm hs.symm)
      (mem_sdiff.mpr ⟨hxj, Finset.disjoint_left.mp he hi⟩) hxi
  · exact Finset.disjoint_left.mp (h.interior_disjoint_vertices hne hs) (mem_sdiff.mpr ⟨hxi, hi⟩) hxj

/-- Packet routing with a common forbidden set `H` and additional static sets
`fixed i` of size at most `w`. They cover `routeOtherEnds`; one can simply use
`fixed := routeOtherEnds packet u v`, with `w = 2*B` by `card_routeOtherEnds_le`.
The caller need not schedule the requests packet by packet. Singleton packets
also handle quotient visits, with no prohibition between different packets. -/
theorem route_packets {E : Edges} {S : Vert} {a : ℝ} {t r w B : ℕ} {κ : Type*} [DecidableEq κ]
    (hdense : CutDense E S a) (ha : 0 < a) (hP : 2000 ≤ a * S.card)
    (u v : Fin t → ℕ) (packet : Fin t → κ) (H : Vert) (fixed : Fin t → Vert)
    (hends : ∀ i, u i ∈ S \ (H ∪ fixed i) ∧ v i ∈ S \ (H ∪ fixed i))
    (hocc : ∀ x, routeOccurrences univ u v x ≤ r)
    (hB : ∀ i, (routePacket packet i).card ≤ B) (hfixed : ∀ i, (fixed i).card ≤ w)
    (hcover : ∀ i, routeOtherEnds packet u v i ⊆ fixed i)
    (hrw : (r : ℝ) + H.card + w + B * (routingLength a : ℝ) ≤ a * S.card / 16)
    (ht : (t : ℝ) * routingLength a ≤ (a * S.card) ^ 2 / 100000) :
    ∃ p : Fin t → List ℕ,
      (∀ i, RoutePath E (S \ (H ∪ fixed i)) (routingLength a) (u i) (v i) (p i)) ∧
      RouteUsage p (a * S.card) ∧ RouteSeparation packet u v p := by
  classical
  let L := routingLength a
  let earlier (i : Fin t) := (routePacket packet i).filter (fun j => j < i)
  let past (i : Fin t) (p : Fin t → List ℕ) :=
    (earlier i).biUnion (fun j => routeInterior (u j) (v j) (p j))
  let ban (i : Fin t) (p : Fin t → List ℕ) := (H ∪ fixed i) ∪ (past i p \ {u i, v i})
  have local_ban : ∀ i p q, (∀ j < i, p j = q j) → ban i p = ban i q := by
    intro i p q heq
    have he : past i p = past i q := biUnion_congr rfl fun j hj => by rw [heq j (mem_filter.mp hj).2]
    simp only [ban, he]
  have bound (i : Fin t) (p : Fin t → List ℕ)
      (hp : ∀ j < i, RoutePath E S L (u j) (v j) (p j)) :
      (ban i p).card ≤ H.card + w + B*L ∧ u i ∉ ban i p ∧ v i ∉ ban i p := by
    have hp' : (past i p).card ≤ B*L := calc
      _ ≤ _ := card_biUnion_le
      _ ≤ ∑ _j ∈ earlier i, L := sum_le_sum fun j hj => (hp j (mem_filter.mp hj).2).card_interior_le
      _ = (earlier i).card * L := by simp
      _ ≤ B * L := Nat.mul_le_mul_right _ ((card_filter_le ..).trans (hB i))
    refine ⟨(card_union_le ..).trans (Nat.add_le_add ((card_union_le ..).trans
      (Nat.add_le_add_left (hfixed i) _)) ((card_le_card sdiff_subset).trans hp')), ?_, ?_⟩
    · have h := (mem_sdiff.mp (hends i).1).2
      simp only [ban, mem_union, mem_sdiff, mem_insert, mem_singleton, true_or, not_true_eq_false,
        and_false, or_false] at h ⊢
      exact h
    · have h := (mem_sdiff.mp (hends i).2).2
      simpa [ban] using h
  obtain ⟨p, paths, usage⟩ := route_adaptive hdense ha hP u v (fun i =>
    ⟨(mem_sdiff.mp (hends i).1).1, (mem_sdiff.mp (hends i).2).1⟩) hocc ban local_ban bound
    (by push_cast; dsimp [L]; linarith only [hrw]) ht
  have fixed_paths (i : Fin t) : RoutePath E (S \ (H ∪ fixed i)) L (u i) (v i) (p i) :=
    (paths i).mono (Subset.rfl) (sdiff_subset_sdiff (Subset.rfl) subset_union_left)
  have sep {i j : Fin t} (hij : j < i) (hs : packet i = packet j) :
      Disjoint (routeInterior (u i) (v i) (p i)) (routeInterior (u j) (v j) (p j)) := by
    refine Finset.disjoint_left.mpr fun x hxi hxj => ?_
    obtain ⟨hxl, hxu, hxv⟩ := mem_routeInterior.mp hxi
    have hj : j ∈ earlier i := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ j, hs.symm⟩, hij⟩
    exact (mem_sdiff.mp ((paths i).vertices x hxl)).2 (mem_union_right _ (mem_sdiff.mpr
      ⟨mem_biUnion.mpr ⟨j, hj, hxj⟩, by simp [hxu, hxv]⟩))
  refine ⟨p, fixed_paths, usage, ⟨?_, ?_⟩⟩
  · intro i j hne hs
    rcases lt_or_gt_of_ne hne with h | h
    · exact (sep h hs.symm).symm
    · exact sep h hs
  · intro i j hs
    refine Finset.disjoint_left.mpr fun x hxi hxj => ?_
    obtain ⟨hxl, hxu, hxv⟩ := mem_routeInterior.mp hxi
    have hf : x ∈ fixed i := hcover i (mem_sdiff.mpr
      ⟨mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨mem_univ j, hs.symm⟩, hxj⟩, by simp [hxu, hxv]⟩)
    exact (mem_sdiff.mp ((fixed_paths i).vertices x hxl)).2 (mem_union_right _ hf)

/-- Ready-to-use packet routing with no static bans other than `H` and the
other fixed ends. The vertex budget is `r + |H| + 2B + Bℓ ≤ P/16`. -/
theorem route_packets_standard {E : Edges} {S : Vert} {a : ℝ} {t r B : ℕ} {κ : Type*} [DecidableEq κ]
    (hdense : CutDense E S a) (ha : 0 < a) (hP : 2000 ≤ a * S.card)
    (u v : Fin t → ℕ) (packet : Fin t → κ) (H : Vert)
    (hends : ∀ i, u i ∈ S \ H ∧ v i ∈ S \ H)
    (hocc : ∀ x, routeOccurrences univ u v x ≤ r) (hB : ∀ i, (routePacket packet i).card ≤ B)
    (hrw : (r : ℝ) + H.card + 2*B + B * (routingLength a : ℝ) ≤ a * S.card / 16)
    (ht : (t : ℝ) * routingLength a ≤ (a * S.card) ^ 2 / 100000) :
    ∃ p : Fin t → List ℕ,
      (∀ i, RoutePath E (S \ (H ∪ routeOtherEnds packet u v i)) (routingLength a) (u i) (v i) (p i)) ∧
      RouteUsage p (a * S.card) ∧ RouteSeparation packet u v p := by
  apply route_packets (w := 2*B) hdense ha hP u v packet H (routeOtherEnds packet u v) _ hocc hB
    (fun i => (card_routeOtherEnds_le packet u v i).trans (Nat.mul_le_mul_left _ (hB i)))
    (fun _ => Subset.rfl) (by push_cast; exact hrw) ht
  intro i
  have h := hends i
  simpa [routeOtherEnds, and_assoc] using h

end EG
