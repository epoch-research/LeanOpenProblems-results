import Submission.PowerAlgebra

/-! # Ordinary extremal numbers of clean rooted powers

`P.graph` is the undirected graph of a bipartite `Pattern`. `P.powerGraph t` takes `t`
copies of its edges, identifying all copies of each root and keeping every interior vertex
in its own petal. Containment here is ordinary, **not necessarily induced**, containment.

On a connected source, a homomorphism between two bicolored graphs preserves colors up to
one global flip. This turns the two algebraic avoidance statements into actual graph
freeness. Padding the near-order host by isolates then gives the lower half of `IsTheta`.
-/

open SimpleGraph Filter

namespace PowerAlgebra

variable {r a b t : ℕ}

/-! ## The underlying graphs and their canonical sides -/

/-- Forget the petal index; retain the distinction between roots and interior labels. -/
def projectLabel : PowerLabel r a t → Label r a := Sum.map id Prod.snd

@[simp] theorem projectLabel_liftLabel (i : Fin t) (v : Label r a) :
    projectLabel (liftLabel i v) = v := by cases v <;> rfl

/-- If there is a petal, every vertex of the whole power lies in some petal, even a root. -/
theorem exists_liftLabel (ht : 0 < t) (x : PowerLabel r a t) :
    ∃ (i : Fin t) (v : Label r a), liftLabel i v = x := by
  rcases x with u | ⟨i, n⟩
  · exact ⟨⟨0, ht⟩, .inl u, rfl⟩
  · exact ⟨i, .inr n, rfl⟩

private def graphOfRows {I V : Type*} (l r : I → V) : SimpleGraph V :=
  fromEdgeSet (Set.range fun e => s(l e, r e))

private theorem graphOfRows_edgeSet {I V : Type*} (l r : I → V) (hne : ∀ e, l e ≠ r e) :
    (graphOfRows l r).edgeSet = Set.range fun e => s(l e, r e) := by
  refine (edgeSet_eq_iff _ _).mpr ⟨rfl, Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨e, rfl⟩ h
  exact hne e (Sym2.mk_isDiag_iff.mp h)

private theorem graphOfRows_adj {I V : Type*} (l r : I → V) (hne : ∀ e, l e ≠ r e) {x y : V} :
    (graphOfRows l r).Adj x y ↔ ∃ e, (x = l e ∧ y = r e) ∨ (x = r e ∧ y = l e) := by
  change s(x, y) ∈ (graphOfRows l r).edgeSet ↔ _
  rw [graphOfRows_edgeSet _ _ hne]
  exact exists_congr fun _ => eq_comm.trans Sym2.eq_iff

private theorem graphOfRows_ncard {I V : Type*} (l r : I → V) (hne : ∀ e f, l e ≠ r f)
    (hi : Function.Injective fun e => (l e, r e)) :
    (graphOfRows l r).edgeSet.ncard = Nat.card I := by
  rw [graphOfRows_edgeSet _ _ fun e => hne e e]
  apply Set.ncard_range_of_injective
  intro e f h
  rcases Sym2.eq_iff.mp h with h | h
  · exact hi (Prod.ext h.1 h.2)
  · exact (hne e f h.1).elim

namespace Pattern

variable (P : Pattern r a b)

theorem left_ne_right (e f : Fin b) : P.left e ≠ P.right f := by
  intro h
  simpa only [P.left_side, P.right_side, Bool.false_eq_true] using congrArg P.side h

/-- The ordinary undirected base graph, on *all* labels of the pattern. -/
def graph : SimpleGraph (Label r a) := graphOfRows P.left P.right

theorem graph_adj {v w : Label r a} :
    P.graph.Adj v w ↔ ∃ e, (v = P.left e ∧ w = P.right e) ∨ (v = P.right e ∧ w = P.left e) :=
  graphOfRows_adj _ _ fun e => P.left_ne_right e e

theorem graph_edge (e : Fin b) : P.graph.Adj (P.left e) (P.right e) :=
  P.graph_adj.mpr ⟨e, Or.inl ⟨rfl, rfl⟩⟩

@[simp] theorem graph_edgeSet_ncard : P.graph.edgeSet.ncard = b := by
  simpa only [graph, Nat.card_fin] using graphOfRows_ncard _ _ P.left_ne_right P.simple

/-- The clean power: roots have no petal index, and an edge is inserted only between the
lifted endpoints of a single pattern edge in a single petal. -/
def powerGraph (t : ℕ) : SimpleGraph (PowerLabel r a t) :=
  graphOfRows (fun p : Fin t × Fin b => liftLabel p.1 (P.left p.2))
    (fun p => liftLabel p.1 (P.right p.2))

private theorem lift_left_ne_right (i j : Fin t) (e f : Fin b) :
    liftLabel i (P.left e) ≠ liftLabel j (P.right f) := by
  intro h
  exact P.left_ne_right e f (by simpa only [projectLabel_liftLabel] using congrArg projectLabel h)

/-- A row-by-row test for adjacency, in either order. -/
theorem powerGraph_adj {x y : PowerLabel r a t} : (P.powerGraph t).Adj x y ↔
    ∃ (i : Fin t) (e : Fin b),
      (x = liftLabel i (P.left e) ∧ y = liftLabel i (P.right e)) ∨
      (x = liftLabel i (P.right e) ∧ y = liftLabel i (P.left e)) := by
  simpa only [powerGraph, Prod.exists] using
    (graphOfRows_adj _ _ (fun p : Fin t × Fin b => P.lift_left_ne_right p.1 p.1 p.2 p.2)
      (x := x) (y := y))

theorem powerGraph_edge (i : Fin t) (e : Fin b) :
    (P.powerGraph t).Adj (liftLabel i (P.left e)) (liftLabel i (P.right e)) :=
  P.powerGraph_adj.mpr ⟨i, e, Or.inl ⟨rfl, rfl⟩⟩

/-- No row collisions, including between petals (the pattern has independent roots). -/
@[simp] theorem powerGraph_edgeSet_ncard (t : ℕ) : (P.powerGraph t).edgeSet.ncard = t * b := by
  simpa only [powerGraph, Nat.card_prod, Nat.card_fin] using
    graphOfRows_ncard _ _ (fun (p q : Fin t × Fin b) => P.lift_left_ne_right p.1 q.1 p.2 q.2)
      P.distinct_rows

/-- Flipping all the side tags and edge orientations leaves the undirected power unchanged. -/
@[simp] theorem powerGraph_orient (rev : Bool) (t : ℕ) :
    (P.orient rev).powerGraph t = P.powerGraph t := by
  cases rev with
  | false => rfl
  | true =>
    apply congrArg fromEdgeSet
    apply congrArg Set.range
    funext p
    exact Sym2.eq_swap

/-- The power inherits its side from the base label, not the petal index. -/
def powerSide (x : PowerLabel r a t) : Bool := P.side (projectLabel x)

@[simp] theorem powerSide_liftLabel (i : Fin t) (v : Label r a) :
    P.powerSide (liftLabel i v) = P.side v := by simp [powerSide]

/-- Forgetting which petal contains an edge gives an edge of the base graph. -/
def projectHom (t : ℕ) : P.powerGraph t →g P.graph where
  toFun := projectLabel
  map_rel' := by
    intro x y h
    rcases P.powerGraph_adj.mp h with ⟨i, e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · simpa only [projectLabel_liftLabel] using P.graph_edge e
    · simpa only [projectLabel_liftLabel] using (P.graph_edge e).symm

/-- Each individual petal is an induced copy of the base graph. -/
def petalEmbedding (i : Fin t) : P.graph ↪g P.powerGraph t where
  toFun := liftLabel i
  inj' := Function.LeftInverse.injective (projectLabel_liftLabel i)
  map_rel_iff' := by
    intro v w
    constructor
    · intro h
      have h' := (P.projectHom t).map_adj h
      change P.graph.Adj (projectLabel (liftLabel i v)) (projectLabel (liftLabel i w)) at h'
      simpa only [projectLabel_liftLabel] using h'
    · intro h
      rcases P.graph_adj.mp h with ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact P.powerGraph_edge i e
      · exact (P.powerGraph_edge i e).symm

@[simp] theorem petalEmbedding_apply (i : Fin t) (v : Label r a) :
    P.petalEmbedding i v = liftLabel i v := rfl

@[simp] theorem powerGraph_adj_liftLabel_iff (i : Fin t) {v w : Label r a} :
    (P.powerGraph t).Adj (liftLabel i v) (liftLabel i w) ↔ P.graph.Adj v w :=
  (P.petalEmbedding i).map_adj_iff

/-- Canonical bicoloring of the base. -/
def bicoloring : P.graph.Coloring Bool := Coloring.mk P.side <| by
  intro v w h
  rcases P.graph_adj.mp h with ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp [P.left_side, P.right_side]

theorem graph_isBipartite : P.graph.IsBipartite := by simpa using P.bicoloring.colorable

/-- Canonical bicoloring of the entire power, including any isolated labels. -/
def powerBicoloring (t : ℕ) : (P.powerGraph t).Coloring Bool := P.bicoloring.comp (P.projectHom t)

@[simp] theorem powerBicoloring_apply (x : PowerLabel r a t) :
    P.powerBicoloring t x = P.powerSide x := rfl

theorem powerGraph_isBipartiteWith (t : ℕ) :
    (P.powerGraph t).IsBipartiteWith {x | P.powerSide x = false} {x | P.powerSide x = true} where
  disjoint := Set.disjoint_left.mpr fun _ hf ht => Bool.noConfusion (hf.symm.trans ht)
  mem_of_adj := by
    intro x y h
    rcases P.powerGraph_adj.mp h with ⟨i, e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
      simp [P.left_side, P.right_side]

theorem powerGraph_isBipartite (t : ℕ) : (P.powerGraph t).IsBipartite :=
  (P.powerGraph_isBipartiteWith t).isBipartite

/-! ## Connectivity through a shared root -/

/-- All vertices of a petal are reachable from *any* common root. -/
theorem petal_reachable_from_root (hc : P.graph.Connected) (u : Fin r) (i : Fin t) (v : Label r a) :
    (P.powerGraph t).Reachable (.inl u) (liftLabel i v) :=
  (hc (.inl u) v).map (P.petalEmbedding i).toHom

/-- With at least one root and one petal, connectedness of the pattern suffices. -/
theorem powerGraph_connected (hc : P.graph.Connected) (hr : 0 < r) (ht : 0 < t) :
    (P.powerGraph t).Connected := by
  let u : Fin r := ⟨0, hr⟩
  apply (P.powerGraph t).connected_iff_exists_forall_reachable.mpr
  refine ⟨.inl u, fun x => ?_⟩
  obtain ⟨i, v, rfl⟩ := exists_liftLabel ht x
  exact P.petal_reachable_from_root hc u i v

/-- Absence of isolates is inherited even without connectedness. -/
theorem powerGraph_not_isIsolated (h : ∀ v, ¬ P.graph.IsIsolated v) (ht : 0 < t)
    (x : PowerLabel r a t) : ¬ (P.powerGraph t).IsIsolated x := by
  obtain ⟨i, v, rfl⟩ := exists_liftLabel ht x
  obtain ⟨w, hw⟩ := exists_adj_iff_not_isIsolated.mpr (h v)
  exact ((P.petalEmbedding i).toHom.map_adj hw).not_isIsolated_left

end Pattern

/-! ## A connected copy aligns with a single orientation -/

/-- A homomorphism from a connected bicolored graph to a bicolored graph preserves both
classes or interchanges both, even when the target is disconnected. No injectivity needed. -/
theorem exists_global_flip_of_hom {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hc : G.Connected) (s : G.Coloring Bool) (c : H.Coloring Bool) (f : G →g H) :
    ∃ rev : Bool, ∀ x, c (f x) = (s x ^^ rev) := by
  obtain ⟨x₀⟩ := hc.nonempty
  let d (x : V) := s x ^^ c (f x)
  have step {x y : V} (h : G.Adj x y) : d x = d y := by
    change (s x ^^ c (f x)) = (s y ^^ c (f y))
    rw [Bool.eq_not_of_ne (s.valid h), Bool.eq_not_of_ne (c.valid (f.map_adj h)), Bool.not_xor_not]
  have along {x y : V} (p : G.Walk x y) : d x = d y := by
    induction p with
    | nil => rfl
    | cons h _ ih => exact (step h).trans ih
  refine ⟨d x₀, fun x => ?_⟩
  rw [along (hc x₀ x).some]
  dsimp only [d]
  rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

variable {K : Type} [CommSemiring K]

/-- The sides of the polynomial function graph are exactly the tags in `hostCoords`. -/
noncomputable def hostBicoloring (c : Coeff r a b K) : (hostGraph c).Coloring Bool :=
  Coloring.mk (fun x => (hostCoords x).1) <| by
    rintro (x | x) (y | y) h <;>
      simp [hostCoords, hostGraph, TreePowerChart.functionGraph, TreePowerChart.graphEdge] at h ⊢

/-- All petal lifts of a connected power have the *same* choice of orientation in the host. -/
theorem exists_orientation_of_hom (P : Pattern r a b) (c : Coeff r a b K)
    (hc : (P.powerGraph t).Connected) (f : P.powerGraph t →g hostGraph c) :
    ∃ rev : Bool, ∀ i v, (hostCoords (f (liftLabel i v))).1 = (P.orient rev).side v := by
  obtain ⟨rev, h⟩ := exists_global_flip_of_hom hc (P.powerBicoloring t) (hostBicoloring c) f
  refine ⟨rev, fun i v => ?_⟩
  have hv := h (liftLabel i v)
  change (hostCoords (f (liftLabel i v))).1 = (P.powerSide (liftLabel i v) ^^ rev) at hv
  rw [P.powerSide_liftLabel] at hv
  cases rev <;> simpa only [Pattern.orient, Pattern.flip, Bool.xor_false, Bool.xor_true] using hv

/-- Every ordinary (not necessarily induced) copy gives an algebraic packing in one orientation. -/
theorem hasPower_of_copy (P : Pattern r a b) (c : Coeff r a b K) (hc : (P.powerGraph t).Connected)
    (f : (P.powerGraph t).Copy (hostGraph c)) : ∃ rev : Bool, HasPower (P.orient rev) c t := by
  obtain ⟨rev, hs⟩ := exists_orientation_of_hom P c hc f.toHom
  refine ⟨rev, hasPower_of_aligned_injection _ c f.toEmbedding hs ?_⟩
  intro i e
  apply f.toHom.map_adj
  simpa only [P.powerGraph_orient] using (P.orient rev).powerGraph_edge i e

theorem powerGraph_free_hostGraph (P : Pattern r a b) (c : Coeff r a b K)
    (hc : (P.powerGraph t).Connected) (avoid : ∀ rev, ¬ HasPower (P.orient rev) c t) :
    (P.powerGraph t).Free (hostGraph c) := by
  rintro ⟨f⟩
  obtain ⟨rev, hp⟩ := hasPower_of_copy P c hc f
  exact avoid rev hp

end PowerAlgebra

/-! ## Padding by isolated vertices, for arbitrary forbidden graphs without isolates -/

namespace SimpleGraph

variable {U V W : Type*} {H : SimpleGraph U} {G : SimpleGraph V} {n : ℕ}

/-- Mapping the host along an injection only adds isolates. Every vertex of a copy of
`H` must be in the image, since it is incident to an edge. This does not assume `H`
connected, nor does it require a retraction from the whole target vertex type. -/
theorem Free.map_of_no_isolates (hfree : H.Free G) (hH : ∀ x, ¬ H.IsIsolated x) (e : V ↪ W) :
    H.Free (G.map e) := by
  rintro ⟨f⟩
  have inImage (x : U) : ∃ v, e v = f x := by
    obtain ⟨y, hy⟩ := exists_adj_iff_not_isIsolated.mpr (hH x)
    obtain ⟨v, _, _, hv, _⟩ := (map_adj e G _ _).mp (f.toHom.map_adj hy)
    exact ⟨v, hv⟩
  choose g hg using inImage
  apply hfree
  refine ⟨⟨⟨g, ?_⟩, ?_⟩⟩
  · intro x y h
    apply (map_adj_apply (f := e)).mp
    rw [hg, hg]
    exact f.toHom.map_adj h
  · intro x y h
    exact f.injective ((hg x).symm.trans ((congrArg e h).trans (hg y)))

/-- An `H`-free host on at most `n` vertices can be padded to exactly `n` with the
same number of edges, provided the *forbidden* graph has no isolates. -/
theorem exists_free_padding [Finite V] (hfree : H.Free G) (hH : ∀ x, ¬ H.IsIsolated x)
    (hn : Nat.card V ≤ n) :
    ∃ G' : SimpleGraph (Fin n), H.Free G' ∧ G'.edgeSet.ncard = G.edgeSet.ncard := by
  classical
  let := Fintype.ofFinite V
  have hc : Fintype.card V ≤ Fintype.card (Fin n) := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using hn
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  exact ⟨G.map e, hfree.map_of_no_isolates hH e, by rw [edgeSet_map, Set.ncard_map]⟩

/-- Generic padding bound in the `Nat.card` / `edgeSet.ncard` interface. -/
theorem edgeSet_ncard_le_extremalNumber_of_card_le [Finite V] (hfree : H.Free G)
    (hH : ∀ x, ¬ H.IsIsolated x) (hn : Nat.card V ≤ n) :
    G.edgeSet.ncard ≤ extremalNumber n H := by
  classical
  obtain ⟨G', hf, he⟩ := exists_free_padding hfree hH hn
  have h := card_edgeFinset_le_extremalNumber hf
  rwa [Fintype.card_fin, edgeFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, he] at h

end SimpleGraph

namespace PowerAlgebra.Pattern

variable {r a b : ℕ} (P : Pattern r a b)

/-- In a connected rooted pattern `r + a ≤ b + 1`, so the arithmetic hypothesis `a ≤ b`
of the near-order theorem is automatic. -/
theorem interior_le_edges_of_connected (hc : P.graph.Connected) (hr : 0 < r) : a ≤ b := by
  have h := hc.card_vert_le_card_edgeSet_add_one
  simp only [Label, Nat.card_sum, Nat.card_fin, Nat.card_coe_set_eq, P.graph_edgeSet_ncard] at h
  omega

/-- For a connected pattern with a root, the nondegeneracy hypotheses `0 < a` and
absence of isolated vertices are equivalent. Here the reverse implication uses root independence. -/
theorem interior_pos_iff_no_isolates (hc : P.graph.Connected) (hr : 0 < r) :
    0 < a ↔ ∀ v, ¬ P.graph.IsIsolated v := by
  constructor
  · intro ha
    have : Nontrivial (Label r a) := ⟨⟨.inl ⟨0, hr⟩, .inr ⟨0, ha⟩, Sum.inl_ne_inr⟩⟩
    exact hc.preconnected.not_isIsolated
  · intro h
    obtain ⟨w, hw⟩ := exists_adj_iff_not_isIsolated.mpr (h (.inl ⟨0, hr⟩))
    obtain ⟨e, _⟩ := P.graph_adj.mp hw
    rcases P.root_independent e with ⟨v, _⟩ | ⟨v, _⟩ <;> exact v.pos

/-- The near-order theorem with alignment and padding discharged. In this modular form
one can verify connectivity and absence of isolates directly for a particular power. -/
theorem powerGraph_extremalNumber_lower_of_connected (ha : 0 < a) (hab : a ≤ b) :
    ∃ t₀ N : ℕ, ∀ t ≥ t₀, (P.powerGraph t).Connected → (∀ x, ¬ (P.powerGraph t).IsIsolated x) →
      ∀ n ≥ N, ((n : ℝ) / 2 ^ (b + 1)) ^ ((2 : ℝ) - a / b) ≤ (extremalNumber n (P.powerGraph t) : ℝ) := by
  obtain ⟨t₀, N, h⟩ := clean_power_near_order P ha hab
  refine ⟨t₀, N, ?_⟩
  intro t ht hc hno n hn
  obtain ⟨m, c, hcard, hedges, avoid⟩ := h n hn
  have hf := powerGraph_free_hostGraph P c hc (avoid t ht)
  exact hedges.trans (Nat.cast_le.mpr (edgeSet_ncard_le_extremalNumber_of_card_le hf hno hcard))

/-- Uniform quantitative lower bound for the ordinary extremal number. No hypothesis about
connectedness of powers, alignment, or finite fields remains; `N` is independent of `t`. -/
theorem powerGraph_extremalNumber_lower (hc : P.graph.Connected) (hr : 0 < r)
    (hno : ∀ v, ¬ P.graph.IsIsolated v) :
    ∃ t₀ N : ℕ, ∀ t ≥ t₀, ∀ n ≥ N,
      ((n : ℝ) / 2 ^ (b + 1)) ^ ((2 : ℝ) - a / b) ≤ (extremalNumber n (P.powerGraph t) : ℝ) := by
  obtain ⟨T, N, h⟩ := P.powerGraph_extremalNumber_lower_of_connected
    ((P.interior_pos_iff_no_isolates hc hr).mpr hno) (P.interior_le_edges_of_connected hc hr)
  refine ⟨T + 1, N, fun t ht => ?_⟩
  have ht' : 0 < t := by omega
  exact h t (by omega) (P.powerGraph_connected hc hr ht') (P.powerGraph_not_isIsolated hno ht')

/-- **Lower half of `IsTheta` for every sufficiently large fixed clean power.**
The comparison is with ordinary `extremalNumber`, not a partite extremal function. -/
theorem rpow_isBigO_extremalNumber_powerGraph (hc : P.graph.Connected) (hr : 0 < r)
    (hno : ∀ v, ¬ P.graph.IsIsolated v) :
    ∃ t₀ : ℕ, ∀ t ≥ t₀,
      (fun n : ℕ => (n : ℝ) ^ ((2 : ℝ) - a / b)) =O[atTop]
        fun n : ℕ => (extremalNumber n (P.powerGraph t) : ℝ) := by
  obtain ⟨T, N, h⟩ := P.powerGraph_extremalNumber_lower hc hr hno
  refine ⟨T, fun t ht => Asymptotics.IsBigO.of_bound (((2 : ℝ) ^ (b + 1)) ^ ((2 : ℝ) - a / b)) ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  simp only [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _), Real.norm_natCast]
  have hl := h t ht n hn
  rw [Real.div_rpow (Nat.cast_nonneg n) (by positivity)] at hl
  exact (div_le_iff₀' (Real.rpow_pos_of_pos (by positivity) _)).mp hl

end PowerAlgebra.Pattern
