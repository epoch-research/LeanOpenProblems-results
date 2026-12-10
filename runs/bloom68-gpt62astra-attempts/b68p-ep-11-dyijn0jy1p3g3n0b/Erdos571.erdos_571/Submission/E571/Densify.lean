import Submission.E571.Lower
import Submission.E571.Regular
import Submission.E571.Star

/-!
# The shared-root density increment

A clean power identifies corresponding roots and nothing else. Given a proper two-coloring,
add a single shared root for each **occupied private color**, joined just to the privates of
that color. This adds exactly one edge per private and does not introduce isolated roots.

* `Densify.exists_dense_rectangle` counts three-edge walks without backtracks.
* `Densify.lift_rectangle` aligns an ordinary power copy with the two anchors. It uses
  connectedness only for positive powers; no edge between the anchors is assumed.
* `Densify.dense_move_regular_at_density` is the finite `[d,K*d]` theorem. The ordinary
  upper uses the independent `Regular.isBigO_of_regular` reduction.
* `RealizedByCleanPowers.add_one` sends density `ρ` to `ρ+1` (excess `β` to `1/(2-β)`).
* `erdos_571_of_low_clean_powers` reduces the singleton theorem to `LowCleanPowers`.

This is the two-sided dense move of §1 of `notes/high-range-new.md`; no low-range
realizability conjecture is assumed as an axiom.
-/

set_option autoImplicit false

namespace Erdos571
open SimpleGraph Function Finset Filter Asymptotics Trees
open scoped Classical

namespace Trees.RootedGraph

variable {R P : Type*} (T : RootedGraph R P) (c : T.graph.Coloring Bool)

/-- Labels for the new shared roots. No root is needed for an empty private color class. -/
abbrev Hubs := Set.range (fun p : P => c (.inr p))

/-- The unique new root joined to private `p`. -/
def hubOf (p : P) : T.Hubs c := ⟨c (.inr p), p, rfl⟩

private def denseAdj : (R ⊕ T.Hubs c) ⊕ P → (R ⊕ T.Hubs c) ⊕ P → Prop
  | .inl (.inl r), .inl (.inl s) => T.graph.Adj (.inl r) (.inl s)
  | .inl (.inl r), .inr q => T.graph.Adj (.inl r) (.inr q)
  | .inr p, .inl (.inl s) => T.graph.Adj (.inr p) (.inl s)
  | .inr p, .inr q => T.graph.Adj (.inr p) (.inr q)
  | .inl (.inr h), .inr p | .inr p, .inl (.inr h) => T.hubOf c p = h
  | _, _ => False

/-- The dense move. The private label type is unchanged; the new root type is `R ⊕ T.Hubs c`. -/
def densify : RootedGraph (R ⊕ T.Hubs c) P where
  graph := {
    Adj := T.denseAdj c
    symm := ⟨by rintro ((r | h) | p) ((s | j) | q) ha <;> first | exact ha | exact ha.symm⟩
    loopless := ⟨by rintro ((r | h) | p) ha <;> first | exact ha | exact T.graph.irrefl ha⟩ }
  roots_independent := by rintro (r | h) (s | j) ha <;> first | exact ha | exact T.roots_independent _ _ ha

/-- The old petal is an induced subgraph of the new one. -/
def densifyOld : T.graph ↪g (T.densify c).graph where
  toEmbedding := (Embedding.inl : R ↪ R ⊕ T.Hubs c).sumMap (Embedding.refl P)
  map_rel_iff' := by rintro (r | p) (s | q) <;> rfl

@[simp] theorem densify_adj_hub_private (h : T.Hubs c) (p : P) :
    (T.densify c).graph.Adj (.inl (.inr h)) (.inr p) ↔ T.hubOf c p = h := Iff.rfl

/-- The two-coloring extends over every new star by coloring its hub oppositely. -/
def densifyColoring : (T.densify c).graph.Coloring Bool :=
  Coloring.mk (fun | .inl (.inl r) => c (.inl r) | .inl (.inr h) => !h.val | .inr p => c (.inr p)) (by
    rintro ((r | h) | p) ((s | j) | q) ha
    all_goals first | exact c.valid ha | exact False.elim ha | skip
    · change T.hubOf c q = h at ha
      subst h
      change (!c (.inr q)) ≠ c (.inr q)
      cases c (.inr q) <;> decide
    · change T.hubOf c p = j at ha
      subst j
      change c (.inr p) ≠ (!c (.inr p))
      cases c (.inr p) <;> decide)

theorem densify_isBipartite : (T.densify c).graph.IsBipartite :=
  ⟨(T.densify c).graph.recolorOfEquiv finTwoEquiv.symm (T.densifyColoring c)⟩

theorem densify_connected (hc : T.graph.Connected) : (T.densify c).graph.Connected := by
  obtain ⟨v, hv⟩ := (connected_iff_exists_forall_reachable _).mp hc
  let e := T.densifyOld c
  apply (connected_iff_exists_forall_reachable _).mpr
  refine ⟨e v, ?_⟩
  rintro ((r | h) | p)
  · exact (hv (.inl r)).map e.toHom
  · obtain ⟨p, hp⟩ := h.property
    exact ((hv (.inr p)).map e.toHom).trans
      (show (T.densify c).graph.Adj (e (.inr p)) (.inl (.inr h)) from Subtype.ext hp).reachable
  · exact (hv (.inr p)).map e.toHom

private def spoke (p : P) : (T.densify c).graph.edgeSet :=
  ⟨s(.inl (.inr (T.hubOf c p)), .inr p), rfl⟩

private theorem old_ne_spoke (e : T.graph.edgeSet) (p : P) :
    (T.densifyOld c).mapEdgeSet e ≠ T.spoke c p := by
  intro he
  have hm : Sum.inl (.inr (T.hubOf c p)) ∈ ((T.densifyOld c).mapEdgeSet e).val := by
    rw [he]; exact Sym2.mem_iff.mpr (.inl rfl)
  obtain ⟨v, _, hv⟩ := Sym2.mem_map.mp hm
  cases v <;> cases hv

/-- An enumeration of the actual unordered edges: old edges plus one edge per private. -/
noncomputable def densifyEdges : T.graph.edgeSet ⊕ P ≃ (T.densify c).graph.edgeSet := by
  let f := Sum.elim (T.densifyOld c).mapEdgeSet (T.spoke c)
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro (e | p) (e' | q) he
    · exact congrArg Sum.inl ((T.densifyOld c).mapEdgeSet.injective he)
    · exact (T.old_ne_spoke c e q he).elim
    · exact (T.old_ne_spoke c e' p he.symm).elim
    · have h : (T.spoke c p).val = (T.spoke c q).val := congrArg Subtype.val he
      rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩
      · exact congrArg Sum.inr (Sum.inr.inj h)
      · cases h
  · rintro ⟨⟨((r | h) | p), ((s | j) | q)⟩, ha⟩
    · exact ⟨.inl ⟨s(.inl r, .inl s), ha⟩, rfl⟩
    · exact False.elim ha
    · exact ⟨.inl ⟨s(.inl r, .inr q), ha⟩, rfl⟩
    · exact False.elim ha
    · exact False.elim ha
    · change T.hubOf c q = h at ha
      subst h; exact ⟨.inr q, rfl⟩
    · exact ⟨.inl ⟨s(.inr p, .inl s), ha⟩, rfl⟩
    · change T.hubOf c p = j at ha
      subst j; exact ⟨.inr p, Subtype.ext Sym2.eq_swap⟩
    · exact ⟨.inl ⟨s(.inr p, .inr q), ha⟩, rfl⟩

@[simp] theorem densify_card_edges [Finite R] [Finite P] :
    Nat.card (T.densify c).graph.edgeSet = Nat.card T.graph.edgeSet + Nat.card P := by
  rw [Nat.card_congr (T.densifyEdges c).symm, Nat.card_sum]

/-- Exactly one or two roots are added when the private type is nonempty. -/
theorem hubs_card_bounds [Nonempty P] : 1 ≤ Nat.card (T.Hubs c) ∧ Nat.card (T.Hubs c) ≤ 2 := by
  obtain ⟨p⟩ := ‹Nonempty P›
  let : Nonempty (T.Hubs c) := ⟨T.hubOf c p⟩
  refine ⟨Nat.card_pos, ?_⟩
  simpa only [Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] using
    Nat.card_le_card_of_injective (Subtype.val : T.Hubs c → Bool) Subtype.val_injective

/-- The root and edge counts together. The private type of `T.densify c` is still `P`. -/
theorem densify_counts [Finite R] [Finite P] :
    Nat.card (R ⊕ T.Hubs c) = Nat.card R + Nat.card (T.Hubs c) ∧
    Nat.card (T.densify c).graph.edgeSet = Nat.card T.graph.edgeSet + Nat.card P :=
  ⟨Nat.card_sum, T.densify_card_edges c⟩

/-- Reindex just the roots. This keeps the increment compatible with interfaces on `Fin`. -/
def reindexRoots {S : Type*} (e : S ≃ R) : RootedGraph S P where
  graph := T.graph.comap (Sum.map e id)
  roots_independent x y := T.roots_independent (e x) (e y)

def reindexRootsIso {S : Type*} (e : S ≃ R) : (T.reindexRoots e).graph ≃g T.graph where
  toEquiv := e.sumCongr (Equiv.refl _)
  map_rel_iff' := Iff.rfl

/-- Reindexing roots commutes with taking a clean power, including the empty power. -/
def reindexRootsPowerIso {S : Type*} (e : S ≃ R) (t : ℕ) :
    (T.reindexRoots e).power t ≃g T.power t where
  toEquiv := e.sumCongr (Equiv.refl _)
  map_rel_iff' := by
    rintro (r | ⟨k, p⟩) (s | ⟨l, q⟩)
    · exact iff_of_false (T.power_not_adj_roots _ _) ((T.reindexRoots e).power_not_adj_roots _ _)
    · exact (T.power_adj_root_private l (e r) q).trans ((T.reindexRoots e).power_adj_root_private l r q).symm
    · exact (T.power t).adj_comm .. |>.trans <| (T.power_adj_root_private k (e s) p).trans <|
        ((T.reindexRoots e).power_adj_root_private k s p).symm.trans (adj_comm ..)
    · exact (T.power_adj_privates k l p q).trans ((T.reindexRoots e).power_adj_privates k l p q).symm

/-- In a positive power, paths inside each petal reach the same labelled root. -/
theorem power_connected [Nonempty R] (hc : T.graph.Connected) {t : ℕ} (ht : 0 < t) :
    (T.power t).Connected := by
  obtain ⟨r₀⟩ := ‹Nonempty R›
  apply (connected_iff_exists_forall_reachable _).mpr
  refine ⟨.inl r₀, ?_⟩
  rintro (r | ⟨k, p⟩)
  · exact (hc (.inl r₀) (.inl r)).map (T.petalEmbedding ⟨0, ht⟩).toHom
  · exact (hc (.inl r₀) (.inr p)).map (T.petalEmbedding k).toHom

/-- Extend a clean power copy when fresh shared hub images with the specified incidences
have been found. The anchors need not be adjacent to each other or to any old root. -/
def copyWithHubs {V : Type*} {G : SimpleGraph V} {t : ℕ} (f : (T.power t).Copy G)
    (h : T.Hubs c ↪ V) (fresh : ∀ i x, h i ≠ f x)
    (spokes : ∀ k p, G.Adj (h (T.hubOf c p)) (f (.inr (k, p)))) :
    ((T.densify c).power t).Copy G := by
  let place : PowerVertex (R ⊕ T.Hubs c) P t → V :=
    Sum.elim (Sum.elim (fun r => f (.inl r)) h) (fun u => f (.inr u))
  refine ⟨⟨place, ?_⟩, ?_⟩
  · intro x y hxy
    obtain ⟨k, a, b, ha, rfl, rfl⟩ := (T.densify c).power_adj.mp hxy
    have old (x y : R ⊕ P) (he : T.graph.Adj x y) :
        G.Adj (f (petalVertex k x)) (f (petalVertex k y)) :=
      f.toHom.map_adj ((T.petalEmbedding k).toHom.map_adj he)
    rcases a with (r | i) | p <;> rcases b with (s | j) | q
    · exact old (.inl r) (.inl s) ha
    · exact False.elim ha
    · exact old (.inl r) (.inr q) ha
    · exact False.elim ha
    · exact False.elim ha
    · change T.hubOf c q = i at ha
      subst i; exact spokes k q
    · exact old (.inr p) (.inl s) ha
    · change T.hubOf c p = j at ha
      subst j; exact (spokes k p).symm
    · exact old (.inr p) (.inr q) ha
  · apply Injective.sumElim
    · exact (f.injective.comp Sum.inl_injective).sumElim h.injective
        (fun r i => (fresh i (.inl r)).symm)
    · exact f.injective.comp Sum.inr_injective
    · rintro (r | i) u
      · exact fun he => Sum.inl_ne_inr (f.injective he)
      · exact fresh i (.inr u)

end Trees.RootedGraph

namespace Densify
open Trees.RootedGraph

/-- On a connected graph two proper boolean colorings differ by a *single* permutation. -/
theorem bicolor_alignment {V : Type*} {G : SimpleGraph V} (hg : G.Connected)
    (a b : G.Coloring Bool) : ∃ σ : Equiv.Perm Bool, ∀ w, b w = σ (a w) := by
  obtain ⟨v⟩ := hg.nonempty
  obtain ⟨σ, hv⟩ : ∃ σ : Equiv.Perm Bool, b v = σ (a v) := by
    rcases Bool.eq_or_eq_not (b v) (a v) with h | h
    · exact ⟨Equiv.refl _, h⟩
    · exact ⟨Equiv.boolNot, h⟩
  refine ⟨σ, fun w => ?_⟩
  have hw := (reachable_iff_reflTransGen v w).mp (hg v w)
  induction hw with
  | refl => exact hv
  | tail _ h ih =>
    rw [Bool.eq_not_of_ne (b.valid h.symm), ih]
    exact (Bool.eq_not_of_ne (σ.injective.ne (a.valid h.symm))).symm

/-- A copy in an anchor-deleted neighborhood rectangle lifts in either orientation. `S` may
be any subset of that rectangle. The power at `t = 0` needs no color alignment. -/
theorem lift_rectangle {R P V : Type*} [Nonempty R] (T : RootedGraph R P)
    (c : T.graph.Coloring Bool) (hc : T.graph.Connected) {t : ℕ}
    {G : SimpleGraph V} (b : G.Coloring Bool) {u v : V} (huv : b u ≠ b v) {S : Set V}
    (hs : ∀ x ∈ S, x ≠ u ∧ x ≠ v ∧ (G.Adj u x ∨ G.Adj v x))
    (hcopy : (T.power t).IsContained (G.induce S)) : ((T.densify c).power t).IsContained G := by
  classical
  obtain ⟨i⟩ := hcopy
  let f := (Copy.induce G S).comp i
  let g (j : Bool) := if j = b u then v else u
  have hg (j : Bool) : b (g j) = !j := by
    by_cases hj : j = b u
    · simpa [g, hj] using Bool.eq_not_of_ne huv.symm
    · simpa only [g, if_neg hj] using Bool.eq_not_of_ne (Ne.symm hj)
  have hgi : Injective g := fun x y h => Bool.not_injective ((hg x).symm.trans ((congrArg b h).trans (hg y)))
  have hmem (x) : f x ∈ S := (i x).property
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm Bool, ∀ (k : Fin t) (p : P),
      b (f (.inr (k, p))) = σ (c (.inr p)) := by
    cases t with
    | zero => exact ⟨Equiv.refl _, fun k => k.elim0⟩
    | succ t =>
      obtain ⟨σ, hσ⟩ := bicolor_alignment (T.power_connected hc (Nat.succ_pos t))
        (c.comp (T.foldHom _)) (b.comp f.toHom)
      exact ⟨σ, fun k p => hσ (.inr (k, p))⟩
  let anchor : T.Hubs c ↪ V := ⟨fun z => g (σ z.val), hgi.comp (σ.injective.comp Subtype.val_injective)⟩
  refine ⟨T.copyWithHubs c f anchor ?_ ?_⟩
  · intro z x
    obtain ⟨hu, hv, _⟩ := hs _ (hmem x)
    change (if σ z.val = b u then v else u) ≠ f x
    split
    · exact hv.symm
    · exact hu.symm
  · intro k p
    change G.Adj (g (σ (c (.inr p)))) (f (.inr (k, p)))
    rw [← hσ k p]
    rcases (hs _ (hmem (.inr (k, p)))).2.2 with hu | hv
    · simpa only [g, if_neg (b.valid hu.symm)] using hu
    · have he := (Bool.eq_not_of_ne (b.valid hv.symm)).trans (Bool.eq_not_of_ne huv).symm
      simpa only [g, if_pos he] using hv

section Rectangle
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The union of the two opposite neighborhoods, with both anchors kept out. -/
def rectangle (u v : V) : Finset V :=
  (G.neighborFinset u).erase v ∪ (G.neighborFinset v).erase u

theorem rectangle_spec {u v x : V} (hx : x ∈ rectangle G u v) :
    x ≠ u ∧ x ≠ v ∧ (G.Adj u x ∨ G.Adj v x) := by
  rcases mem_union.mp hx with h | h
  · obtain ⟨hne, hm⟩ := mem_erase.mp h
    have ha := (G.mem_neighborFinset _ _).mp hm
    exact ⟨ha.ne.symm, hne, .inl ha⟩
  · obtain ⟨hne, hm⟩ := mem_erase.mp h
    have ha := (G.mem_neighborFinset _ _).mp hm
    exact ⟨hne, ha.ne.symm, .inr ha⟩

theorem card_rectangle_le (u v : V) : (rectangle G u v).card ≤ G.degree u + G.degree v := by
  apply (card_union_le _ _).trans
  simpa only [card_neighborFinset_eq_degree] using
    Nat.add_le_add (card_erase_le (s := G.neighborFinset u) (a := v))
      (card_erase_le (s := G.neighborFinset v) (a := u))

/-- For a directed middle edge, choices of the two endpoints of a non-backtracking
three-edge walk. Bipartiteness will also ensure the endpoints have opposite colors. -/
private def choices (e : G.Dart) : Finset (V × V) :=
  ((G.neighborFinset e.fst).erase e.snd) ×ˢ ((G.neighborFinset e.snd).erase e.fst)

private theorem mem_choices {e : G.Dart} {z : V × V} : z ∈ choices G e ↔
    (z.1 ≠ e.snd ∧ G.Adj e.fst z.1) ∧ (z.2 ≠ e.fst ∧ G.Adj e.snd z.2) := by
  simp only [choices, mem_product, mem_erase, mem_neighborFinset]

private theorem card_choices (e : G.Dart) : (choices G e).card =
    (G.degree e.fst - 1) * (G.degree e.snd - 1) := by
  rw [choices, card_product, card_erase_of_mem ((G.mem_neighborFinset _ _).mpr e.adj),
    card_erase_of_mem ((G.mem_neighborFinset _ _).mpr e.adj.symm)]
  simp only [card_neighborFinset_eq_degree]

end Rectangle

/-- A finite neighborhood-averaging inequality. In a bipartite graph of minimum degree
at least `d ≥ 2`, opposite anchors give a rectangle containing at least
`d (d-1)^2 / (2 n)` edges **after** deleting the anchors. There is no balance-of-parts
hypothesis and the anchors themselves need not form an edge. -/
theorem exists_dense_rectangle {n d : ℕ} (hn : 0 < n) (hd : 2 ≤ d)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (b : G.Coloring Bool)
    (hdeg : ∀ x, d ≤ G.degree x) :
    ∃ u v, b u ≠ b v ∧ (rectangle G u v).Nonempty ∧
      d * (d - 1)^2 ≤ n * (2 * (G.induce (rectangle G u v : Set _)).edgeFinset.card) := by
  classical
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let rel (e : G.Dart) (z : Fin n × Fin n) := z ∈ choices G e
  let fiber (z : Fin n × Fin n) := univ.bipartiteBelow rel z
  obtain ⟨z, _, hz⟩ := univ.exists_max_image (fun z => (fiber z).card) univ_nonempty
  have low (e : G.Dart) : (d - 1)^2 ≤ (univ.bipartiteAbove rel e).card := by
    have h : univ.bipartiteAbove rel e = choices G e := by ext; simp [rel]
    rw [h, card_choices, sq]
    exact Nat.mul_le_mul (Nat.sub_le_sub_right (hdeg _) _) (Nat.sub_le_sub_right (hdeg _) _)
  have count : Fintype.card G.Dart * (d - 1)^2 ≤ (n * n) * (fiber z).card := by
    simpa only [card_univ, Fintype.card_prod, Fintype.card_fin] using
      card_mul_le_card_mul rel (fun e _ => low e) hz
  have hNd : n * d ≤ Fintype.card G.Dart := by
    rw [G.dart_card_eq_sum_degrees]
    simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] using
      sum_le_sum (s := univ) (f := fun _ : Fin n => d) (fun x _ => hdeg x)
  have cap : d * (d - 1)^2 ≤ n * (fiber z).card := by
    apply Nat.le_of_mul_le_mul_left _ hn
    simpa only [Nat.mul_assoc] using (Nat.mul_le_mul_right _ hNd).trans count
  have hpos : 0 < d * (d - 1)^2 := Nat.mul_pos (by omega) (pow_pos (by omega) _)
  have hnon : (fiber z).Nonempty := card_pos.mp <| by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.mul_zero] at cap
    omega
  have spec (e : ↥(fiber z)) := (mem_choices G).mp ((mem_bipartiteBelow rel).mp e.property).2
  have leftIn (e : ↥(fiber z)) : e.val.fst ∈ rectangle G z.1 z.2 :=
    mem_union_left _ <| mem_erase.mpr ⟨(spec e).2.1.symm, (G.mem_neighborFinset _ _).mpr (spec e).1.2.symm⟩
  have rightIn (e : ↥(fiber z)) : e.val.snd ∈ rectangle G z.1 z.2 :=
    mem_union_right _ <| mem_erase.mpr ⟨(spec e).1.1.symm, (G.mem_neighborFinset _ _).mpr (spec e).2.2.symm⟩
  let X := G.induce (rectangle G z.1 z.2 : Set _)
  let f (e : ↥(fiber z)) : X.Dart :=
    ⟨(⟨e.val.fst, leftIn e⟩, ⟨e.val.snd, rightIn e⟩), e.val.adj⟩
  have fi : Injective f := fun x y h => Subtype.ext (Dart.ext _ _
    (congrArg (fun e : X.Dart => (e.fst.val, e.snd.val)) h))
  have hcard := Fintype.card_le_of_injective _ fi
  rw [Fintype.card_coe, X.dart_card_eq_twice_card_edges] at hcard
  obtain ⟨e, he⟩ := hnon
  have hspec := spec ⟨e, he⟩
  refine ⟨z.1, z.2, ?_, ⟨_, leftIn ⟨e, he⟩⟩, cap.trans (Nat.mul_le_mul_left n hcard)⟩
  rw [Bool.eq_not_of_ne (b.valid hspec.1.2.symm), Bool.eq_not_of_ne (b.valid e.adj), Bool.not_not]
  exact b.valid hspec.2.2

/-- Ordinary (unoriented, single forbidden graph) extremal upper bound. -/
abbrev Upper {W : Type*} (H : SimpleGraph W) (s : ℝ) : Prop :=
  (fun n : ℕ => (extremalNumber n H : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ s)

theorem upper_congr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (s : ℝ) :
    Upper G s ↔ Upper H s := by simp only [Upper, extremalNumber_congr_right e]

private theorem uniform_upper {W : Type*} {H : SimpleGraph W} {s : ℝ} (hs : 0 ≤ s)
    (h : Upper H s) : ∃ A ≥ (0 : ℝ), ∀ n : ℕ, 0 < n → (extremalNumber n H : ℝ) ≤ A * (n : ℝ)^s := by
  obtain ⟨c, hc, hc'⟩ := h.exists_pos
  obtain ⟨N, hN⟩ := hc'.bound.exists_forall_of_atTop
  let M := (range N).sup (fun n => extremalNumber n H)
  refine ⟨max c (M : ℝ), hc.le.trans (le_max_left ..), fun n hn => ?_⟩
  have hpow : 0 ≤ (n : ℝ)^s := Real.rpow_nonneg (by positivity) _
  by_cases hNn : N ≤ n
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left ..) hpow)
    simpa only [Real.norm_eq_abs, abs_of_nonneg hpow, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] using hN n hNn
  · have hM : extremalNumber n H ≤ M := le_sup (f := fun m => extremalNumber m H) (show n ∈ range N from mem_range.mpr (by omega))
    exact (show (extremalNumber n H : ℝ) ≤ M by exact_mod_cast hM).trans <|
      (le_max_right ..).trans (le_mul_of_one_le_right (hc.le.trans (le_max_left ..))
        (Real.one_le_rpow (by exact_mod_cast hn : (1 : ℝ) ≤ n) hs))

/-- **Finite almost-regular dense move.** For every fixed `K ≥ 0` and every fixed power `t`,
the *unoriented* old upper at `s` gives a uniform bound on `d / n^(1/(3-s))` in bipartite
hosts with degrees in `[d,K*d]` excluding the new power. In particular at `s = 2 - 1/ρ`
the new excess is `1 - 1/(ρ+1)`. No regularization theorem is needed for this step. -/
theorem dense_move_regular {R P : Type*} [Nonempty R] (T : RootedGraph R P)
    (c : T.graph.Coloring Bool) (hc : T.graph.Connected) (t : ℕ) {s : ℝ}
    (hs : 0 ≤ s) (hs' : s < 2) (old : Upper (T.power t) s) (K : ℝ) (hK : 0 ≤ K) :
    ∃ C ≥ (1 : ℝ), ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ),
      0 < n → G.IsBipartite → ((T.densify c).power t).Free G → Regular.AlmostRegular G K d →
        (d : ℝ) ≤ C * (n : ℝ) ^ (3 - s)⁻¹ := by
  obtain ⟨A, hA, bound⟩ := uniform_upper hs old
  let M := 8 * A * (2 * K)^s
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hw : 0 < 3 - s := by linarith
  refine ⟨max 1 (M ^ (3 - s)⁻¹), le_max_left .., ?_⟩
  intro n G _ d hn hb hf hr
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  by_cases hd : 2 ≤ d
  swap
  · exact (show (d : ℝ) ≤ 1 by exact_mod_cast (by omega : d ≤ 1)).trans <|
      (le_max_left ..).trans (le_mul_of_one_le_right (zero_le_one.trans (le_max_left ..))
        (Real.one_le_rpow hnR (inv_nonneg.mpr hw.le)))
  classical
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdp : 0 < (d : ℝ) := by linarith
  let b := G.recolorOfEquiv finTwoEquiv hb.some
  obtain ⟨u, v, huv, hne, hrect⟩ := exists_dense_rectangle hn hd G b (fun x => by exact_mod_cast (hr x).1)
  let S := rectangle G u v
  let X := G.induce (S : Set _)
  have hfree : (T.power t).Free X := fun h => hf (lift_rectangle T c hc b huv (fun _ hx => rectangle_spec G hx) h)
  have hcap : (S.card : ℝ) ≤ 2 * K * d := calc
    _ ≤ (G.degree u : ℝ) + G.degree v := by exact_mod_cast card_rectangle_le G u v
    _ ≤ _ := by linarith only [(hr u).2, (hr v).2]
  have edge : (X.edgeFinset.card : ℝ) ≤ A * (2 * K * d)^s := calc
    _ ≤ (extremalNumber S.card (T.power t) : ℝ) := by
      exact_mod_cast (show X.edgeFinset.card ≤ extremalNumber S.card (T.power t) by
        rw [← Fintype.card_coe S]; exact card_edgeFinset_le_extremalNumber hfree)
    _ ≤ A * (S.card : ℝ)^s := bound _ hne.card_pos
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hcap hs) hA
  have mass : (d : ℝ) * ((d - 1 : ℕ) : ℝ)^2 ≤ n * (2 * (X.edgeFinset.card : ℝ)) := by
    exact_mod_cast hrect
  rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one] at mass
  have cube : (d : ℝ)^3 ≤ 8 * n * X.edgeFinset.card := calc
    _ = (d : ℝ) * (d : ℝ)^2 := by ring
    _ ≤ (d : ℝ) * (2 * ((d : ℝ) - 1))^2 := by gcongr; linarith
    _ ≤ _ := by linarith only [mass]
  have hp : (d : ℝ) ^ (3 - s) ≤ M * n := by
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hdp s)
    calc
      _ = (d : ℝ)^3 := by rw [← Real.rpow_add hdp, sub_add_cancel]; norm_num
      _ ≤ 8 * n * X.edgeFinset.card := cube
      _ ≤ 8 * n * (A * (2 * K * d)^s) := mul_le_mul_of_nonneg_left edge (by positivity)
      _ = _ := by dsimp [M]; rw [Real.mul_rpow (by positivity : 0 ≤ 2 * K) hdp.le]; ring
  calc
    (d : ℝ) = ((d : ℝ)^(3-s))^(3-s)⁻¹ := (Real.rpow_rpow_inv hdp.le hw.ne').symm
    _ ≤ (M * n)^(3-s)⁻¹ := Real.rpow_le_rpow (by positivity) hp (inv_nonneg.mpr hw.le)
    _ = M^(3-s)⁻¹ * (n : ℝ)^(3-s)⁻¹ := Real.mul_rpow hM (Nat.cast_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- The ordinary dense-move upper. Only the last step leaves the almost-regular bipartite
class, via the separate general-host theorem `Regular.isBigO_of_regular`. -/
theorem dense_move_upper {R P : Type*} [Nonempty R] (T : RootedGraph R P)
    (c : T.graph.Coloring Bool) (hc : T.graph.Connected) (t : ℕ) {s : ℝ}
    (hs : 0 ≤ s) (hs' : s < 2) (old : Upper (T.power t) s) :
    Upper ((T.densify c).power t) (1 + (3 - s)⁻¹) := by
  have hpos : 0 < (3 - s)⁻¹ := inv_pos.mpr (by linarith)
  have hlt : (3 - s)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  obtain ⟨C, hC, h⟩ := dense_move_regular T c hc t hs hs' old (Regular.regularK (3 - s)⁻¹)
    (zero_le_one.trans (Regular.one_le_regularK hpos))
  exact Regular.isBigO_of_regular _ hpos hlt ⟨C, zero_le_one.trans hC, h⟩

/-- The degree exponent produced by the rectangle argument in density coordinates. -/
theorem increment_excess {ρ : ℝ} (hρ : 0 < ρ) :
    (3 - (2 - ρ⁻¹))⁻¹ = 1 - (ρ + 1)⁻¹ := by
  have he : 3 - (2 - ρ⁻¹) = (ρ + 1) / ρ := by field_simp; ring
  rw [he, inv_div]
  field_simp; ring

private theorem exponent_range {ρ : ℝ} (hρ : 1 ≤ ρ) : 0 ≤ 2 - ρ⁻¹ ∧ 2 - ρ⁻¹ < 2 := by
  have hp : 0 < ρ := zero_lt_one.trans_le hρ
  exact ⟨by linarith [(inv_le_one₀ hp).mpr hρ], sub_lt_self _ (inv_pos.mpr hp)⟩

/-- The regular-host bound in density coordinates, also for a real degree threshold `d`.
The constant may depend on `K`, the old pattern, power and exponent, but not on the host. -/
theorem dense_move_regular_at_density {R P : Type*} [Nonempty R] (T : RootedGraph R P)
    (c : T.graph.Coloring Bool) (hc : T.graph.Connected) (t : ℕ) {ρ : ℝ} (hρ : 1 ≤ ρ)
    (old : Upper (T.power t) (2 - ρ⁻¹)) (K : ℝ) (hK : 0 ≤ K) :
    ∃ C ≥ (1 : ℝ), ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℝ),
      0 < n → G.IsBipartite → ((T.densify c).power t).Free G → Regular.AlmostRegular G K d →
        d ≤ C * (n : ℝ) ^ (1 - (ρ + 1)⁻¹) := by
  obtain ⟨hs, hs'⟩ := exponent_range hρ
  obtain ⟨C, hC, h⟩ := dense_move_regular T c hc t hs hs' old K hK
  rw [increment_excess (zero_lt_one.trans_le hρ)] at h
  refine ⟨C, hC, ?_⟩
  intro n G _ d hn hb hf hr
  apply (Nat.le_ceil d).trans (h G ⌈d⌉₊ hn hb hf ?_)
  intro x
  exact ⟨by exact_mod_cast Nat.ceil_le.mpr (hr x).1,
    (hr x).2.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil d) hK)⟩

/-- Edge-count version of the finite test. This also covers the empty host (for which
there can be no informative bound on an arbitrary lower degree parameter). -/
theorem dense_move_regular_edges {R P : Type*} [Nonempty R] (T : RootedGraph R P)
    (c : T.graph.Coloring Bool) (hc : T.graph.Connected) (t : ℕ) {ρ : ℝ} (hρ : 1 ≤ ρ)
    (old : Upper (T.power t) (2 - ρ⁻¹)) (K : ℝ) (hK : 0 ≤ K) :
    ∃ A ≥ (0 : ℝ), ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℝ),
      G.IsBipartite → ((T.densify c).power t).Free G → Regular.AlmostRegular G K d →
        (G.edgeFinset.card : ℝ) ≤ A * (n : ℝ) ^ (2 - (ρ + 1)⁻¹) := by
  obtain ⟨C, hC, hd⟩ := dense_move_regular_at_density T c hc t hρ old K hK
  have hKC := mul_nonneg hK (zero_le_one.trans hC)
  refine ⟨K * C, hKC, ?_⟩
  intro n G _ d hb hf hr
  have hs : 2 * (G.edgeFinset.card : ℝ) ≤ n * (K * d) := calc
    _ = ∑ x, (G.degree x : ℝ) := by exact_mod_cast G.sum_degrees_eq_twice_card_edges.symm
    _ ≤ _ := by simpa only [card_univ, Fintype.card_fin, nsmul_eq_mul] using
      univ.sum_le_card_nsmul (fun x => (G.degree x : ℝ)) (K * d) (fun x _ => (hr x).2)
  have he : (G.edgeFinset.card : ℝ) ≤ n * (K * d) := by
    linarith only [hs, Nat.cast_nonneg (α := ℝ) G.edgeFinset.card]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, zero_mul] at he
    exact he.trans (mul_nonneg hKC (Real.rpow_nonneg (by positivity) _))
  calc
    _ ≤ (n : ℝ) * (K * d) := he
    _ ≤ (n : ℝ) * (K * (C * (n : ℝ) ^ (1 - (ρ + 1)⁻¹))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hd G d hn hb hf hr) hK) (Nat.cast_nonneg _)
    _ = K * C * ((n : ℝ) ^ (1 - (ρ + 1)⁻¹) * n) := by ring
    _ = _ := by rw [← Real.rpow_add_one (by exact_mod_cast hn.ne' : (n : ℝ) ≠ 0)]; congr 2; ring

/-- At density `ρ ≥ 1`, the dense power has the ordinary upper at density `ρ+1`. -/
theorem dense_move_upper_at_density {R P : Type*} [Nonempty R] (T : RootedGraph R P)
    (c : T.graph.Coloring Bool) (hc : T.graph.Connected) (t : ℕ) {ρ : ℝ} (hρ : 1 ≤ ρ)
    (old : Upper (T.power t) (2 - ρ⁻¹)) : Upper ((T.densify c).power t) (2 - (ρ + 1)⁻¹) := by
  obtain ⟨hs, hs'⟩ := exponent_range hρ
  have h := dense_move_upper T c hc t hs hs' old
  rwa [increment_excess (zero_lt_one.trans_le hρ), show 1 + (1 - (ρ + 1)⁻¹) = 2 - (ρ + 1)⁻¹ by ring] at h

end Densify

/-- A density realized by clean powers. The **same** connected bipartite rooted graph
with `r > 0` independent roots, `a > 0` privates and `b ≥ a` edges has the ordinary
extremal upper at *every* fixed power. Neither balance nor an oriented extremal-number
hypothesis is part of this property. -/
def RealizedByCleanPowers (ρ : ℚ) : Prop :=
  ∃ (a b r : ℕ) (T : RootedGraph (Fin r) (Fin a)),
    0 < a ∧ a ≤ b ∧ 0 < r ∧ ρ = (b : ℚ) / a ∧ Nat.card T.graph.edgeSet = b ∧
    T.graph.IsBipartite ∧ T.graph.Connected ∧ ∀ t : ℕ, Densify.Upper (T.finPower t) (2 - (ρ : ℝ)⁻¹)

namespace RealizedByCleanPowers

/-- Introduce a realization directly with the counts and power-upper exponent used in `Lower`.
The fraction `b/a` does not have to be reduced. -/
theorem of_counts {a b r : ℕ} (ha : 0 < a) (hab : a ≤ b) (hr : 0 < r)
    (T : RootedGraph (Fin r) (Fin a)) (hE : Nat.card T.graph.edgeSet = b)
    (hbip : T.graph.IsBipartite) (hc : T.graph.Connected)
    (upper : ∀ t : ℕ, Densify.Upper (T.finPower t) (2 - (a : ℝ) / b)) :
    RealizedByCleanPowers ((b : ℚ) / a) := by
  refine ⟨a, b, r, T, ha, hab, hr, rfl, hE, hbip, hc, ?_⟩
  simpa only [Rat.cast_div, Rat.cast_natCast, inv_div] using upper

/-- The checked lower half in `E571.Lower` applies to this very witness. -/
theorem realization {ρ : ℚ} (h : RealizedByCleanPowers ρ) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧ IsTheta atTop
      (fun n : ℕ => (extremalNumber n G : ℝ)) (fun n : ℕ => (n : ℝ) ^ (2 - (ρ : ℝ)⁻¹)) := by
  obtain ⟨a, b, r, T, ha, hab, _, rfl, hE, hbip, _, upper⟩ := h
  simp only [Rat.cast_div, Rat.cast_natCast, inv_div] at upper ⊢
  exact realization_of_power_upper ha hab T (Finite.equivFinOfCardEq hE).symm hbip upper

/-- **Density increment for clean-power realizations.** Privates are unchanged, the edge
count is `b+a`, and the root count is `r + Nat.card (T.Hubs c)`. The upper transfer works
power by power, before the lower theorem selects its fixed power. -/
theorem add_one {ρ : ℚ} (h : RealizedByCleanPowers ρ) : RealizedByCleanPowers (ρ + 1) := by
  classical
  obtain ⟨a, b, r, T, ha, hab, hr, hρ, hE, hbip, hc, old⟩ := h
  let : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  let c := T.graph.recolorOfEquiv finTwoEquiv hbip.some
  let D := T.densify c
  let S := Fin r ⊕ T.Hubs c
  let e : Fin (Nat.card S) ≃ S := (Finite.equivFin S).symm
  let E := D.reindexRootsIso e
  have hpos : 0 < (a : ℚ) := by exact_mod_cast ha
  have hrho : 1 ≤ ρ := by rw [hρ, one_le_div hpos]; exact_mod_cast hab
  refine ⟨a, b+a, Nat.card S, D.reindexRoots e, ha, by omega, Nat.card_pos, ?_, ?_,
    Colorable.of_hom E.toHom (T.densify_isBipartite c), E.connected_iff.mpr (T.densify_connected c hc), ?_⟩
  · rw [hρ, Nat.cast_add, add_div, div_self hpos.ne']
  · rw [Nat.card_congr E.mapEdgeSet, T.densify_card_edges, hE, Nat.card_fin]
  · intro t
    have h := Densify.dense_move_upper_at_density T c hc t (by exact_mod_cast hrho : 1 ≤ (ρ : ℝ))
      ((Densify.upper_congr (T.finPowerIso t) _).mpr (old t))
    let iso := ((D.reindexRoots e).finPowerIso t).comp (D.reindexRootsPowerIso e t).symm
    simpa only [Rat.cast_add, Rat.cast_one] using (Densify.upper_congr iso _).mp h

/-- Iterate the same dense move any prescribed number of times. -/
theorem add_nat {ρ : ℚ} (h : RealizedByCleanPowers ρ) (j : ℕ) :
    RealizedByCleanPowers (ρ + j) := by
  induction j with
  | zero => simpa using h
  | succ j ih => simpa only [Nat.cast_succ, ← add_assoc] using ih.add_one

/-- The increment written in excess coordinates: `β ↦ 1 / (2 - β)`. -/
theorem excess_step {β : ℚ} (hβ : β < 1) (h : RealizedByCleanPowers (1 - β)⁻¹) :
    RealizedByCleanPowers (1 - (2 - β)⁻¹)⁻¹ := by
  have h₁ : 0 < 1 - β := by linarith
  have h₂ : 0 < 2 - β := by linarith
  have he : 1 - (2 - β)⁻¹ = (1 - β) / (2 - β) := by field_simp; ring
  rw [he, inv_div, show (2 - β) / (1 - β) = (1 - β)⁻¹ + 1 by field_simp; ring]
  exact h.add_one

/-- The one-private rooted star realizes each positive integral density, including `1`. -/
theorem natCast (b : ℕ) (hb : 1 ≤ b) : RealizedByCleanPowers b := by
  let T := rootedStar b
  refine ⟨1, b, b, T, by decide, hb, hb, by simp, ?_, rootedStar_isBipartite b, ?_, ?_⟩
  · simpa only [Nat.card_fin] using Nat.card_congr (rootedStarEdges b).symm
  · apply (connected_iff_exists_forall_reachable _).mpr
    refine ⟨.inr 0, ?_⟩
    rintro (r | p)
    · exact (show T.graph.Adj (.inr 0) (.inl r) from by simp [T, rootedStar]).reachable
    · exact Subsingleton.elim (0 : Fin 1) p ▸ Reachable.rfl
  · intro t
    let e := (rootedStarPowerIso b t).comp (T.finPowerIso t).symm
    apply (Densify.upper_congr e _).mpr
    simpa only [Rat.cast_natCast, one_div] using kst_upper hb t

end RealizedByCleanPowers

/-- The low-range hypothesis is about clean powers of a fixed witness for each excess,
not merely an unrooted graph of the right extremal order. -/
def LowCleanPowers : Prop :=
  ∀ β : ℚ, 0 < β → β ≤ 1 / 2 → RealizedByCleanPowers (1 - β)⁻¹

/-- The exact integer shift into the fundamental interval `(1,2]`. In particular, for
integral target density greater than one the remainder is `2`, not `1`. -/
theorem Densify.low_density_remainder {ρ : ℚ} (hρ : 1 < ρ) :
    1 < ρ - ⌈ρ - 2⌉₊ ∧ ρ - ⌈ρ - 2⌉₊ ≤ 2 := by
  constructor
  · linarith [Nat.ceil_lt_add_one_of_gt_neg_one (by linarith : -1 < ρ - 2)]
  · linarith [Nat.le_ceil (ρ - 2)]

/-- Every rational density greater than one follows by integer densifications from the
specified low excesses. The integer shift is `⌈ρ - 2⌉₊`, including zero in the base range. -/
theorem LowCleanPowers.all_densities (low : LowCleanPowers) {ρ : ℚ} (hρ : 1 < ρ) :
    RealizedByCleanPowers ρ := by
  let j := ⌈ρ - 2⌉₊
  let ρ₀ := ρ - j
  obtain ⟨h₁, h₂⟩ : 1 < ρ₀ ∧ ρ₀ ≤ 2 := Densify.low_density_remainder hρ
  have hp : 0 < ρ₀ := zero_lt_one.trans h₁
  have hlo : 0 < 1 - ρ₀⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ h₁)
  have hhi : 1 - ρ₀⁻¹ ≤ 1 / 2 := by linarith [one_div_le_one_div_of_le hp h₂, one_div ρ₀]
  have hbase := low _ hlo hhi
  rw [sub_sub_cancel, inv_inv] at hbase
  simpa only [ρ₀, sub_add_cancel] using hbase.add_nat j

/-- Excess form of `LowCleanPowers.all_densities`. -/
theorem LowCleanPowers.all_excesses (low : LowCleanPowers) {β : ℚ} (h₁ : 0 < β) (h₂ : β < 1) :
    RealizedByCleanPowers (1 - β)⁻¹ :=
  low.all_densities ((one_lt_inv₀ (sub_pos.mpr h₂)).mpr (by linarith))

/-- **Conditional singleton Erdős 571**. All interior exponents reduce to fixed witnesses
for `0 < β ≤ 1/2`; the endpoint `α = 1` uses the star and needs no low-range hypothesis. -/
theorem erdos_571_of_low_clean_powers (low : LowCleanPowers) :
    ∀ α : ℚ, 1 ≤ α → α < 2 → ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      IsTheta atTop (fun n : ℕ => (extremalNumber n G : ℝ)) (fun n : ℕ => (n : ℝ) ^ (α : ℝ)) := by
  intro α h₁ h₂
  rcases h₁.eq_or_lt with h | h
  · subst α
    simpa [show (2 : ℝ) - 1 = 1 by norm_num] using (RealizedByCleanPowers.natCast 1 (le_refl _)).realization
  · have hρ : 1 < (2 - α)⁻¹ := (one_lt_inv₀ (sub_pos.mpr h₂)).mpr (by linarith)
    simpa only [Rat.cast_inv, inv_inv, Rat.cast_sub, Rat.cast_ofNat, sub_sub_cancel] using
      (low.all_densities hρ).realization

end Erdos571
