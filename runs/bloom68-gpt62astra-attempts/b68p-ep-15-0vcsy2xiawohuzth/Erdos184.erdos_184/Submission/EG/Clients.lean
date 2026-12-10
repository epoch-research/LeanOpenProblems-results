import Submission.EG.Interface

/-! # A bounded-load system of client paths

Remove a forest to correct parity, then orient consecutive pairs of incident edges.
At each vertex, classify pairs by whether their *incoming neighbor* is below or above the
vertex. Rotate the lower class in decreasing pair order and the upper class in increasing
order. Except at the two possible wraps, the outgoing neighbor of the next pair is strictly
farther out than the incoming neighbor of the current pair.

Cut at the wraps. In each remaining run, the interval of the last edge contains the whole
path so far, and the next vertex lies outside that interval. The resulting simple paths
cover the even subgraph, with at most two starts and two ends at each vertex.
-/

namespace Research184
open SimpleGraph Equiv
open scoped Classical

namespace Clients

/-- At the turn `a,b,c`, the new vertex `c` extends the interval of the old edge. -/
def Wider {V : Type*} [LinearOrder V] (a b c : V) : Prop :=
  (c < a ∧ a < b) ∨ (b < a ∧ a < c)

/-- Marked transitions can be encoded by their meeting vertex and one extra bit. -/
structure Routing {V : Type*} [LinearOrder V] (H : SimpleGraph V) extends Orientation H where
  next : Perm H.edgeSet
  compat : Compat src dst next
  cut : H.edgeSet → Prop
  grows : ∀ e, ¬cut e → Wider (src e) (dst e) (dst (next e))
  tag : H.edgeSet → Bool
  unique_cut : ∀ {e f}, cut e → cut f → dst e = dst f → tag e = tag f → e = f

private theorem wrap_unique {n : ℕ} (i j : Fin n)
    (hi : ¬i < finRotate n i) (hj : ¬j < finRotate n j) : i = j := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    rw [lt_finRotate_iff_ne_last, not_not] at hi hj
    exact hi.trans hj.symm

private theorem exists_up (A : Type*) [Fintype A] [LinearOrder A] :
    ∃ r : Perm A, ∀ i j, ¬i < r i → ¬j < r j → i = j := by
  let t := Fintype.orderIsoFinOfCardEq A rfl
  let r := (t.toEquiv.symm.trans (finRotate _)).trans t.toEquiv
  have hr (i) : r (t i) = t (finRotate _ i) := by simp [r]
  refine ⟨r, fun i j hi hj => ?_⟩
  obtain ⟨i, rfl⟩ := t.surjective i
  obtain ⟨j, rfl⟩ := t.surjective j
  rw [hr, t.lt_iff_lt] at hi hj
  exact congrArg t (wrap_unique i j hi hj)

private def Moves {A : Type*} [LinearOrder A] (lower : A → Prop) (r : Perm A) (i : A) : Prop :=
  (lower i ∧ r i < i) ∨ (¬lower i ∧ i < r i)

/-- Rotate each of the two classes independently, in opposite orders. -/
private theorem local_rotation {A : Type*} [Fintype A] [LinearOrder A] (p : A → Prop) :
    ∃ r : Perm A, ∀ i j, ¬Moves p r i → ¬Moves p r j → (p i ↔ p j) → i = j := by
  classical
  obtain ⟨down, hd⟩ := exists_up ({i // p i}ᵒᵈ)
  obtain ⟨up, hu⟩ := exists_up {i // ¬p i}
  let split := sumCompl p
  let r := (split.symm.trans (down.sumCongr up)).trans split
  have pos (i : A) (h : p i) : r i = (down ⟨i, h⟩).val := by
    change sumCompl p ((down.sumCongr up) ((sumCompl p).symm i)) = _
    rw [sumCompl_symm_apply_of_pos h]
    rfl
  have neg (i : A) (h : ¬p i) : r i = (up ⟨i, h⟩).val := by
    change sumCompl p ((down.sumCongr up) ((sumCompl p).symm i)) = _
    rw [sumCompl_symm_apply_of_neg h]
    rfl
  refine ⟨r, fun i j hi hj h => ?_⟩
  by_cases pi : p i
  · have pj := h.mp pi
    have aux (x : A) (px : p x) (hx : ¬Moves p r x) : ¬(down ⟨x, px⟩).val < x :=
      fun hh => hx (.inl ⟨px, (pos _ px).symm ▸ hh⟩)
    exact congrArg Subtype.val (hd ⟨i, pi⟩ ⟨j, pj⟩ (aux _ _ hi) (aux _ _ hj))
  · have pj := h.not.mp pi
    have aux (x : A) (px : ¬p x) (hx : ¬Moves p r x) : ¬x < (up ⟨x, px⟩).val :=
      fun hh => hx (.inr ⟨px, (neg _ px).symm ▸ hh⟩)
    exact congrArg Subtype.val (hu ⟨i, pi⟩ ⟨j, pj⟩ (aux _ _ hi) (aux _ _ hj))

private theorem even_routing {V : Type*} [Fintype V] [LinearOrder V] (H : SimpleGraph V)
    (heven : ∀ v, Even (H.degree v)) : Nonempty (Routing H) := by
  classical
  choose k hk using heven
  obtain ⟨slot, base, ordered⟩ := InitLowTurns.ordered_slots H k
    (fun v => by simpa [Nat.mul_two] using hk v)
  obtain ⟨o, side, outEdge, inEdge, hout, hin⟩ := InitLowTurns.orient_pairs slot
  let lower (v : V) (i : Fin (k v)) := o.src (inEdge ⟨v, i⟩) < v
  choose r hr using fun v => local_rotation (lower v)
  let rot : Perm (Σ v, Fin (k v)) := sigmaCongrRight r
  let π := (inEdge.symm.trans rot).trans outEdge
  have step (q) : π (inEdge q) = outEdge (rot q) := by simp [π]
  have dst (q) : o.dst (inEdge q) = q.1 := ((hin q).1).trans (base _ _)
  have compat : Compat o.src o.dst π := by
    intro e
    obtain ⟨q, rfl⟩ := inEdge.surjective e
    rw [step, (hout _).1, base, dst]
    rfl
  let bad (q : Σ v, Fin (k v)) := ¬Moves (lower q.1) (r q.1) q.2
  let cut (e : H.edgeSet) := bad (inEdge.symm e)
  have cut_pair (q) : cut (inEdge q) ↔ ¬Moves (lower q.1) (r q.1) q.2 := by
    change bad (inEdge.symm (inEdge q)) ↔ bad q
    rw [Equiv.symm_apply_apply]
  let tag (e : H.edgeSet) := decide (o.src e < o.dst e)
  refine ⟨{ toOrientation := o, next := π, compat := compat, cut := cut,
            grows := ?_, tag := tag, unique_cut := ?_ }⟩
  · intro e hg
    obtain ⟨⟨v, i⟩, rfl⟩ := inEdge.surjective e
    simp only [cut_pair, not_not] at hg
    have adj (d : H.edgeSet) : H.Adj (o.src d) (o.dst d) :=
      H.mem_edgeSet.mp (o.edge_eq d ▸ d.property)
    rw [dst]
    rcases hg with ⟨ha, hi⟩ | ⟨ha, hi⟩
    · refine Or.inl ⟨?_, ha⟩
      rw [step, (hout _).2, (hin _).2]
      exact ordered v _ _ _ _ hi
    · have hne : o.src (inEdge ⟨v, i⟩) ≠ v := by
        simpa only [dst] using (adj (inEdge ⟨v, i⟩)).ne
      refine Or.inr ⟨lt_of_le_of_ne (not_lt.mp ha) hne.symm, ?_⟩
      rw [step, (hout _).2, (hin _).2]
      exact ordered v _ _ _ _ hi
  · intro e f he hf hd ht
    obtain ⟨⟨v, i⟩, rfl⟩ := inEdge.surjective e
    obtain ⟨⟨w, j⟩, rfl⟩ := inEdge.surjective f
    simp only [dst] at hd
    subst w
    simp only [cut_pair] at he hf
    simp only [tag, dst, decide_eq_decide] at ht
    rw [hr v i j he hf ht]

/-- A single parity correction suffices for the two-sided rotation. -/
private theorem exists_routed {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) :
    ∃ H ≤ G, Nonempty (Routing H) ∧ (G \ H).edgeFinset.card ≤ Fintype.card V := by
  obtain ⟨H, hle, heven, _, hcard⟩ := exists_even_spanning_forest G
  refine ⟨H, hle, even_routing H heven, ?_⟩
  simpa only [edgeFinset_card, Set.fintypeCard_eq_ncard] using hcard.trans (Nat.sub_le ..)

namespace Routing
open Relation

variable {V : Type*} [fV : Fintype V] [LinearOrder V] {H G : SimpleGraph V} (R : Routing H)

/-- Each cut indexes the run that ends there. -/
abbrev Mark := {e : H.edgeSet // R.cut e}

private noncomputable def band (a b : V) : Finset V :=
  Finset.univ.filter (fun x => min a b ≤ x ∧ x ≤ max a b)

private theorem mem_band {x a b : V} : x ∈ band a b ↔ min a b ≤ x ∧ x ≤ max a b := by
  simp [band]

private theorem left_mem (a b : V) : a ∈ band a b := mem_band.mpr ⟨min_le_left .., le_max_left ..⟩
private theorem right_mem (a b : V) : b ∈ band a b := mem_band.mpr ⟨min_le_right .., le_max_right ..⟩

private theorem widen {a b c : V} (h : Wider a b c) :
    band a b ⊆ band b c ∧ c ∉ band a b := by
  rcases h with ⟨ca, ab⟩ | ⟨ba, ac⟩
  · have cb := ca.trans ab
    simp only [Finset.subset_iff, mem_band, min_eq_left ab.le, max_eq_right ab.le,
      min_eq_right cb.le, max_eq_left cb.le]
    exact ⟨fun _ ⟨ax, xb⟩ => ⟨ca.le.trans ax, xb⟩, fun h => ca.not_ge h.1⟩
  · have bc := ba.trans ac
    simp only [Finset.subset_iff, mem_band, min_eq_right ba.le, max_eq_left ba.le,
      min_eq_left bc.le, max_eq_right bc.le]
    exact ⟨fun _ ⟨bx, xa⟩ => ⟨bx, xa.trans ac.le⟩, fun h => ac.not_ge h.2⟩

private noncomputable abbrev span (e : H.edgeSet) := band (R.src e) (R.dst e)

private def Step (d e : H.edgeSet) : Prop := ¬R.cut d ∧ R.next d = e
private abbrev Run := ReflTransGen R.Step

private theorem step_grows {d e : H.edgeSet} (h : R.Step d e) :
    R.span d ⊆ R.span e ∧ R.dst e ∉ R.span d := by
  rcases h with ⟨h, rfl⟩
  simpa only [span, R.compat d] using widen (R.grows d h)

private theorem card_grows {d e : H.edgeSet} (h : R.Step d e) : (R.span d).card < (R.span e).card :=
  Finset.card_lt_card <| (Finset.ssubset_iff_of_subset (R.step_grows h).1).mpr
    ⟨R.dst e, right_mem .., (R.step_grows h).2⟩

private theorem reaches_cut (e : H.edgeSet) : ∃ f, R.cut f ∧ R.Run e f := by
  classical
  induction e using (measure (fun e => Fintype.card V - (R.span e).card)).wf.induction with
  | h e ih =>
    by_cases he : R.cut e
    · exact ⟨e, he, .refl⟩
    · have h := R.card_grows (show R.Step e (R.next e) from ⟨he, rfl⟩)
      have hb := Finset.card_le_univ (R.span (R.next e))
      have lt : Fintype.card V - (R.span (R.next e)).card < Fintype.card V - (R.span e).card := by
        omega
      obtain ⟨f, hf, hr⟩ := ih (R.next e) lt
      exact ⟨f, hf, hr.head ⟨he, rfl⟩⟩

omit fV in
private theorem end_unique {d : H.edgeSet} {i j : R.Mark} (hi : R.Run d i.val)
    (hj : R.Run d j.val) : i = j := by
  have stuck {a b : H.edgeSet} (h : R.cut a) (r : R.Run a b) : a = b := by
    rcases r.cases_head with he | ⟨_, hs, _⟩
    · exact he
    · exact (hs.1 h).elim
  have det : Relator.RightUnique R.Step := by
    intro a b c h h'
    exact h.2.symm.trans h'.2
  apply Subtype.ext
  rcases ReflTransGen.total_of_right_unique det hi hj with h | h
  · exact stuck i.property h
  · exact (stuck j.property h).symm

omit fV in
private theorem run_last {d e : H.edgeSet} (h : R.Run d e) :
    d = e ∨ (¬R.cut (R.next.symm e) ∧ R.Run d (R.next.symm e)) := by
  rcases h.cases_tail with h | ⟨b, hb, hn, rfl⟩
  · exact Or.inl h.symm
  · simpa only [Equiv.symm_apply_apply] using Or.inr (a := d = R.next b) (And.intro hn hb)

/-- Build the prefix ending at `e`. Its edges are exactly the predecessors reaching `e`
without a cut; its vertices already lie in the interval of `e`. -/
private theorem path_to (hle : H ≤ G) (e : H.edgeSet) :
    ∃ (b : R.Mark) (w : G.Walk (R.dst b.val) (R.dst e)),
      R.Run (R.next b.val) e ∧ w.IsPath ∧ R.dst b.val ≠ R.dst e ∧
      (∀ x ∈ w.support, x ∈ R.span e) ∧
      ∀ z, z ∈ w.edges ↔ ∃ d : H.edgeSet, R.Run d e ∧ d.val = z := by
  classical
  let a := R.next.symm e
  have ae : R.next a = e := R.next.apply_symm_apply _
  have joint : R.dst a = R.src e := (R.compat a).symm.trans (congrArg R.src ae)
  have edge : G.Adj (R.dst a) (R.dst e) := by
    rw [joint]
    exact hle (H.mem_edgeSet.mp (R.edge_eq e ▸ e.property))
  have ee : s(R.dst a, R.dst e) = e.val := by rw [joint, R.edge_eq]
  by_cases ha : R.cut a
  · refine ⟨⟨a, ha⟩, edge.toWalk, ae ▸ ReflTransGen.refl, edge.isPath_toWalk, edge.ne, ?_, ?_⟩
    · intro x hx
      simp only [Adj.support_toWalk, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · rw [joint]; exact left_mem ..
      · exact right_mem ..
    · intro z
      rw [Adj.edges_toWalk, List.mem_singleton, ee]
      constructor
      · rintro rfl; exact ⟨e, .refl, rfl⟩
      · rintro ⟨d, h, rfl⟩
        rcases R.run_last h with rfl | ⟨hn, _⟩
        · rfl
        · exact (hn ha).elim
  · have step : R.Step a e := ⟨ha, ae⟩
    obtain ⟨b, w, hrun, hp, _, hband, hedges⟩ := path_to hle a
    obtain ⟨hsub, hfresh⟩ := R.step_grows step
    have fresh : R.dst e ∉ w.support := fun h => hfresh (hband _ h)
    refine ⟨b, w.concat edge, hrun.tail step, hp.concat fresh edge,
      fun h => fresh (h ▸ w.start_mem_support), ?_, ?_⟩
    · intro x hx
      simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hsub (hband x hx)
      · exact right_mem ..
    · intro z
      simp only [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton,
        ee, hedges]
      constructor
      · rintro (⟨d, h, rfl⟩ | rfl)
        · exact ⟨d, h.tail step, rfl⟩
        · exact ⟨e, .refl, rfl⟩
      · rintro ⟨d, h, rfl⟩
        rcases R.run_last h with rfl | ⟨_, hd⟩
        · exact Or.inr rfl
        · exact Or.inl ⟨d, hd, rfl⟩
termination_by (R.span e).card
decreasing_by exact R.card_grows step

/-- The runs ending at marks partition the routed edges. Their starting cuts are distinct. -/
private theorem run_family (hle : H ≤ G) :
    ∃ (P : R.Mark → ClientPath G) (start : R.Mark → R.Mark), Function.Injective start ∧
      (∀ i, (P i).s = R.dst (start i).val ∧ (P i).t = R.dst i.val) ∧
      (∀ i j, i ≠ j → Disjoint (P i).graph (P j).graph) ∧
      ∀ x y, H.Adj x y → ∃ i, (P i).graph.Adj x y := by
  classical
  choose b w hrun hp hne _ hedges using fun i : R.Mark => R.path_to hle i.val
  let P (i : R.Mark) : ClientPath G := ⟨_, _, w i, hp i, hne i⟩
  have adj (i : R.Mark) (x y : V) :
      (P i).graph.Adj x y ↔ ∃ d : H.edgeSet, R.Run d i.val ∧ d.val = s(x, y) :=
    Walk.adj_toSubgraph_iff_mem_edges.trans (hedges i _)
  refine ⟨P, b, ?_, fun _ => ⟨rfl, rfl⟩, ?_, ?_⟩
  · intro i j hij
    exact R.end_unique (hrun i) (hij ▸ hrun j)
  · intro i j hne
    apply SimpleGraph.disjoint_left.mpr
    intro x y hi hj
    obtain ⟨d, hd, he⟩ := (adj i x y).mp hi
    obtain ⟨f, hf, he'⟩ := (adj j x y).mp hj
    have eq : d = f := Subtype.ext (he.trans he'.symm)
    exact hne (R.end_unique (eq ▸ hd) hf)
  · intro x y hxy
    let e : H.edgeSet := ⟨s(x, y), hxy⟩
    obtain ⟨f, hf, h⟩ := R.reaches_cut e
    exact ⟨⟨f, hf⟩, (adj _ _ _).mpr ⟨e, h, rfl⟩⟩

end Routing

private theorem mark_load {V I : Type*} [LinearOrder V] [Fintype I] {H : SimpleGraph V}
    (R : Routing H) (f : I → R.Mark) (hf : Function.Injective f) (v : V) :
    (Finset.univ.filter (fun i => R.dst (f i).val = v)).card ≤ 2 := by
  classical
  calc
    _ ≤ (Finset.univ : Finset Bool).card := by
      apply Finset.card_le_card_of_injOn (fun i => R.tag (f i).val) (fun _ _ => Finset.mem_univ _)
      intro i hi j hj h
      exact hf (Subtype.ext (R.unique_cut (f i).property (f j).property
        ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm) h))
    _ = 2 := by simp

end Clients

open Clients in
/-- Every finite simple graph admits edge-disjoint simple client paths with bounded endpoint
load and only linearly many uncovered edges. -/
theorem exists_clientSystem {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ (k : ℕ) (P : Fin k → ClientPath G), ClientSystem G P := by
  classical
  let : LinearOrder V := linearOrderOfSTO WellOrderingRel
  obtain ⟨H, hHG, ⟨R⟩, hcard⟩ := exists_routed G
  obtain ⟨P, start, hs, ports, disj, cover⟩ := R.run_family hHG
  let k := Fintype.card R.Mark
  let e : Fin k ≃ R.Mark := (Fintype.equivFin R.Mark).symm
  refine ⟨k, fun i => P (e i), ?_, ?_, ?_, ?_⟩
  · let code (i : R.Mark) := (R.dst i.val, R.tag i.val)
    have inj : Function.Injective code := fun i j h =>
      Subtype.ext (R.unique_cut i.property j.property (congrArg Prod.fst h) (congrArg Prod.snd h))
    have hk : k ≤ Fintype.card V * 2 := by
      simpa only [Fintype.card_prod, Fintype.card_bool] using Fintype.card_le_of_injective code inj
    omega
  · intro v
    have hl := mark_load R (start ∘ e) (hs.comp e.injective) v
    have hr := mark_load R e e.injective v
    simp only [Function.comp_apply] at hl
    simp only [fun i => (ports i).1, fun i => (ports i).2]
    rw [Finset.filter_or]
    exact (Finset.card_union_le ..).trans (by omega)
  · intro i j hij
    exact disj _ _ (e.injective.ne hij)
  · have cov : H ≤ ⨆ i : Fin k, (P (e i)).graph := by
      intro x y h
      obtain ⟨j, hj⟩ := cover x y h
      exact iSup_adj.mpr ⟨e.symm j, by simpa using hj⟩
    have rem : G \ (⨆ i : Fin k, (P (e i)).graph) ≤ G \ H := sdiff_le_sdiff_left cov
    have hb := Finset.card_le_card (edgeFinset_mono rem)
    simp only [edgeFinset_card, Set.fintypeCard_eq_ncard] at hcard hb ⊢
    omega

end Research184
