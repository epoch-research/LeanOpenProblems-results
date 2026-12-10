import Submission.DenseTypes
import Submission.DenseAssign

/-!
# Routing client itineraries through sampled bridges

`exists_trips` produces the bridge steps and local sections for an edge-disjoint
family of client paths. For the terminal load, a vertex can meet at most one
section of each itinerary, since section labels do not repeat. A client charged
there either ends there or uses a bridge there. In the latter case the clients
inject into the union of the incident bridge supplies.
-/

open SimpleGraph Finset

namespace EGDense

namespace TripAux

variable {V L ι : Type*}

open Classical in
/-- A list of within-cell sections with distinct labels charges a vertex at most once. -/
private theorem count_terminal_le_one (lab : V → L) (v : V) (l : List (V × V))
    (hs : ∀ e ∈ l, lab e.1 = lab e.2) (hn : (l.map fun e ↦ lab e.1).Nodup) :
    (l.filter fun e ↦ decide (e.1 = v ∨ e.2 = v)).length ≤ 1 := by
  classical
  have H := List.nodup_iff_count_le_one.mp hn (lab v)
  rw [List.count_eq_countP, List.countP_map] at H
  rw [← List.countP_eq_length_filter]
  refine (List.countP_mono_left ?_).trans H
  intro e he h
  apply beq_iff_eq.mpr
  change lab e.1 = lab v
  rcases of_decide_eq_true h with h | h
  · rw [h]
  · rw [hs e he,h]

/-- Every terminal is either a client endpoint or incident to one of the steps. -/
private theorem terminal_origin (v x y : V) (l : List (V × V)) {e : V × V}
    (he : e ∈ sections x y l) (hv : e.1 = v ∨ e.2 = v) :
    (x = v ∨ y = v) ∨ ∃ f ∈ l, f.1 = v ∨ f.2 = v := by
  induction l generalizing x with
  | nil =>
    have : e = (x,y) := by simpa [sections] using he
    subst e
    exact Or.inl hv
  | cons f l ih =>
    rcases f with ⟨a,b⟩
    rcases List.mem_cons.mp he with rfl | he
    · rcases hv with hx | ha
      · exact Or.inl (Or.inl hx)
      · exact Or.inr ⟨(a,b),List.mem_cons_self,Or.inl ha⟩
    · rcases ih b he with (hb | hy) | ⟨g,hg,hv'⟩
      · exact Or.inr ⟨(a,b),List.mem_cons_self,Or.inr hb⟩
      · exact Or.inl (Or.inr hy)
      · exact Or.inr ⟨g,List.mem_cons_of_mem _ hg,hv'⟩

variable [Fintype V] {G : SimpleGraph V} {b : ℕ} {C : CellData G b} {F : FanData G b C}
variable {T : Finset V} (s : Sample G b C F T)

open Classical in
/-- All undirected bridge edges incident to `v`, counted over all interfaces. -/
private noncomputable def pool (v : V) : Finset (Sym2 V) :=
  univ.biUnion fun k : Fin (b^4) × Fin (b^4) ↦
    ((s.bridge k.1 k.2).filter fun e ↦ e.1 = v ∨ e.2 = v).image fun e ↦ s(e.1,e.2)

private theorem pool_bound (v : V) : (pool s v).card ≤ b^48 := by
  classical
  calc
    (pool s v).card ≤ (univ : Finset (Fin (b^4) × Fin (b^4))).card * b^40 :=
      card_biUnion_le_card_mul _ _ _ fun k _ ↦ card_image_le.trans (s.bridge_cap k.1 k.2 v)
    _ = _ := by simp only [card_univ, Fintype.card_prod, Fintype.card_fin, ← pow_add]

private theorem mem_pool {e : V × V} (hs : Supplied s e) (v : V) (hv : e.1 = v ∨ e.2 = v) :
    s(e.1,e.2) ∈ pool s v := by
  classical
  obtain ⟨a,c,_,he⟩ := hs
  apply mem_biUnion.mpr
  refine ⟨(a,c),mem_univ _,mem_image.mpr ?_⟩
  rcases he with h | h
  · exact ⟨e,mem_filter.mpr ⟨h,hv⟩,rfl⟩
  · exact ⟨e.swap,mem_filter.mpr ⟨h,hv.symm⟩,Sym2.eq_swap⟩

variable [Fintype ι]

open Classical in
/-- Clients using a bridge at `v` inject into the pool. The injection uses undirected
edges, so the choices of direction on the different itineraries do not matter. -/
private theorem bridge_users_le (l : ι → List (V × V)) (hs : ∀ i e, e ∈ l i → Supplied s e)
    (hd : ∀ i j : ι, i ≠ j → ∀ e ∈ l i, ∀ f ∈ l j, s(e.1,e.2) ≠ s(f.1,f.2)) (v : V) :
    (univ.filter fun i ↦ ∃ e ∈ l i, e.1 = v ∨ e.2 = v).card ≤ b^48 := by
  classical
  let D := univ.filter fun i ↦ ∃ e ∈ l i, e.1 = v ∨ e.2 = v
  have pick (i : D) : ∃ e ∈ l i.val, e.1 = v ∨ e.2 = v := (mem_filter.mp i.property).2
  choose f hf hit using pick
  let g (i : D) : pool s v := ⟨s((f i).1,(f i).2), mem_pool s (hs _ _ (hf i)) v (hit i)⟩
  have hg : g.Injective := by
    intro i j h
    apply Subtype.ext
    by_contra hne
    exact hd i.val j.val hne _ (hf i) _ (hf j) (congrArg Subtype.val h)
  exact (card_le_card_of_injective hg).trans (pool_bound s v)

open Classical in
/-- Terminal accounting for any simple-label itineraries with disjoint supplied steps. -/
private theorem terminal_bound (p : ι → PathItem s.client) (l : ι → List (V × V)) (hb : 2 ≤ b)
    (hend : ∀ v, (univ.filter fun i ↦ (p i).src = v ∨ (p i).dst = v).card ≤ b^60)
    (hs : ∀ i e, e ∈ l i → Supplied s e)
    (hd : ∀ i j : ι, i ≠ j → ∀ e ∈ l i, ∀ f ∈ l j, s(e.1,e.2) ≠ s(f.1,f.2))
    (same : ∀ i e, e ∈ sections (p i).src (p i).dst (l i) → C.lab e.1 = C.lab e.2)
    (nd : ∀ i, ((sections (p i).src (p i).dst (l i)).map fun e ↦ C.lab e.1).Nodup) (v : V) :
    (∑ i, ((sections (p i).src (p i).dst (l i)).filter
      (fun e ↦ decide (e.1 = v ∨ e.2 = v))).length) ≤ b^62 := by
  classical
  let ends := univ.filter fun i ↦ (p i).src = v ∨ (p i).dst = v
  let crossings := univ.filter fun i ↦ ∃ e ∈ l i, e.1 = v ∨ e.2 = v
  let w (i : ι) := ((sections (p i).src (p i).dst (l i)).filter
    (fun e ↦ decide (e.1 = v ∨ e.2 = v))).length
  have hw (i : ι) : w i ≤ if i ∈ ends ∪ crossings then 1 else 0 := by
    split_ifs with h
    · exact count_terminal_le_one C.lab v _ (same i) (nd i)
    · apply Nat.le_of_not_gt
      intro hpos
      obtain ⟨e,he,hit⟩ := List.length_filter_pos_iff.mp hpos
      have origin := terminal_origin v _ _ _ he (of_decide_eq_true hit)
      exact h (mem_union.mpr (origin.imp (fun h ↦ mem_filter.mpr ⟨mem_univ _,h⟩)
        (fun h ↦ mem_filter.mpr ⟨mem_univ _,h⟩)))
  calc
    ∑ i, w i ≤ ∑ i, if i ∈ ends ∪ crossings then 1 else 0 := sum_le_sum fun i _ ↦ hw i
    _ = (ends ∪ crossings).card := by rw [← card_filter, filter_mem_eq_inter, univ_inter]
    _ ≤ ends.card + crossings.card := card_union_le ..
    _ ≤ b^60 + b^48 := Nat.add_le_add (hend v) (bridge_users_le s l hs hd v)
    _ ≤ b^62 := by
      have hpos : 0 < b := by omega
      have h₁ := Nat.pow_le_pow_right hpos (by decide : 48 ≤ 60)
      have h₂ : 2 * b^60 ≤ b^61 := (Nat.mul_le_mul_right _ hb).trans_eq (pow_succ' b 60).symm
      have h₃ := Nat.pow_le_pow_right hpos (by decide : 61 ≤ 62)
      omega

end TripAux

open TripAux

variable {V ι : Type*} [Fintype V] [Fintype ι] {G : SimpleGraph V} {b : ℕ}
variable {C : CellData G b} {F : FanData G b C} {T : Finset V}

open Classical in
/-- Construct trips for an edge-disjoint family of client paths with bounded size
and endpoint multiplicity. All disjointness hypotheses use ambient undirected edges. -/
theorem exists_trips (s : Sample G b C F T) (p : ι → PathItem s.client) (hb : 1000 ≤ b)
    (hd : Pairwise fun i j ↦ Disjoint (p i).walk.edgeSet (p j).walk.edgeSet)
    (hn : Fintype.card ι ≤ 8 * Fintype.card V)
    (hend : ∀ v, (univ.filter fun i ↦ (p i).src = v ∨ (p i).dst = v).card ≤ b^60) :
    Nonempty (Trips s p) := by
  classical
  obtain ⟨A⟩ := exists_allocation s p hd hn
  choose q hq using fun i ↦ exists_itinerary C.lab (p i).walk
  let l (i : ι) := (q i).darts.map (port A i)
  have hs (i : ι) (e) (he : e ∈ l i) : Supplied s e := by
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp he
    exact port_supplied A i d
  have disj (i j : ι) (hne : i ≠ j) (e) (he : e ∈ l i) (f) (hf : f ∈ l j) :
      s(e.1,e.2) ≠ s(f.1,f.2) := by
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp he
    obtain ⟨d',_,rfl⟩ := List.mem_map.mp hf
    exact port_disjoint A hne d d'
  have H (i : ι) := realize_sections C.lab (port A i) (port_labels A i) (q i) rfl rfl
  have same (i : ι) (e) (he : e ∈ sections (p i).src (p i).dst (l i)) := (H i).1 e he
  have nd (i : ι) : ((sections (p i).src (p i).dst (l i)).map fun e ↦ C.lab e.1).Nodup := by
    rw [(H i).2]
    exact (hq i).support_nodup
  exact ⟨⟨l, fun i e he ↦ (hs i e he).ok, disj, same, nd,
    terminal_bound s p l (by omega) hend hs disj same nd⟩⟩

open Classical in
/-- Variant using the ambient edge sets of the walk subgraphs. -/
theorem exists_trips_of_toSubgraph (s : Sample G b C F T) (p : ι → PathItem s.client) (hb : 1000 ≤ b)
    (hd : Pairwise fun i j ↦ Disjoint (p i).walk.toSubgraph.edgeSet (p j).walk.toSubgraph.edgeSet)
    (hn : Fintype.card ι ≤ 8 * Fintype.card V)
    (hend : ∀ v, (univ.filter fun i ↦ (p i).src = v ∨ (p i).dst = v).card ≤ b^60) :
    Nonempty (Trips s p) :=
  exists_trips s p hb (by simpa only [Walk.edgeSet_toSubgraph] using hd) hn hend

end EGDense
