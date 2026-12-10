import Submission.EG.RouteStep

/-! # Deterministic routing in one expanding core

* `short_path`: one geodesic after edge and vertex deletions.
* `route_batch`: a finite **list** of requests (output indexed by list position).
* `route_indexed`: the same result for an arbitrary finite occurrence type.
* `State.next`, `State.install`, `State.complete`: one-at-a-time routing, or
  completion without rerouting a given partial solution. Only future terminals
  of the *same packet* are reserved by a partial solution.

Everything is local to `S`; invoke the theorem independently on other cores.
-/
namespace EG.Route

variable {ι : Type*} [Fintype ι]

/-- Output paths, exact spent supply, and the restored-vertex guarantee. The
used edge set is defined from the words, not an existential overestimate. -/
structure Routing (q : ι → Request) (E : Edges) (S : VSet) (h : ℝ) (ℓ : ℕ) where
  paths : ι → List ℕ
  valid : ∀ i, Path E ((q i).allowed S) (q i).x (q i).y (paths i)
  length : ∀ i, (line (paths i)).length ≤ ℓ
  edge_disjoint : ∀ ⦃i j⦄, i ≠ j → Disjoint (pathEdges (paths i)) (pathEdges (paths j))
  packet_disjoint : ∀ ⦃i j⦄, i ≠ j → (q i).packet = (q j).packet → Disjoint (paths i).toFinset (paths j).toFinset
  used_inside : usedEdges Finset.univ paths ⊆ inside E S
  max_degree : ∀ v, ((nbr (usedEdges Finset.univ paths) v S).card : ℝ) ≤ h/4
  leftover : Expands (E \ usedEdges Finset.univ paths) S (3*h/4)

variable {q : ι → Request} {E : Edges} {S : VSet} {h : ℝ} {s m D b B ℓ : ℕ}
  {I : Finset ι} {p : ι → List ℕ}

/-- Abbreviation for the *exact* union of the returned path edge sets. -/
abbrev Routing.used (r : Routing q E S h ℓ) : Edges := usedEdges Finset.univ r.paths

/-- Adjoin any finite set of requests, freezing all existing words. -/
theorem State.extend [DecidableEq ι] (st : State q E S h ℓ I p) (he : Expands E S h) (hs : S.card ≤ s)
    (bd : Budget h s m D b B ℓ) (dem : Demand q S m D b B) (J : Finset ι) :
    ∃ p', State q E S h ℓ (I ∪ J) p' ∧ ∀ i ∈ I, p' i = p i := by
  classical
  induction J using Finset.induction_on with
  | empty => exact ⟨p, by simpa using st, fun _ _ => rfl⟩
  | @insert j J _ ih =>
    obtain ⟨p', st', hold⟩ := ih
    rw [Finset.union_insert]
    by_cases hj : j ∈ I ∪ J
    · rw [Finset.insert_eq_of_mem hj]; exact ⟨p', st', hold⟩
    obtain ⟨l, hl⟩ := st'.next he hs bd dem hj
    refine ⟨Function.update p' j l, st'.install hj hl, fun i hi => ?_⟩
    rw [Function.update_of_ne (show i ≠ j from fun e => hj (Finset.mem_union_left _ (e ▸ hi))), hold i hi]

/-- Finish routing the whole batch with no change to any old link. -/
theorem State.complete (st : State q E S h ℓ I p) (he : Expands E S h) (hs : S.card ≤ s)
    (bd : Budget h s m D b B ℓ) (dem : Demand q S m D b B) :
    ∃ r : Routing q E S h ℓ, ∀ i ∈ I, r.paths i = p i := by
  classical
  obtain ⟨p', ha, hold⟩ := st.extend he hs bd dem Finset.univ
  have hf : State q E S h ℓ Finset.univ p' := by simpa only [Finset.union_eq_right.mpr (Finset.subset_univ I)] using ha
  refine ⟨⟨p', fun i => (hf.fits i (Finset.mem_univ _)).path, fun i => (hf.fits i (Finset.mem_univ _)).length,
    fun {_ _} hn => (hf.pairs _ (Finset.mem_univ _) _ (Finset.mem_univ _) hn).edges,
    fun {_ _} hn => (hf.pairs _ (Finset.mem_univ _) _ (Finset.mem_univ _) hn).packet,
    hf.used_inside, ?_, expands_leftover he (hf.max_degree bd dem)⟩, hold⟩
  intro v
  by_cases hv : v ∈ S
  · exact hf.max_degree bd dem v hv
  have hz : nbr (usedEdges Finset.univ p') v S = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro w hw
    have hmem := hf.used_inside (Finset.mem_filter.mp hw).2
    exact hv ((Finset.mem_filter.mp hmem).2 v (Sym2.mem_mk_left ..))
  rw [hz, Finset.card_empty, Nat.cast_zero]; linarith [bd.pos]

/-- Arbitrary finite occurrence type. No particular choice of ordering,
random sample or mixing assumption is required. -/
theorem route_indexed (he : Expands E S h) (hs : S.card ≤ s) (bd : Budget h s m D b B ℓ)
    (dem : Demand q S m D b B) : Nonempty (Routing q E S h ℓ) := by
  obtain ⟨r, _⟩ := (State.empty (q := q) (ℓ := ℓ) bd.pos.le (fun _ => [])).complete he hs bd dem
  exact ⟨r⟩

private theorem count_positions {α : Type*} (rs : List α) (f : α → Bool) :
    ((Finset.univ : Finset (Fin rs.length)).filter (fun i => f (rs.get i))).card = rs.countP f := by
  have hc := List.toFinset_card_of_nodup ((List.nodup_finRange rs.length).filter (f ∘ rs.get))
  rw [List.toFinset_filter, List.toFinset_finRange] at hc
  rw [List.countP_eq_length_filter]
  calc
    _ = ((List.finRange _).filter (f ∘ rs.get)).length := hc
    _ = (((List.finRange _).map rs.get).filter f).length := by simp only [List.filter_map, List.length_map]
    _ = _ := by rw [List.map_get_finRange]

/-- **List interface.** End loads and packet sizes count *list occurrences*.
Disjointness of terminal sets is required only within packets. The extra
forbidden set is arbitrary per request and may include its own ends: those
ends (only) are exempt. Equal ends always produce the singleton word by
`Path.eq_singleton`. -/
theorem route_batch (rs : List Request) (he : Expands E S h) (hs : S.card ≤ s)
    (bd : Budget h s m D b B ℓ) (hm : rs.length ≤ m) (hend : ∀ r ∈ rs, r.ends ⊆ S)
    (hload : ∀ v ∈ S, rs.countP (fun r => v ∈ r.ends) ≤ D)
    (hpacket : ∀ k, rs.countP (fun r => r.packet = k) ≤ b)
    (hsep : rs.Pairwise (fun r r' => r.packet = r'.packet → Disjoint r.ends r'.ends))
    (hextra : ∀ r ∈ rs, r.extra.card ≤ B) : Nonempty (Routing rs.get E S h ℓ) := by
  apply route_indexed he hs bd
  constructor
  · simpa using hm
  · exact fun i => hend _ (rs.get_mem i)
  · intro v hv
    simpa only [load, ← count_positions rs (fun r => v ∈ r.ends), decide_eq_true_eq] using hload v hv
  · intro k
    simpa only [packetMembers, ← count_positions rs (fun r => r.packet = k), decide_eq_true_eq] using hpacket k
  · intro i j hn hp
    rcases lt_or_gt_of_ne hn with hij | hji
    · exact List.pairwise_iff_get.mp hsep i j hij hp
    · exact (List.pairwise_iff_get.mp hsep j i hji hp.symm).symm
  · exact fun i => hextra _ (rs.get_mem i)

end EG.Route
