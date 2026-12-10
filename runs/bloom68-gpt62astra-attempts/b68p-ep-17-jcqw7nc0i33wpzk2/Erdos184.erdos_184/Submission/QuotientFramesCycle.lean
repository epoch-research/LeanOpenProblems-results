import Submission.OuterData

/-!
# Lifting one cycle of a quotient certificate

Positions refer to the simple *child* word. At each position the incoming and outgoing
lifted edges prescribe ports in its fiber. Only class positions can request a connector,
including when counting requests or prescribed vertices; exterior singleton positions
can make the word long without spending these budgets.
-/

namespace EG184.QuotientData

variable {g : Region}

/-- Count child edge occurrences whose real lift is incident to `w`. Keeping this count
additive on multisets allows it to be summed along the original partition certificate. -/
def incidence (Q : QuotientData g) (w : ℕ) : Multiset Edge →+ ℕ :=
  Multiset.countPAddMonoidHom (fun e => w ∈ Q.lift e)

theorem incidence_singleton (Q : QuotientData g) (w : ℕ) (e : Edge) :
    Q.incidence w {e} = if w ∈ Q.lift e then 1 else 0 := by
  change Multiset.countP (fun e => w ∈ Q.lift e) (e ::ₘ 0) = _
  rw [Multiset.countP_cons, Multiset.countP_zero, zero_add]

/-- A cycle piece, known to use only child edges. -/
structure ChildCycle (Q : QuotientData g) where
  word : List ℕ
  simple : word.Nodup
  long : 3 ≤ word.length
  real : ∀ e ∈ cycleEdges word, e ∈ Q.E

namespace ChildCycle

open EG184.Frame
variable {Q : QuotientData g} (C : Q.ChildCycle)

abbrev vertex (i : Fin C.word.length) := C.word.get i
abbrev edge (i : Fin C.word.length) := ed (C.vertex i) (C.vertex (next i))

private theorem edge_mem (i : Fin C.word.length) : C.edge i ∈ Q.E := by
  apply C.real
  change C.edge i ∈ (↑(cycleEdges C.word) : Multiset Edge)
  rw [cycleEdges_eq_sum]
  exact Multiset.mem_sum.mpr ⟨i, Finset.mem_univ _, Multiset.mem_singleton_self _⟩

private theorem vertex_mem (i : Fin C.word.length) : C.vertex i ∈ Q.V :=
  (Q.valid _ (C.edge_mem i)).2 _ (Sym2.mem_mk_left ..)

private abbrev prev {n : ℕ} := (finRotate n).symm

private theorem next_prev {n : ℕ} (i : Fin n) : next (prev i) = i := by
  rw [next_eq_rotate]; exact (finRotate n).apply_symm_apply i

private theorem prev_next {n : ℕ} (i : Fin n) : prev (next i) = i := by
  rw [next_eq_rotate]; exact (finRotate n).symm_apply_apply i

private abbrev arrival (i : Fin C.word.length) := Q.port (C.vertex i) (C.edge (prev i))
private abbrev departure (i : Fin C.word.length) := Q.port (C.vertex i) (C.edge i)

private theorem arrival_mem (i : Fin C.word.length) : C.arrival i ∈ Q.fiber (C.vertex i) := by
  apply Q.port_mem _ (C.edge_mem (prev i))
  simp only [edge, next_prev]; exact Sym2.mem_mk_right ..

private theorem departure_mem (i : Fin C.word.length) : C.departure i ∈ Q.fiber (C.vertex i) :=
  Q.port_mem _ (C.edge_mem i) _ (Sym2.mem_mk_left ..)

private theorem pair_sub (i : Fin C.word.length) :
    ({C.arrival i, C.departure i} : Finset ℕ) ⊆ Q.fiber (C.vertex i) := by
  simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using
    And.intro (C.arrival_mem i) (C.departure_mem i)

private theorem disjoint_fibers {i j : Fin C.word.length} (ne : i ≠ j) :
    Disjoint (Q.fiber (C.vertex i)) (Q.fiber (C.vertex j)) :=
  Q.fiber_disjoint _ (C.vertex_mem i) _ (C.vertex_mem j) (fun h => ne (C.simple.get_inj_iff.mp h))

/-- The predecessor's edge supplies the arrival and this position's edge the departure. -/
def visits : Visits C.word.length where
  arrive := C.arrival
  depart := C.departure
  separate := fun i j hij => (C.disjoint_fibers hij).mono (C.pair_sub i) (C.pair_sub j)

private theorem lift_edge (i : Fin C.word.length) :
    Q.lift (C.edge i) = ed (C.visits.depart i) (C.visits.arrive (next i)) := by
  change Q.lift (C.edge i) = ed _ (Q.port _ (C.edge (prev (next i))))
  rw [prev_next]; exact Q.lift_eq _ _ (C.edge_mem i)

private theorem two_le : 2 ≤ C.word.length := by have := C.long; omega

/-- One cycle of the child is lifted to one frame, even if every visit is trivial. -/
def frame : Frame := ofVisits C.visits C.two_le

theorem fixedEdges : C.frame.fixedEdges = (↑(cycleEdges C.word) : Multiset Edge).map Q.lift :=
  ofVisits_fixedEdges_map _ _ _ _ (fun i => (C.lift_edge i).symm)

/-- Positions whose fiber is a class. This includes those with coinciding ports. -/
def classPos := Finset.univ.filter fun i : Fin C.word.length => Q.fiber (C.vertex i) ∈ g.us

private theorem mem_classPos {i : Fin C.word.length} :
    i ∈ C.classPos ↔ Q.fiber (C.vertex i) ∈ g.us := by simp [classPos]

/-- Different positions cannot represent the same class: their inhabited fibers are disjoint. -/
theorem classPos_card : C.classPos.card ≤ g.us.card := by
  apply Finset.card_le_card_of_injOn (fun i => Q.fiber (C.vertex i))
    (fun _ hi => C.mem_classPos.mp hi)
  intro i _ j _ he
  change Q.fiber (C.vertex i) = Q.fiber (C.vertex j) at he
  by_contra ne
  exact Finset.disjoint_left.mp (C.disjoint_fibers ne) (C.arrival_mem i) (he ▸ C.arrival_mem i)

private theorem ordinary {i : Fin C.word.length} (hi : i ∉ C.classPos) :
    Q.fiber (C.vertex i) = {C.vertex i} ∧ (C.vertex i ∉ g.W ∨ C.vertex i ∈ g.T) :=
  (Q.fiber_form _ (C.vertex_mem i)).resolve_right (fun h => hi (C.mem_classPos.mpr h))

private theorem ordinary_port {i : Fin C.word.length} (hi : i ∉ C.classPos) {w : ℕ}
    (hw : w ∈ C.visits.ports i) : w = C.vertex i := by
  have h := C.pair_sub i hw
  rwa [(C.ordinary hi).1, Finset.mem_singleton] at h

private theorem nontrivial_class : C.visits.nontrivial ⊆ C.classPos := by
  intro i hi
  by_contra hp
  apply C.visits.mem_nontrivial.mp hi
  exact (C.ordinary_port hp (Finset.mem_insert_self ..)).trans
    (C.ordinary_port hp (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).symm

/-- Each gap comes from a nontrivial visit and hence from one of the distinct class fibers. -/
theorem gap_count : C.frame.gaps.card ≤ g.us.card :=
  (ofVisits_card_gaps_le _ _ _ C.nontrivial_class).trans C.classPos_card

theorem same_class (a : C.frame.Gap) :
    ∃ U ∈ g.us, C.frame.src a ∈ U ∧ C.frame.dst a ∈ U := by
  obtain ⟨i, rfl⟩ := (C.visits.gapEquiv C.two_le).surjective a
  refine ⟨Q.fiber (C.vertex i), C.mem_classPos.mp (C.nontrivial_class i.prop), ?_⟩
  simp only [frame, Visits.gapEquiv_apply, Visits.gap_src, Visits.gap_dst]
  exact ⟨C.arrival_mem i, C.departure_mem i⟩

/-- Ordinary positions prescribing a reserve vertex can do so only in `T`. -/
theorem forbidden : (g.R ∩ C.frame.verts.toFinset).card ≤ g.T.card + 2*g.us.card := by
  rw [Finset.inter_comm]
  refine (ofVisits_prescribed_bound C.visits C.two_le g.R g.T C.classPos ?_).trans ?_
  · intro i hi w hw
    obtain ⟨hp, hr⟩ := Finset.mem_inter.mp hw
    obtain rfl := C.ordinary_port hi hp
    exact (C.ordinary hi).2.resolve_left (not_not_intro (g.res.sub hr))
  · have := C.classPos_card; omega

/-- Within any class *no* ordinary position can prescribe a vertex. -/
theorem inner_forbidden (U : Finset ℕ) (hu : U ∈ g.us) :
    ((g.R ∩ U) ∩ C.frame.verts.toFinset).card ≤ 2*g.us.card := by
  rw [Finset.inter_comm (g.R ∩ U)]
  refine (ofVisits_prescribed_bound C.visits C.two_le (g.R ∩ U) ∅ C.classPos ?_).trans ?_
  · intro i hi w hw
    obtain ⟨hp, ha⟩ := Finset.mem_inter.mp hw
    obtain rfl := C.ordinary_port hi hp
    have hm := Finset.mem_sdiff.mp (g.cls.class_sub hu (Finset.mem_inter.mp ha).2)
    exact ((C.ordinary hi).2.elim (fun hn => hn hm.1) hm.2).elim
  · simp only [Finset.card_empty, zero_add]; have := C.classPos_card; omega

theorem localFrame : LocalFrame g C.frame := by
  refine ⟨Or.inl (C.long.trans (ofVisits_length_bounds _ _).1), C.same_class, ?_, ?_, ?_⟩
  · have := C.gap_count; unfold Region.K; omega
  · intro U hu; have := C.inner_forbidden U hu; unfold Region.K; omega
  · have := C.forbidden; unfold Region.K; omega

/-- Reindex arrivals by the preceding edge. Non-diagonality ensures that the two ends of
one lifted edge cannot make two charges at `w`. Thus we use at most one unit of incidence
per child edge occurrence, not a separate full budget for arrivals and departures. -/
theorem load_le_incidence (w : ℕ) : C.frame.load w ≤ Q.incidence w ↑(cycleEdges C.word) := by
  let hit (v : ℕ) : ℕ := if v = w then 1 else 0
  calc C.frame.load w = ∑ i ∈ C.visits.nontrivial, (hit (C.visits.arrive i) + hit (C.visits.depart i)) :=
         ofVisits_end_sum _ _ hit hit
       _ ≤ ∑ i, (hit (C.visits.arrive i) + hit (C.visits.depart i)) :=
         Finset.sum_le_sum_of_subset (Finset.subset_univ _)
       _ = ∑ i, (hit (C.visits.depart i) + hit (C.visits.arrive (next i))) := by
         rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_next (fun i => hit (C.visits.arrive i)), add_comm]
       _ = ∑ i, Q.incidence w {C.edge i} := by
         apply Finset.sum_congr rfl; intro i _
         have ne := Q.lift_nondiag _ (C.edge_mem i)
         rw [C.lift_edge, ed, Sym2.mk_isDiag_iff] at ne
         rw [incidence_singleton, C.lift_edge]
         simp only [hit, ed, Sym2.mem_iff]
         split_ifs <;> omega
       _ = Q.incidence w ↑(cycleEdges C.word) := by rw [cycleEdges_eq_sum, map_sum]

end ChildCycle
end EG184.QuotientData
