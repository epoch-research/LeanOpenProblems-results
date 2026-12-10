import Submission.EG.Triples

/-! # Cyclic link requests

There is exactly one request per occurrence `i : ↥I`. Its end ports belong to
`i` and the cyclic successor of `i` in the same packet. At a fixed vertex,
charge an end to the triple contributing that port, not necessarily the triple
indexing the request.
-/
namespace EG.Packets

variable {I : Finset Triple} {pkt : Triple → ℕ} {B : VSet} {m D : ℕ}

def members (I : Finset Triple) (pkt : Triple → ℕ) (k : ℕ) : Finset I :=
  Finset.univ.filter fun i => pkt i.val = k

@[simp] theorem mem_members {i : I} {k : ℕ} : i ∈ members I pkt k ↔ pkt i.val = k := by
  simp [members]

/-- An ordering chosen separately for each packet. -/
noncomputable def order (I : Finset Triple) (pkt : Triple → ℕ) (k : ℕ) : List I :=
  (members I pkt k).toList

@[simp] theorem mem_order {i : I} {k : ℕ} : i ∈ order I pkt k ↔ pkt i.val = k := by
  simp [order]

theorem nodup_order (I : Finset Triple) (pkt : Triple → ℕ) (k : ℕ) :
    (order I pkt k).Nodup := Finset.nodup_toList _

noncomputable def successor (pkt : Triple → ℕ) (i : I) : I :=
  (order I pkt (pkt i.val)).formPerm i

theorem successor_key (pkt : Triple → ℕ) (i : I) : pkt (successor pkt i).val = pkt i.val :=
  mem_order.mp (List.formPerm_apply_mem_of_mem (mem_order.mpr (rfl : pkt i.val = pkt i.val)))

theorem successor_injective (I : Finset Triple) (pkt : Triple → ℕ) :
    Function.Injective (successor (I := I) pkt) := by
  intro i j he
  have hk : pkt i.val = pkt j.val := (successor_key pkt i).symm.trans
    ((congrArg (fun t : I => pkt t.val) he).trans (successor_key pkt j))
  unfold successor at he
  rw [hk] at he
  exact (order I pkt (pkt j.val)).formPerm.injective he

theorem successor_surjective (I : Finset Triple) (pkt : Triple → ℕ) :
    Function.Surjective (successor (I := I) pkt) :=
  Finite.surjective_of_injective (successor_injective I pkt)

noncomputable def request (pkt : Triple → ℕ) (i : I) : Route.Request where
  x := i.val.b
  y := (successor pkt i).val.a
  packet := pkt i.val
  extra := ∅

@[simp] theorem mem_ends {v : ℕ} {i : I} :
    v ∈ (request pkt i).ends ↔ v = i.val.b ∨ v = (successor pkt i).val.a := by
  simp [Route.Request.ends, request]

/-- A shared vertex identifies two triples of the same packet. This applies
also to middles. -/
theorem eq_of_vertex (data : PacketData I pkt B m D) {i j : I} {v : ℕ}
    (hk : pkt i.val = pkt j.val) (hi : v ∈ i.val.verts) (hj : v ∈ j.val.verts) : i = j := by
  by_contra hne
  exact Finset.disjoint_left.mp (data.packet_disj _ i.prop _ j.prop
    (Subtype.val_injective.ne hne) hk) hi hj

/-- Even for the one-triple packet the two requested terminals differ. -/
theorem ends_ne (data : PacketData I pkt B m D) (i : I) : i.val.b ≠ (successor pkt i).val.a := by
  intro he
  have hi : i = successor pkt i := eq_of_vertex data (successor_key pkt i).symm
    (show i.val.b ∈ i.val.verts by simp [Triple.verts]) (by rw [he]; simp [Triple.verts])
  rw [← hi] at he
  exact (data.vertex_ok i.val i.prop).2.2.2 he.symm

private noncomputable def charge (pkt : Triple → ℕ) (v : ℕ) (i : I) : I :=
  if v = i.val.b then i else successor pkt i

private theorem charge_port {v : ℕ} {i : I} (h : v ∈ (request pkt i).ends) :
    v = (charge pkt v i).val.a ∨ v = (charge pkt v i).val.b := by
  by_cases hb : v = i.val.b
  · simp [charge, hb]
  · rw [charge, if_neg hb]
    exact .inl ((mem_ends.mp h).resolve_left hb)

private theorem charge_key (v : ℕ) (i : I) : pkt (charge pkt v i).val = pkt i.val := by
  unfold charge
  split
  · rfl
  · exact successor_key pkt i

/-- A fixed triple port is used by only one request: its `b` port is used by
its own request, and its `a` port by its unique predecessor. The two cases
cannot clash since the two ports differ. -/
private theorem eq_of_charge (data : PacketData I pkt B m D) {v : ℕ} {i j : I}
    (hi : v ∈ (request pkt i).ends) (hj : v ∈ (request pkt j).ends)
    (he : charge pkt v i = charge pkt v j) : i = j := by
  by_cases hbi : v = i.val.b <;> by_cases hbj : v = j.val.b
  · simpa only [charge, if_pos hbi, if_pos hbj] using he
  · have he' : i = successor pkt j := by simpa only [charge, if_pos hbi, if_neg hbj] using he
    have ha : v = i.val.a := he' ▸ (mem_ends.mp hj).resolve_left hbj
    exact ((data.vertex_ok _ i.prop).2.2.2 (ha.symm.trans hbi)).elim
  · have he' : successor pkt i = j := by simpa only [charge, if_neg hbi, if_pos hbj] using he
    have ha : v = j.val.a := he' ▸ (mem_ends.mp hi).resolve_left hbi
    exact ((data.vertex_ok _ j.prop).2.2.2 (ha.symm.trans hbj)).elim
  · apply successor_injective I pkt
    simpa only [charge, if_neg hbi, if_neg hbj] using he

/-- The request load at *each* vertex is bounded by the number of triple
incidences there, without the factor two from bounding the two ports separately. -/
theorem terminal_load_le (data : PacketData I pkt B m D) (v : ℕ) :
    Route.load (request (I := I) pkt) Finset.univ v ≤ (I.filter fun t => v = t.a ∨ v = t.b).card := by
  apply Finset.card_le_card_of_injOn (fun i : I => (charge pkt v i).val)
  · intro i hi
    exact Finset.mem_filter.mpr ⟨(charge pkt v i).prop, charge_port (Finset.mem_filter.mp hi).2⟩
  · intro i hi j hj he
    exact eq_of_charge data (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 (Subtype.ext he)

/-- All the hypotheses of indexed routing on the entire packet family. -/
theorem demand (data : PacketData I pkt B m D) :
    Route.Demand (request (I := I) pkt) B m D D 0 := by
  constructor
  · simpa using data.card
  · intro i v hv
    rcases mem_ends.mp hv with rfl | rfl
    · exact (data.vertex_ok _ i.prop).2.1
    · exact (data.vertex_ok _ (successor pkt i).prop).1
  · exact fun v hv => (terminal_load_le data v).trans (data.load v hv)
  · intro k
    apply le_trans ?_ (data.packet_size k)
    exact Finset.card_le_card_of_injOn Subtype.val (fun i hi =>
      Finset.mem_filter.mpr ⟨i.prop, (Finset.mem_filter.mp hi).2⟩) Subtype.val_injective.injOn
  · intro i j hn hk
    apply Finset.disjoint_left.mpr
    intro v hi hj
    have hver {t : I} (ht : v ∈ (request pkt t).ends) : v ∈ (charge pkt v t).val.verts := by
      simp only [Triple.verts, Finset.mem_insert, Finset.mem_singleton]
      exact (charge_port ht).imp_right Or.inr
    have he := eq_of_vertex data ((charge_key v i).trans (hk.trans (charge_key v j).symm))
      (hver hi) (hver hj)
    exact hn (eq_of_charge data hi hj he)
  · intro i; simp [request]

end EG.Packets
