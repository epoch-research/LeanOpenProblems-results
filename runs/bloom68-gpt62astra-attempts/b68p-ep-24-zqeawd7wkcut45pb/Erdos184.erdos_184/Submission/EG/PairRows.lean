import Submission.EG.Triples

/-! Pair successive entries in the (duplicate-free) list of neighbors of a middle vertex. -/
namespace EG.Pairing

/-- The two regular ports of a contact pair. -/
def ports (t : Triple) : VSet := {t.a, t.b}

@[simp] theorem mem_ports {v : ℕ} {t : Triple} : v ∈ ports t ↔ v = t.a ∨ v = t.b := by
  simp [ports]

theorem port_edge {v : ℕ} {t : Triple} (hv : v ∈ ports t) : s(t.x,v) ∈ t.edges := by
  rcases mem_ports.mp hv with rfl | rfl
  · rw [Sym2.eq_swap (a := t.x) (b := t.a)]
    exact Finset.mem_insert_self ..
  · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

theorem edge_port {e : Edge} {t : Triple} (he : e ∈ t.edges) : ∃ v ∈ ports t, e = s(t.x,v) := by
  rcases Finset.mem_insert.mp he with rfl | he
  · exact ⟨t.a, by simp, Sym2.eq_swap⟩
  · exact ⟨t.b, by simp, Finset.mem_singleton.mp he⟩

structure Row (x : ℕ) (N : VSet) (J : Finset Triple) : Prop where
  valid : ∀ t ∈ J, t.x = x ∧ t.a ∈ N ∧ t.b ∈ N ∧ t.a ≠ t.b
  separate : (J : Set Triple).PairwiseDisjoint ports
  spare : ∃ R : VSet, R.card ≤ 1 ∧ ∀ v ∈ N, v ∈ R ∨ ∃ t ∈ J, v ∈ ports t

theorem Row.port_mem {x N J} (h : Row x N J) {t : Triple} (ht : t ∈ J) {v : ℕ}
    (hv : v ∈ ports t) : v ∈ N := by
  rcases mem_ports.mp hv with rfl | rfl
  · exact (h.valid _ ht).2.1
  · exact (h.valid _ ht).2.2.1

private def row (x : ℕ) : List ℕ → Finset Triple
  | a :: b :: vs => insert ⟨a, x, b⟩ (row x vs)
  | _ => ∅

private theorem list_row (x : ℕ) : ∀ (l : List ℕ), l.Nodup → Row x l.toFinset (row x l)
  | [], _ => by
    refine ⟨by simp [row], by simp [row], ∅, by simp, by simp⟩
  | [a], _ => by
    refine ⟨by simp [row], by simp [row], {a}, by simp, ?_⟩
    intro v hv
    exact .inl (by simpa using hv)
  | a :: b :: vs, hl => by
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hl
    obtain ⟨hb, hvs⟩ := List.nodup_cons.mp ht
    have ih := list_row x vs hvs
    have hab : a ≠ b := fun h => ha (List.mem_cons.mpr (.inl h))
    have hav : a ∉ vs := fun h => ha (List.mem_cons_of_mem _ h)
    refine ⟨?_, ?_, ?_⟩
    · intro t h
      rcases Finset.mem_insert.mp h with rfl | h
      · exact ⟨rfl, by simp, by simp, hab⟩
      · obtain ⟨hx, hu, hw, hn⟩ := ih.valid t h
        exact ⟨hx, by simp [List.mem_toFinset.mp hu], by simp [List.mem_toFinset.mp hw], hn⟩
    · rw [row, Finset.coe_insert]
      apply ih.separate.insert
      intro t ht _
      apply Finset.disjoint_left.mpr
      intro v hv hp
      have hv' := List.mem_toFinset.mp (ih.port_mem ht hp)
      rcases mem_ports.mp hv with rfl | rfl
      · exact hav hv'
      · exact hb hv'
    · obtain ⟨R, hR, hrest⟩ := ih.spare
      refine ⟨R, hR, fun v hv => ?_⟩
      simp only [List.mem_toFinset, List.mem_cons] at hv
      rcases hv with rfl | rfl | hv
      · exact .inr ⟨⟨_, x, _⟩, Finset.mem_insert_self .., mem_ports.mpr (.inl rfl)⟩
      · exact .inr ⟨⟨_, x, _⟩, Finset.mem_insert_self .., mem_ports.mpr (.inr rfl)⟩
      · rcases hrest v (List.mem_toFinset.mpr hv) with h | ⟨t, ht, hp⟩
        · exact .inl h
        · exact .inr ⟨t, Finset.mem_insert_of_mem ht, hp⟩

theorem exists_row (x : ℕ) (N : VSet) : ∃ J, Row x N J :=
  ⟨row x N.toList, by simpa using list_row x _ N.nodup_toList⟩

end EG.Pairing
