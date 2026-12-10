import Submission.SplitWords

/-! # Two descents on a simple cycle in a bipartite graph

On a simple word of length at least three, the vertex two steps after `x`
differs from `x`. It lies in the same class of the cut. Thus the largest
vertex of each of the two classes is the source of a strict descent.
-/

namespace EG.Split

variable {V : Type*}

/-- In a loopless bipartite graph, a nonempty closed trail with distinct
edges cannot have fewer than four vertices (counted with multiplicity). -/
theorem four_le_length [LinearOrder V] {U : Finset V} {E : ES V} (hG : Good U E) {S : Finset V}
    (hS : ∀ a b : V, s(a,b) ∈ E → (a ∈ S ↔ b ∉ S))
    (w : List V) (hne : w ≠ []) (hn : (ring w).Nodup) (he : ∀ e ∈ ring w, e ∈ E) :
    4 ≤ w.length := by
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩
  · contradiction
  · exact ((hG a a (he _ (by simp [ring, links]))).1 rfl).elim
  · change [s(a,b), s(b,a)].Nodup at hn
    exact ((List.nodup_cons.mp hn).1 (List.mem_singleton.mpr Sym2.eq_swap)).elim
  · have h₁ := hS a b (he _ (by simp [ring, links]))
    have h₂ := hS b c (he _ (by simp [ring, links]))
    have h₃ := hS c a (he _ (by simp [ring, links]))
    tauto
  · simp

private theorem rotate_at {w : List V} {a : V} (ha : a ∈ w) (hl : 3 ≤ w.length) :
    ∃ b c : V, ∃ t : List V, w.IsRotated (a :: b :: c :: t) := by
  obtain ⟨p, r, rfl⟩ := List.append_of_mem ha
  have h : (p ++ a :: r).IsRotated (a :: (r ++ p)) := List.isRotated_append
  have hlen : 3 ≤ (a :: (r ++ p)).length := h.perm.length_eq ▸ hl
  rcases ht : r ++ p with _ | ⟨b, _ | ⟨c, t⟩⟩
  · simp [ht] at hlen
  · simp [ht] at hlen
  · exact ⟨b, c, t, ht ▸ h⟩

/-- Read two successive edges starting at any chosen vertex. -/
private theorem steps {w : List V} (hn : w.Nodup) (hl : 3 ≤ w.length) {a : V} (ha : a ∈ w) :
    ∃ b c : V, b ∈ w ∧ c ∈ w ∧ c ≠ a ∧ s(a,b) ∈ ring w ∧ s(b,c) ∈ ring w ∧
      (a,c) ∈ chords Prod.mk w 2 := by
  obtain ⟨b, c, t, hr⟩ := rotate_at ha hl
  refine ⟨b, c, hr.perm.symm.subset (by simp), hr.perm.symm.subset (by simp), ?_,
    (ring_perm hr).symm.subset (by simp [ring, links]),
    (ring_perm hr).symm.subset (by simp [ring, links]),
    (chords_perm hr Prod.mk 2).symm.subset (by simp [chords, List.rotate_cons_succ])⟩
  have head_not_mem := (List.nodup_cons.mp (hr.nodup_iff.mp hn)).1
  rintro rfl
  exact head_not_mem (by simp)

/-- Each of the two step-two subsequences contains a descent: choose the
largest vertex on each side of the cut. -/
theorem two_le_desc [LinearOrder V] {w : List V} (hn : w.Nodup) (hl : 3 ≤ w.length) (S : Finset V)
    (halt : ∀ a b : V, s(a,b) ∈ ring w → (a ∈ S ↔ b ∉ S)) : 2 ≤ desc w := by
  classical
  let drops := (chords Prod.mk w 2).filter down
  have find_drop (a : V) (ha : a ∈ w) : ∃ p ∈ drops, (p.1 ∈ S ↔ a ∈ S) := by
    let F := w.toFinset.filter fun x => (x ∈ S ↔ a ∈ S)
    have memF (x : V) : x ∈ F ↔ x ∈ w ∧ (x ∈ S ↔ a ∈ S) := by simp [F]
    have hF : F.Nonempty := ⟨a, (memF a).2 ⟨ha, Iff.rfl⟩⟩
    let x := F.max' hF
    have hx := (memF x).1 (F.max'_mem hF)
    obtain ⟨y, z, _, hzw, hne, hxy, hyz, hj⟩ := steps hn hl hx.1
    have h₁ := halt x y hxy
    have h₂ := halt y z hyz
    have hzx : z ∈ S ↔ x ∈ S := by tauto
    have hzF := (memF z).2 ⟨hzw, hzx.trans hx.2⟩
    have hlt : z < x := lt_of_le_of_ne (F.le_max' z hzF) hne
    exact ⟨(x,z), List.mem_filter.mpr ⟨hj, by simpa [down] using hlt⟩, hx.2⟩
  obtain ⟨a, ha⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0 < w.length)
  obtain ⟨b, _, hb, _, _, he, _, _⟩ := steps hn hl ha
  obtain ⟨p, hp, hc⟩ := find_drop a ha
  obtain ⟨q, hq, hc'⟩ := find_drop b hb
  have hne : p ≠ q := by
    rintro rfl
    have := halt a b he
    tauto
  have hcard : 1 < drops.toFinset.card := Finset.one_lt_card.mpr
    ⟨p, List.mem_toFinset.mpr hp, q, List.mem_toFinset.mpr hq, hne⟩
  rw [desc_chords, List.countP_eq_length_filter]
  exact (show 2 ≤ drops.toFinset.card from hcard).trans drops.toFinset_card_le

end EG.Split
