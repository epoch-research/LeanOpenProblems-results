import Submission.EG.Defs

/-! # Simultaneous greedy choice of spare arms

The induction processes all three colors in one pass. For a source `v`, the
old arms that could duplicate the new **unordered** edge come in two kinds:
those with source `v` (at most six) and those with chosen port `v` (at most
`K`). Full ports are counted separately by summing fibers over all colors.
-/
namespace EG.Arms

/-- `(i,v,b)` requests copy `b` of an arm from `v` into color `i`. -/
abbrev Slot := Fin 3 × ℕ × Fin 2

abbrev Slot.color (t : Slot) := t.1
abbrev Slot.source (t : Slot) := t.2.1

private def box (S : VSet) : Finset Slot := Finset.univ ×ˢ (S ×ˢ Finset.univ)

/-- The active slots: exactly two copies for each `v ∈ S \ U i`. -/
def slots (S : VSet) (U : Fin 3 → VSet) : Finset Slot :=
  (box S).filter (fun t => t.source ∉ U t.color)

@[simp] theorem mem_slots {S U t} : t ∈ slots S U ↔ t.source ∈ S \ U t.color := by
  simp [slots, box]

theorem card_slots_le (S : VSet) (U : Fin 3 → VSet) : (slots S U).card ≤ 6*S.card := calc
  _ ≤ (box S).card := Finset.card_filter_le ..
  _ = _ := by simp [box]; omega

/-- Outgoing demand at a vertex is bounded independently of the order of
processing (the six possible color/copy combinations). -/
theorem card_source_le (I : Finset Slot) (v : ℕ) : (I.filter (fun t => t.source = v)).card ≤ 6 := by
  have hs : I.filter (fun t => t.source = v) ⊆ box {v} := by
    intro t ht
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr
      ⟨Finset.mem_singleton.mpr (Finset.mem_filter.mp ht).2, Finset.mem_univ _⟩⟩
  simpa [box] using Finset.card_le_card hs

/-- The edge is deliberately unoriented even though the slot is oriented. -/
def armEdge (z : Slot → ℕ) (t : Slot) : Edge := s(t.source, z t)

/-- Multiplicity of `v` as a chosen port on the indicated domain. -/
def portLoad (I : Finset Slot) (z : Slot → ℕ) (v : ℕ) : ℕ :=
  (I.filter (fun t => z t = v)).card

/-- Partial or complete certificate; no conditions on entries outside `I`. -/
structure Picks (E : Edges) (U : Fin 3 → VSet) (I : Finset Slot) (z : Slot → ℕ) (K : ℕ) : Prop where
  neighbor : ∀ t ∈ I, z t ∈ nbr E t.source (U t.color)
  unique_edge : (I : Set Slot).InjOn (armEdge z)
  load : ∀ v, portLoad I z v ≤ K

private theorem available {E U I z K} (st : Picks E U I z K) (t : Slot) {m : ℕ}
    (hI : I.card ≤ m) (hK : 0 < K)
    (room : m / K + K + 6 < (nbr E t.source (U t.color)).card) :
    ∃ w ∈ nbr E t.source (U t.color), portLoad I z w < K ∧ ∀ u ∈ I, s(t.source,w) ≠ armEdge z u := by
  classical
  let A := nbr E t.source (U t.color)
  let full := A.filter fun v => K ≤ portLoad I z v
  let forward := (I.filter fun u => u.source = t.source).image z
  let back := (I.filter fun u => z u = t.source).image Slot.source
  have hf : full.card ≤ m / K := by
    apply (Nat.le_div_iff_mul_le hK).mpr
    calc
      full.card * K = ∑ _v ∈ full, K := by simp
      _ ≤ ∑ v ∈ full, portLoad I z v := Finset.sum_le_sum fun _ hv => (Finset.mem_filter.mp hv).2
      _ = (I.filter fun u => z u ∈ full).card := Finset.sum_card_fiberwise_eq_card_filter ..
      _ ≤ I.card := Finset.card_filter_le ..
      _ ≤ m := hI
  have hfwd : forward.card ≤ 6 := Finset.card_image_le.trans (card_source_le I t.source)
  have hback : back.card ≤ K := Finset.card_image_le.trans (st.load t.source)
  have hroom : (full ∪ (forward ∪ back)).card < A.card := by
    have := Finset.card_union_le full (forward ∪ back)
    have := Finset.card_union_le forward back
    change _ < A.card at room
    omega
  obtain ⟨w, hw, hfree⟩ := Finset.exists_mem_notMem_of_card_lt_card hroom
  refine ⟨w, hw, lt_of_not_ge (fun h => hfree (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw,h⟩))), ?_⟩
  intro u hu he
  apply hfree
  apply Finset.mem_union_right full
  rcases Sym2.eq_iff.mp he with ⟨hv, hwz⟩ | ⟨hv, hws⟩
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hu,hv.symm⟩, hwz.symm⟩)
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hu,hv.symm⟩, hws.symm⟩)

private theorem Picks.install {E U I z K} (st : Picks E U I z K) {t : Slot} (ht : t ∉ I) {w : ℕ}
    (hw : w ∈ nbr E t.source (U t.color)) (room : portLoad I z w < K)
    (fresh : ∀ u ∈ I, s(t.source,w) ≠ armEdge z u) : ∃ z', Picks E U (insert t I) z' K := by
  classical
  let z' := Function.update z t w
  have newZ : z' t = w := Function.update_self ..
  have oldZ {u} (hu : u ∈ I) : z' u = z u := Function.update_of_ne (show u ≠ t from fun h => ht (h ▸ hu)) ..
  have newE : armEdge z' t = s(t.source,w) := by rw [armEdge, newZ]
  have oldE {u} (hu : u ∈ I) : armEdge z' u = armEdge z u := by rw [armEdge, oldZ hu]; rfl
  refine ⟨z', ?_, ?_, ?_⟩
  · intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · rwa [newZ]
    · rw [oldZ hu]; exact st.neighbor u hu
  · intro a ha b hb he
    rcases Finset.mem_insert.mp ha with hat | haI
    · subst a
      rcases Finset.mem_insert.mp hb with hbt | hbI
      · exact hbt.symm
      · exact (fresh b hbI (newE.symm.trans (he.trans (oldE hbI)))).elim
    · rcases Finset.mem_insert.mp hb with hbt | hbI
      · subst b; exact (fresh a haI (newE.symm.trans (he.symm.trans (oldE haI)))).elim
      · exact st.unique_edge haI hbI ((oldE haI).symm.trans (he.trans (oldE hbI)))
  · intro v
    have hf : (I.filter fun u => z' u = v) = I.filter fun u => z u = v :=
      Finset.filter_congr fun _ hu => by rw [oldZ hu]
    rw [portLoad, Finset.filter_insert, hf, newZ]
    split_ifs with he
    · subst v
      rw [Finset.card_insert_of_notMem (fun h => ht (Finset.mem_filter.mp h).1)]
      exact room
    · exact st.load v

/-- Finite greedy theorem, usable with any integral cap for which enough
neighbors survive. Neither disjointness of the colors nor expansion is
needed for the choice itself. -/
theorem choose_ports (E : Edges) (S : VSet) (U : Fin 3 → VSet) {K : ℕ} (hK : 0 < K)
    (room : ∀ i v, v ∈ S \ U i → 6*S.card / K + K + 6 < (nbr E v (U i)).card) :
    ∃ z : Slot → ℕ, Picks E U (slots S U) z K := by
  classical
  refine Finset.induction_on' (motive := fun I => ∃ z, Picks E U I z K) (slots S U) ?_ ?_
  · exact ⟨fun _ => 0, by simp, by simp [Set.InjOn], by simp [portLoad]⟩
  · intro t I ht hsub hnew ih
    obtain ⟨z, st⟩ := ih
    obtain ⟨w, hw, hload, hfresh⟩ := available st t ((Finset.card_le_card hsub).trans (card_slots_le S U))
      hK (room t.color t.source (mem_slots.mp ht))
    exact st.install hnew hw hload hfresh

end EG.Arms
