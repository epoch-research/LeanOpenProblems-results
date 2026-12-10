import Submission.Router184Layers

/-! # Exclusions for one greedy routing request -/

namespace EG184.Routing.RouterConstruction

set_option exponentiation.threshold 4100

variable {V : Type*} {F : Finset (Sym2 V)}

/-- No loop-freeness assumption on the previously used edge set is needed:
`adj` in ClusterDefs' interface always omits the vertex itself. -/
theorem mem_used_adj {v w : V} : w ∈ adj F v ↔ s(v,w) ∈ F ∧ v ≠ w := by
  classical
  simp only [adj, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_erase, Sym2.mem_toFinset]
  constructor
  · rintro ⟨e, ⟨he,hv⟩,hne,hw⟩
    exact ⟨(Sym2.mem_and_mem_iff hne.symm).mp ⟨hv,hw⟩ ▸ he, hne.symm⟩
  · rintro ⟨he,hne⟩
    exact ⟨_, ⟨he, Sym2.mem_mk_left _ _⟩, hne.symm, Sym2.mem_mk_right _ _⟩

/-- Count incidences: distinct neighbors give distinct incident edges,
whereas an edge can be charged by at most two heavy vertices. -/
private theorem heavy_bound {M : Finset V} {s : ℕ} (hs : 0 < s) (hF : F.card ≤ s^1200)
    (hM : ∀ v ∈ M, s^800 ≤ (adj F v).card) : M.card ≤ 2 * s^400 := by
  classical
  let inc (v : V) (e : Sym2 V) := v ∈ e
  have lo (v : V) (hv : v ∈ M) : s^800 ≤ (F.bipartiteAbove inc v).card := by
    apply (hM v hv).trans
    exact Finset.card_le_card_of_injOn (fun w : V ↦ s(v,w))
      (fun w hw ↦ (Finset.mem_bipartiteAbove inc).mpr ⟨(mem_used_adj.mp hw).1, Sym2.mem_mk_left _ _⟩)
      (fun _ _ _ _ h ↦ Sym2.congr_right.mp h)
  have hi (e : Sym2 V) (_ : e ∈ F) : (M.bipartiteBelow inc e).card ≤ 2 := by
    have hsub : M.bipartiteBelow inc e ⊆ e.toFinset := fun _ hx ↦
      Sym2.mem_toFinset.mpr ((Finset.mem_bipartiteBelow inc).mp hx).2
    apply (Finset.card_le_card hsub).trans
    rw [Sym2.card_toFinset]; split <;> decide
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hs 800)
  calc
    M.card * s^800 ≤ F.card * 2 := Finset.card_mul_le_card_mul inc lo hi
    _ ≤ s^1200 * 2 := Nat.mul_le_mul_right _ hF
    _ = 2 * s^400 * s^800 := by rw [mul_comm (s^1200), mul_assoc, ← pow_add]

/-- Avoid all used neighbors of both terminals and all heavy vertices of
the core. Even at a light current vertex there is room to exclude its
used neighbors in addition to this common forbidden set. -/
theorem exists_forbidden {s : ℕ} (hs : 10 ≤ s) (C : Finset V) {x y : V} (hF : F.card ≤ s^1200)
    (hx : (adj F x).card ≤ s^800) (hy : (adj F y).card ≤ s^800) :
    ∃ B : Finset V, adj F x ⊆ B ∧ adj F y ⊆ B ∧
      (∀ v ∈ C, v ∉ B → (adj F v).card ≤ s^800) ∧ B.card + s^800 < s^860 := by
  classical
  let M := C.filter fun v ↦ s^800 < (adj F v).card
  let B := (adj F x ∪ adj F y) ∪ M
  have hM : M.card ≤ 2 * s^400 := heavy_bound (by omega) hF
    (fun v hv ↦ ((Finset.mem_filter.mp hv).2 : s^800 < (adj F v).card).le)
  have hnear := (Finset.card_union_le (adj F x) (adj F y)).trans (Nat.add_le_add hx hy)
  have hB := (Finset.card_union_le (adj F x ∪ adj F y) M).trans (Nat.add_le_add hnear hM)
  refine ⟨B, Finset.subset_union_left.trans Finset.subset_union_left,
    Finset.subset_union_right.trans Finset.subset_union_left, ?_, ?_⟩
  · intro v hv hfree
    exact le_of_not_gt fun h ↦ hfree (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv,h⟩))
  · have hpow : s^400 ≤ s^800 := Nat.pow_le_pow_right (by omega) (by decide)
    have hslack : 5 * s^800 < s^860 := mul_pow_lt (by omega) (by omega) (by decide)
    change (adj F x ∪ adj F y ∪ M).card + s^800 < s^860
    omega

end EG184.Routing.RouterConstruction
