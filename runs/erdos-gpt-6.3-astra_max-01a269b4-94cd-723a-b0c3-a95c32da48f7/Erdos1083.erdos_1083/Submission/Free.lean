import Submission.Rank

/-! # Independence and rank in towers of subfields -/

namespace Erdos1083

open scoped Classical in
theorem vals_sum {K : Type} [Field K] {I J : Type} [Fintype I] [Fintype J]
    (x : I → K) (y : J → K) :
    vals (Sum.elim x y) = vals x ∪ vals y := by
  ext z
  simp [Sum.exists]

variable {K : Type} [Field K] {F G : Subfield K} {s t u v : Finset K}

theorem adj_mono (h : F ≤ G) (hst : s ⊆ t) : adj F s ≤ adj G t :=
  adj_le (h.trans (le_adj G t)) (fun _ hx ↦ mem_adj (hst hx))

theorem adj_eq (h : ∀ x ∈ s, x ∈ F) : adj F s = F :=
  le_antisymm (adj_le le_rfl h) (le_adj F s)

open scoped Classical in
theorem adj_map {L : Type} [Field L] (φ : K →+* L) (F : Subfield K) (s : Finset K) :
    (adj F s).map φ = adj (F.map φ) (s.image φ) := by
  apply le_antisymm
  · refine Subfield.map_le_iff_le_comap.mpr (adj_le ?_ ?_)
    · intro x hx
      exact Subfield.mem_comap.mpr (le_adj _ _ ((Subfield.map_mem_map φ).mpr hx))
    · intro x hx
      exact Subfield.mem_comap.mpr (mem_adj (Finset.mem_image_of_mem φ hx))
  · refine adj_le ((Subfield.gc_map_comap φ).monotone_l (le_adj F s)) ?_
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact (Subfield.map_mem_map φ).mpr (mem_adj hx)

theorem fixed_adj (φ : K →+* K) (h : ∀ x ∈ F, φ x = x) (hs : ∀ x ∈ s, φ x = x) :
    ∀ x ∈ adj F s, φ x = x := by
  have hle : adj F s ≤ φ.eqLocusField (RingHom.id K) := adj_le (fun x hx ↦ h x hx) hs
  exact fun _ hx ↦ hle hx

theorem adj_mem {I : Type} [Fintype I] (x : I → K) (i : I) : x i ∈ adj F (vals x) :=
  mem_adj ((mem_vals x _).mpr ⟨i, rfl⟩)

open scoped Classical in
theorem rk_subadd (F : Subfield K) (s t : Finset K) : rk F (s ∪ t) ≤ rk F s + rk F t := by
  rw [rk_union]
  exact add_le_add le_rfl (rk_anti (le_adj F s) t)

theorem rk_le_adj (h : ∀ x ∈ s, x ∈ adj F t) : rk F s ≤ rk F t :=
  rk_le fun x hx ↦ le_acl _ (h x hx)

open scoped Classical in
theorem rk_union_eq (h : ∀ x ∈ t, x ∈ acl (adj F s)) : rk F (s ∪ t) = rk F s := by
  rw [rk_union, rk_zero.mpr h, add_zero]

/-- If extending the base preserves the rank of `s`, it also preserves the rank of
any finite set algebraic over `s`. -/
theorem rk_base_change (h : F ≤ G) (hs : rk G s = rk F s)
    (h' : ∀ x ∈ t, x ∈ acl (adj F s)) : rk G t = rk F t := by
  classical
  refine le_antisymm (rk_anti h t) ?_
  have hle : rk F t + rk (adj F t) s ≤ rk G t + rk (adj F t) s := calc
    _ = rk F s := by rw [← rk_union, Finset.union_comm, rk_union_eq h']
    _ = rk G s := hs.symm
    _ ≤ rk G (t ∪ s) := rk_mono (Finset.subset_union_right ..)
    _ = rk G t + rk (adj G t) s := rk_union G t s
    _ ≤ _ := add_le_add le_rfl (rk_anti (adj_mono h (Finset.Subset.refl t)) s)
  exact Nat.le_of_add_le_add_right hle

theorem rk_adj_congr (h : acl (adj F s) = acl (adj F t)) (u : Finset K) :
    rk (adj F s) u = rk (adj F t) u := by
  rw [← rk_acl (adj F s), h, rk_acl]

theorem free_iff : Free F s t ↔ rk (adj F s) t = rk F t := by
  rw [Free, rk_union, Nat.add_left_cancel_iff]

theorem Free.symm (h : Free F s t) : Free F t s := by
  classical
  unfold Free at *
  rw [Finset.union_comm, h, Nat.add_comm]

theorem Free.mono (h : Free F s t) (hu : ∀ x ∈ u, x ∈ acl (adj F s))
    (hv : ∀ x ∈ v, x ∈ acl (adj F t)) : Free F u v := by
  have hsv : Free F s v := free_iff.mpr (rk_base_change (le_adj F s) (free_iff.mp h) hv)
  exact Free.symm (free_iff.mpr (rk_base_change (le_adj F v) (free_iff.mp hsv.symm) hu))

theorem Free.inter (h : Free F s t) {x : K} (hx : x ∈ acl (adj F s))
    (hy : x ∈ acl (adj F t)) : x ∈ acl F := by
  classical
  have hxx : Free F {x} {x} := h.mono (by simpa using hx) (by simpa using hy)
  rw [Free, Finset.union_self] at hxx
  have hz : rk F {x} = 0 := by omega
  exact rk_zero.mp hz x (Finset.mem_singleton_self x)

open scoped Classical in
theorem Free.map {L : Type} [Field L] (h : Free F s t) (φ : K →+* L) :
    Free (F.map φ) (s.image φ) (t.image φ) := by
  rw [Free, ← Finset.image_union, rk_map, rk_map, rk_map]
  exact h

end Erdos1083
