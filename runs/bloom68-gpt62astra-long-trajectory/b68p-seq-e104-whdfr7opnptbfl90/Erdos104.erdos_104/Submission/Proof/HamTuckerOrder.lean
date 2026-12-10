import Submission.Proof.HamTuckerParity

/-! # Ordering the labels on a flag

One last coning subdivision selects a vertex of maximal (unsigned) color in
 each face. The colors along each resulting tuple are therefore nonincreasing.
If equal colors have equal signs, alternating signs require distinct colors.
-/
namespace HamPartition.Chain
noncomputable section
variable {α : Type*} {m n : ℕ}

private def peak (q : Fin (n+1) → Fin m) : Fin (n+1) :=
  (Finset.univ.exists_max_image q Finset.univ_nonempty).choose

private theorem le_peak (q : Fin (n+1) → Fin m) (i : Fin (n+1)) : q i ≤ q (peak q) :=
  (Finset.univ.exists_max_image q Finset.univ_nonempty).choose_spec.2 i (Finset.mem_univ _)

private def top (color : α → Fin m) : Apex α α := fun _ s => s (peak (color ∘ s))

private theorem top_equiv (color : α → Fin m) (a : α → α) (h : ∀ x, color (a x) = color x)
    (k : ℕ) (s : Tup α (k+1)) : top color k (a ∘ s) = a (top color k s) := by
  have e : color ∘ (a ∘ s) = color ∘ s := funext fun _ => h _
  simp [top, e]

private theorem top_vertices (color : α → Fin m) (s : Tup α n) :
    Carr (All fun x => ∃ i, x = s i) (refine (top color) n (gen s)) :=
  refine_all (top color) (P := fun x => ∃ i, x = s i) (Q := fun x => ∃ i, x = s i) (fun _ _ hs => hs _) s (fun i => ⟨i, rfl⟩)

private theorem top_ordered (color : α → Fin m) (s : Tup α n) :
    Carr (fun t => Antitone (color ∘ t)) (refine (top color) n (gen s)) := by
  induction n with
  | zero => rw [refine_zero_gen]; exact carr_gen (fun {i} => i.elim0)
  | succ n ih =>
    rw [refine_succ_gen]
    refine carr_map (cone _) (carr_map (refine _ n) (carr_bd_gen s) (Q := fun t =>
      Antitone (color ∘ t) ∧ All (fun x => color x ≤ color (top color n s)) t) ?_) ?_
    · intro u hu
      apply (ih u).and
      refine (top_vertices color u).mono ?_
      intro t ht i
      obtain ⟨j, e⟩ := ht i
      obtain ⟨l, e'⟩ := hu j
      rw [e,e']; exact le_peak (color ∘ s) l
    · intro u hu
      rw [extend_gen]
      apply carr_gen
      intro i j hij
      cases i using Fin.cases with
      | zero => cases j using Fin.cases with
                | zero => rfl
                | succ j => exact hu.2 j
      | succ i => cases j using Fin.cases with
                  | zero => exact False.elim (by have := Fin.pos_iff_ne_zero.mpr (Fin.succ_ne_zero i); exact this.not_ge hij)
                  | succ j => exact hu.1 (Fin.succ_le_succ_iff.mp hij)

private theorem alt_head (sign : α → Bool) (s : Tup α (n+1)) (b : Bool)
    (h : altVal sign (n+1) b s ≠ 0) : sign (s 0) = b ∧ altVal sign n (!b) (Fin.tail s) ≠ 0 := by
  by_cases e : sign (s 0) = b
  · exact ⟨e, by simpa [altVal, e] using h⟩
  · simp [altVal, e] at h

private theorem alt_adj (sign : α → Bool) (s : Tup α (n+1)) (b : Bool)
    (h : altVal sign _ b s ≠ 0) (i : Fin n) : sign (s i.succ) ≠ sign (s i.castSucc) := by
  induction n generalizing b with
  | zero => exact i.elim0
  | succ n ih =>
    obtain ⟨h0, ht⟩ := alt_head sign s b h
    cases i using Fin.cases with
    | zero =>
      have ht0 := (alt_head sign (Fin.tail s) (!b) ht).1
      change sign (s (Fin.succ 0)) ≠ sign (s 0)
      change sign (s (Fin.succ 0)) = !b at ht0
      rw [ht0, h0]; cases b <;> decide
    | succ i => exact ih (Fin.tail s) (!b) ht i

/-- A compatible signed coloring of all top simplices of such a flag needs at
least `m+1` colors. Compatibility here is simplex-wise, not just on edges of
some separate geometric triangulation. -/
theorem flag_obstruction {a : α → α} (F : Flag α a) (color : α → Fin m) (sign : α → Bool)
    (hc : ∀ x, color (a x) = color x)
    (hs : ∀ j ≤ m, Carr (All fun x => sign (a x) = ! sign x) (F.chain (j+1)))
    (hcompat : Carr (fun s => ∀ i j, color (s i) = color (s j) → sign (s i) = sign (s j))
      (F.chain (m+1))) : False := by
  let G := F.sub (top color) (top_equiv color a hc)
  have hodd := G.alternating sign m (fun j hj => carr_map (refine _ _) (hs j hj) (fun s ht =>
    refine_all _ (fun _ _ hv => hv _) s ht))
  have hzero (b : Bool) : alt sign _ b (G.chain (m+1)) = 0 := by
    refine eval_eq_on (alt sign _ b) 0 (c := G.chain (m+1)) ((carr_map (refine (top color) _)
      hcompat (Q := fun t => Antitone (color ∘ t) ∧
        ∀ i j, color (t i) = color (t j) → sign (t i) = sign (t j)) ?_)) ?_
    · intro s hs'
      apply (top_ordered color s).and
      refine (top_vertices color s).mono ?_
      intro t hv i j
      obtain ⟨i',ei⟩ := hv i
      obtain ⟨j',ej⟩ := hv j
      rw [ei,ej]; exact hs' i' j'
    · intro s ht
      simp only [extend_gen, LinearMap.zero_apply]
      by_contra hn
      have hi : StrictAnti (color ∘ s) := Fin.strictAnti_iff_succ_lt.mpr fun i =>
        lt_of_le_of_ne (ht.1 (Fin.castSucc_le_succ i)) (fun e => alt_adj sign s b hn i (ht.2 _ _ e))
      have le := Fintype.card_le_of_injective _ hi.injective
      simp at le
  rw [hzero, hzero, add_zero] at hodd
  exact zero_ne_one hodd

end
end HamPartition.Chain
