import Submission.BoundedGeneric

/-!
# Selecting coordinates from distinct tagged copies

The tag contributes at most a factor of two to the number of candidate vectors. At each
step we remove the already selected indices and adjoin a coordinate of an unused vector.
-/

namespace Erdos571.LB

/-- Forget which of the two copies contains a point. -/
def coords {X : Type*} : X ⊕ X → X := Sum.elim id id

private theorem card_le_twice_image_coords {X : Type*} [DecidableEq X] (s : Finset (X ⊕ X)) :
    s.card ≤ 2 * (s.image coords).card := by
  have h : s ⊆ (s.image coords).disjSum (s.image coords) := by
    rintro (x | x) hx
    · exact Finset.inl_mem_disjSum.mpr (Finset.mem_image_of_mem coords hx)
    · exact Finset.inr_mem_disjSum.mpr (Finset.mem_image_of_mem coords hx)
  simpa only [Finset.card_disjSum, two_mul] using Finset.card_le_card h

/-- The newly adjoined coordinate (`none`) is the first of the selected coordinates. -/
private def newFirst (σ : Type) (n : ℕ) : σ ⊕ Fin (n + 1) ≃ Option (σ ⊕ Fin n) where
  toFun := Sum.elim (fun x ↦ some (.inl x)) (Fin.cases none (fun i ↦ some (.inr i)))
  invFun := fun o ↦ o.elim (.inr 0) (Sum.elim Sum.inl (fun i ↦ .inr i.succ))
  left_inv
    | .inl _ => rfl
    | .inr i => by cases i using Fin.cases <;> rfl
  right_inv
    | none | some (.inl _) | some (.inr _) => rfl

/-- From sufficiently many distinct tagged vectors one can select `L` different indices and
one coordinate of each, preserving bounded-degree genericity together with the old tuple.
The bound is independent of the extension field `K` and of both input tuples. -/
theorem select_coords (F σ : Type) [Field F] [Finite F] [Finite σ] (D b L : ℕ) :
    ∃ B : ℕ, ∀ {K : Type} [Field K] [Algebra F K] {p : ℕ}
      (v : Fin p ↪ ((Fin b → K) ⊕ (Fin b → K))) (c : σ → K), B ≤ p →
      Erdos571.GenericUpTo F D c → ∃ e : Fin L ↪ Fin p, ∃ j : Fin L → Fin b,
        GenericUpTo F D (Sum.elim c (fun i ↦ coords (v (e i)) (j i))) := by
  classical
  induction L with
  | zero =>
    refine ⟨0, ?_⟩
    intro K _ _ p v c _ hc
    refine ⟨Fin.castLEEmb (Nat.zero_le p), Fin.elim0, ?_⟩
    let E := Equiv.sumEmpty σ (Fin 0)
    convert hc.comp_injective E E.injective using 1
    funext z
    rcases z with x | i
    · rfl
    · exact i.elim0
  | succ n ih =>
    obtain ⟨B, hB⟩ := ih
    let _ := Fintype.ofFinite σ
    let q := genericBound F (Option (σ ⊕ Fin n)) D ^ b
    refine ⟨max B (n + 2 * q + 1), ?_⟩
    intro K _ _ p v c hp hc
    obtain ⟨e, j, hg⟩ := hB v c ((le_max_left ..).trans hp) hc
    let s : Finset (Fin p) := Finset.univ \ Finset.univ.map e
    have hsc : s.card = p - n := by
      simp [s, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    have htag := card_le_twice_image_coords (s.map v)
    rw [Finset.card_map, hsc] at htag
    have hq : q < ((s.map v).image coords).card := by
      have := (le_max_right ..).trans hp
      omega
    obtain ⟨w, hw, k, hk⟩ := hg.exists_coord_of_lt_card _ hq
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ht
    have hfresh : i ∉ Set.range e := by
      rintro ⟨a, rfl⟩
      exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_map.mpr ⟨a, Finset.mem_univ _, rfl⟩)
    let e' : Fin (n + 1) ↪ Fin p :=
      ⟨Fin.cons i e, Fin.cons_injective_of_injective hfresh e.injective⟩
    refine ⟨e', Fin.cons k j, ?_⟩
    convert hk.comp_injective (newFirst σ n) (newFirst σ n).injective using 1
    funext z
    rcases z with x | a
    · rfl
    · cases a using Fin.cases <;> rfl

end Erdos571.LB
