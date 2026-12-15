import Submission.Coloring
import FormalConjecturesForMathlib.Combinatorics.AP.Basic

/-!
# Passing to the set formulation of arithmetic progressions

We also need the finiteness direction of van der Waerden's theorem: the infimum in the
question is taken in `ℕ`, so a lower bound requires knowing that the set is nonempty.
For this we apply finite Hales–Jewett to the map taking a word to one plus its digit sum.
-/

namespace E138
open Finset Combinatorics

/-- Every sufficiently long interval forces a progression; here we only need one such
interval for each `k`. -/
theorem finite_vdw (k : ℕ) :
    ∃ N : ℕ, ∀ f : Finset.Icc 1 N → Fin 2, ContainsMonoAPofLength f k := by
  classical
  obtain ⟨ι, _, hj⟩ := Line.exists_mono_in_high_dimension (Fin k) (Fin 2)
  let N := 1 + Fintype.card ι * k
  let point : (ι → Fin k) → Finset.Icc 1 N := fun v =>
    ⟨1 + ∑ i, (v i).val, mem_Icc.mpr ⟨Nat.le_add_right .., by
      apply Nat.add_le_add_left
      simpa [nsmul_eq_mul] using univ.sum_le_card_nsmul (fun i => (v i).val) k
        (fun i _ => (v i).isLt.le)⟩⟩
  refine ⟨N, fun f => ?_⟩
  obtain ⟨l,c,hc⟩ := hj (fun v => f (point v))
  let s := univ.filter (fun i => l.idxFun i = none)
  let a := 1 + ∑ i ∈ sᶜ, ((l.idxFun i).map Fin.val).getD 0
  have hs : 0 < #s := by
    obtain ⟨i,hi⟩ := l.proper
    exact card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  let P : Fin k → Finset.Icc 1 N := fun t => point (l t)
  have hP (t : Fin k) : (P t).val = a + t.val * #s := by
    have hw : ∑ i ∈ s, (l t i).val = #s * t.val := by
      calc
        _ = ∑ _i ∈ s, t.val := by
          exact sum_congr rfl fun i hi => congrArg Fin.val (l.apply_none _ _ (mem_filter.mp hi).2)
        _ = _ := by simp
    have hf : ∑ i ∈ sᶜ, (l t i).val = ∑ i ∈ sᶜ, ((l.idxFun i).map Fin.val).getD 0 := by
      apply sum_congr rfl
      intro i hi
      have hn : l.idxFun i ≠ none := fun he =>
        mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _, he⟩)
      obtain ⟨v,hv⟩ := Option.ne_none_iff_exists.mp hn
      rw [Line.apply_some hv.symm, ← hv]
      rfl
    change 1 + ∑ i, (l t i).val = _
    rw [← sum_add_sum_compl s, hw, hf]
    unfold a
    ring
  refine ⟨c, Set.range P, ⟨a, #s, ?_⟩, ?_⟩
  · have hset : ((fun m => m.val) '' Set.range P) =
        (fun n : ℕ => a + n * #s) '' {n | n < k} := by
      ext m
      constructor
      · rintro ⟨_,⟨t,rfl⟩,rfl⟩
        exact ⟨t.val, t.isLt, (hP t).symm⟩
      · rintro ⟨n,hn,rfl⟩
        exact ⟨P ⟨n,hn⟩, ⟨_,rfl⟩, hP _⟩
    erw [hset]
    constructor
    · rw [ENat.card_image_of_injective _ _ (fun _ _ he =>
        Nat.eq_of_mul_eq_mul_right hs (Nat.add_left_cancel he)), ENat.card_coe_set_eq,
        Set.Nat.encard_range]
    · ext m
      simp
  · rintro _ ⟨t,rfl⟩
    exact hc t

/-- A set arithmetic progression of cardinality at least two cannot have zero step. -/
lemma step_pos {k a d : ℕ} {s : Set ℕ} (hk : 1 < k) (hs : s.IsAPOfLengthWith k a d) :
    0 < d := by
  by_contra! hd
  have he : s.encard ≤ 1 := by
    refine (Set.encard_mono (b := {a}) ?_).trans_eq (Set.encard_singleton a)
    rw [hs.eq, Nat.eq_zero_of_le_zero hd]
    rintro _ ⟨i, _, rfl⟩
    simp
  rw [← ENat.card_coe_set_eq, hs.card] at he
  exact (by exact_mod_cast hk : (1 : ℕ∞) < k).not_ge he

theorem Avoids.no_mono {k N : ℕ} {f : ℕ → Fin 2} (hf : Avoids k N f) (hk : 1 < k) :
    ¬ContainsMonoAPofLength (M := (Finset.Icc 1 N : Set ℕ)) (fun x => f x.val) k := by
  rintro ⟨c,ap,⟨a,d,hs⟩,hc⟩
  have hd := step_pos hk hs
  have hterm (i : Fin k) : (1 ≤ a + i.val*d ∧ a + i.val*d ≤ N) ∧ f (a + i.val*d) = c := by
    have hmem : a + i.val*d ∈ (fun x => x.val) '' ap := by
      rw [hs.eq]
      exact ⟨i.val, ENat.natCast_lt_natCast.mpr i.isLt, by simp⟩
    obtain ⟨x,hx,he⟩ := hmem
    rw [← he]
    exact ⟨mem_Icc.mp x.property, hc x hx⟩
  have ha : 1 ≤ a := by simpa using (hterm ⟨0, by omega⟩).1.1
  have hall (b : Fin 2) : c = b := by
    obtain ⟨i,hi⟩ := hf a d ha hd (fun i => (hterm i).1.2) b
    exact (hterm i).2.symm.trans hi
  exact zero_ne_one ((hall 0).symm.trans (hall 1))

end E138
