import Submission.Erdos571LightFibers
import Submission.Erdos571PathTotals
import Submission.Erdos571TripleBounds

/-! # The clean-path / rich-path alternative

Every injective path of length `k+2` which is not clean has a shortest bad window
of length `j ≤ k`. The path on that window is clean up to `j-1`, but its endpoints
are `j`-rich. There are at most `D^(k+2-j)` extensions of any such window at a
fixed offset. Thus many paths give either many clean sandwiches or many rich
windows of some definite length. The counting loss does not involve the richness
thresholds; this permits them to be chosen sequentially by window length.
-/
noncomputable section
open SimpleGraph Function
namespace Erdos571.PathCount

variable {V : Type*} [Fintype V] (G : SimpleGraph V) (M : ℕ → ℕ)

/-- The shortest rich interval in an unclean path has only smaller clean intervals. -/
private theorem exists_heavy_seg {k n : ℕ} {p : Seq V n} (hp : Path G p)
    (hc : ¬Clean G M k p) : ∃ o j, ∃ h : o+j ≤ n,
      2 ≤ j ∧ j ≤ k ∧ seg p o j h ∈ heavyChains G M j := by
  classical
  let P (j : ℕ) := ∃ o : ℕ, ∃ h : o+j ≤ n,
    2 ≤ j ∧ j ≤ k ∧ Avoid G j (M j) (p ⟨o, by omega⟩) (p ⟨o+j, by omega⟩)
  have hex : ∃ j, P j := by
    by_contra! h
    exact hc fun o j hj hjk ho ha => h j ⟨o, ho, hj, hjk, ha⟩
  let j := Nat.find hex
  obtain ⟨o, ho, hj, hjk, ha⟩ := Nat.find_spec hex
  refine ⟨o,j,ho,hj,hjk, mem_heavyChains.mpr ⟨⟨hp.seg ho, ?_⟩, by simpa [j] using ha⟩⟩
  intro l d hd hdj hl had
  have hlt : d < j := by omega
  apply Nat.find_min hex hlt
  refine ⟨o+l, by omega, hd, by omega, ?_⟩
  simpa [Nat.add_assoc] using had

open scoped Classical in
private def windowClass (k n : ℕ) : Option (Fin (n+1) × Fin (n+1)) → Finset (Seq V n)
  | none => cleanChains G M k n
  | some (o,j) => if h : o.val+j.val ≤ n ∧ 2 ≤ j.val ∧ j.val ≤ k then
      (chains G n).filter fun p => seg p o j h.1 ∈ heavyChains G M j else ∅

private theorem cover_windowClass (k n : ℕ) (p : Seq V n) (hp : p ∈ chains G n) :
    ∃ i, p ∈ windowClass G M k n i := by
  classical
  by_cases hc : Clean G M k p
  · exact ⟨none, mem_cleanChains.mpr ⟨mem_chains.mp hp, hc⟩⟩
  obtain ⟨o,j,ho,hj,hjk,hs⟩ := exists_heavy_seg G M (mem_chains.mp hp) hc
  refine ⟨some (⟨o,by omega⟩,⟨j,by omega⟩), ?_⟩
  simpa [windowClass, ho, hj, hjk, hp] using hs

private theorem class_card_bound (k n : ℕ) :
    ∃ i, (chains G n).card ≤ (2 * (n+1)^2) * (windowClass G M k n i).card := by
  classical
  let S := windowClass G M k n
  obtain ⟨i,_,him⟩ := Finset.exists_max_image Finset.univ (fun i => (S i).card)
    (Finset.univ_nonempty : (Finset.univ : Finset (Option (Fin (n+1) × Fin (n+1)))).Nonempty)
  refine ⟨i, ?_⟩
  calc (chains G n).card ≤ (Finset.univ.biUnion S).card :=
            Finset.card_le_card fun p hp => Finset.mem_biUnion.mpr (by
              obtain ⟨v,hv⟩ := cover_windowClass G M k n p hp
              exact ⟨v,Finset.mem_univ _,hv⟩)
    _ ≤ ∑ i, (S i).card := Finset.card_biUnion_le
    _ ≤ _ :=
      (Finset.sum_le_sum him).trans (show ∑ _ : Option (Fin (n+1) × Fin (n+1)), (S i).card ≤ _ by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_option,
          Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (by nlinarith))

/-- Multiplicity loss depending only on the path length and degree ratio, not richness. -/
def loss (k K : ℕ) : ℕ := (2 * (k + 3)^2) * (2*K)^(k+2)

open scoped Classical in
/-- Either many `k+2` sandwiches are clean, or an abundance of `j`-rich paths for a
fixed smaller length `j` survives the requirement that all their subwindows be clean. -/
theorem dichotomy [Nonempty V] [DecidableRel G.Adj] (k K D : ℕ) (_hk : 1 ≤ k) (hK : 1 ≤ K)
    (hsize : 2*K*(k+3) ≤ D) (hmax : ∀ v, G.degree v ≤ D) (hmin : ∀ v, D ≤ K*G.degree v) :
    Fintype.card V * D^(k+2) ≤ loss k K * (cleanChains G M k (k+2)).card ∨
    ∃ j, 2 ≤ j ∧ j ≤ k ∧ Fintype.card V * D^j ≤ loss k K * (heavyChains G M j).card := by
  classical
  set n := k + 2 with hn
  have htot := card_chains_lower G n K D hK hsize hmin
  obtain ⟨i,hi⟩ := class_card_bound G M k n
  have hD : 0 < D := by nlinarith
  have hi' : Fintype.card V * D^n ≤ loss k K * (windowClass G M k n i).card := calc
    _ ≤ (2*K)^n * (chains G n).card := htot
    _ ≤ _ := Nat.mul_le_mul_left _ hi
    _ = _ := by change _ = 2*(n+1)^2 * (2*K)^n * _; ac_rfl
  cases i with
  | none => exact Or.inl hi'
  | some i =>
    obtain ⟨⟨o,ho⟩,⟨j,hj⟩⟩ := i
    by_cases h : o+j ≤ n ∧ 2 ≤ j ∧ j ≤ k
    · right
      refine ⟨j,h.2.1,h.2.2, ?_⟩
      let T := (chains G n).filter fun p => seg p o j h.1 ∈ heavyChains G M j
      have hiT : Fintype.card V * D^n ≤ loss k K * T.card := by
        simpa [T,windowClass,h] using hi'
      have hT : T.card ≤ D^(n-j) * (heavyChains G M j).card := by
        apply Finset.card_le_mul_card_image_of_maps_to (f := fun p => seg p o j h.1)
          (s := T) (t := heavyChains G M j) (fun p hp => (Finset.mem_filter.mp hp).2)
        intro u hu
        apply le_trans _ (card_chains_extensions_le G h.1 u hmax)
        apply Finset.card_le_card
        exact Finset.filter_subset_filter _ (Finset.filter_subset _ _)
      apply Nat.le_of_mul_le_mul_right (c := D^(n-j)) _ (pow_pos hD _)
      calc (Fintype.card V * D^j) * D^(n-j) = Fintype.card V * D^n := by
             rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega : j ≤ n)]
        _ ≤ _ := hiT.trans (Nat.mul_le_mul_left _ hT)
        _ = _ := by ac_rfl
    · have hc : Fintype.card V * D^n = 0 := by simpa [windowClass,h] using hi'
      exact False.elim ((Nat.mul_pos Fintype.card_pos (pow_pos hD n)).ne' hc)

end Erdos571.PathCount
