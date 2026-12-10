import Submission.Mass
import Submission.MaskInd
import Submission.MaskFits
import Submission.Final26

/-! # Sharp degree bound for a forest mask obstructed on every dart -/
open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Erdos548.Rank
variable {V W : Type*} [Fintype W]

theorem bound (T : SimpleGraph V) (hT : T.IsAcyclic) (G : SimpleGraph W)
    (M : Finset V) (r : V) (hr : r ∈ M) :
    mass G (Fits T G M r) ≤ ((M.card : ℚ) - 1) * Fintype.card W := by
  refine MaskInd.forest_induction T hT (fun A x => mass G (Fits T G A x) ≤
    ((A.card : ℚ) - 1) * Fintype.card W) ?_ ?_ ?_ M r hr
  · intro x
    rw [mass_zero G (by intros; apply fits_singleton)]
    simp
  · intro B p s hp hs hs' ih
    have h := mass_unary (G := G) (P := Fits T G B s) (R := Fits T G (insert p B) p)
      (fun _ _ _ h h' => h'.mono h) (by
        intro u v huv D hd hf
        apply hf.addParent hp hs (fun {_} hx' ha => hs' _ hx' ha) huv
        intro h; simpa [ground] using hd h)
    rw [Finset.card_insert_of_notMem hp, Nat.cast_add, Nat.cast_one]
    linarith
  · intro A B x hA hB hinter hcross ihA ihB
    have h := mass_merge (G := G) (P := Fits T G A x) (Q := Fits T G B x)
      (R := Fits T G (A ∪ B) x) (by
        intro u v huv S hs D hD hf hg
        have eo {a b : V} (ha : a ∈ A ∪ B) (hb : b ∈ A ∪ B) (hab : T.Adj a b) :
            (a ∈ A ∧ b ∈ A) ∨ (a ∈ B ∧ b ∈ B) := by
          rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
          · exact Or.inl ⟨ha, hb⟩
          · rcases hcross a ha b hb hab with rfl | rfl
            · exact Or.inr ⟨hB,hb⟩
            · exact Or.inl ⟨ha,hA⟩
          · rcases hcross b hb a ha hab.symm with rfl | rfl
            · exact Or.inr ⟨ha,hB⟩
            · exact Or.inl ⟨hA,hb⟩
          · exact Or.inr ⟨ha,hb⟩
        apply (hf.merge hg hA hB (by intro a ha hb; exact mem_singleton.mp (hinter ▸ mem_inter.mpr ⟨ha,hb⟩))
          (fun {_ _} => eo) disjoint_sdiff).mono
        exact Finset.union_subset hD sdiff_subset)
    have hc := Finset.card_union_add_card_inter A B
    rw [hinter, Finset.card_singleton] at hc
    have he : ((A ∪ B).card : ℚ) + 1 = A.card + B.card := by exact_mod_cast hc
    nlinarith

theorem complete (n k : ℕ) (hk : k+1 ≤ n) (G : SimpleGraph (Fin n))
    (H : ((k : ℚ) - 1) / 2 * n + 1 ≤ (G.edgeSet.ncard : ℚ))
    (T : SimpleGraph (Fin (k+1))) (hT : T.IsTree) : T.IsContained G := by
  apply Final26.complete_by_masks n k hk G H T hT
  intro A r hr _ hf
  have hn : 0 < A.card := card_pos.mpr ⟨r,hr⟩
  have h := bound T hT.isAcyclic G A r hr
  have h' : mass G (Fits T G A r) = 2 * G.edgeSet.ncard := by
    apply mass_full
    intro u v huv S hS
    rintro ⟨f, hfr, hi, he, hs⟩
    refine hf u v huv ⟨f, hfr, hi, fun _ hx _ hy hab => he hx hy hab, ?_⟩
    intro a ha
    by_cases h : a = r
    · simpa [h,hfr] using huv.ne
    · intro e; have hz := hS (hs ha h); exact (by simpa [ground, e] using hz : False)
  rw [h', Fintype.card_fin] at h
  exact_mod_cast (by simpa only [Nat.cast_sub (show 1 ≤ A.card by omega), Nat.cast_one] using h :
    (2:ℚ) * G.edgeSet.ncard ≤ ((A.card-1 : ℕ):ℚ) * n)

end Erdos548.Rank
