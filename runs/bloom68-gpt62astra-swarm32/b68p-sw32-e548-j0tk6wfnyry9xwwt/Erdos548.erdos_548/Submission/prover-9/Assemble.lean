import Submission.Finish9
import Submission.Lubell
import Submission.RootMass6
import Submission.MaskFits
import Submission.MaskInd

/-! # Bounding the directed-edge prefix mass of any rooted forest -/

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Erdos548.Rank
open RootMass6

def kernel (W : Type*) : Kernel W where
  tau X P := loss X P
  anti X P R h := by
    apply avg_mono
    intro s hs
    by_cases hp : P s
    · simp [bad, h s hs hp, hp]
    · simp [bad, hp]; split <;> norm_num
  merge X P Q R _ hg := loss_subadd X P Q R hg
  piv X P _ := by
    change ∑ v ∈ X, (avg (X.erase v) (bad P) - avg (X.erase v) (fun S => bad P (insert v S))) ≤ 1
    rw [pivot]
    unfold bad
    split <;> split <;> norm_num
  vanish X P h := by
    calc
      loss X P = avg X (fun _ => 0) := avg_congr _ _ _ fun s hs => by simp [bad,h s hs]
      _ = 0 := avg_const ..
  full X P h := by
    calc
      loss X P = avg X (fun _ => 1) := avg_congr _ _ _ fun s hs => by simp [bad,h s hs]
      _ = 1 := avg_const ..

variable {A W : Type*} [Fintype W]

theorem mass_forest_bound (T : SimpleGraph A) (hT : T.IsAcyclic) (G : SimpleGraph W)
    (U : Finset A) (r : A) (hr : r ∈ U) :
    mass G (kernel W) (Fits T G U r) ≤ ((U.card:ℚ)-1) * Fintype.card W := by
  apply MaskInd.forest_induction T hT
    (fun U r => mass G (kernel W) (Fits T G U r) ≤ ((U.card:ℚ)-1) * Fintype.card W) ?_ ?_ ?_ U r hr
  · intro r
    rw [mass_zero (hP := fun u v _ S _ => fits_singleton T G r u S)]
    simp
  · intro B r s hr hs hsole hB
    have h := mass_unary G (kernel W) (R := Fits T G (insert r B) r) (P := Fits T G B s)
      (fun _ _ _ hsub hfit => hfit.mono hsub) (by
        intro u v huv S hS hfit
        apply hfit.addParent hr hs (fun {_} => hsole _) huv
        exact fun hu => (mem_erase.mp (mem_erase.mp (hS hu)).2).1 rfl)
    rw [card_insert_of_notMem hr, Nat.cast_add, Nat.cast_one]
    linarith
  · intro B C r hB hC hc hed h₁ h₂
    have h := mass_merge G (kernel W) (P := Fits T G B r) (Q := Fits T G C r) (R := Fits T G (B ∪ C) r)
      (fun _ _ _ hsub hfit => hfit.mono hsub) (by
        intro u v huv S hS X hX hp hq
        have hBC : ∀ {a}, a ∈ B → a ∈ C → a = r := by
          intro a ha hb
          have h' := mem_inter.mpr ⟨ha,hb⟩
          rwa [hc, mem_singleton] at h'
        have hEdge : ∀ {a b}, a ∈ B ∪ C → b ∈ B ∪ C → T.Adj a b →
            (a ∈ B ∧ b ∈ B) ∨ (a ∈ C ∧ b ∈ C) := by
          intro a b ha hb hab
          rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
          · exact Or.inl ⟨ha,hb⟩
          · rcases hed a ha b hb hab with rfl | rfl
            · exact Or.inr ⟨hC,hb⟩
            · exact Or.inl ⟨ha,hB⟩
          · rcases hed b hb a ha hab.symm with rfl | rfl
            · exact Or.inr ⟨ha,hC⟩
            · exact Or.inl ⟨hB,hb⟩
          · exact Or.inr ⟨ha,hb⟩
        have hh := hp.merge hq hB hC (fun {_} => hBC) (fun {_ _} => hEdge) disjoint_sdiff
        exact hh.mono (union_subset hX sdiff_subset))
    have hc' := Finset.card_union_add_card_inter B C
    rw [hc,card_singleton] at hc'
    have hq : (((B ∪ C).card : ℚ) + 1) = (B.card : ℚ) + C.card := by exact_mod_cast hc'
    linarith only [h,h₁,h₂, congrArg (· * (Fintype.card W : ℚ)) hq]

/-- Quantitative rooted bounds produce a copy by adding the last leaf. -/
theorem finish (n k : ℕ) (hk : k+1 ≤ n) (G : SimpleGraph (Fin n))
    (H : ((k:ℚ)-1)/2*n+1 ≤ G.edgeSet.ncard) (T : SimpleGraph (Fin (k+1))) (hT : T.IsTree) :
    T.IsContained G := by
  apply Finish9.of_mask_bound n k hk G H T hT
  intro U r hr _ hbad
  have hb := mass_forest_bound T hT.isAcyclic G U r hr
  have hfull : mass G (kernel (Fin n)) (Fits T G U r) = 2 * G.edgeSet.ncard := by
    apply mass_full
    intro u v huv S hS
    rintro ⟨f,hfr,hinj,he,hrest⟩
    obtain ⟨a,ha,hv⟩ := hbad u v huv f hfr hinj (fun a ha b hb hab => he ha hb hab)
    by_cases har : a=r
    · subst a
      exact huv.ne (hfr.symm.trans hv)
    · have := hS (hrest ha har)
      rw [hv] at this
      simpa [ground] using this
  simpa only [hfull,Fintype.card_fin] using hb

end Erdos548.Rank
