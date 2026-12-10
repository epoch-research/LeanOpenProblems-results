import Submission.Erdos571.DualLargeRouting

/-! Translating the fixed window indices to the central routing interface. -/
namespace E571Work.Dual.Lift
open Finset Function
noncomputable section
open scoped Classical
variable {V M : Type} {s L : ℕ} {H : Host V M} {P Q : V} {X Y : Finset (Window V s)}

lemma cut_mono (hX : Cut H P Q L X) (h : Y ⊆ X) : Cut H P Q L Y where
  start := fun p hp ↦ hX.start p (h hp)
  stop := fun p hp ↦ hX.stop p (h hp)
  side := hX.side
  good := fun p hp ↦ hX.good p (h hp)
  mult := fun x y ↦ (card_le_card (filter_subset_filter _ h)).trans (hX.mult x y)
  loadL := fun x c ↦ (card_le_card (filter_subset_filter _ h)).trans (hX.loadL x c)
  loadR := fun y c ↦ (card_le_card (filter_subset_filter _ h)).trans (hX.loadR y c)

abbrev midEdge (i : Fin (s+1)) : Fin (s+3) := i.succ.castSucc
abbrev rightPos (s : ℕ) := (Fin.last (s+2)).castSucc
abbrev innerPos (i : Fin s) : Fin (s+4) := ⟨i.val+2,by omega⟩

lemma midLab (H : Host V M) (p : Window V s) (i : Fin (s+1)) :
    lab H (Window.central p) i = lab H p (midEdge i) := rfl

lemma leftLab {p : Window V s} (hp : p 0 = P) :
    H.marks P (Window.left p) = lab H p 0 := by rw [← hp]; rfl

lemma rightLab {p : Window V s} (hp : p (Fin.last (s+3)) = Q) :
    H.marks Q (Window.right p) = lab H p (Fin.last (s+2)) := by rw [H.symm,← hp]; rfl

lemma leftAdj {p : Window V s} (hX : Cut H P Q L X) (hp : p ∈ X) : H.G.Adj P (Window.left p) := by
  rw [← hX.start p hp]; exact (hX.good p hp).1 0

lemma rightAdj {p : Window V s} (hX : Cut H P Q L X) (hp : p ∈ X) : H.G.Adj Q (Window.right p) := by
  rw [← hX.stop p hp]; exact ((hX.good p hp).1 (Fin.last (s+2))).symm

lemma central_good {p : Window V s} (hg : goodRoute H p) : goodRoute H (Window.central p) := by
  refine ⟨fun i ↦ hg.1 (midEdge i), ?_, ?_⟩
  · intro i j he; exact Fin.ext (by simpa [Window.central] using congrArg Fin.val (hg.2.1 he))
  · intro i j hij; rw [midLab,midLab]; apply hg.2.2; intro he; exact hij (by simpa [midEdge] using he)

lemma central_bag (H : Host V M) (p : Window V s) :
    Large.bag H (Window.central p) = Window.coreMarks H p := rfl

lemma side_window {p : Window V s} (hX : Cut H P Q L X) (hp : p ∈ X) (i : Fin (s+4)) :
    H.side (p i) = decide (i.val%2=0) := by
  rw [Large.side_along H _ (hX.good _ hp).1, hX.start p hp, hX.side]; split <;> simp_all

lemma side_left {p : Window V s} (hX : Cut H P Q L X) (hp : p ∈ X) : H.side (Window.left p) = false := by
  simpa [Window.left] using side_window hX hp 1

lemma side_right {p : Window V s} (hX : Cut H P Q L X) (hp : p ∈ X) :
    H.side (Window.right p) = decide (s%2=0) := by
  simpa [Window.right] using side_window hX hp (rightPos s)

lemma side_stop (hX : Cut H P Q L X) (hne : X.Nonempty) : H.side Q = !decide (s%2=0) := by
  obtain ⟨p,hp⟩ := hne
  exact (Bool.eq_not_of_ne (H.proper (rightAdj hX hp))).trans (congrArg Bool.not (side_right hX hp))

end
end E571Work.Dual.Lift
