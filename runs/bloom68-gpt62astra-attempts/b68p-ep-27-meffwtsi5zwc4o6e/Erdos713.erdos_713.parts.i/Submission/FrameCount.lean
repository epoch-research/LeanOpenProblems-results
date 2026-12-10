import Submission.FrameRoles

/-! Counting clean quadrangles. All inverse counts use only tests imposed in
earlier stages. In particular the adjacent-side and corner-direction tests
charge *witnesses*, not squares of codegrees. -/
namespace E713.Frame
open Finset SimpleGraph
noncomputable section
variable {X : Type*} [Fintype X] [Nonempty X] (G : SimpleGraph X) {D : ℕ}

omit [Nonempty X] in
private theorem count_corner (l : Side) : cnt (fun t : Quad X => True ∧
    ¬ OK G (t (end0 l)) (t (end1 l))) ≤ cnt (Bad G) * Fintype.card X ^ 2 := by
  obtain ⟨c,d,hcov⟩ := extra_corners l
  apply le_trans (charge _ (Bad G) (fun t => (t (end0 l), t (end1 l))) (fun t => (t c,t d))
      (fun _ ht => ht.2) ?_) (by simp [sq])
  intro t u _ _ h g; funext k
  rcases hcov k with (rfl|rfl)|rfl|rfl
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h
  · exact congrArg Prod.fst g
  · exact congrArg Prod.snd g

variable (C : Chart G D)
include C
private theorem count_opposite (i j : Side) (cover : ∀ c, On i c ∨ On j c) :
    cnt (fun t => Corners G t ∧ ¬ OK G (side G t i) (side G t j)) ≤ cnt (Bad G) * D^4 := by
  let which (c : Corner) := if On i c then i else j
  have hw (c : Corner) : On (which c) c := by
    dsimp [which]; split_ifs with h; exact h; exact (cover c).resolve_left h
  apply le_trans (charge _ (Bad G) (fun t => (side G t i,side G t j))
      (fun t c => C.ix (side G t (which c)) (t c)) (fun _ ht => ht.2) ?_) (by simp)
  intro t u ht hu e f; funext c
  apply C.read _ (ht.1.inc (hw c)).symm (hu.1.inc (hw c)).symm (congrFun f c)
  dsimp [which]; split_ifs
  · exact congrArg Prod.fst e
  · exact congrArg Prod.snd e

private theorem count_adjacent (i j : Side) {a b c d : Corner} (hia : On i a) (hja : On j a)
    (hib : On i b) (hjc : On j c) (cov : ∀ k, k = a ∨ k = b ∨ k = c ∨ k = d) :
    cnt (fun t => Corners G t ∧ ¬ OK G (side G t i) (side G t j)) ≤
    cnt (Dirty G) * (Fintype.card X * D^2) := by
  apply le_trans (charge _ (Dirty G) (fun t => ((side G t i,side G t j),t a))
      (fun t => (t d,C.ix (side G t i) (t b),C.ix (side G t j) (t c)))
      (fun t ht => ⟨ht.2,(ht.1.inc hia).symm,(ht.1.inc hja).symm⟩) ?_) (by simp [sq])
  intro t u ht hu e f; funext k; rcases cov k with rfl|rfl|rfl|rfl
  · exact congrArg Prod.snd e
  · exact C.read (congrArg (fun z => z.1.1) e) (ht.1.inc hib).symm (hu.1.inc hib).symm (congrArg (fun z => z.2.1) f)
  · exact C.read (congrArg (fun z => z.1.2) e) (ht.1.inc hjc).symm (hu.1.inc hjc).symm (congrArg (fun z => z.2.2) f)
  · exact congrArg Prod.fst f

private theorem count_pencil (a : Corner) (i : Dir) :
    cnt (fun t => Sides G t ∧ ¬ OK G (t a) (tip G t i)) ≤ cnt (Dirty G) * D^4 := by
  -- The base is the exceptional wedge, including the line through this
  -- corner. Record the opposite line at the tip and the three other corners.
  let l := through i a
  let r := if l = leftS i then rightS i else leftS i
  have hr : r = leftS i ∨ r = rightS i := by dsimp [r]; split_ifs <;> simp
  have cov (k : Corner) : through i k = l ∨ through i k = r := by
    have hk := through_cases i k
    have hl : l = leftS i ∨ l = rightS i := through_cases i a
    dsimp [r]; split_ifs <;> grind
  obtain ⟨v,hv⟩ := other_three a
  apply le_trans (charge _ (Dirty G) (fun t => ((t a, tip G t i),side G t l))
      (fun t => (C.ix (tip G t i) (side G t r), fun k : Fin 3 => C.ix (pencil G t i (v k)) (t (v k))))
      (fun _ ht => ⟨ht.2,ht.1.1.inc (on_through i a), ht.1.inc (through_cases i a)⟩) ?_) (by simp [pow_succ, Nat.mul_comm])
  intro t u ht hu e f
  have er : side G t r = side G u r := C.read (congrArg (fun z => z.1.2) e)
    (ht.1.inc hr) (hu.1.inc hr) (congrArg Prod.fst f)
  funext c; rcases hv c with rfl | ⟨k,rfl⟩
  · exact congrArg (fun z => z.1.1) e
  · apply C.read _ (ht.1.1.inc (on_through i (v k))).symm (hu.1.1.inc (on_through i (v k))).symm
        (congrFun (congrArg Prod.snd f) k)
    rcases cov (v k) with h|h <;> rw [h]
    · exact congrArg Prod.snd e
    · exact er

private theorem count_tips (i j : Dir) (hne : i ≠ j) :
    cnt (fun t => Pencils G t ∧ ¬ OK G (tip G t i) (tip G t j)) ≤ cnt (Bad G) * D^4 := by
  let ix (t : Quad X) (k : Dir) := (C.ix (tip G t k) (side G t (leftS k)), C.ix (tip G t k) (side G t (rightS k)))
  apply le_trans (charge _ (Bad G) (fun t => (tip G t i,tip G t j)) (fun t => (ix t i,ix t j))
      (fun _ ht => ht.2) ?_) (by simp [pow_succ, Nat.mul_assoc])
  intro t u ht hu e f
  have read {k : Dir} (et : tip G t k = tip G u k) (ef : ix t k = ix u k) (c : Corner) :
      pencil G t k c = pencil G u k c := by
    rcases through_cases k c with h|h <;> unfold pencil <;> rw [h]
    · exact C.read et (ht.1.1.inc (Or.inl rfl)) (hu.1.1.inc (Or.inl rfl)) (congrArg Prod.fst ef)
    · exact C.read et (ht.1.1.inc (Or.inr rfl)) (hu.1.1.inc (Or.inr rfl)) (congrArg Prod.snd ef)
  funext c; exact ht.1.1.readCorner hu.1.1 hne (read (congrArg Prod.fst e) (congrArg Prod.fst f) c)
    (read (congrArg Prod.snd e) (congrArg Prod.snd f) c)

/-- Finite clean-frame bound with just a degree cap, bad pair count, and
bad witness count. The coefficient of the main term is one. -/
theorem clean_count (hc : Fintype.card X ≤ D^2) :
    Fintype.card X ^ 4 ≤ cnt (Clean G) + 63*((cnt (Bad G) + cnt (Dirty G))*D^4) := by
  let L := (cnt (Bad G) + cnt (Dirty G))*D^4
  have b : cnt (Bad G)*D^4 ≤ L := by dsimp [L]; gcongr; omega
  have w : cnt (Dirty G)*D^4 ≤ L := by dsimp [L]; gcongr; omega
  have b0 : cnt (Bad G)*Fintype.card X^2 ≤ L := by
    apply le_trans _ b; apply Nat.mul_le_mul_left; calc _ ≤ (D^2)^2 := by gcongr
                                      _ = _ := by ring
  have w1 : cnt (Dirty G)*(Fintype.card X*D^2) ≤ L := by
    apply le_trans _ w; apply Nat.mul_le_mul_left; calc _ ≤ D^2*D^2 := by gcongr
                                      _ = _ := by ring
  have H0 := impose (fun _ : Quad X => True) (fun l t => OK G (t (end0 l)) (t (end1 l))) L
    (fun l => (count_corner G l).trans b0)
  have H1 := impose (Corners G) (fun z : Side × Side => fun t => z.1 ≠ z.2 → OK G (side G t z.1) (side G t z.2)) L (by
    rintro ⟨i,j⟩; by_cases he : i = j
    · simp [he,cnt]
    · dsimp only; simp only [ne_eq, he, not_false_eq_true, true_implies]
      rcases two_sides i j he with h|⟨a,b',c,d,hia,hja,hib,hjc,cov⟩
      · exact (count_opposite G C i j h).trans b
      · exact (count_adjacent G C i j hia hja hib hjc cov).trans w1)
  have H2 := impose (Sides G) (fun z : Corner × Dir => fun t => OK G (t z.1) (tip G t z.2)) L
    (fun z => (count_pencil G C z.1 z.2).trans w)
  have H3 := impose (Pencils G) (fun z : Dir × Dir => fun t => z.1 ≠ z.2 → OK G (tip G t z.1) (tip G t z.2)) L (by
    rintro ⟨i,j⟩; by_cases he : i = j
    · simp [he,cnt]
    · dsimp only; simp only [ne_eq, he, not_false_eq_true, true_implies]; exact (count_tips G C i j he).trans b)
  simp only [true_and] at H0
  have e0 : cnt (fun _ : Quad X => True) = Fintype.card X^4 := by simp [cnt]
  rw [e0] at H0
  have h0 : Fintype.card X^4 ≤ cnt (Corners G) + 6*L := by exact H0
  change cnt (Corners G) ≤ cnt (Sides G) + _ at H1
  change cnt (Sides G) ≤ cnt (Pencils G) + _ at H2
  change cnt (Pencils G) ≤ cnt (Clean G) + _ at H3
  simp only [Fintype.card_prod,Fintype.card_fin] at H1 H2 H3
  change _ ≤ _ + 63*L
  omega

end
end E713.Frame
