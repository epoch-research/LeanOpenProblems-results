import Submission.Proof.RectangleIncidenceBlocks
import Submission.Proof.RectangleIncidenceExceptional
import Submission.Proof.PacketBlockSigns

/-! # One-dimensional ordered box visits of a common-output row

Use the published dimension-sensitive ternary sign bound. Only the *two
measured coordinates* have to be finite over one base scalar; no assertion
of finiteness of the witnesses or prior elimination is used. -/
namespace Audit104.RectangleIncidence
noncomputable section
open Set Finset MvPolynomial PacketBlock
open scoped Classical

private theorem sign_of_agrees {x y : ℝ} (h : agrees x y) : SignType.sign y = SignType.sign x := by
  obtain ⟨he,hp⟩ := h
  rcases lt_trichotomy 0 x with hx | hx | hx
  · rw [sign_eq_one_iff.mpr hx,sign_eq_one_iff.mpr (hp.mp hx)]
  · rw [sign_eq_zero_iff.mpr hx.symm, sign_eq_zero_iff.mpr (he.mp hx.symm)]
  · have hy : y < 0 := lt_of_le_of_ne (le_of_not_gt (fun hh ↦ hx.not_gt (hp.mpr hh))) (fun hh ↦ hx.ne (he.mpr hh))
    rw [sign_eq_neg_one_iff.mpr hx,sign_eq_neg_one_iff.mpr hy]

def cutPrice (v A d : ℕ) := boostFactor 1 v (4*v+8*(A*d+1))

theorem Chart.cut_words {v A I : Type} [Fintype v] [Fintype A] [Fintype I] {d s : ℕ} (C : Chart v A d)
    (a b : v) (hf : ∀ x : ℝ, {y : ℝ | ∃ w, C.ok w ∧ w a=x ∧ w b=y}.Finite)
    (c : Fin s → ℝ) (w : I → Pt v) (hw : ∀ i, C.ok (w i)) (hi : ∀ i j,
      (∀ l, c l ≤ w i a ↔ c l ≤ w j a) → (∀ l, c l ≤ w i b ↔ c l ≤ w j b) → i=j) :
    Fintype.card I ≤ cutPrice (Fintype.card v) (Fintype.card A) d * (4*s+1) := by
  let P : A ⊕ Unit → Pol (Unit ⊕ v) := Sum.elim (fun j ↦ rename Sum.inr (C.p j)) (fun _ ↦ X (.inr a)-X (.inl ()))
  let slot (h : Bool) := if h then a else b
  let q (j : Bool × Fin s) : Pol (Unit ⊕ v) := MvPolynomial.C (c j.2)-X (.inr (slot j.1))
  let R (x : Pt Unit) (u : Pt v) := C.ok u ∧ u a=x ()
  let x (i : I) (_ : Unit) := w i a
  have hP (x u t) (h : R x u) (he : ∀ j, agrees (eval (join x u) (P j)) (eval (join x t) (P j))) : R x t := by
    refine ⟨C.stable _ _ h.1 (fun l ↦ ?_),?_⟩
    · simpa only [P,Sum.elim_inl,eval_rename,Function.comp_def,join,Sum.elim_inr] using sign_of_agrees (he (.inl l))
    · simpa [P,join,sub_eq_zero] using (he (.inr ())).1.mp (by simpa [P,join,sub_eq_zero] using h.2)
  let read (t u : ℝ) (j : Bool × Fin s) := c j.2-(if j.1 then t else u)
  have ev (x : Pt Unit) (u : Pt v) : readings q x u = read (u a) (u b) := by
    funext j; rcases j with ⟨k,l⟩; cases k <;> simp [readings,q,read,join,slot]
  have fin (x : Pt Unit) : (readings q x '' {u | R x u}).Finite := by
    apply ((hf (x ())).image (read (x ()))).subset
    rintro _ ⟨w,h,rfl⟩; exact ⟨w b,⟨w,h.1,h.2,rfl⟩,by rw [ev,h.2]⟩
  have sep (i j) (he : ∀ l, agrees (readings q (x i) (w i) l) (readings q (x j) (w j) l)) : i=j := by
    have hh (l) := (he l).2.not
    simp only [ev,read,sub_pos,not_lt] at hh
    exact hi i j (fun l ↦ hh (true,l)) (fun l ↦ hh (false,l))
  have res := signs_count P R hP q fin x w (fun i ↦ ⟨hw i,rfl⟩) sep
  have dc : cost P ≤ Fintype.card A*d+1 := by
    simp only [cost,P,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique]
    apply Nat.add_le_add _ ((totalDegree_sub ..).trans (by simp))
    exact (sum_le_sum fun j _ ↦ (totalDegree_rename_le ..).trans (C.deg j)).trans (by simp)
  have dq : cost q ≤ 2*s := (sum_le_sum (s := univ) (fun j _ ↦ (totalDegree_sub .. : (q j).totalDegree ≤ _).trans (by simp : _ ≤ 1))).trans (by simp)
  rw [Fintype.card_unit,pow_one] at res
  apply res.trans (Nat.mul_le_mul _ (by omega)); unfold cutPrice boostFactor; gcongr

def visitPrice (v A d : ℕ) := cutPrice (2*v) (2*A+3) (max d 1)

/-- The actual number of data boxes visited at each fixed real point, with
cut comparisons including equality. -/
theorem Presentation.visits {k v : Type} [Field k] [Algebra k ℝ] [Fintype v] {S : ℝ → ℝ → ℝ → Prop}
    (P : Presentation k v S) (hp : FinitePairs S) (d : ℕ) (hd : ∀ p ∈ P.tests, p.totalDegree ≤ d)
    {Y : Finset ℝ} {s m : ℕ} (B : Blocks Y s m) (p : Pair) (Q : Finset Pair) (hQ : Q ⊆ Y ×ˢ Y)
    (hE : ∀ q ∈ Q, Edge S p q) : (Q.image B.box).card ≤ visitPrice (Fintype.card v) P.tests.card d * (4*s+1) := by
  let D := P.chart fun u h ↦ (hd u h).trans (le_max_left d 1)
  let C := (D.copies (Fin 2)).meet <| (Chart.pins (le_max_right d 1) (fun i ↦ (i,P.X)) ![p.1,p.2]).meet
    (Chart.links (le_max_right d 1) (fun _ : Unit ↦ (0,P.Z)) (fun _ ↦ (1,P.Z)))
  let a := ((0:Fin 2),P.Y); let b := ((1:Fin 2),P.Y)
  have edge (w) (h : C.ok w) : Edge S p (w a,w b) :=
    ⟨w (0,P.Z),(P.presents ..).mpr ⟨_,h.1 0,h.2.1 0,rfl,rfl⟩,(P.presents ..).mpr ⟨_,h.1 1,h.2.1 1,rfl,(h.2.2 ()).symm⟩⟩
  have fin (x : ℝ) : {y : ℝ | ∃ w, C.ok w ∧ w a=x ∧ w b=y}.Finite := by
    apply ((hp.out p.1 x).biUnion fun z _ ↦ hp.right p.2 z).subset
    rintro _ ⟨w,h,rfl,rfl⟩; obtain ⟨z,h₁,h₂⟩ := edge w h; exact mem_iUnion₂.mpr ⟨z,h₁,h₂⟩
  let T := Q.image B.box
  choose q hq hbox using fun i : T ↦ mem_image.mp i.2
  choose z hz using fun i ↦ hE _ (hq i)
  choose u hu using fun i ↦ (P.presents ..).mp (hz i).1
  choose t ht using fun i ↦ (P.presents ..).mp (hz i).2
  let w (i : T) (l : Fin 2 × v) := ![u i,t i] l.1 l.2
  have hw (i : T) : C.ok (w i) := by
    refine ⟨fun j ↦ ?_,fun j ↦ ?_,fun _ ↦ (hu i).2.2.2.trans (ht i).2.2.2.symm⟩
    · fin_cases j; exact (hu i).1; exact (ht i).1
    · fin_cases j; exact (hu i).2.1; exact (ht i).2.1
  have ha (i) : w i a = (q i).1 := (hu i).2.2.1
  have hb (i) : w i b = (q i).2 := (ht i).2.2.1
  have hmem (i) := mem_product.mp (hQ (hq i))
  have res := C.cut_words a b fin B.cut w hw (fun i j h₁ h₂ ↦ by
    apply Subtype.ext; rw [← hbox i,← hbox j]; apply Prod.ext
    · exact B.sep _ (hmem i).1 _ (hmem j).1 (fun l ↦ by simpa only [ha] using h₁ l)
    · exact B.sep _ (hmem i).2 _ (hmem j).2 (fun l ↦ by simpa only [hb] using h₂ l))
  simpa [T,visitPrice,add_assoc] using res

end
end Audit104.RectangleIncidence
