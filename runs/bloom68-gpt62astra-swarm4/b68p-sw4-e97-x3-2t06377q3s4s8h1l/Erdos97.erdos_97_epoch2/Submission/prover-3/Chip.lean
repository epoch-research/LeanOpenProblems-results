import FormalConjecturesUtil

/-! The edge reversal token construction for lifting a directed drawing. -/

open Finset EuclideanGeometry
namespace Erdos97.Chip

variable {I E : Type*} [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]

private def src (a b : E → I) (B : Finset E) (e : E) := if e ∈ B then b e else a e
private def dst (a b : E → I) (B : Finset E) (e : E) := if e ∈ B then a e else b e
private def flip (B : Finset E) (e : E) := if e ∈ B then B.erase e else insert e B
private def out (a b : E → I) (B : Finset E) (i : I) := univ.filter fun e => src a b B e = i

omit [Fintype I] in
private theorem count_flip (a b : E → I) (B : Finset E) (e : E) (i : I) :
    (out a b (flip B e) i).card + (if src a b B e = i then 1 else 0) =
    (out a b B i).card + (if dst a b B e = i then 1 else 0) := by
  simp only [out, card_filter]
  rw [← sum_erase_add univ (fun d => if src a b (flip B e) d = i then 1 else 0) (mem_univ e),
      ← sum_erase_add univ (fun d => if src a b B d = i then 1 else 0) (mem_univ e)]
  have h : ∀ d ∈ (univ : Finset E).erase e, src a b (flip B e) d = src a b B d := by
    intro d hd
    have hne := (mem_erase.mp hd).1
    by_cases hB : e ∈ B <;> simp [src, flip, hB, hne]
  have h' := sum_congr (rfl : (univ : Finset E).erase e = _) (fun d hd => congrArg (fun k : I => if k = i then 1 else 0) (h d hd))
  rw [h']
  by_cases hB : e ∈ B <;> simp [src, dst, flip, hB, Nat.add_right_comm]

private def legal (a b : E → I) (i : I) (B : Finset E) : Prop :=
  ∀ j, 3 + (if i = j then 1 else 0) ≤ (out a b B j).card

private theorem legal_move (a b : E → I) (B : Finset E) (i : I) (h : legal a b i B)
    (e : E) (he : src a b B e = i) : legal a b (dst a b B e) (flip B e) := by
  intro j
  have h₁ := count_flip a b B e j
  rw [he] at h₁
  have h₂ := h j
  omega

/-- A point drawing of all the orientations, where a directed move and edge reversal always give
one fixed distance.  The token can be moved in at least four ways forever, in a finite set. -/
theorem lift [Nonempty I] (a b : E → I)
    (simple : ∀ e d, ((a e = a d ∧ b e = b d) ∨ (a e = b d ∧ b e = a d)) → e = d)
    (deg : ∀ i, 4 ≤ (univ.filter fun e => a e = i).card)
    (point : I → Finset E → ℝ²)
    (conv : ConvexIndep (Set.range fun w : I × Finset E => point w.1 w.2))
    (sep : ∀ {i j : I} {B C : Finset E}, point i B = point j C → i = j)
    (step : ∀ e B, e ∉ B → dist (point (a e) B) (point (b e) (insert e B)) = 2) :
    ∃ A : Finset ℝ², A.Nonempty ∧ ConvexIndep (A : Set ℝ²) ∧
      ∀ p ∈ A, 4 ≤ (A.filter fun q => dist p q = 2).card := by
  classical
  let D := (univ : Finset (I × Finset E)).filter fun w => legal a b w.1 w.2
  let A := D.image fun w => point w.1 w.2
  have memA {i : I} {B : Finset E} (h : legal a b i B) : point i B ∈ A := by
    exact mem_image.mpr ⟨(i,B), mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩
  have hsub : (A : Set ℝ²) ⊆ Set.range (fun w : I × Finset E => point w.1 w.2) := by
    intro x hx; obtain ⟨w,hw,rfl⟩ := mem_image.mp (show x ∈ A from hx); exact ⟨w,rfl⟩
  refine ⟨A, ?_, ?_, ?_⟩
  · let i := Classical.choice ‹Nonempty I›
    refine ⟨point i ∅, memA ?_⟩
    intro j
    simp only [out,src,notMem_empty,if_false]
    specialize deg j
    split <;> omega
  · intro x hx hh
    apply conv x (hsub hx)
    exact convexHull_mono (Set.sdiff_subset_sdiff_left hsub) hh
  · intro x hx
    obtain ⟨⟨i,B⟩,hw,rfl⟩ := mem_image.mp hx
    have h : legal a b i B := (mem_filter.mp hw).2
    let next (e : E) := point (dst a b B e) (flip B e)
    have hinj : Set.InjOn next (out a b B i) := by
      intro e he d hd hh
      have ht : dst a b B e = dst a b B d := sep hh
      have hs : src a b B e = src a b B d := (mem_filter.mp he).2.trans (mem_filter.mp hd).2.symm
      apply simple e d
      by_cases ee : e ∈ B <;> by_cases ed : d ∈ B <;> simp_all [src,dst]
    have hle : (out a b B i).image next ⊆ A.filter (fun q => dist (point i B) q = 2) := by
      intro y hy
      obtain ⟨e,he,rfl⟩ := mem_image.mp hy
      have hsrc : src a b B e = i := (mem_filter.mp he).2
      refine mem_filter.mpr ⟨memA (legal_move a b B i h e hsrc), ?_⟩
      rw [← hsrc]; dsimp [next]
      by_cases heB : e ∈ B
      · simp only [src,dst,flip,heB,ite_true]
        rw [dist_comm, ← insert_erase heB] at * -- use step on the reverse transition
        simpa using step e (B.erase e) (notMem_erase e B)
      · simpa [src,dst,flip,heB] using step e B heB
    calc
      4 ≤ (out a b B i).card := by simpa using h i
      _ = ((out a b B i).image next).card := (card_image_of_injOn hinj).symm
      _ ≤ _ := card_le_card hle

end Erdos97.Chip
