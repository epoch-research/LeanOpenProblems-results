import Submission.Scales

/-! Apply the ordered kernel once, interleaving the unused spoke and deferred payload layers. -/
namespace EG184

open Finset

private def halfIdx {l : ℕ} (i : Fin (2*l)) : Fin l := ⟨i.val/2, by have := i.isLt; omega⟩

private def interleave {α : Type*} {l : ℕ} (f g : Fin l → α) (i : Fin (2*l)) : α :=
  if i.val % 2 = 0 then f (halfIdx i) else g (halfIdx i)

private theorem interleave_biUnion {l : ℕ} (F G : Fin l → ES) :
    univ.biUnion (interleave F G) = univ.biUnion F ∪ univ.biUnion G := by
  classical
  ext e
  simp only [mem_biUnion, mem_univ, true_and, mem_union]
  constructor
  · rintro ⟨i,hi⟩
    by_cases h : i.val % 2 = 0
    · exact Or.inl ⟨_,by simpa [interleave,h] using hi⟩
    · exact Or.inr ⟨_,by simpa [interleave,h] using hi⟩
  · rintro (⟨i,hi⟩|⟨i,hi⟩)
    · let j : Fin (2*l) := ⟨2*i.val,by have := i.isLt; omega⟩
      have h0 : j.val % 2 = 0 := by dsimp [j]; omega
      have hh : halfIdx j = i := Fin.ext (by dsimp [halfIdx,j]; omega)
      exact ⟨j,by simpa [interleave,h0,hh] using hi⟩
    · let j : Fin (2*l) := ⟨2*i.val+1,by have := i.isLt; omega⟩
      have h1 : j.val % 2 ≠ 0 := by dsimp [j]; omega
      have hh : halfIdx j = i := Fin.ext (by dsimp [halfIdx,j]; omega)
      exact ⟨j,by simpa [interleave,h1,hh] using hi⟩

private theorem interleave_prices {l b : ℕ} (s : Scales l b) (hb : 64 ≤ b) :
    let q := interleave (fun i => (s.p i)^20) s.p
    (∀ i, b ≤ q i) ∧ (∀ i j, i < j → 2*q j ≤ q i) := by
  intro q
  constructor
  · intro i
    dsimp [q,interleave]; split
    · exact (s.low _).trans (Nat.le_self_pow (by decide) _)
    · exact s.low _
  · intro i j hij
    have hlt : i.val < j.val := hij
    by_cases heq : halfIdx i = halfIdx j
    · have heq' : i.val/2 = j.val/2 := congrArg Fin.val heq
      have hi : i.val % 2 = 0 := by omega
      have hj : j.val % 2 ≠ 0 := by omega
      simp only [q, interleave, if_pos hi, if_neg hj, heq]
      have hp : 2 ≤ s.p (halfIdx j) := (by omega : 2 ≤ b).trans (s.low _)
      calc
        _ ≤ (s.p (halfIdx j))^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hp
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
    · have hh : halfIdx i < halfIdx j := by
        have hn : i.val/2 ≠ j.val/2 := fun e => heq (Fin.ext e)
        change i.val/2 < j.val/2; omega
      have hj : q j ≤ (s.p (halfIdx j))^20 := by
        dsimp [q, interleave]; split <;> first | exact le_rfl | exact Nat.le_self_pow (by decide) _
      have hi : s.p (halfIdx i) ≤ q i := by
        dsimp [q, interleave]; split <;> first | exact le_rfl | exact Nat.le_self_pow (by decide) _
      exact (Nat.mul_le_mul_left 2 hj).trans ((scaleSep s hb _ _ hh).trans hi)

/-- Cleanup has one constant for all choices of base and number of levels. -/
theorem clean_jobs (jk : JointKernel) : ∃ J : ℕ, ∀ {l b} (s : Scales l b) (m : Marks l)
    (a : Park l) (d : Batch s) (E : ES) (A : Block) (C K : ℕ), 64 ≤ b →
    Simple E → verts E ⊆ A → MarkOK s m E A → ParkOK s m a E A C K → BatchOK s m a d A C →
    ∀ T : ES, ∃ R, Strip ((m.allRes \ T) ∪ d.allDef) R (J*(1024*(C+1)+1)*A.card) ∧
      (verts R).card*b ≤ J*(1024*(C+1))*A.card := by
  classical
  obtain ⟨J, kernel⟩ := jk
  refine ⟨J, ?_⟩
  intro l b s m a d E A C K hb hE hv hm ha hd T
  let A0 := 1024*(C+1)
  have large : 64 ≤ A0 := by dsimp [A0]; omega
  have hc : C+1 ≤ A0 := by dsimp [A0]; omega
  let spoke (i : Fin l) := m.reserve i \ T
  let H := interleave spoke d.defer
  let X := interleave m.pool d.cover
  let q := interleave (fun i => (s.p i)^20) s.p
  have hs1 (i) : spoke i ⊆ E := sdiff_subset.trans (hm.reserveSub i)
  have hs2 (i) : d.defer i ⊆ E := calc
    _ ⊆ d.allDef := subset_biUnion_of_mem d.defer (mem_univ i)
    _ ⊆ d.allBody ∪ d.allDef := subset_union_right
    _ ⊆ a.all := hd.strip.1
    _ ⊆ _ := ha.strip.1
    _ ⊆ E := sdiff_subset
  have conditions (i : Fin (2*l)) : Simple (H i) ∧ verts (H i) ⊆ A ∧ Covers (X i) (H i) ∧ X i ⊆ A ∧
       (H i).card ≤ A0*A.card*q i ∧ (X i).card*(q i)^3 ≤ A0*A.card := by
    dsimp only [H,X,q,interleave]
    by_cases he : i.val % 2 = 0
    · simp only [if_pos he]; let j := halfIdx i
      refine ⟨hE.mono (hs1 _), (verts_mono (hs1 _)).trans hv,fun e he' => hm.coverRes _ e (sdiff_subset he'),
        hm.poolSub _,(card_le_card (sdiff_subset : spoke j ⊆ m.reserve j)).trans ((hm.sizeRes j).trans ?_),?_⟩
      · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ large)
      · rw [← pow_mul]; exact (hm.poolSize j).trans (by have := Nat.mul_le_mul_right A.card large; omega)
    · simp only [if_neg he]; let j := halfIdx i
      refine ⟨hE.mono (hs2 _), (verts_mono (hs2 _)).trans hv, hd.covers _, hd.covSub _, (hd.defSize j).trans ?_, hd.covSize _⟩
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)
  obtain ⟨hqmin,hqsep⟩ := interleave_prices s hb
  obtain ⟨R,hR,hsize⟩ := kernel A (2*l) A0 q H X b (by omega) hqmin hqsep conditions
  have hsp : univ.biUnion spoke = m.allRes \ T := by
    ext e; simp only [spoke, Marks.allRes, mem_biUnion, mem_univ, true_and, mem_sdiff]; aesop
  rw [show H = interleave spoke d.defer from rfl,interleave_biUnion,hsp] at hR
  exact ⟨R,hR,hsize⟩

end EG184
