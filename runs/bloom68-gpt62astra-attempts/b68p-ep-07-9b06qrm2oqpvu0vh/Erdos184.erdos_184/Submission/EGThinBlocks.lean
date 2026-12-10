import Submission.EGBase

/-! # Cycle certificate for a cyclic list of ordered triples -/
namespace EG.Thin
open Finset Function
variable {V : Type*} [DecidableEq V]

theorem rot_val {n : ℕ} (i : Fin n) : (finRotate n i).val = (i.val+1)%n := by
  let := i.neZero; simp [finRotate_apply, Fin.val_add, Nat.add_mod_mod]

private def pos {n : ℕ} (i : Fin n) (j : Fin 3) : Fin (3*n) := ⟨3*i.val+j.val,by omega⟩
private theorem rep {n : ℕ} (x : Fin (3*n)) : ∃ (i : Fin n) (j : Fin 3), x = pos i j := by
  refine ⟨⟨x.val/3,by omega⟩,⟨x.val%3,by omega⟩,Fin.ext ?_⟩; dsimp [pos]; omega
private theorem rot0 {n : ℕ} (i : Fin n) : finRotate (3*n) (pos i 0) = pos i 1 := by
  apply Fin.ext; rw [rot_val, Nat.mod_eq_of_lt]; all_goals simp [pos] <;> omega
private theorem rot1 {n : ℕ} (i : Fin n) : finRotate (3*n) (pos i 1) = pos i 2 := by
  apply Fin.ext; rw [rot_val, Nat.mod_eq_of_lt]; all_goals simp [pos] <;> omega
private theorem rot2 {n : ℕ} (i : Fin n) : finRotate (3*n) (pos i 2) = pos (finRotate n i) 0 := by
  apply Fin.ext; rw [rot_val]; simp only [pos, Fin.val_two, Fin.val_zero, rot_val, add_zero]
  by_cases h : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega : 3*i.val+2+1<3*n)]; omega
  · have h' : i.val+1=n := by omega
    rw [show 3*i.val+2+1=3*n by omega, h']; simp

private theorem ring_fn {n : ℕ} (f : Fin n → V) :
    ring (List.ofFn f) = univ.image (fun i ↦ s(f i, f (finRotate n i))) := by
  ext e
  simp only [ring, List.mem_toFinset, List.mem_iff_getElem, List.length_map, List.length_zip,
    List.length_rotate, List.length_ofFn, min_self, List.getElem_map, List.getElem_zip,
    List.getElem_rotate, List.getElem_ofFn, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨j,hj,rfl⟩; refine ⟨⟨j,hj⟩,?_⟩; congr 2; exact Fin.ext (rot_val _)
  · rintro ⟨j,rfl⟩; refine ⟨j.val,j.isLt,?_⟩; congr 2; exact Fin.ext (rot_val _).symm

/-- The second edge joins position 1 to position 2; the last joins 2 to 0 of the
*following* triple. All vertices of all triples must be distinct. -/
theorem triple_pack {n : ℕ} (hn : 0 < n) (f : Fin n → Fin 3 → V)
    (hinj : ∀ i j a b, f i a = f j b → i=j ∧ a=b) :
    Pack ((univ.image fun i ↦ s(f i 0, f i 1)) ∪
      ((univ.image fun i ↦ s(f i 1,f i 2)) ∪ (univ.image fun i ↦ s(f i 2, f (finRotate n i) 0)))) 1 := by
  let g := fun x : Fin (3*n) ↦ f ⟨x.val/3,by omega⟩ ⟨x.val%3,by omega⟩
  have eval (i : Fin n) (a : Fin 3) : g (pos i a) = f i a := by
    dsimp [g,pos]; congr 1 <;> apply Fin.ext <;> dsimp <;> omega
  have hg : Injective g := by
    intro x y h; obtain ⟨i,a,rfl⟩ := rep x; obtain ⟨j,b,rfl⟩ := rep y
    rw [eval,eval] at h; obtain ⟨rfl,rfl⟩ := hinj _ _ _ _ h; rfl
  have p := Pack.cycle (List.ofFn g) (List.nodup_ofFn.mpr hg) (by simp; omega)
  rw [ring_fn] at p
  convert p using 1
  ext e; simp only [mem_image, mem_univ, true_and, mem_union]
  constructor
  · rintro (⟨i,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩)
    · exact ⟨pos i 0,by rw [rot0,eval,eval]⟩
    · exact ⟨pos i 1,by rw [rot1,eval,eval]⟩
    · exact ⟨pos i 2,by rw [rot2,eval,eval]⟩
  · rintro ⟨x,rfl⟩; obtain ⟨i,a,rfl⟩ := rep x; have ha : a=0 ∨ a=1 ∨ a=2 := by fin_cases a <;> decide
    rcases ha with rfl|rfl|rfl
    · exact Or.inl ⟨i,by rw [rot0,eval,eval]⟩
    · exact Or.inr (.inl ⟨i,by rw [rot1,eval,eval]⟩)
    · exact Or.inr (.inr ⟨i,by rw [rot2,eval,eval]⟩)

end EG.Thin
