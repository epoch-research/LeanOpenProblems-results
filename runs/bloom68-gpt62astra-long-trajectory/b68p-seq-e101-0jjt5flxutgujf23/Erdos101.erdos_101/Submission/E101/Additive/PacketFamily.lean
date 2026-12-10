import Submission.E101.Additive.PivotWords
import Submission.E101.Additive.PivotFamily
import Submission.E101.Additive.SamplerSix

/-! # Typed addressing of the six sampled triangles

We use the sampler's `fixed_steps` interface (the same engine as
`terminal_six`) so that the enumerated triples and the actual finite Pivot
core can be read directly. The exception is just a variable renaming. -/
noncomputable section
namespace E101.Terminal.Packet
open Pivot Sampler Finset
open scoped Classical

variable {S : Finset ℝ} {r : ℕ}

/-- Order of scalar variables: outer step, five inner steps, left starts, right starts. -/
def layout (e : Triple S ≃ Fin r) : Variable S ≃ Fin (6+(r+r)) :=
  (Equiv.sumCongr (finSuccEquiv 5).symm ((Equiv.sumCongr e e).trans finSumFinEquiv)).trans finSumFinEquiv

def values (e : Triple S ≃ Fin r) (h : Fin 6 → ℝ) (s : Fin (r+r) → ℝ) : Values S :=
  Sum.elim (fun v => v.elim (h 0) (fun f => h f.succ))
    (Sum.elim (fun a => s ((e a).castAdd r)) (fun b => s (Fin.natAdd r (e b))))

private theorem layout_apply (e : Triple S ≃ Fin r) (h : Fin 6 → ℝ) (s : Fin (r+r) → ℝ) :
    (Fin.append h s) ∘ layout e = values e h s := by
  funext v; rcases v with (_|f)|(a|b) <;> simp [layout,values]

def exception (z : ℝ) (e : Triple S ≃ Fin r) := MvPolynomial.rename (layout e) (gridPoly z S)

theorem exception_ne {z : ℝ} (hz : z ≠ 0) (h1 : z ≠ 1) (e : Triple S ≃ Fin r) : exception z e ≠ 0 :=
  fun he => gridPoly_ne hz h1 S ((MvPolynomial.rename_injective _ (layout e).injective) (he.trans (map_zero _).symm))

/-- A six-word displacement in the real scalar coordinates of `fixed_steps`. -/
def column (z : ℝ) (e : Triple S ≃ Fin r) (d : Fin 3) (i : Fin 6) : Fin (r+r) → ℝ :=
  Fin.cases (Fin.append (fun a => offset (e.symm a) d) (fun b => -offset (e.symm b) d))
    (fun f => Fin.append (fun _ => (corner z f d).1) (fun _ => (corner z f d).2)) i

theorem column_field {z : ℝ} (e : Triple S ≃ Fin r) (inK : ∀ x ∈ S, x ∈ Coeff z) (d i j) :
    column z e d i j ∈ Coeff z := by
  have zK : z ∈ Coeff z := Subfield.subset_closure (by simp)
  have sig (a : Triple S) (l : Fin 3) : signal a l ∈ Coeff z := inK _ (a.val l).property
  have off (a : Triple S) : offset a d ∈ Coeff z := by
    fin_cases d
    · exact zero_mem _
    · exact sig a 0
    · exact add_mem (sig a 0) (sig a 1)
  have corn (f : Factor) : (corner z f d).1 ∈ Coeff z ∧ (corner z f d).2 ∈ Coeff z := by
    fin_cases f <;> fin_cases d <;> simp [corner,zK,neg_mem_iff]
  apply Fin.cases (motive := fun i => column z e d i j ∈ Coeff z) _ _ i
  · apply Fin.addCases (motive := fun j => column z e d 0 j ∈ Coeff z) _ _ j
    · intro a; simpa [column] using off (e.symm a)
    · intro b; simpa only [column,Fin.cases_zero,Fin.append_right] using neg_mem (off (e.symm b))
  · intro f; apply Fin.addCases (motive := fun j => column z e d f.succ j ∈ Coeff z) _ _ j
    · intro a; simpa [column] using (corn f).1
    · intro b; simpa only [column,Fin.cases_succ,Fin.append_right] using (corn f).2

private theorem column_zero (z : ℝ) (e : Triple S ≃ Fin r) (i : Fin 6) : column z e 0 i = 0 := by
  apply Fin.cases (motive := fun i => column z e 0 i = 0) _ _ i
  · funext j; apply Fin.addCases (motive := fun j => column z e 0 0 j = 0) _ _ j <;> intro k
    · rw [column,Fin.cases_zero,Fin.append_left]; rfl
    · rw [column,Fin.cases_zero,Fin.append_right]; exact neg_zero
  · intro f; funext j; apply Fin.addCases (motive := fun j => column z e 0 f.succ j = 0) _ _ j <;> intro k
    · rw [column,Fin.cases_succ,Fin.append_left]; rfl
    · rw [column,Fin.cases_succ,Fin.append_right]; rfl

private theorem choose_column (z : ℝ) (e : Triple S ≃ Fin r) (d : Fin 3) (i : Fin 6) :
    ![0,column z e 1 i,column z e 2 i] d = column z e d i := by
  fin_cases d <;> first | rfl | exact (column_zero ..).symm

/-- All 225 core cells of every tile in every sampled outer occurrence
are in the *assigned* set. This is the place where the inner word order,
state signs, start enumeration, and common five steps must agree. -/
theorem core_assigned {z : ℝ} (e : Triple S ≃ Fin r) {B E M}
    (F : Family B E (column z e 1) (column z e 2) (exception z e) M) (s : F.starts) (i : Occ S) (c : Cell) :
    let p := occurrence z (values e F.steps s.val) i
    (p.eval (x c),p.eval (y c)) ∈ E := by
  intro p
  let w : Fin 6 → Fin 3 := Fin.cons i.2.2 (Pivot.digit (word c))
  let Δ := Displacement (column z e 1) (column z e 2) F.steps w
  have hs := F.assigned s.val s.property w (e i.1) (e i.2.1)
  change ((s.val+Δ) ((e i.1).castAdd r),(s.val+Δ) (Fin.natAdd r (e i.2.1))) ∈ E at hs
  obtain ⟨hx,hy⟩ := physical_site p c
  have hd : Δ = ∑ k, F.steps k • column z e (w k) k := by simp only [Δ,Displacement,choose_column]
  convert! hs using 1
  apply Prod.ext
  · rw [hx,hd]; simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Fin.sum_univ_succ (n := 5),
      column,Fin.cases_zero,Fin.cases_succ,Fin.append_left,w,Fin.cons_zero,Fin.cons_succ,Equiv.symm_apply_apply]
    change _ + offset i.1 i.2.2 * F.steps 0 + _ = _
    simp [p,occurrence,grid,leftStart,values,add_assoc,mul_comm]
  · rw [hy,hd]; simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Fin.sum_univ_succ (n := 5),
      column,Fin.cases_zero,Fin.cases_succ,Fin.append_right,w,Fin.cons_zero,Fin.cons_succ,Equiv.symm_apply_apply]
    simp [p,occurrence,grid,rightStart,values,add_assoc,mul_comm,sub_eq_add_neg]

theorem family_good {z : ℝ} (e : Triple S ≃ Fin r) {B E M}
    (F : Family B E (column z e 1) (column z e 2) (exception z e) M) (s : F.starts) :
    MvPolynomial.eval (values e F.steps s.val) (gridPoly z S) ≠ 0 := by
  simpa only [exception,MvPolynomial.eval_rename,layout_apply] using F.generic _ s.property

end E101.Terminal.Packet
