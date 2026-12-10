import Submission.Erdos713.ForbiddenPort

/-! Extracting a private path from a positive path kernel with auxiliary light-role budgets. -/
open scoped BigOperators
set_option linter.unusedSectionVars false

namespace E713.RunKernel

variable {V U W Z : Type*} [Fintype V] [DecidableEq V] [Fintype U]
variable {k : ℕ}

noncomputable def event {Ω : Type*} [Fintype Ω] (w : Ω→ℝ) (A : Ω→Prop) : ℝ :=
  open Classical in ∑ i, if A i then w i else 0

theorem event_mono {Ω : Type*} [Fintype Ω] {w : Ω→ℝ} (hw : ∀ i,0≤w i)
    {A B : Ω→Prop} (h : ∀i,A i→B i) : event w A ≤ event w B := by
  classical
  unfold event
  apply Finset.sum_le_sum; intro i _
  split_ifs with ha hb <;> first | exact le_rfl | exact hw i | exact (hb (h i ha)).elim

theorem event_union {Ω : Type*} [Fintype Ω] {w : Ω→ℝ} (hw : ∀i,0≤w i) (A B : Ω→Prop) :
    event w (fun i => A i ∨ B i) ≤ event w A + event w B := by
  classical
  unfold event; rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro i _; split_ifs <;> simp_all [hw]

theorem event_biUnion {Ω I : Type*} [Fintype Ω] {w : Ω→ℝ} (hw : ∀i,0≤w i)
    (S : Finset I) (A : I→Ω→Prop) : event w (fun i => ∃j∈S, A j i) ≤ ∑j∈S,event w (A j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [event]
  | insert j S hj ih =>
    simp only [Finset.sum_insert hj, Finset.mem_insert, exists_eq_or_imp]
    refine (event_union hw _ _).trans ?_
    exact add_le_add le_rfl ih

/-- A finite union of marked sites tested against a finite set of forbidden labels. -/
theorem event_run_hit {Ω I : Type*} [Fintype Ω] {w : Ω→ℝ} (hw : ∀i,0≤w i)
    (B : Finset I) (A : Fin k→I→Ω→Prop) {L : ℝ} (h : ∀j,∀i∈B, event w (A j i)≤L) :
    event w (fun r=>∃j,∃i∈B,A j i r) ≤ k * B.card * L := by
  classical
  have ht : event w (fun r=>∃j,∃i∈B,A j i r) ≤ ∑ j : Fin k, event w (fun r=>∃ i ∈ B,A j i r) := by
    simpa using event_biUnion hw (Finset.univ : Finset (Fin k)) (fun j r => ∃i∈B, A j i r)
  apply ht.trans
  calc
    _ ≤ ∑ _j : Fin k, ∑ _i ∈ B, L := by
      apply Finset.sum_le_sum; intro j _
      exact (event_biUnion hw B (A j)).trans (Finset.sum_le_sum (fun i hi => h j i hi))
    _ = _ := by simp; ring

theorem exists_outside {Ω : Type*} [Fintype Ω] {w : Ω→ℝ} (hw : ∀i,0≤w i)
    {A B : Ω→Prop} (h : event w B < event w A) : ∃ i, 0 < w i ∧ A i ∧ ¬B i := by
  classical
  by_contra! hc
  have hh : event w A ≤ event w B := by
    unfold event; apply Finset.sum_le_sum; intro i _; split_ifs with ha hb
    · rfl
    · exact not_lt.1 fun hi => hb (hc i hi ha)
    · exact hw i
    · rfl
  linarith

/-- Extract a positive record avoiding all clearances, local blocking sets, and outstanding
role exclusions. Only single-site bounds for blocking vertices are needed. -/
theorem select_route {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (hw : ∀x,0≤w x)
    (Good Aux : Ω→Prop) (CoreHit : Fin k→Z→Ω→Prop) (MarkHit : Fin k→W→Ω→Prop)
    (C : Finset Z) (M : Finset W) {Lc Lm : ℝ}
    (hc : ∀j,∀z∈C,event w (CoreHit j z) ≤ Lc)
    (hm : ∀j,∀z∈M,event w (MarkHit j z) ≤ Lm)
    (ht : event w (fun x=>Good x ∧ Aux x) + k*C.card*Lc + k*M.card*Lm < event w Good) :
    ∃x,0<w x ∧ Good x ∧ ¬ Aux x ∧
      (∀j,∀z∈C,¬CoreHit j z x) ∧ (∀j,∀z∈M,¬MarkHit j z x) := by
  classical
  let Cbad (x:Ω) := ∃j,∃z∈C,CoreHit j z x
  let Mbad (x:Ω) := ∃j,∃z∈M,MarkHit j z x
  have hbc : event w Cbad ≤ k*C.card*Lc := event_run_hit hw C CoreHit hc
  have hbm : event w Mbad ≤ k*M.card*Lm := event_run_hit hw M MarkHit hm
  have hbad : event w (fun x=>((Good x ∧ Aux x) ∨ Cbad x) ∨ Mbad x) < event w Good := by
    have h₁ := event_union hw (fun x=>(Good x ∧ Aux x) ∨ Cbad x) Mbad
    have h₂ := event_union hw (fun x=>Good x ∧ Aux x) Cbad
    linarith
  rcases exists_outside hw hbad with ⟨x,hx,hg,h⟩
  exact ⟨x,hx,hg,fun h' => h (.inl (.inl ⟨hg,h'⟩)),
    fun j z hz hc => h (.inl (.inr ⟨j,z,hz,hc⟩)), fun j z hz hm => h (.inr ⟨j,z,hz,hm⟩)⟩

noncomputable def obs {A : Type*} (p : A→Prop) (x : A) : ℝ := open Classical in if p x then 1 else 0

theorem event_eq_sum_mark {Ω : Type*} [Fintype Ω] (w:Ω→ℝ) (p : Ω→Prop) :
    event w p = ∑i,w i*obs p i := by classical simp [event,obs,mul_ite]

open scoped Classical in
theorem event_readPort (P : K V U) (S : Mat V) (a b : V) (f : V→V→U→Prop) (j : Fin k) :
    event (weight (fun _:Fin k => P) S a b) (fun r => f (states a r j.castSucc) (r j).1 (r j).2) =
      ∑ r, weight (fun _:Fin k=>P) S a b r * readPort (fun x y z=>if f x y z then 1 else 0) a r j := by
  classical
  apply event_eq_sum_mark

end E713.RunKernel
