import Submission.FlagLawMarks
import Submission.FlagRouteBase

/-! # Diffusion along positive-length walks and repeated ordinary labels -/
set_option warningAsError true

namespace FlagWalk.Complex
open Finset Function
set_option linter.style.openClassical false
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} (C : FlagWalk.Complex G)

/-- Both coordinates count as hits, even in a host with no bipartition. -/
def labelHit (B : Finset V) (x : C.F) : Prop := x.val.1 ∈ B ∨ x.val.2 ∈ B
noncomputable def coordSet (x : C.F) : Finset V := {x.val.1,x.val.2}

theorem labelHit_of_coord_mem (B : Finset V) (x : C.F) (b : Bool)
    (h : flagCoord x.val b ∈ B) : C.labelHit B x := by
  cases b
  · exact Or.inl h
  · exact Or.inr h

private theorem overlap_of_eq (x y : C.F) (a b : Bool) (h : flagCoord x.val a = flagCoord y.val b) :
    C.labelHit (C.coordSet x) y := by
  apply C.labelHit_of_coord_mem _ y b
  rw [← h]; cases a <;> simp [flagCoord,coordSet]

/-- Single ordinary label bound for *every positive power*, uniformly in its start. -/
theorem powK_diffuse (k : ℕ) (hk : 0 < k) {p : ℝ} (hd : C.diffuse p) (x : C.F) (v : V) :
    ∑ y ∈ univ.filter (fun y : C.F => y.val.1 = v ∨ y.val.2 = v), C.powK k x y ≤ p := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  let hits := univ.filter (fun y : C.F => y.val.1 = v ∨ y.val.2 = v)
  calc
    _ = ∑ u, C.powK t x u * ∑ y ∈ hits, C.K u y := by
      simp only [C.powK_add t 1, powK_one, Finset.mul_sum, hits]
      exact sum_comm
    _ ≤ ∑ u, C.powK t x u * p := sum_le_sum fun u _ =>
      mul_le_mul_of_nonneg_left (hd u v) (C.powK_nonneg t x u)
    _ = p := by rw [← Finset.sum_mul, C.powK_row_sum, one_mul]

/-- Unconditioned bound at a fixed positive time for a finite blocker. -/
theorem powK_labelHit_le (k : ℕ) (hk : 0 < k) {p : ℝ} (hd : C.diffuse p) (x : C.F) (B : Finset V) :
    (∑ y, if C.labelHit B y then C.powK k x y else 0) ≤ (B.card : ℝ) * p := by
  let val (v : V) (y : C.F) : ℝ := if y.val.1 = v ∨ y.val.2 = v then C.powK k x y else 0
  have nn (v y) : 0 ≤ val v y := by dsimp only [val]; split <;> first | exact C.powK_nonneg k x y | rfl
  calc
    _ ≤ ∑ y, ∑ v ∈ B, val v y := by
      apply sum_le_sum; intro y _
      split
      next h =>
        obtain ⟨v,hv,eq⟩ : ∃ v ∈ B, y.val.1 = v ∨ y.val.2 = v := by
          rcases h with h|h
          · exact ⟨_,h,Or.inl rfl⟩
          · exact ⟨_,h,Or.inr rfl⟩
        simpa only [val,if_pos eq] using single_le_sum (fun v _ => nn v y) hv
      next => exact sum_nonneg fun v _ => nn v y
    _ = ∑ v ∈ B, ∑ y, val v y := sum_comm
    _ ≤ B.card • p := B.sum_le_card_nsmul _ _ fun v _ => by
      simpa only [sum_filter,val] using C.powK_diffuse k hk hd x v
    _ = _ := nsmul_eq_mul ..

private theorem pathProb_overlap (a b c : ℕ) (hb : 0 < b) {p : ℝ} (hd : C.diffuse p) :
    C.pathProb (a+b+c) (fun w => C.labelHit (C.coordSet (w a)) (w (a+b))) ≤ 2*p := by
  have h := C.pathLaw_four_nested a b c (fun _ u y _ => if C.labelHit (C.coordSet u) y then 1 else 0)
  simp only [← Finset.sum_mul, powK_row_sum, one_mul] at h
  simp only [mul_ite, mul_one, mul_zero] at h
  calc
    _ = _ := h
    _ ≤ ∑ x, C.pi x * ∑ u, C.powK a x u * (2*p) := by
      apply sum_le_sum; intro x _
      apply mul_le_mul_of_nonneg_left _ (C.pi_nonneg x)
      apply sum_le_sum; intro u _
      apply mul_le_mul_of_nonneg_left _ (C.powK_nonneg a x u)
      simpa [coordSet, (C.inc u.val u.property).ne] using C.powK_labelHit_le b hb hd u (C.coordSet u)
    _ = _ := by simp only [← Finset.sum_mul, powK_row_sum, one_mul, C.pi_sum]

private theorem coord_injective (x : C.F) : Injective (flagCoord x.val) := by
  have ne := (C.inc x.val x.property).ne
  intro a b h
  cases a <;> cases b <;> simp_all [flagCoord]

/-- Unconditional cost of any repeat in the `2(t+1)` ordinary coordinate positions
of a single genuine trajectory; the two coordinates of a flag are distinct by incidence. -/
theorem pathProb_repeat_le (t : ℕ) {p : ℝ} (hd : C.diffuse p) (hp : 0 ≤ p) :
    C.pathProb t (fun w => ¬ Injective (labels C (fun i : Fin (t+1) => w i))) ≤
      2*((t : ℝ)+1)^2*p := by
  let I := Fin (t+1) × Fin (t+1)
  let E (q : I) (w : C.Trace) := q.1 < q.2 ∧ C.labelHit (C.coordSet (w q.1)) (w q.2)
  have one (q : I) : C.pathProb t (E q) ≤ 2*p := by
    obtain ⟨i,j⟩ := q
    by_cases hij : i < j
    · have first : i.val + (j.val-i.val) = j.val := by omega
      have last : j.val + (t-j.val) = t := by omega
      simpa only [E,hij,true_and,first,last] using
        C.pathProb_overlap i.val (j.val-i.val) (t-j.val) (by omega) hd
    · have hz := C.pathProb_two t (fun _ _ => False)
      simp only [if_false,sum_const_zero] at hz
      simpa only [E,hij,false_and,hz] using (show C.pathProb t (fun _ => False) ≤ 2*p from
        hz.trans_le (by linarith))
  calc
    _ ≤ C.pathProb t (fun w => ∃ q : I, E q w) := by
      apply C.pathProb_mono_support; intro w _ fail
      obtain ⟨⟨i,a⟩,⟨j,b⟩,eq,ne⟩ := not_injective_iff.mp fail
      change flagCoord (w i).val a = flagCoord (w j).val b at eq
      rcases lt_trichotomy i j with lt|rfl|gt
      · exact ⟨(i,j),lt,C.overlap_of_eq _ _ _ _ eq⟩
      · exact (ne (Prod.ext rfl (C.coord_injective (w i) eq))).elim
      · exact ⟨(j,i),gt,C.overlap_of_eq _ _ _ _ eq.symm⟩
    _ ≤ ∑ q, C.pathProb t (E q) := C.pathProb_exists_le t E
    _ ≤ ∑ _q : I, (2*p) := sum_le_sum fun q _ => one q
    _ = _ := by simp [I,nsmul_eq_mul,Fintype.card_prod]; ring

end FlagWalk.Complex
