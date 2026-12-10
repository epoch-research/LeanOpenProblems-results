import Submission.MarkedCircle
import Submission.TaggedMean

/-! # Rare full-period bounds for an actual list of certified field and seam slots -/
namespace Erdos66.SyncedCarry.Marked
open Finset Matrix Cell
noncomputable section

/-- Insert a joint charge involving both digits of both operands in one place of the
ordinary cyclic period. Other places are the very same already certified transfers. -/
lemma oneBounds (L : List Prepared) (R : List Prepared) (d : Cell) (z : ℝ) (w : Charge)
    (P : Comparison) (halign : P.A = normT z (wKernel d.r d.s d.n d.m d.A d.B w)) :
    ((L.map Prepared.norm).prod * (z*(R.map Prepared.norm).prod)) *
      oneCircle (L.map Prepared.d) d (R.map Prepared.d) w ≤
    (L.map (Comparison.hi ∘ Prepared.model)).prod * (P.hi*(R.map (Comparison.hi ∘ Prepared.model)).prod) := by
  have h := (Comparison.period_bounds (L.map Prepared.model ++ P :: R.map Prepared.model)).2
  simp only [List.map_append,List.map_cons,List.map_map,List.prod_append,List.prod_cons,Prepared.prod_norm,
    halign,normT_mul,part,normT_apply] at h
  rw [oneCircle_eq]
  push_cast
  simpa only [mul_sum,List.map_map] using h

lemma certified_exp {α : Type*} (L : List α) (V : α → Prepared) (δ : α → ℝ)
    (h : ∀ i∈L, (V i).Certified (δ i)) :
    (L.map (fun i ↦ (V i).model.hi)).prod ≤ Real.exp (L.map δ).sum := by
  induction L with
  | nil => simp
  | cons j L ih =>
    have hj := h j List.mem_cons_self
    have hL := ih (fun i hi ↦ h i (List.mem_cons_of_mem _ hi))
    simp only [List.map_cons,List.prod_cons,List.sum_cons,Real.exp_add]
    have hu := (hj.upper.trans (by simpa [add_comm] using Real.add_one_le_exp (δ j)))
    exact (mul_le_mul_of_nonneg_left hL (by unfold Comparison.hi; positivity [(V j).model.hb,(V j).model.herr])).trans
      (mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le)

/-- One common marked slot in a list certifying a near period. The full count is
restricted by the carry-correct heavy predicate at this slot. On both sides of that
slot the unmarked cells may be common, blanks, or either type of seam. -/
theorem oneRare {α : Type*} (L R : List α) (V : α → Prepared) (δ : α → ℝ)
    (h : ∀ i∈L++R, (V i).Certified (δ i)) {D : Layer.Family} {err rare : ℝ} (hg : D.Good err rare)
    {r n m : ℕ} (hn : n<r) (hm : m<D.p^2) :
    ((L.map (fun i ↦ (V i).norm)).prod * ((1/(r:ℝ))*(R.map (fun i ↦ (V i).norm)).prod)) *
      oneCircle (L.map (fun i ↦ (V i).d)) (Prepared.layerCell D true true hn hm) (R.map (fun i ↦ (V i).d)) (heavy D m) ≤
      2*rare*(1+D.t/(r:ℝ)) * Real.exp ((L++R).map δ).sum := by
  let P := rareComparison D hg hn hm
  have hA : P.A = normT (1/r) (wKernel _ _ _ _ (Prepared.layerCell D true true hn hm).A
      (Prepared.layerCell D true true hn hm).B (heavy D m)) := rfl
  have h₀ := oneBounds (L.map V) (R.map V) (Prepared.layerCell D true true hn hm) (1/r) (heavy D m) P hA
  simp only [List.map_map,Function.comp_def] at h₀
  refine h₀.trans ?_
  have hL := certified_exp L V δ (fun i hi ↦ h i (List.mem_append_left R hi))
  have hR := certified_exp R V δ (fun i hi ↦ h i (List.mem_append_right L hi))
  have hP : 0 ≤ P.hi := by unfold Comparison.hi; positivity [P.hb,P.herr]
  have hhi : P.hi = 2*rare*(1+D.t/(r:ℝ)) := by change 0+2*(rare*(1+_/(_ : ℝ))) = _; ring
  rw [List.map_append,List.sum_append,Real.exp_add,←hhi]
  calc
    _ = P.hi * ((L.map (fun i ↦ (V i).model.hi)).prod * (R.map (fun i ↦ (V i).model.hi)).prod) := by ring
    _ ≤ _ := by apply mul_le_mul_of_nonneg_left _ hP; exact mul_le_mul hL hR
                  (List.prod_nonneg (by intro x hx; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
                                        unfold Comparison.hi; positivity [(V i).model.hb,(V i).model.herr])) (Real.exp_pos _).le

/-- Compatible version for a slot already in the indexing sequence. -/
theorem period_rare {α : Type*} (L R : List α) (j : α) (V : α → Prepared) (δ : α → ℝ)
    (h : ∀ i∈L++j::R, (V i).Certified (δ i)) {D : Layer.Family} {err rare : ℝ} (hg : D.Good err rare)
    {r n m : ℕ} (hn : n<r) (hm : m<D.p^2) (hV : V j = Prepared.layer hg true true hn hm) :
    ((L++j::R).map (fun i ↦ (V i).norm)).prod *
      oneCircle (L.map (fun i ↦ (V i).d)) (V j).d (R.map (fun i ↦ (V i).d)) (heavy D m) ≤
      2*rare*(1+D.t/(r:ℝ)) * Real.exp (((L++j::R).map δ).sum) := by
  have hs : ∀ i∈L++R, (V i).Certified (δ i) := fun i hi ↦
    h i (by simp only [List.mem_append,List.mem_cons] at *; tauto)
  have h₀ := oneRare L R V δ hs hg hn hm
  have ht := Nat.cast_pos (α:=ℝ).mpr D.ht
  have hrare := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans (hg.few_double 0 m 0 hm)) ht
  have hj := (h j (List.mem_append_right L List.mem_cons_self)).nonneg
  have hnorm : (V j).norm = 1/r := by
    have hp := D.hp
    have hp' : 0<(D.p:ℝ) := by exact_mod_cast (show 0<D.p by omega)
    rw [hV,Prepared.layer_norm]; simp [Prepared.mass]; field_simp
  rw [List.map_append,List.map_cons,List.prod_append,List.prod_cons,hnorm,hV,Prepared.layer_d]
  refine h₀.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  apply Real.exp_le_exp.mpr
  simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons]; linarith

end
end Erdos66.SyncedCarry.Marked
