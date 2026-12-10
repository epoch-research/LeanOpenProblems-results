import Submission.StarWindowDietData
import Submission.StarWindowDietMoment
import Submission.StarWindowScalarAdapters

/-! # Exact finite-list adapters for the actual color history -/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 0
open scoped BigOperators Classical
noncomputable section
namespace StarWindowDiet
open FiniteLaw StarWindowFiniteKernel StarWindowMask
lemma univ_filter_member {I : Type*} [Fintype I] [DecidableEq I] (J : Finset I) :
    Finset.univ.filter (fun i => i ∈ J) = J := by ext i; simp

variable {W C : Type*} [Fintype W] [DecidableEq W] [Fintype C] [DecidableEq C]

/-- Extend a finite frozen list by harmless empty slots, not by new atoms. -/
def natMask {n : ℕ} (A : Fin n → Finset W) (j : ℕ) : Finset W := if hj : j<n then A ⟨j,hj⟩ else ∅
def activeSlot {n : ℕ} (J : Finset (Fin n)) (j : ℕ) : Prop := ∃ hj : j<n, (⟨j,hj⟩ : Fin n) ∈ J

@[simp] lemma natMask_fin {n : ℕ} (A : Fin n → Finset W) (j : Fin n) : natMask A j.val = A j := by
  simp [natMask, j.isLt]
@[simp] lemma activeSlot_fin {n : ℕ} (J : Finset (Fin n)) (j : Fin n) : activeSlot J j.val ↔ j ∈ J := by
  simp [activeSlot, j.isLt]
lemma activeCount_eq {n : ℕ} (J : Finset (Fin n)) : activeCount (activeSlot J) n = (J.card : ℝ) := by
  unfold activeCount
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [activeSlot_fin]
  simp

lemma occurrences_eq {n : ℕ} (J : Finset (Fin n)) (A : Fin n → Finset W) (v : W) :
    occurrences (fun j => if activeSlot J j then natMask A j else ∅) n v =
      ((J.filter fun i => v ∈ A i).card : ℝ) := by
  unfold occurrences
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [activeSlot_fin, natMask_fin]
  calc
    _ = ∑ i : Fin n, if i ∈ J.filter (fun k => v∈A k) then (1:ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i∈J <;> simp [hi]
    _ = _ := by
      simp only [Finset.sum_boole]
      congr 1
      congr 1
      ext i
      simp

lemma mem_adaptedMask (A : ℕ → Finset W) (P : ℕ → C → Prop) (n : ℕ) (h : History C n) (v : W) :
    v ∈ adaptedMask A (fun j _ x => P j x) n h ↔ ∃ i : Fin n, P i.val (h i) ∧ v ∈ A i.val := by
  induction n with
  | zero => simp [adaptedMask]
  | succ n ih =>
    rw [adaptedMask, Finset.mem_union, ih]
    have he : v ∈ (if P n (h (Fin.last n)) then A n else ∅) ↔ P n (h (Fin.last n)) ∧ v∈A n := by
      by_cases hp : P n (h (Fin.last n)) <;> simp [hp]
    rw [he]
    constructor
    · rintro (⟨i,hi,hv⟩ | ⟨hp,hv⟩)
      · exact ⟨i.castSucc,hi,hv⟩
      · exact ⟨Fin.last n,hp,hv⟩
    · rintro ⟨i,hi,hv⟩
      obtain ⟨i,rfl⟩ | rfl := i.eq_castSucc_or_eq_last
      · exact Or.inl ⟨i,hi,hv⟩
      · exact Or.inr ⟨hi,hv⟩

lemma adaptedMask_eq {n : ℕ} (J : Finset (Fin n)) (A : Fin n → Finset W) (h : History C n) (c : C) :
    adaptedMask (natMask A) (fun j _ x => activeSlot J j ∧ x=c) n h =
      (J.filter fun i => h i=c).biUnion A := by
  ext v
  rw [mem_adaptedMask]
  simp only [activeSlot_fin,natMask_fin,Finset.mem_biUnion,Finset.mem_filter]

lemma scalarSum_eq (w : ℕ → ℝ) (P : ℕ → C → Prop) (n : ℕ) (h : History C n) :
    StarWindowScalar.partialSum (fun j _ x => w j * if P j x then 1 else 0) n h =
      ∑ i : Fin n, w i.val * if P i.val (h i) then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [StarWindowScalar.partialSum, ih, Fin.sum_univ_castSucc]; rfl

lemma sum_biUnion_le {I : Type*} [DecidableEq I] (J : Finset I) (A : I → Finset W)
    (f : W → ℝ) (hf : ∀ v, 0≤f v) :
    (∑ v ∈ J.biUnion A, f v) ≤ ∑ i ∈ J, ∑ v ∈ A i, f v := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert i J hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have he := Finset.sum_union_inter (s₁ := A i) (s₂ := J.biUnion A) (f := f)
    have hn : 0 ≤ ∑ v ∈ A i ∩ J.biUnion A, f v := Finset.sum_nonneg (fun v _ => hf v)
    linarith

/-- Exact collection by frozen label occurrences, allowing repeated labels. -/
lemma sum_atoms_eq {I : Type*} [Fintype I] [DecidableEq I]
    (J : Finset I) (A : I → Finset W) (f : W → ℝ) :
    (∑ i ∈ J, ∑ v ∈ A i, f v) = ∑ v, ((J.filter fun i => v ∈ A i).card : ℝ) * f v := by
  have he (i : I) : (∑ v ∈ A i, f v) = ∑ v, if v ∈ A i then f v else 0 := by simp
  simp_rw [he]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  rw [←Finset.sum_filter]
  simp

/-- One arbitrary weighted column or row test under the unchanged kernel. -/
theorem weighted_color_tail {n : ℕ}
    (K : (j : ℕ) → History C j → Distribution C)
    (J : Finset (Fin n)) (w : Fin n → ℝ) (c : C) {pi b Wsum : ℝ}
    (hpi : 0≤pi) (hb : 0<b) (hw : ∀ i, 0≤w i ∧ w i≤b)
    (hp : ∀ i∈J, ∀ a : History C i.val, (K i.val a).weight c ≤ pi)
    (hsum : (∑ i∈J, w i) ≤ Wsum) (s : ℝ) :
    (historyLaw K n).prob (fun h => 2*(pi*Wsum)+b*s < ∑ i∈J, if h i=c then w i else 0) ≤ Real.exp (-s) := by
  let wn : ℕ → ℝ := fun j => if hj : j<n then w ⟨j,hj⟩ else 0
  let P := fun (j : ℕ) (_ : History C j) (x : C) => activeSlot J j ∧ x=c
  let rate := fun (j : ℕ) (_ : History C j) => if activeSlot J j then pi else 0
  have hrate j (hj : j<n) (a : History C j) (_ : 0<(historyLaw K j).weight a) :
      (K j a).prob (P j a) ≤ rate j a := by
    by_cases hJ : activeSlot J j
    · have hi : (⟨j,hj⟩ : Fin n) ∈ J := (activeSlot_fin J ⟨j,hj⟩).mp hJ
      simpa only [P,rate,hJ,true_and,if_true,prob_singleton] using hp ⟨j,hj⟩ hi a
    · simp [P,rate,hJ,Distribution.prob]
  have hmean (a : History C n) (_ : 0<(historyLaw K n).weight a) :
      StarWindowScalar.partialSum (fun j h _ => wn j * rate j h) n a ≤ pi*Wsum := by
    dsimp only [rate]
    rw [StarWindowScalar.partialSum_deterministic]
    rw [←Fin.sum_univ_eq_sum_range]
    simp only [wn,Fin.is_lt,dif_pos,rate,activeSlot_fin]
    simp only [mul_ite,mul_zero,←Finset.sum_filter]
    simp only [univ_filter_member,←Finset.sum_mul]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hsum hpi
  have ht := StarWindowScalar.adapted_weighted_indicator_tail K P (fun j _ => wn j) rate hb n
    (fun j hj _ _ => by simpa only [wn,dif_pos hj] using hw ⟨j,hj⟩) hrate hmean s
  have he (a : History C n) :
      StarWindowScalar.partialSum (fun j h x => wn j * if P j h x then 1 else 0) n a =
        ∑ i∈J, if a i=c then w i else 0 := by
    calc
      _ = ∑ i : Fin n, wn i.val * if activeSlot J i.val ∧ a i=c then (1:ℝ) else 0 := by
        convert scalarSum_eq wn (fun j x => activeSlot J j ∧ x=c) n a using 1 <;> congr!
      _ = ∑ i : Fin n, if i∈J then (if a i=c then w i else 0) else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [wn, i.isLt, dif_pos,activeSlot_fin]
        by_cases hi : i∈J <;> by_cases hc : a i=c <;> simp [hi,hc]
      _ = _ := by
        rw [←Finset.sum_filter,univ_filter_member]

  convert ht using 1
  congr 1
  funext a
  congr 1
  convert (he a).symm using 1 <;> congr!

/-- The scalar MGF controls a set union using its nonnegative whole-atom weights. -/
theorem set_weight_color_tail {n : ℕ}
    (K : (j : ℕ) → History C j → Distribution C) (J : Finset (Fin n))
    (A : Fin n → Finset W) (f : W → ℝ) (hf : ∀ v,0≤f v) (c : C) {pi b Wsum : ℝ}
    (hpi : 0≤pi) (hb : 0<b) (hw : ∀ i, (∑ v∈A i, f v)≤b)
    (hp : ∀ i∈J, ∀ a : History C i.val, (K i.val a).weight c≤pi)
    (hsum : (∑ i∈J,∑ v∈A i,f v)≤Wsum) (s : ℝ) :
    (historyLaw K n).prob (fun h => 2*(pi*Wsum)+b*s <
      ∑ v∈(J.filter fun i => h i=c).biUnion A, f v) ≤ Real.exp (-s) := by
  apply (prob_mono _ (fun h hh => lt_of_lt_of_le hh ?_)).trans
    (weighted_color_tail K J (fun i => ∑ v∈A i, f v) c hpi hb
      (fun i => ⟨Finset.sum_nonneg (fun v _ => hf v),hw i⟩) hp hsum s)
  have h := sum_biUnion_le (J.filter fun i => h i=c) A f hf
  simpa only [Finset.sum_filter] using h

/-- Graph-valued finite-list tail with the actual private/shared sublist size. -/
theorem finite_graph_mask_tail {n : ℕ} (R : SimpleGraph W) [DecidableRel R.Adj]
    {d gamma pi count tau : ℝ} (hd : 0<d) (hg : 0<gamma)
    (hdegree : ∀v,d≤(R.degree v:ℝ)) (hgap : StarWindow.HasGap R gamma)
    (hpi : 0≤pi) (hcount : 0≤count) (htau : 0<tau)
    (K : (j : ℕ) → History C j → Distribution C) (J : Finset (Fin n))
    (A : Fin n → Finset W) (c : C)
    (hfour : ∀i,(A i).card≤4)
    (hocc : ∀v, ((J.filter fun i => v∈A i).card:ℝ)≤count)
    (hp : ∀i∈J,∀a:History C i.val,(K i.val a).weight c≤pi) :
    (historyLaw K n).prob (fun h => ¬∀f:W→ℝ,
      StarWindow.smoothedMask R ((J.filter fun i => h i=c).biUnion A) f ≤
        (2*(pi*count)+tau)*StarWindow.energy R f) ≤
      (Fintype.card W:ℝ)*Psi (pi*J.card) (4*(2/gamma+4/d)) tau := by
  have ht := counted_graph_mask_tail R hd hg hdegree hgap hpi hcount htau K
    (natMask A) (fun _ _ x => x=c) (activeSlot J) n
    (fun j hj => by simpa only [natMask,dif_pos hj] using hfour ⟨j,hj⟩)
    (fun v => by rw [occurrences_eq]; exact hocc v)
    (by intro j hj hJ a _; obtain ⟨_,hi⟩ := hJ; simpa only [prob_singleton] using hp ⟨j,hj⟩ hi a)
  simp_rw [adaptedMask_eq,activeCount_eq,←historyLaw_eq_matrix_history] at ht
  exact ht
end StarWindowDiet

namespace StarWindowDiet
open FiniteLaw StarWindowFiniteKernel
variable {W C : Type*} [Fintype W] [DecidableEq W] [Fintype C] [DecidableEq C]

/-- The jump bound need hold only on this color's frozen block. Other blocks
are zero increments, not extra experiments or a renormalized color law. -/
theorem set_weight_color_tail_on {n : ℕ}
    (K : (j : ℕ) → History C j → Distribution C) (J : Finset (Fin n))
    (A : Fin n → Finset W) (f : W → ℝ) (hf : ∀ v,0≤f v) (c : C) {pi b Wsum : ℝ}
    (hpi : 0≤pi) (hb : 0<b) (hw : ∀ i∈J, (∑ v∈A i, f v)≤b)
    (hp : ∀ i∈J, ∀ a : History C i.val, (K i.val a).weight c≤pi)
    (hsum : (∑ i∈J,∑ v∈A i,f v)≤Wsum) (s : ℝ) :
    (historyLaw K n).prob (fun h => 2*(pi*Wsum)+b*s <
      ∑ v∈(J.filter fun i => h i=c).biUnion A, f v) ≤ Real.exp (-s) := by
  let A' : Fin n → Finset W := fun i => if i∈J then A i else ∅
  have hw' i : (∑v∈A' i,f v)≤b := by
    by_cases hi:i∈J
    · simpa only [A',if_pos hi] using hw i hi
    · simpa only [A',if_neg hi,Finset.sum_empty] using hb.le
  have hs' : (∑i∈J,∑v∈A' i,f v)≤Wsum := by
    convert hsum using 1
    apply Finset.sum_congr rfl
    intro i hi
    simp only [A',if_pos hi]
  have he (h:History C n) : (J.filter fun i => h i=c).biUnion A' = (J.filter fun i => h i=c).biUnion A := by
    apply Finset.biUnion_congr rfl
    intro i hi
    simp only [A',if_pos (Finset.mem_filter.mp hi).1]
  have ht := set_weight_color_tail K J A' f hf c hpi hb hw' hp hs' s
  simpa only [he] using ht
end StarWindowDiet
