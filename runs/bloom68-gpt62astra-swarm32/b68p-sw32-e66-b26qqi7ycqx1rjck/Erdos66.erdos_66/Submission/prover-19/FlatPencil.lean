import Submission.PencilRoots

/-! # Completing a punctured pencil by a symmetric set on its vertical axis

Proper parabolas have mutually disjoint supports. A symmetric signed-Sidon set on
`x=0` restores the representation count at `(0,0)` while changing every other count
by at most two per coefficient and two additional vertical-vertical representations.
-/

namespace Erdos66.Pencil

open Finset

section Counting

variable {G I : Type*} [DecidableEq G] [AddCommGroup G]

theorem cnt_comm (A B : Finset G) (n : G) : cnt A B n = cnt B A n := by
  unfold cnt
  apply card_bij (fun x _ ↦ n - x)
  · intro x hx
    simpa only [mem_filter, sub_sub_cancel, and_comm] using hx
  · intro a _ b _ h
    exact sub_right_inj.mp h
  · intro b hb
    refine ⟨n-b, ?_, sub_sub_cancel ..⟩
    simpa only [mem_filter, sub_sub_cancel, and_comm] using hb

theorem cnt_union_left {A B : Finset G} (C : Finset G) (n : G) (h : Disjoint A B) :
    cnt (A ∪ B) C n = cnt A C n + cnt B C n := by
  simp only [cnt, filter_union, card_union_of_disjoint (disjoint_filter_filter h)]

theorem cnt_union_right (C : Finset G) {A B : Finset G} (n : G) (h : Disjoint A B) :
    cnt C (A ∪ B) n = cnt C A n + cnt C B n := by
  rw [cnt_comm, cnt_union_left C n h, cnt_comm A, cnt_comm B]

theorem cnt_biUnion_left (A : Finset I) (f : I → Finset G) (C : Finset G) (n : G)
    (h : (A : Set I).PairwiseDisjoint f) :
    cnt (A.biUnion f) C n = ∑ i ∈ A, cnt (f i) C n := by
  simp only [cnt, filter_biUnion]; apply card_biUnion
  exact fun i hi j hj hij => disjoint_filter_filter (h hi hj hij)

theorem cnt_biUnion_right (A : Finset I) (f : I → Finset G) (C : Finset G) (n : G)
    (h : (A : Set I).PairwiseDisjoint f) :
    cnt C (A.biUnion f) n = ∑ i ∈ A, cnt C (f i) n := by
  rw [cnt_comm, cnt_biUnion_left A f C n h]
  exact sum_congr rfl (fun i _ => cnt_comm (f i) C n)

end Counting

section Field
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The union of the nonzero-abscissa parabolas for parameters in `U`. -/
noncomputable def properUnion (U : Finset F) : Finset (F × F) := U.biUnion old

/-- The vertical axis restricted to `V`. -/
def vertical (V : Finset F) : Finset (F × F) := V.image fun t => (0, t)

/-- Punctured pencil with its vertical patch. -/
noncomputable def patched (U V : Finset F) : Finset (F × F) := properUnion U ∪ vertical V

omit [Fintype F] in
@[simp] theorem mem_vertical {V : Finset F} {q : F × F} : q ∈ vertical V ↔ q.1 = 0 ∧ q.2 ∈ V := by
  rcases q with ⟨x,y⟩
  simp [vertical, eq_comm, and_comm]

omit [Fintype F] in
@[simp] theorem card_vertical (V : Finset F) : (vertical V).card = V.card :=
  card_image_of_injective _ (fun _ _ e ↦ congrArg Prod.snd e)

theorem pairwise_old {U : Finset F} (h0 : ∀ u ∈ U, u ≠ 0) : (U : Set F).PairwiseDisjoint old :=
  fun i hi j hj hij => old_disjoint (h0 i hi) (h0 j hj) hij

theorem old_ne_vertical (U V : Finset F) : Disjoint (properUnion U) (vertical V) := by
  apply disjoint_left.mpr
  intro a ha hv
  obtain ⟨i, _, h⟩ := mem_biUnion.mp ha
  exact (mem_old.mp h).1 ((mem_vertical.mp hv).1)

theorem card_patched (U V : Finset F) (h0 : ∀ u ∈ U, u ≠ 0) :
    (patched U V).card = U.card * (Fintype.card F-1) + V.card := by
  rw [patched, card_union_of_disjoint (old_ne_vertical U V), properUnion, card_biUnion (pairwise_old h0)]
  simp

theorem cnt_properUnion (U : Finset F) (h0 : ∀ u ∈ U, u ≠ 0) (n : F × F) :
    cnt (properUnion U) (properUnion U) n = ∑ u ∈ U, ∑ v ∈ U, CR.properCount u v n.1 n.2 := by
  rw [properUnion, cnt_biUnion_left _ _ _ _ (pairwise_old h0)]
  simp_rw [cnt_biUnion_right _ _ _ _ (pairwise_old h0), cnt_old_eq_properCount]

theorem cnt_old_vert_le (u : F) (V : Finset F) (n : F × F) : cnt (old u) (vertical V) n ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨h₁,h₂⟩ := mem_filter.mp ha
  obtain ⟨h₃,h₄⟩ := mem_filter.mp hb
  have e₁ : n.1 - a.1 = 0 := (mem_vertical.mp h₂).1
  have e₂ : n.1 - b.1 = 0 := (mem_vertical.mp h₄).1
  have e := ((sub_eq_zero.mp e₁).symm.trans (sub_eq_zero.mp e₂))
  exact Prod.ext e (by rw [(mem_old.mp h₁).2, (mem_old.mp h₃).2, e])

theorem cnt_properUnion_vert_le (U V : Finset F) (h0 : ∀ u ∈ U, u ≠ 0) (n : F × F) :
    cnt (properUnion U) (vertical V) n ≤ U.card := by
  rw [properUnion, cnt_biUnion_left _ _ _ _ (pairwise_old h0)]
  simpa using (sum_le_sum (s := U) fun u _ => cnt_old_vert_le u V n)

omit [Fintype F] in
theorem cnt_vert_vert (V : Finset F) (n : F × F) : cnt (vertical V) (vertical V) n =
    if n.1 = 0 then (V.filter fun t => n.2-t ∈ V).card else 0 := by
  rw [cnt]
  split_ifs with hn
  · apply card_bij fun x _ => x.2
    · intro a ha
      obtain ⟨h₁,h₂⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨(mem_vertical.mp h₁).2,(mem_vertical.mp h₂).2⟩
    · intro a ha b hb he
      exact Prod.ext (((mem_vertical.mp (mem_filter.mp ha).1).1).trans
        (mem_vertical.mp (mem_filter.mp hb).1).1.symm) he
    · intro b hb
      refine ⟨(0,b),mem_filter.mpr ⟨mem_vertical.mpr ⟨rfl,(mem_filter.mp hb).1⟩,
        mem_vertical.mpr ⟨?_,(mem_filter.mp hb).2⟩⟩,rfl⟩
      change n.1-0=0; simp [hn]
  · apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro a ha
    obtain ⟨h₁,h₂⟩ := mem_filter.mp ha
    have eh : n.1-a.1=0 := (mem_vertical.mp h₂).1
    exact hn ((sub_eq_zero.mp eh).trans (mem_vertical.mp h₁).1)

/-- The four types of ordered pair are disjoint. -/
theorem cnt_patched (U V : Finset F) (n : F × F) :
    cnt (patched U V) (patched U V) n = cnt (properUnion U) (properUnion U) n +
      2*cnt (properUnion U) (vertical V) n + cnt (vertical V) (vertical V) n := by
  simp only [patched, cnt_union_left _ _ (old_ne_vertical U V),
    cnt_union_right _ _ (old_ne_vertical U V)]
  rw [cnt_comm (vertical V) (properUnion U)]; omega

/-- At zero neither proper-proper nor mixed pairs occur. -/
theorem cnt_patched_zero (U V : Finset F) (h0 : ∀ u ∈ U, u ≠ 0)
    (hopp : ∀ u ∈ U, ∀ v ∈ U, u+v≠0) (hneg : ∀ t ∈ V, -t ∈ V) :
    cnt (patched U V) (patched U V) 0 = V.card := by
  have hl : cnt (properUnion U) (properUnion U) 0 = 0 := by
    rw [cnt_properUnion _ h0]
    apply sum_eq_zero fun u hu => sum_eq_zero fun v hv => ?_
    change CR.properCount u v 0 0 = 0
    unfold CR.properCount
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hxe,he⟩ := (mem_filter_univ _).mp hx
    have hf := (CR.graph_eq_iff _ _ _ _ _ (h0 u hu) (h0 v hv) (hopp u hu v hv)).mp he
    simp only [mul_zero, sub_zero, zero_pow (by decide : 2 ≠ 0)] at hf
    exact pow_ne_zero 2 (mul_ne_zero (hopp u hu v hv) hxe.1) hf
  have hm : cnt (properUnion U) (vertical V) 0 = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro a ha
    obtain ⟨h, hv⟩ := mem_filter.mp ha
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    have e : (0:F) - a.1 = 0 := (mem_vertical.mp hv).1
    exact (mem_old.mp hi).1 (sub_eq_zero.mp e).symm
  rw [cnt_patched, hl, hm, cnt_vert_vert]
  simp only [Prod.fst_zero, if_true]
  simp only [Prod.snd_zero, zero_sub, mul_zero, zero_add]
  exact congrArg _ (filter_true_of_mem hneg)

/-- On every target, the completed pencil has close to `k²` ordered representations.
The raw estimate is for the graph pairs prior to deleting the common origin. -/
theorem patched_uniform {k : ℕ} (U V : Finset F) (hk : U.card = k)
    (h0 : ∀ u ∈ U, u ≠ 0) (hopp : ∀ u ∈ U, ∀ v ∈ U, u+v≠0)
    (hV : V.card = k^2) (hneg : ∀ t ∈ V, -t ∈ V)
    (hsid : ∀ a : F, a ≠ 0 → (V.filter (fun t => a-t∈V)).card ≤ 2)
    (hraw : ∀ s t : F, |((∑ u ∈ U, ∑ v ∈ U, CR.graphCount u v s t : ℕ) : ℝ) - (k:ℝ)^2| ≤
      2*(k:ℝ)*Real.sqrt k) (n : F × F) :
    |((cnt (patched U V) (patched U V) n : ℕ) : ℝ)-(k:ℝ)^2| ≤
      2*(k:ℝ)*Real.sqrt k + 2*k+2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [cnt_patched_zero _ _ h0 hopp hneg, hV, Nat.cast_pow, sub_self, abs_zero]; positivity
  have hst : n.1 ≠ 0 ∨ n.2 ≠ 0 := not_and_or.mp (fun h => hn <| Prod.ext h.1 h.2)
  have low := CR.aggregate_proper_lower U U n.1 n.2 h0 h0 hst
  rw [← cnt_properUnion U h0 n, hk] at low
  have upp : cnt (properUnion U) (properUnion U) n ≤
        ∑ u ∈ U, ∑ v ∈ U, CR.graphCount u v n.1 n.2 := by
    rw [cnt_properUnion U h0 n]
    exact sum_le_sum fun u _ => sum_le_sum fun v _ => CR.properCount_le ..
  have mixed := cnt_properUnion_vert_le U V h0 n
  rw [hk] at mixed
  have vert : cnt (vertical V) (vertical V) n ≤ 2 := by
    rw [cnt_vert_vert]
    split_ifs with h
    · exact hsid _ (hst.resolve_left (not_not_intro h))
    · decide
  have havg := abs_le.mp (hraw n.1 n.2)
  rw [cnt_patched]
  push_cast
  apply abs_le.mpr
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (cnt (vertical V) (vertical V) n),
    Nat.cast_nonneg (α:=ℝ) (cnt (properUnion U) (vertical V) n),
    (show ((∑ u ∈ U, ∑ v ∈ U, CR.graphCount u v n.1 n.2 : ℕ):ℝ) ≤
        cnt (properUnion U) (properUnion U) n + (k:ℝ) + k by exact_mod_cast low),
    (show (cnt (properUnion U) (properUnion U) n : ℝ) ≤
      ((∑ u ∈ U, ∑ v ∈ U, CR.graphCount u v n.1 n.2 : ℕ):ℝ) by exact_mod_cast upp),
    (show (cnt (properUnion U) (vertical V) n : ℝ) ≤ k by exact_mod_cast mixed),
    (show (cnt (vertical V) (vertical V) n : ℝ) ≤ 2 by exact_mod_cast vert)]

end Field
end Erdos66.Pencil
