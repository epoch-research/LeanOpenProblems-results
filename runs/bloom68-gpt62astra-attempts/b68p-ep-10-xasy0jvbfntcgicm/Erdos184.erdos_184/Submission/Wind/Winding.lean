import Submission.Wind.Splitting

/-! # Winding of a successor orbit

The normalized positive circular increments telescope to the (integer) number
of two-step descents. In a bipartite graph each color class on a circuit has a
maximum label, giving two *distinct* descents.
-/
namespace EG184Winding
open SimpleGraph Equiv Function Finset
open scoped Classical
noncomputable section

/-- Clockwise distance divided by the circumference. The numerator is exactly
`[b - a]ₙ`, with residue in `0, …, n-1`. -/
def circularDistance {n : ℕ} (a b : Fin n) : ℚ := ((b.val + n - a.val) % n : ℕ) / (n : ℚ)

lemma circularDistance_formula {n : ℕ} (a b : Fin n) : circularDistance a b =
    ((b.val : ℚ) - a.val) / (n : ℚ) + if b.val < a.val then 1 else 0 := by
  have hn : n ≠ 0 := by have := a.isLt; omega
  have hab : a.val ≤ b.val+n := by omega
  unfold circularDistance
  split_ifs with h
  · rw [Nat.mod_eq_of_lt (show b.val + n - a.val < n by omega), Nat.cast_sub hab, Nat.cast_add]
    field_simp; ring
  · have heq : (b.val + n - a.val) % n = b.val - a.val := by
      rw [show b.val + n - a.val = b.val - a.val + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [heq,Nat.cast_sub (by omega),add_zero]

namespace Orientation
variable {V : Type*} [Fintype V] {G : SimpleGraph V} (O : Orientation G)

/-- The integer two-step descent count of one circuit. -/
def windingCount (r : V → ℕ) {p : Perm G.edgeSet} (C : Circuit p) : ℕ :=
  ∑ i : Slot C, O.turn r i.val (p i.val)

/-- The actual winding: sum of normalized circular distances from tail of each
dart to head of the following dart. -/
def winding (label : V ≃ Fin (Fintype.card V)) {p : Perm G.edgeSet} (C : Circuit p) : ℚ :=
  ∑ i : Slot C, circularDistance (label (O.dart i.val).fst) (label (O.dart (p i.val)).snd)

theorem winding_eq_count (label : V ≃ Fin (Fintype.card V)) {p : Perm G.edgeSet}
    (hp : O.Follows p) (C : Circuit p) :
    O.winding label C = (O.windingCount (fun v => (label v).val) C : ℚ) := by
  classical
  let L (i : Slot C) : ℚ := (label (O.dart i.val).fst).val
  let s := advance C
  let t (i : Slot C) := O.turn (fun v => (label v).val) i.val (p i.val)
  have term (i : Slot C) : circularDistance (label (O.dart i.val).fst) (label (O.dart (p i.val)).snd) =
      (L (s (s i)) - L i) / (Fintype.card V : ℚ) + t i := by
    rw [circularDistance_formula]; simp only [L,s,advance_val,← hp (p i.val),t,turn]
    split_ifs <;> simp
  have hz : ∑ i, L (s (s i)) = ∑ i, L i := (Equiv.sum_comp s (fun i => L (s i))).trans (Equiv.sum_comp s L)
  simp only [winding,windingCount,term,Finset.sum_add_distrib,← Finset.sum_div,
    Finset.sum_sub_distrib,hz,sub_self,zero_div,zero_add,Nat.cast_sum,t]

lemma sum_windingCount (r : V → ℕ) (p : Perm G.edgeSet) :
    ∑ C : Circuit p, O.windingCount r C = O.cost r p :=
  Fintype.sum_fiberwise (circuit p) (fun e => O.turn r e (p e))

omit [Fintype V] in
/-- Every nonempty set of positions closed under the two-step successor
contains a descent, witnessed by an element of maximum tail label. -/
lemma exists_descent (r : V → ℕ) (hr : Injective r) {p : Perm G.edgeSet} (hp : O.Follows p)
    {C : Circuit p} {S : Finset (Slot C)} (hne : S.Nonempty)
    (hclosed : ∀ i ∈ S, advance C (advance C i) ∈ S) :
    ∃ i ∈ S, O.turn r i.val (p i.val) = 1 := by
  obtain ⟨i,hi,hmax⟩ := S.exists_max_image (fun i => r (O.dart i.val).fst) hne
  have hle := hmax _ (hclosed i hi)
  simp only [advance_val, ← hp (p i.val)] at hle
  have hne' := hr.ne (O.two_step_ne hp i.val)
  exact ⟨i,hi,if_pos (lt_of_le_of_ne hle hne')⟩

lemma windingCount_pos (r : V → ℕ) (hr : Injective r) {p : Perm G.edgeSet} (hp : O.Follows p)
    (C : Circuit p) : 1 ≤ O.windingCount r C := by
  obtain ⟨i,hi,h⟩ := O.exists_descent r hr hp (C := C) univ_nonempty (fun _ _ => mem_univ _)
  rw [← h]; exact single_le_sum (f := fun j : Slot C => O.turn r j.val (p j.val)) (fun _ _ => Nat.zero_le _) hi

/-- Each orbit of the two-step successor supplies its own descent. -/
lemma count_square_le_windingCount (r : V → ℕ) (hr : Injective r) {p : Perm G.edgeSet}
    (hp : O.Follows p) (C : Circuit p) : count (advance C * advance C) ≤ O.windingCount r C := by
  classical
  let q := advance C * advance C
  have pick (A : Circuit q) : ∃ i : Slot C, circuit q i = A ∧ O.turn r i.val (p i.val) = 1 := by
    let S := univ.filter fun i => circuit q i = A
    obtain ⟨i,hi,h⟩ := O.exists_descent r hr hp (S := S)
      ⟨A.out,mem_filter.mpr ⟨mem_univ _,A.out_eq⟩⟩
      (fun i hi => mem_filter.mpr ⟨mem_univ _,(circuit_step q i).trans (mem_filter.mp hi).2⟩)
    exact ⟨i,(mem_filter.mp hi).2,h⟩
  choose f hclass hdesc using pick
  simp only [windingCount,turn,sum_boole,Nat.cast_id]
  rw [count,← card_univ]
  exact card_le_card_of_injOn f (fun A _ => mem_filter.mpr ⟨mem_univ _,by
    simpa [turn] using hdesc A⟩) (fun A _ B _ h => (hclass A).symm.trans ((congrArg _ h).trans (hclass B)))

/-- Every even-length circuit, irrespective of bipartiteness of the ambient
graph, has at least two units of winding. -/
lemma two_le_windingCount_of_even (r : V → ℕ) (hr : Injective r) {p : Perm G.edgeSet}
    (hp : O.Follows p) (C : Circuit p) (he : Even (Fintype.card (Slot C))) :
    2 ≤ O.windingCount r C := by
  apply le_trans (two_le_count_square (advance C) he ?_) (O.count_square_le_windingCount r hr hp C)
  intro i h
  have hi : p (p i.val) = i.val := congrArg Subtype.val h
  exact O.two_step_ne hp i.val ((hp (p i.val)).trans (congrArg (fun e => (O.dart e).fst) hi))

lemma two_le_windingCount_of_bipartite (r : V → ℕ) (hr : Injective r) {p : Perm G.edgeSet}
    (hp : O.Follows p) (hb : G.IsBipartite) (C : Circuit p) : 2 ≤ O.windingCount r C := by
  classical
  obtain ⟨col⟩ := hb
  let c (i : Slot C) := col (O.dart i.val).fst
  have flip (i : Slot C) : c i ≠ c (advance C i) := by
    change col _ ≠ col (O.dart (p _)).fst
    rw [← hp i.val]; exact col.map_adj (O.dart i.val).adj
  have keep (i : Slot C) : c (advance C (advance C i)) = c i := by
    have := flip i; have := flip (advance C i); omega
  have desc (x : Slot C) : ∃ i : Slot C, c i = c x ∧ O.turn r i.val (p i.val) = 1 := by
    let S := univ.filter fun i => c i = c x
    obtain ⟨i,hi,ht⟩ := O.exists_descent r hr hp (S := S) ⟨x,by simp [S]⟩
      (fun j hj => mem_filter.mpr ⟨mem_univ _,(keep j).trans (mem_filter.mp hj).2⟩)
    exact ⟨i,(mem_filter.mp hi).2,ht⟩
  let x : Slot C := Classical.choice inferInstance
  obtain ⟨i,hi,ti⟩ := desc x
  obtain ⟨j,hj,tj⟩ := desc (advance C x)
  have hn : i ≠ j := fun h => flip x (hi.symm.trans ((congrArg c h).trans hj))
  have h := sum_le_sum_of_subset_of_nonneg (subset_univ ({i,j} : Finset _))
    (f := fun a : Slot C => O.turn r a.val (p a.val)) (fun _ _ _ => Nat.zero_le _)
  simpa only [sum_pair hn,ti,tj, windingCount] using h

end Orientation
end
end EG184Winding
