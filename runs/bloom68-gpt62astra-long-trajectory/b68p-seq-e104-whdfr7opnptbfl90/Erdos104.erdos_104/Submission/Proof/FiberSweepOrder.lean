import Submission.Proof.FiberSweepSeams
import Submission.Proof.FiberSweepRows

/-! Construct finite rows from the polynomial fiber at an actual regular
probe. Thus the bounded change of geometric neighbors is enough to compile
sample-independent seam moves. Incomparable points need not have different
horizontal projections. -/
namespace Research104.FiberSweep.Polar
noncomputable section
open List Finset MvPolynomial
open scoped Classical
set_option linter.unusedSimpArgs false
variable {G : Type*}

theorem sorted_test (h : G → ℝ) (l : List G) (p : l.Pairwise (fun a b => h a<h b)) (i j : G) :
    (i,j) ∈ edges l ↔ i ∈ l ∧ j ∈ l ∧ h i<h j ∧ ∀ k ∈ l, h k ∉ Set.Ioo (h i) (h j) := by
  rw [edge_iff]; constructor
  · rintro ⟨a,b,rfl⟩; simp only [List.append_assoc,List.cons_append,List.nil_append] at *
    have pp := pairwise_append.mp p; have ii := pairwise_cons.mp pp.2.1; have jj := pairwise_cons.mp ii.2
    refine ⟨by simp,by simp,ii.1 _ (by simp),?_⟩; intro k hk ht
    rcases List.mem_append.mp hk with m|m
    · exact ht.1.asymm (pp.2.2 k m i (by simp))
    · rcases List.mem_cons.mp m with rfl|m; exact ht.1.false
      rcases List.mem_cons.mp m with rfl|m; exact ht.2.false; exact ht.2.asymm (jj.1 _ m)
  · rintro ⟨hi,hj,lt,no⟩; obtain ⟨a,b,rfl⟩ := List.append_of_mem hi
    have P := pairwise_append.mp p; have S := pairwise_cons.mp P.2.1
    have mem : j ∈ b := by
      rcases List.mem_append.mp hj with h|h; exact (lt.asymm (P.2.2 _ h _ (by simp))).elim
      rcases List.mem_cons.mp h with rfl|h; exact lt.false.elim; exact h
    cases b with
    | nil => simp at mem
    | cons k b =>
      rcases List.mem_cons.mp mem with rfl|mem
      · exact ⟨a,b,by simp⟩
      · exact (no k (by simp) ⟨S.1 _ (by simp),(pairwise_cons.mp S.2).1 _ mem⟩).elim

def byCoord (u : G → ℝ) (s : Finset G) := s.toList.mergeSort (fun i j => decide (u i≤u j))
theorem inRow (u : G → ℝ) (s : Finset G) (g : G) : g ∈ byCoord u s ↔ g ∈ s := (List.mergeSort_perm ..).mem_iff.trans Finset.mem_toList
theorem sortCoord (u : G → ℝ) (s : Finset G) (inj : Set.InjOn u s) : (byCoord u s).Pairwise (fun i j => u i<u j) := by
  have p := List.pairwise_mergeSort (le := fun i j : G => decide (u i≤u j)) (fun _ _ _ hi hj => by simpa using le_trans (of_decide_eq_true hi) (of_decide_eq_true hj))
    (fun i j => by simp [le_total (u i) (u j)]) s.toList
  have nd : (byCoord u s).Nodup := (mergeSort_perm ..).nodup_iff.mpr s.nodup_toList
  apply (p.and nd).imp_of_mem; intro a b ha hb h; exact (of_decide_eq_true h.1).lt_of_ne (fun eq => h.2 (inj ((inRow ..).mp ha) ((inRow ..).mp hb) eq))

variable [Fintype G]

/-- Rows are all the occupied equivalence classes of positive horizontal
continuation, with each class internally sorted. Every class contributes at
most once, no auxiliary labels or copies. -/
theorem actual_rows (F : P4) (b : ℝ×ℝ) (y : G → ℝ×ℝ) (inj : Function.Injective y)
    (root : ∀ g, eval (frame b (y g).1 (y g).2) F=0) (pos : ∀ g, 0<eval (frame b (y g).1 (y g).2) (pderiv 3 F)) :
    ∃ R : List (List G), R.flatten.Nodup ∧ (∀ g, g ∈ R.flatten) ∧ rowEdges R=arcs F b y := by
  let C (i : G) := univ.filter (fun j => Linked F b (y i) (y j))
  let u (i : G) := (y i).1
  let S := univ.image C
  let R := S.toList.map (byCoord u)
  have mem (i j : G) : j ∈ C i ↔ Linked F b (y i) (y j) := by simp [C]
  have self (i : G) : i ∈ C i := (mem i i).mpr (linked_of_eq (root i) (pos i))
  have eqC (i j k : G) (a : k ∈ C i) (h : k ∈ C j) : C i=C j := by
    have ij := ((mem i k).mp a).trans ((mem j k).mp h).symm
    ext s; rw [mem,mem]; exact ⟨ij.symm.trans,ij.trans⟩
  have unique (i : G) : Set.InjOn u (C i) := fun j hj k hk eq => inj ((((mem i j).mp hj).symm.trans ((mem i k).mp hk)).same_height eq)
  have classRow (i : G) : byCoord u (C i) ∈ R := mem_map.mpr ⟨C i,Finset.mem_toList.mpr (mem_image_of_mem C (mem_univ i)),rfl⟩
  have rows (r : List G) (hr : r ∈ R) : ∃ i, r=byCoord u (C i) := by
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp hc); exact ⟨i,rfl⟩
  have dp : R.flatten.Nodup := by
    apply nodup_flatten.mpr; constructor
    · intro r hr; obtain ⟨i,rfl⟩ := rows r hr; exact (mergeSort_perm ..).nodup_iff.mpr (C i).nodup_toList
    · apply List.pairwise_map.mpr; apply S.nodup_toList.imp_of_mem
      intro A B hA hB ne g hga hgb; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp hA)
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp hB)
      exact ne (eqC i j g ((inRow ..).mp hga) ((inRow ..).mp hgb))
  refine ⟨R,dp,fun g => mem_flatten.mpr ⟨_,classRow g,(inRow ..).mpr (self g)⟩,?_⟩
  ext e; obtain ⟨i,j⟩ := e; constructor
  · intro h; obtain ⟨r,hr,h⟩ := mem_biUnion.mp h; obtain ⟨k,rfl⟩ := rows _ (List.mem_toFinset.mp hr)
    obtain ⟨mi,mj,lt,no⟩ := (sorted_test _ _ (sortCoord u _ (unique k)) i j).mp h
    have ki := (mem k i).mp ((inRow ..).mp mi); have kj := (mem k j).mp ((inRow ..).mp mj)
    have dir := (ki.symm.trans kj).resolve_right (fun ⟨L⟩ => lt.not_ge L.ordered)
    exact mem_filter.mpr ⟨mem_univ _,fun e => lt.ne (congrArg u e),⟨⟨dir.some,fun s hs => no s ((inRow ..).mpr ((mem k s).mpr (ki.trans hs)))⟩⟩⟩
  · intro h; obtain ⟨ne,⟨N⟩⟩ := (mem_filter.mp h).2; refine mem_biUnion.mpr ⟨_,List.mem_toFinset.mpr (classRow i),?_⟩
    have z : Linked F b (y i) (y j) := Or.inl ⟨N.link⟩
    exact (sorted_test _ _ (sortCoord u _ (unique i)) i j).mpr ⟨(inRow ..).mpr (self i),(inRow ..).mpr ((mem i j).mpr z),
      N.link.ordered.lt_of_ne (fun e => ne (inj (z.same_height e))),fun k hk => N.internal k ((mem i k).mp ((inRow ..).mp hk))⟩

/-- Compile a transition to the actual directed adjacency constraints.
Supply the geometric difference, NOT a per-pair projection bound. -/
theorem compile_slice (F : P4) (b : ℝ×ℝ) (y : G → ℝ×ℝ) (inj : Function.Injective y)
    (root : ∀ g, eval (frame b (y g).1 (y g).2) F=0) (pos : ∀ g, 0<eval (frame b (y g).1 (y g).2) (pderiv 3 F))
    (w : List G) (nd : w.Nodup) (inW : ∀ g, g ∈ w) (m : Movie G w) :
    ∃ (v : List G) (out : Movie G v), v.Perm w ∧ arcs F b y ⊆ edges v ∧ m.states ⊆ out.states ∧
      out.stats.starts=m.stats.starts ∧ out.stats.ends=m.stats.ends ∧ out.stats.swaps=m.stats.swaps ∧
      out.stats.seams ≤ m.stats.seams+6*(arcs F b y\edges w).card := by
  obtain ⟨R,dr,_,eq⟩ := actual_rows F b y inj root pos
  obtain ⟨v,out,per,has,st,a,c,d,h⟩ := rewire w nd R dr (fun g _ => inW g) m
  refine ⟨v,out,per,?_,st,a,c,d,eq ▸ h⟩; rintro ⟨i,j⟩ he; rw [←eq] at he
  obtain ⟨r,hr,ed⟩ := mem_biUnion.mp he; exact (edge_iff ..).mpr (((edge_iff ..).mp ed).trans (has r (List.mem_toFinset.mp hr)))

end
end Research104.FiberSweep.Polar
