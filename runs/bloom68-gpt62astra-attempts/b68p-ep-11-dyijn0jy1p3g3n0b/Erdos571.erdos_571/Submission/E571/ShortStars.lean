import Submission.E571.ShortRouting

/-! From two reservoirs of physical stars to one fixed ample tuple. The
kernel bipartition only chooses which reservoir a group uses; it is not a
host coloring. A spare root and unused leaves of a terminal star are simply
dropped, not identified with roles in a different group. -/
noncomputable section
open SimpleGraph Function Finset
open scoped Classical
namespace Erdos571.Upper.ShortRouting
variable {V : Type*} {G : SimpleGraph V}

theorem Stars.pick {C : Finset V} {t N : ℕ} (rich : Stars G C t N) (ban : Finset V) (hban : ban.card ≤ N) :
    ∃ f : Fin (t+1) ↪ V, (∀ i : Fin t, G.Adj (f 0) (f i.succ) ∧ f i.succ ∈ C) ∧
      Disjoint (univ.image f) ban := by
  classical
  obtain ⟨a,ha,hsize⟩ := rich ban hban
  obtain ⟨leaf,hf⟩ := Embedding.exists_of_card_le_finset (α := Fin t) (by simpa using hsize)
  have hm (i : Fin t) := mem_sdiff.mp (hf (Set.mem_range_self i))
  have hne : a ∉ Set.range leaf := by
    rintro ⟨i,hi⟩; exact (mem_filter.mp (hm i).1).2.ne hi.symm
  let f : Fin (t+1) ↪ V := ⟨Fin.cons a leaf,Fin.cons_injective_of_injective hne leaf.injective⟩
  refine ⟨f,fun i => ⟨(mem_filter.mp (hm i).1).2,(mem_filter.mp (hm i).1).1⟩,disjoint_left.mpr ?_⟩
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact Fin.cases ha (fun i => (hm i).2) i

variable (K : Kernel)

/-- Bans handed to one group during the placement of the group forest. -/
def starBudget (t : ℕ) := (Fintype.card K.A - 1)*(t+1)

private def slot {N : ℕ} : K.PetalBranch (N+1) → K.A × Fin ((N+1)+1)
  | .inl x => (x, if K.IsCell x then 0 else (0 : Fin (N+1)).succ)
  | .inr (i,c) => (c.val,i.succ)

private theorem slot_inj (N : ℕ) : Injective (slot K (N := N)) := by
  rintro (x | ⟨i,c⟩) (y | ⟨j,d⟩) h
  · exact congrArg Sum.inl (congrArg Prod.fst h)
  · obtain rfl : x = d.val := congrArg Prod.fst h
    exact False.elim (Fin.succ_ne_zero j (by simpa [slot,d.prop] using (congrArg Prod.snd h).symm))
  · obtain rfl : y = c.val := (congrArg Prod.fst h).symm
    exact False.elim (Fin.succ_ne_zero i (by simpa [slot,c.prop] using congrArg Prod.snd h))
  · obtain rfl : c = d := Subtype.ext (congrArg Prod.fst h)
    obtain rfl : i = j := Fin.succ_injective _ (congrArg Prod.snd h)
    rfl

/-- A finite, labelled star per node of either color. The pool test on a
bond is only imposed on *distinct* centers. -/
theorem fullAmple_of_stars {k N P : ℕ} {black white : Finset V}
    (bs : Stars G black (N+1) (starBudget K (N+1))) (ws : Stars G white (N+1) (starBudget K (N+1)))
    (link : ∀ x ∈ black, ∀ y ∈ white, x ≠ y → Link G k P x y)
    (budget : K.routeBudget k (N+1) 0 ≤ P) : ∃ v, K.FullAmple k G N v := by
  classical
  obtain ⟨col⟩ := K.tree.isBipartite
  let pool (x : K.A) := if col x = 0 then black else white
  let t := N+1
  let ok (x : K.A) (f : Fin (t+1) ↪ V) := ∀ i : Fin t, G.Adj (f 0) (f i.succ) ∧ f i.succ ∈ pool x
  let foot (f : Fin (t+1) ↪ V) := univ.image f
  obtain ⟨f,hf,hd⟩ := PhysicalPacking.select_fresh ok foot ∅ (L := t+1)
    (fun f => card_image_le.trans (by simp)) (A := starBudget K t) (by simp [starBudget]) (by
      intro x ban hb
      by_cases h : col x = 0
      · simpa only [ok,pool,if_pos h,foot] using bs.pick ban hb
      · simpa only [ok,pool,if_neg h,foot] using ws.pick ban hb)
  let flat (p : K.A × Fin (t+1)) := f p.1 p.2
  have inj : Injective flat := by
    rintro ⟨x,i⟩ ⟨y,j⟩ eq
    obtain rfl : x = y := by
      by_contra h
      exact disjoint_iff_ne.mp (hd h) _ (mem_image_of_mem _ (mem_univ i)) _ (mem_image_of_mem _ (mem_univ j)) eq
    exact Prod.ext rfl ((f x).injective eq)
  let b : K.PetalBranch t ↪ V := ⟨flat ∘ slot K,inj.comp (slot_inj K N)⟩
  have cell (i : Fin t) (c : K.Cell) : b (K.branchInPetal i (.inl c.val)) = f c.val i.succ := by
    rw [K.branchInPetal_cell]; rfl
  have short (i : Fin t) (c : K.Cell) : b (K.branchInPetal i (.inr c)) = f c.val 0 := by
    simp [b,flat,slot,c.prop]
  have center (i : Fin t) (x : K.A) : b (K.branchInPetal i (.inl x)) ∈ pool x := by
    by_cases hx : K.IsCell x
    · exact cell i ⟨x,hx⟩ ▸ ((hf x).1 i).2
    · rw [K.branchInPetal_terminal i hx]; simpa [b,flat,slot,hx] using ((hf x).1 0).2
  refine ⟨_,K.fullAmple_of_petal_branch_links (by dsimp [t]; omega) b (fun i c => ?_) (fun i e => ?_) budget⟩
  · change G.Adj (b (K.branchInPetal i (.inl c.val))) (b (K.branchInPetal i (.inr c)))
    rw [cell,short]; exact ((hf c.val).1 i).1.symm
  · let x := e.val.out.1; let y := e.val.out.2
    have ha : K.D.Adj x y := K.bond_out_adj e
    let c (x : K.A) := b (K.branchInPetal i (.inl x))
    have hn : c x ≠ c y := fun eq => ha.ne (Sum.inl.inj ((K.branchInPetal i).injective (b.injective eq)))
    have cx : c x ∈ pool x := center i x
    have cy : c y ∈ pool y := center i y
    have diff : col x ≠ col y := col.valid ha
    change Link G k P (c x) (c y)
    by_cases hx : col x = 0
    · have hy : col y ≠ 0 := fun h => diff (hx.trans h.symm)
      exact link _ (by simpa [pool,hx] using cx) _ (by simpa [pool,hy] using cy) hn
    · have hy : col y = 0 := by by_contra h; apply diff; exact Fin.ext (by have := (col x).isLt; have := (col y).isLt; simp only [Fin.ext_iff,Fin.val_zero] at hx h; omega)
      exact (link _ (by simpa [pool,hy] using cy) _ (by simpa [pool,hx] using cx) hn.symm).symm

end Erdos571.Upper.ShortRouting
