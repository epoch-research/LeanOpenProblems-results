import Submission.D713RouteWeak

/-! Compose the four legs of a routed rectangle, then delete one edge of its rim. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace D713.Route
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V Z : Type*} {G : SimpleGraph V} {l : Labels V Z} {h r : ℕ} {z : Fin h → V}

def Fan.join (F : Fan G l r z) (i j : Fin h) := (F.p i).reverse.append (F.p j)

theorem not_start {x y : V} {p : G.Walk x y} (hp : p.IsPath) : x ∉ p.support.tail :=
  List.Nodup.notMem (p.cons_tail_support.symm ▸ hp.support_nodup)

theorem Fan.join_valid (F : Fan G l r z) {i j : Fin h} (ij : i ≠ j) : Valid l (F.join i j) := by
  have sep := Finset.disjoint_left.mp (F.sep i j ij)
  have hi := F.valid i; have hj := F.valid j
  constructor
  · rw [Walk.isPath_def,Fan.join,Walk.support_append,List.nodup_append']; refine ⟨by simpa using hi.1.support_nodup,hj.1.support_nodup.tail,?_⟩
    intro v hv h; rw [Walk.support_reverse,List.mem_reverse,← (F.p i).cons_tail_support,List.mem_cons] at hv
    rcases hv with rfl|hv
    · exact not_start hj.1 h
    · exact sep (show Sum.inl v ∈ foot l (F.p i) by simpa [foot] using hv) (by simpa [foot] using h)
  · rw [Fan.join,Walk.edges_append,List.pairwise_append]; refine ⟨((valid_rev ..).mpr hi).2,hj.2,?_⟩
    intro e he f hf; apply Finset.disjoint_left.mpr; intro a ha hb
    have he' : e ∈ (F.p i).edges := by simpa using he
    exact sep (show Sum.inr a ∈ foot l (F.p i) by simpa [foot,marks] using (show ∃ e ∈ (F.p i).edges, a ∈ l e from ⟨_,he',ha⟩))
      (by simpa [foot,marks] using (show ∃ f ∈ (F.p j).edges, a ∈ l f from ⟨_,hf,hb⟩))

theorem Fan.join_names (F : Fan G l r z) (i j : Fin h) : names l (F.join i j) ⊆ insert (.inl (z i)) (insert (.inl (z j)) F.used) := by
  have each (k : Fin h) : names l (F.p k) ⊆ insert (.inl (z k)) F.used := by
    rw [← names_rev, names_eq]; exact insert_subset_insert _ (subset_biUnion_of_mem (fun k ↦ foot l (F.p k).reverse) (mem_univ k))
  intro a ha; have alt : a ∈ names l (F.p i) ∨ a ∈ names l (F.p j) := by
    cases a with
    | inl v => simpa [Fan.join,names,Walk.mem_support_append_iff] using ha
    | inr v => simpa [Fan.join,names,marks,or_and_right,exists_or] using ha
  rcases alt with hi|hj
  · have := each i hi; simp only [mem_insert] at this ⊢; tauto
  · have := each j hj; simp only [mem_insert] at this ⊢; tauto

theorem grid_rim {B : Finset V} {m : ℕ} (net : Grid G l B r h m) (hr : 0 < r)
    {i j : Fin h} (ij : i ≠ j) {b c : Fin m} (bc : b ≠ c) : Rim G l (4*r-1) := by
  let F := net.fan b; let H := net.fan c
  let p := F.join i j; let w := H.join j i
  have hp := F.join_valid ij; have hw := H.join_valid ij.symm
  have lp : p.length = 2*r := by simp [p,Fan.join,F.len,two_mul]
  have lw : w.length = 2*r := by simp [w,Fan.join,H.len,two_mul]
  have sep := Finset.disjoint_left.mp (net.across b c bc)
  have cyc : (p.append w).IsCycle := hp.1.isCycle_append hw.1 (by
    intro v hv hv'; have ni := not_start hp.1; have nj := not_start hw.1
    have hvi : v ≠ net.router i := fun eq ↦ ni (eq ▸ hv); have hvj : v ≠ net.router j := fun eq ↦ nj (eq ▸ hv')
    have arg {x y : V} (t : G.Walk x y) (ht : v ∈ t.support.tail) : Sum.inl v ∈ names l t := by simpa [names] using (List.tail_subset t.support ht)
    exact sep (by simpa [hvi,hvj] using F.join_names i j (arg p hv)) (by simpa [hvi,hvj] using H.join_names j i (arg w hv'))) (Or.inl (by change 1 < p.length; omega))
  have rain : (p.append w).edges.Pairwise (fun e f ↦ Disjoint (l e) (l f)) := by
    rw [Walk.edges_append,List.pairwise_append]; refine ⟨hp.2,hw.2,?_⟩
    intro e he f hf; apply Finset.disjoint_left.mpr; intro a ha hb
    have arg {x y : V} (t : G.Walk x y) (e) (he : e ∈ t.edges) (ha : a ∈ l e) : Sum.inr a ∈ names l t := by simp [names,marks]; exact ⟨e,he,ha⟩
    exact sep (by simpa using F.join_names i j (arg p e he ha)) (by simpa using H.join_names j i (arg w f hf hb))
  have len : (p.append w).length = 4*r := by rw [Walk.length_append,lp,lw]; omega
  generalize e : p.append w = W at cyc rain len
  cases W with
  | nil => simp at len; omega
  | @cons _ y _ h w =>
    rw [Walk.edges_cons,List.pairwise_cons] at rain
    refine ⟨y,_,h.symm,w,by simp at len; omega,⟨((Walk.cons_isCycle_iff ..).mp cyc).1,rain.2⟩,?_⟩
    apply Finset.disjoint_left.mpr; intro a ha hb; obtain ⟨f,hf,ha⟩ := mem_biUnion.mp ha
    exact Finset.disjoint_left.mp (rain.1 f (List.mem_toFinset.mp hf)) (by simpa [Sym2.eq_swap] using hb) ha
end
end D713.Route
