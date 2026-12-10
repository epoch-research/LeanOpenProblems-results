import Submission.RetireSpec

/-! Glue block-simple connectors and distinct interblock anchors into a simple cycle. -/
open SimpleGraph Finset
namespace Erdos184.Retire
open scoped Classical
variable {V I : Type*} {G : SimpleGraph V}

/-- Concatenate a line of vertex-disjoint simple paths, successive paths joined by one edge. -/
private theorem chainOfPaths {k : ℕ} {a b : Fin (k+1) → V} (c : ∀ j, G.Walk (a j) (b j))
    (hpath : ∀ j, (c j).IsPath) (hdisj : ∀ i j, i ≠ j → (c i).support.Disjoint (c j).support)
    (ha : ∀ j : Fin k, G.Adj (b j.castSucc) (a j.succ)) :
    ∃ q : G.Walk (a 0) (b (Fin.last k)), q.IsPath ∧ (c 0).length ≤ q.length ∧
      (∀ v, v ∈ q.support ↔ ∃ j, v ∈ (c j).support) ∧
      q.edgeSet = Set.range (fun j : Fin k ↦ s(b j.castSucc,a j.succ)) ∪ (⋃ j, (c j).edgeSet) := by
  have hpre (j : Fin (k+1)) : ∃ q : G.Walk (a 0) (b j), q.IsPath ∧ (c 0).length ≤ q.length ∧
      (∀ v, v ∈ q.support ↔ ∃ i ≤ j, v ∈ (c i).support) ∧
      (∀ e, e ∈ q.edgeSet ↔ (∃ i : Fin k, i.val < j.val ∧ e = s(b i.castSucc,a i.succ)) ∨
        ∃ i ≤ j, e ∈ (c i).edgeSet) := by
    induction j using Fin.induction with
    | zero => exact ⟨c 0, hpath 0, le_rfl, by simp, by simp⟩
    | succ j ih =>
      have hJ1 : j.succ.val = j.val + 1 := rfl
      have hJ2 : j.castSucc.val = j.val := rfl
      obtain ⟨w,hw,hlen,hs,he⟩ := ih
      let p := w.append ((c j.succ).cons (ha j))
      have hs' : p.support = w.support ++ (c j.succ).support := by simp [p, Walk.support_append]
      have hpath' : p.IsPath := by
        apply Walk.IsPath.mk'
        rw [hs', List.nodup_append']
        refine ⟨hw.support_nodup, (hpath _).support_nodup, List.disjoint_left.mpr ?_⟩
        intro v hv hvc
        obtain ⟨i,hi,hvi⟩ := (hs v).mp hv
        exact List.disjoint_left.mp (hdisj i j.succ (Fin.castSucc_lt_succ.trans_le' hi).ne) hvi hvc
      refine ⟨p,hpath', by simp [p]; omega, fun v ↦ ?_, fun e ↦ ?_⟩
      · rw [hs', List.mem_append, hs]
        constructor
        · rintro (⟨i, hi, hh⟩|hh)
          · exact ⟨i,hi.trans Fin.castSucc_lt_succ.le,hh⟩
          · exact ⟨_,le_rfl,hh⟩
        · rintro ⟨i,hi,hh⟩
          by_cases heq : i = j.succ
          · exact Or.inr (heq ▸ hh)
          · exact Or.inl ⟨i, by omega, hh⟩
      · simp only [p, Walk.edgeSet_append, Walk.edgeSet_cons, Set.mem_union,
          Set.mem_insert_iff, he]
        constructor
        · rintro ((⟨i,hi,hh⟩|⟨i,hi,hh⟩)|hh|hh)
          · exact Or.inl ⟨i,by omega,hh⟩
          · exact Or.inr ⟨i,by omega,hh⟩
          · exact Or.inl ⟨j,by omega,hh⟩
          · exact Or.inr ⟨_,le_rfl,hh⟩
        · rintro (⟨i,hi,hh⟩|⟨i,hi,hh⟩)
          · by_cases hij : i = j
            · subst i; exact Or.inr (Or.inl hh)
            · exact Or.inl (Or.inl ⟨i,by omega,hh⟩)
          · by_cases hij : i = j.succ
            · subst i; exact Or.inr (Or.inr hh)
            · exact Or.inl (Or.inr ⟨i,by omega,hh⟩)
  obtain ⟨q,hq,hl,hs,he⟩ := hpre (Fin.last k)
  exact ⟨q,hq,hl,fun v ↦ by simpa [Fin.le_last] using hs v, by
    ext e
    simpa [eq_comm, Fin.isLt, Fin.le_last] using he e⟩

private theorem notMem_start_tail {x y : V} {p : G.Walk x y} (hp : p.IsPath) : x ∉ p.support.tail := by
  have h : (x :: p.support.tail).Nodup := p.cons_tail_support.symm ▸ hp.support_nodup
  exact h.notMem

namespace Route
variable {D : I → Finset V} {label : V → I} {A R : Finset V} {x y : V}

/-- Glue the supplied return connectors to a nonempty job `p`. Each itinerary block is
visited just once. Interiors lie in `R`, and all intermediate ports are outside `A`.
The resulting cycle uses precisely the job, anchor, and connector edge sets. -/
theorem assembleCycle (d : Route G D label A R y x) (p : G.Walk x y) (hp : p.IsPath)
    (hpos : 0 < p.length) (hA : ∀ z ∈ p.support, z ∈ A) (hAR : Disjoint A R)
    (hD : ∀ i j : I, i ≠ j → Disjoint (D i) (D j))
    (c : ∀ j, G.Walk (d.entry j) (d.exitPort j)) (hc : ∀ j, (c j).IsPath)
    (hcLen : ∀ j, d.entry j ≠ d.exitPort j → 2 ≤ (c j).length)
    (hcMem : ∀ j z, z ∈ (c j).support → z ≠ d.entry j → z ≠ d.exitPort j → z ∈ D (d.box j) ∧ z ∈ R) :
    ∃ q : G.Walk x x, q.IsCycle ∧
      q.edgeSet = p.edgeSet ∪ Set.range d.edge ∪ (⋃ j, (c j).edgeSet) := by
  have hxy : x ≠ y := fun h ↦ Walk.not_nil_iff_lt_length.mpr hpos (hp.nil_iff_eq.mpr h)
  have hx := hA x p.start_mem_support
  have hy := hA y p.end_mem_support
  have hen (j : Fin (d.k+1)) : d.entry j = y ∨ d.entry j ∉ A := Fin.cases
    (by simp) (fun i ↦ Or.inr (by simpa using (d.dst_out i).1)) j
  have hex (j : Fin (d.k+1)) : d.exitPort j = x ∨ d.exitPort j ∉ A := Fin.lastCases
    (by simp) (fun i ↦ Or.inr (by simpa using (d.src_out i).1)) j
  have hblock (j) (z) (hz : z ∈ (c j).support) : z ∈ D (d.box j) := by
    by_cases he : z = d.entry j
    · exact he ▸ d.entry_mem j
    by_cases hf : z = d.exitPort j
    · exact hf ▸ d.exitPort_mem j
    exact (hcMem j z hz he hf).1
  have hd (i j) (hne : i ≠ j) : (c i).support.Disjoint (c j).support :=
    List.disjoint_left.mpr fun z hzi hzj ↦
      Finset.disjoint_left.mp (hD _ _ (d.box_inj.ne hne)) (hblock _ z hzi) (hblock _ z hzj)
  have hh (j : Fin d.k) : G.Adj (d.exitPort j.castSucc) (d.entry j.succ) := by simpa using d.adj j
  obtain ⟨a,ha,hlen,hs,hed⟩ := chainOfPaths c hc hd hh
  let q := a.copy d.entry_zero d.exitPort_last
  have hq : q.IsPath := (Walk.isPath_copy a _ _).mpr ha
  have hfirst : d.entry 0 ≠ d.exitPort 0 := by
    rw [d.entry_zero]
    rcases hex 0 with h | h
    · rw [h]; exact hxy.symm
    · exact fun hy' ↦ h (hy' ▸ hy)
  have hl : 1 < q.length := by
    dsimp only [q]
    rw [Walk.length_copy]
    exact (hcLen 0 hfirst).trans hlen
  have hshare {z : V} (hz : z ∈ A) (hzq : z ∈ q.support) : z = y ∨ z = x := by
    obtain ⟨j,hj⟩ := (hs z).mp (by simpa only [q, Walk.support_copy] using hzq)
    by_cases he : z = d.entry j
    · obtain h | h := hen j
      · exact Or.inl (he.trans h)
      · exact False.elim (h (he ▸ hz))
    by_cases hf : z = d.exitPort j
    · obtain h | h := hex j
      · exact Or.inr (hf.trans h)
      · exact False.elim (h (hf ▸ hz))
    exact False.elim (Finset.disjoint_left.mp hAR hz (hcMem j z hj he hf).2)
  have ht : p.support.tail.Disjoint q.support.tail := by
    apply List.disjoint_left.mpr
    intro z h1 h2
    rcases hshare (hA z (List.mem_of_mem_tail h1)) (List.mem_of_mem_tail h2) with rfl | rfl
    · exact notMem_start_tail hq h2
    · exact notMem_start_tail hp h1
  refine ⟨p.append q, hp.isCycle_append hq ht (Or.inr hl), ?_⟩
  rw [Walk.edgeSet_append, show q.edgeSet = a.edgeSet from Walk.edgeSet_copy .., hed, Set.union_assoc]
  simp only [d.exitPort_castSucc, d.entry_succ]
  rfl

end Route
end Erdos184.Retire
