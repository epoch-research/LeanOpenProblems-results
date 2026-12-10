import Submission.Short184Close

/-! # One request within a core, or two requests across a matched pair

Each job is supplied with its `Ready.assemble` proof, and exact raw-edge and
terminal accounts. In particular no terminal gets billed for an unmatched
or trimmed edge.
-/

namespace EG184.Routing.ShortPaths

variable {I V : Type*} [Fintype I]

open scoped Classical in
private noncomputable def oneJob (p : Strand I V) : Job I V :=
  ⟨p.col, p.raw, fun k ↦ if k = p.src then some (p.b,p.a) else none⟩

open scoped Classical in
private noncomputable def twoJob (p q : Strand I V) : Job I V :=
  ⟨p.col, p.raw + q.raw, fun k ↦ if k = p.src then some (q.a,p.a)
    else if k = p.dst then some (p.b,q.b) else none⟩

private def tipAt : Option (V × V) → Multiset V
  | none => 0
  | some (a,b) => {a} + {b}

private def drawAt (w : List V) : Option (V × V) → Multiset (Sym2 V)
  | none => 0
  | some _ => wordEdges w

private theorem sum_one (p : Strand I V) {A : Type*} [AddCommMonoid A]
    (g : I → Option (V × V) → A) (hz : ∀ k, g k none = 0) :
    (∑ k, g k ((oneJob p).req k)) = g p.src (some (p.b,p.a)) := by
  classical
  simp [oneJob, apply_ite (g _), hz]

private theorem sum_two (p q : Strand I V) (hne : p.src ≠ p.dst) {A : Type*} [AddCommMonoid A]
    (g : I → Option (V × V) → A) (hz : ∀ k, g k none = 0) :
    (∑ k, g k ((twoJob p q).req k)) = g p.src (some (q.a,p.a)) + g p.dst (some (p.b,q.b)) := by
  classical
  let f k := g k ((twoJob p q).req k)
  calc
    ∑ k, f k = ∑ k ∈ {p.src,p.dst}, f k := by
      symm; apply Finset.sum_subset (Finset.subset_univ _)
      intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      simp [f, twoJob, (not_or.mp hk).1, (not_or.mp hk).2, hz]
    _ = _ := by simp [f, hne, twoJob, hne.symm]

/-- Close one path by returning from its end to its start in their common core. -/
theorem same_job {C : I → Finset V} {lab : V → Label} {p : Strand I V}
    (hp : p.Valid C lab) (hs : p.src = p.dst) :
    ∃ j : Job I V, Ready C lab j ∧ j.raw = p.raw ∧ j.tips = p.tips := by
  classical
  refine ⟨oneJob p, ⟨?_,?_⟩, rfl, ?_⟩
  · intro k x y hr
    by_cases hk : k = p.src
    · subst k
      obtain ⟨rfl,rfl⟩ : p.b = x ∧ p.a = y := by simpa [oneJob] using hr
      exact ⟨hs ▸ hp.right, hp.left, hp.nonroute p.right_mem, hp.nonroute p.left_mem, hp.ne.symm⟩
    · simp [oneJob,hk] at hr
  · intro w hw
    have h : Local C lab p.col p.src p.b p.a (w p.src) := hw _ _ _ (by simp [oneJob])
    obtain ⟨D, hd, hg, hn⟩ := JourneySeal.close_words hp.path h.1.1 (h.1.2.1.trans p.last.symm)
      (h.1.2.2.trans p.head.symm) (by
        intro z hz hm
        by_cases h₁ : z = p.b
        · exact Or.inl ((congrArg some h₁).trans h.1.2.1.symm)
        by_cases h₂ : z = p.a
        · exact Or.inr ((congrArg some h₂).trans h.1.2.2.symm)
        exact (hp.nonroute hm (h.2.2 z hz h₁ h₂)).elim)
    have draw : (oneJob p).drawn w = wordEdges (w p.src) :=
      sum_one p (fun k ↦ drawAt (w k)) (fun _ ↦ rfl)
    exact ⟨D, hd.trans (congrArg (p.raw + ·) draw.symm), hg, hn⟩
  · exact (sum_one p (fun _ ↦ tipAt) (fun _ ↦ rfl)).trans (add_comm ..)

/-- The paths have the same ordered tag, but the second is traversed backwards. -/
theorem pair_job {C : I → Finset V} {lab : V → Label} {p q : Strand I V}
    (hd : Pairwise fun i j ↦ Disjoint (C i) (C j)) (hp : p.Valid C lab) (hq : q.Valid C lab)
    (he : p.tag = q.tag) (hne : p.src ≠ p.dst) (sep : List.Disjoint p.word q.word) :
    ∃ j : Job I V, Ready C lab j ∧ j.raw = p.raw + q.raw ∧ j.tips = p.tips + q.tips := by
  classical
  have hc : q.col = p.col := congrArg Prod.fst he.symm
  have hs : q.src = p.src := congrArg (fun k : Col × I × I ↦ k.2.1) he.symm
  have ht : q.dst = p.dst := congrArg (fun k : Col × I × I ↦ k.2.2) he.symm
  have qsafe {z : V} (hz : z ∈ q.word) : lab z ≠ (p.col,true) := hc ▸ hq.nonroute hz
  refine ⟨twoJob p q, ⟨?_,?_⟩, rfl, ?_⟩
  · intro k x y hr
    by_cases hk : k = p.src
    · subst k
      obtain ⟨rfl,rfl⟩ : q.a = x ∧ p.a = y := by simpa [twoJob] using hr
      exact ⟨hs ▸ hq.left, hp.left, qsafe q.left_mem, hp.nonroute p.left_mem,
        fun e ↦ sep p.left_mem (e ▸ q.left_mem)⟩
    by_cases hk' : k = p.dst
    · subst k
      obtain ⟨rfl,rfl⟩ : p.b = x ∧ q.b = y := by simpa [twoJob,hne.symm] using hr
      exact ⟨hp.right, ht ▸ hq.right, hp.nonroute p.right_mem, qsafe q.right_mem,
        fun e ↦ sep p.right_mem (e ▸ q.right_mem)⟩
    · simp [twoJob,hk,hk'] at hr
  · intro w hw
    have u : Local C lab p.col p.src q.a p.a (w p.src) := hw _ _ _ (by simp [twoJob])
    have d : Local C lab p.col p.dst p.b q.b (w p.dst) := hw _ _ _ (by simp [twoJob,hne.symm])
    obtain ⟨D,hD,hg,hn⟩ := close_pair hp hq hc (hd hne) sep u d
    have draw : (twoJob p q).drawn w = wordEdges (w p.src) + wordEdges (w p.dst) :=
      sum_two p q hne (fun k ↦ drawAt (w k)) (fun _ ↦ rfl)
    exact ⟨D, hD.trans (congrArg ((p.raw + q.raw) + ·) draw.symm), hg, hn⟩
  · apply (sum_two p q hne (fun _ ↦ tipAt) (fun _ ↦ rfl)).trans
    dsimp only [tipAt, Strand.tips]; ac_rfl

end EG184.Routing.ShortPaths
