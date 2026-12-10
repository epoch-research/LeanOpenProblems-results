import Submission.LiftJoin

/-! Scan the path left by cutting one projected cycle edge. At each fresh
projected position the incoming and outgoing body incidences can require a
change of representative. The cut edge is kept for the final closure. -/
namespace EG.Lift
open SimpleGraph
variable {B R : ES} {X Z : VS} {π : ℕ → ℕ} {D : ℕ}
def todo (A : ES) (π : ℕ → ℕ) (c : Sym2 ℕ) {i j : ℕ} (q : Full.Walk i j) : ES := insert c (pull A π (walkEdges q))

lemma todo_sub {A : ES} {π : ℕ → ℕ} {c : Sym2 ℕ} (hc : c ∈ A) {i j : ℕ} (q : Full.Walk i j) :
    todo A π c q ⊆ A := Finset.insert_subset hc (Finset.filter_subset ..)

lemma Setup.noSpoke (s : Setup B R X Z π D) (t : ℕ) {z : ℕ} (hz : z ∈ Z) : s(t,z) ∉ B :=
  fun h ↦ Finset.disjoint_left.mp s.cleared (ends_mem h).2 hz

lemma Setup.atPosition (s : Setup B R X Z π D) {A F : ES} (hA : A ⊆ B) (hF : ∀ t ∈ X, deg F t ≤ D)
    {i j : ℕ} (q : Full.Walk i j) {x y root : ℕ} (l : Live x root)
    (hx : x ∈ verts A) (hy : y ∈ verts A) (xi : π x = i) (yi : π y = i)
    (clean : ∀ t ∈ l.path.support, t ∉ Z → π t ∈ q.support → t = x)
    (unused : ∀ t ∈ X, π t ∈ q.support → ∀ z ∈ Z, s(t,z) ∉ l.all) :
    ∃ (m : Live y root) (W : ES), W ⊆ R \ F ∧
      Batch (fun t ↦ t ∈ X ∧ t ∈ verts A ∧ π t = i) Z W ∧
      m.all = l.all ∪ W ∧ m.bill Z D ≤ l.bill Z D + W.card ∧
      ∀ t ∈ m.path.support, t ∉ Z → t = y ∨ t ∈ l.path.support := by
  have ny := Finset.disjoint_left.mp s.cleared (verts_mono hA hy)
  have newY : y ≠ x → y ∉ l.path.support := fun ne ht ↦ ne (clean y ht ny (yi ▸ q.start_mem_support))
  simpa only [xi] using s.join hA hF l hx hy (yi.trans xi.symm) newY
    (fun t ht eq ↦ unused t ht ((eq.trans xi) ▸ q.start_mem_support))

/-- `free` protects remaining body edges (including the cut edge).
`unused` protects every possible future spoke against *all* edges traversed
so far, not just the live ones. `clean` ensures only middles can cause pops. -/
lemma Setup.scan (s : Setup B R X Z π D) {A F : ES} (hA : A ⊆ B) (hF : ∀ t ∈ X, deg F t ≤ D)
    {root a : ℕ} (ha : s(root,a) ∈ A) (adj : Full.Adj root a)
    {i j : ℕ} (q : Full.Walk i j) (hq : q.IsPath) (aj : π a = j)
    (noClose : Sym2.map π s(root,a) ∉ q.edges) (cover : walkEdges q ⊆ A.image (Sym2.map π))
    {x : ℕ} (l : Live x root) (hx : x ∈ verts A) (xi : π x = i)
    (clean : ∀ t ∈ l.path.support, t ∉ Z → π t ∈ q.support → t = x)
    (free : Disjoint l.all (todo A π s(root,a) q))
    (unused : ∀ t ∈ X, π t ∈ q.support → ∀ z ∈ Z, s(t,z) ∉ l.all) :
    ∃ U ⊆ R \ F, Batch (fun t ↦ t ∈ X ∧ t ∈ verts A ∧ π t ∈ q.support) Z U ∧
      cost (l.all ∪ todo A π s(root,a) q ∪ U) * (D+1) ≤ l.bill Z D + (D+1) + U.card := by
  induction q generalizing x with
  | @nil i =>
    obtain ⟨m,W,hW,batch,hm,bill,_⟩ := s.atPosition hA hF (.nil : Full.Walk i i) l hx (ends_mem ha).2 xi aj clean unused
    have htodo : todo A π s(root,a) (.nil : Full.Walk i i) = {s(root,a)} := by simp [todo,pull,walkEdges]
    have fresh : s(root,a) ∉ m.all := by
      rw [hm, Finset.mem_union]; rintro (h | h)
      · exact Finset.disjoint_left.mp free h (Finset.mem_insert_self ..)
      · exact Finset.disjoint_left.mp s.separate (hA ha) (Finset.mem_sdiff.mp (hW h)).1
    have hh := m.close adj fresh Z D
    refine ⟨W,hW,batch.mono (fun t h ↦ ⟨h.1,h.2.1,h.2.2 ▸ Walk.start_mem_support _⟩),?_⟩
    rw [htodo, Finset.union_singleton, Finset.insert_union, ← hm]; omega
  | @cons i j k e q ih =>
    obtain ⟨hp,ni⟩ := (Walk.cons_isPath_iff ..).mp hq
    have edgeCov : s(i,j) ∈ A.image (Sym2.map π) := cover (by simp [walkEdges,Walk.edges_cons])
    obtain ⟨y,b,yb,yi,bj⟩ := orient edgeCov
    obtain ⟨hy,hb⟩ := ends_mem yb
    obtain ⟨m,W,hW,batch,hm,bill,supp⟩ := s.atPosition hA hF (.cons e q) l hx hy xi yi clean unused
    have nb := Finset.disjoint_left.mp s.cleared (verts_mono hA hb)
    have avoid (t) (ht : t ∈ m.path.support) (nt : t ∉ Z) (ft : π t ∈ q.support) : False := by
      rcases supp t ht nt with rfl | ht
      · exact ni (yi ▸ ft)
      · have := clean t ht nt (List.mem_cons_of_mem _ ft)
        exact ni ((congrArg π this |>.trans xi) ▸ ft)
    have freshB : b ∉ m.path.support := fun h ↦ avoid b h nb (bj ▸ q.start_mem_support)
    have byA : s(b,y) ∈ A := Sym2.eq_swap ▸ yb
    have mapE : Sym2.map π s(b,y) = s(i,j) := by rw [Sym2.map_mk,bj,yi,Sym2.eq_swap]
    have step : todo A π s(root,a) (.cons e q) = insert s(b,y) (todo A π s(root,a) q) := by
      simp only [todo,walkEdges,Walk.edges_cons,List.toFinset_cons]
      rw [← mapE,pull_insert (s.uniqueEdge.mono hA) byA,Finset.insert_comm]
    have freeM : Disjoint m.all (insert s(b,y) (todo A π s(root,a) q)) := by
      rw [hm, ← step, Finset.disjoint_union_left]; refine ⟨free,?_⟩
      exact s.separate.symm.mono (hW.trans Finset.sdiff_subset) ((todo_sub ha _).trans hA)
    have fE := (Finset.disjoint_insert_right.mp freeM).1
    have byAdj : Full.Adj b y := fun eq ↦ e.ne ((yi.symm.trans (congrArg π eq.symm)).trans bj)
    let n := m.push byAdj freshB fE
    have hn : n.all = insert s(b,y) m.all := Live.push_all ..
    have bn : n.bill Z D = m.bill Z D := by simp [n, Live.push_bill, nb]
    have tailC : Sym2.map π s(root,a) ∉ q.edges := fun h ↦ noClose (List.mem_cons_of_mem _ h)
    have tailCov : walkEdges q ⊆ A.image (Sym2.map π) := fun f hf ↦ cover (by simp [walkEdges,Walk.edges_cons, List.mem_toFinset.mp hf])
    have nc : s(b,y) ≠ s(root,a) := fun eq ↦ noClose (List.mem_cons.mpr (Or.inl (eq ▸ mapE)))
    have ns : s(b,y) ∉ todo A π s(root,a) q := by
      rw [todo,Finset.mem_insert,mem_pull]; rintro (he | ⟨_,he⟩)
      · exact nc he
      · have hne : s(i,j) ∉ q.edges := hq.isTrail.edges_nodup.notMem
        exact hne (mapE ▸ List.mem_toFinset.mp he)
    have freeN : Disjoint n.all (todo A π s(root,a) q) := by
      rw [hn, Finset.disjoint_insert_left]; exact ⟨ns,(Finset.disjoint_insert_right.mp freeM).2⟩
    have cleanN (t) (ht : t ∈ n.path.support) (nt : t ∉ Z) (ft : π t ∈ q.support) : t = b := by
      rcases List.mem_cons.mp ht with h | h
      · exact h
      · exact (avoid t h nt ft).elim
    have unusedN (t) (ht : t ∈ X) (ft : π t ∈ q.support) (z) (hz : z ∈ Z) : s(t,z) ∉ n.all := by
      rw [hn,hm,Finset.mem_insert,Finset.mem_union]; rintro (eq | h | h)
      · exact s.noSpoke t hz (eq ▸ hA byA)
      · exact unused t ht (List.mem_cons_of_mem _ ft) z hz h
      · have eq := (batch.label h (Finset.disjoint_left.mp s.outside ht) (by simp : t ∈ s(t,z))).2.2
        exact ni (eq ▸ ft)
    obtain ⟨U,hU,bt,price⟩ := ih hp aj tailC tailCov n hb bj cleanN freeN unusedN
    have sep : ∀ t, (t ∈ X ∧ t ∈ verts A ∧ π t = i) → (t ∈ X ∧ t ∈ verts A ∧ π t ∈ q.support) → False :=
      fun _ h g ↦ ni (h.2.2 ▸ g.2.2)
    refine ⟨W ∪ U, Finset.union_subset hW hU, batch.union bt sep ?_ ?_, ?_⟩
    · intro t h; exact ⟨h.1,h.2.1,List.mem_cons.mpr (Or.inl h.2.2)⟩
    · intro t h; exact ⟨h.1,h.2.1,List.mem_cons_of_mem _ h.2.2⟩
    · have eqn : l.all ∪ todo A π s(root,a) (.cons e q) ∪ (W ∪ U) = n.all ∪ todo A π s(root,a) q ∪ U := by
        rw [step,hn,hm]; ext; simp only [Finset.mem_union,Finset.mem_insert]; tauto
      rw [eqn,Finset.card_union_of_disjoint (batch.disjoint bt sep)]; omega

end EG.Lift
