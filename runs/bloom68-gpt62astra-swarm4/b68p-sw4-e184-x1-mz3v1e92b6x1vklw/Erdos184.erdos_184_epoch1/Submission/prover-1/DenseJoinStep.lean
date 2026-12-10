import Submission.DenseTypes

/-!
# One unused join within a cell

A first step from the source is followed by a strictly level-decreasing walk
and a last edge into the target. The two terminals, vertices at the internal
load cap, and used neighbors of the target are never chosen as intermediates.
-/

open SimpleGraph Finset

namespace EGDense

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {b : ℕ} {C : CellData G b}
variable {F : FanData G b C} {T : Finset V}

/-- The geometric guarantees for a single routed request. In particular, a
nontrivial join has an intermediate vertex even if its terminals are adjacent. -/
structure IsJoin (s : Sample G b C F T) {x y : V} (p : G.Walk x y) : Prop where
  path : p.IsPath
  cell : ∀ v ∈ p.support, C.lab v = C.lab x
  outside : ∀ v ∈ p.support, v ∈ s.S → v = x ∨ v = y
  noSS : ∀ u v, u ∈ s.S → v ∈ s.S → s(u,v) ∉ p.edgeSet
  short : p.length ≤ b ^ 6 + 2
  long : x ≠ y → 2 ≤ p.length

theorem IsJoin.nil_iff {s : Sample G b C F T} {x y : V} {p : G.Walk x y}
    (hp : IsJoin s p) : p.Nil ↔ x = y := hp.path.nil_iff_eq

open Classical in
/-- Neighbors at a vertex in an ambient set of undirected edges. -/
noncomputable def joinNeighbors (J : Set (Sym2 V)) (v : V) : Finset V :=
  univ.filter fun w ↦ s(v,w) ∈ J

@[simp] theorem mem_joinNeighbors {J : Set (Sym2 V)} {v w : V} :
    w ∈ joinNeighbors J v ↔ s(v,w) ∈ J := by classical simp [joinNeighbors]

namespace JoinAux

omit [Fintype V] in
/-- A descent entirely in `good`, except for its last vertex `y`. The level
bound on *all* its vertices other than `y` proves simplicity on prepending. -/
private theorem descent (y : V) (level : V → ℕ) (good : V → Prop) (E : Set (Sym2 V))
    (hy : ∀ u, good u → u ≠ y)
    (last : ∀ u, good u → level u = 0 → G.Adj u y ∧ s(u,y) ∉ E)
    (down : ∀ u, good u → level u ≠ 0 →
      ∃ v, G.Adj u v ∧ good v ∧ level v < level u ∧ s(u,v) ∉ E)
    (u : V) (hu : good u) :
    ∃ p : G.Walk u y, p.IsPath ∧ p.length ≤ level u + 1 ∧ Disjoint p.edgeSet E ∧
      ∀ z ∈ p.support, z = y ∨ (good z ∧ level z ≤ level u) := by
  by_cases h : level u = 0
  · obtain ⟨ha, hf⟩ := last u hu h
    refine ⟨ha.toWalk, ha.isPath_toWalk, by simp [h], ?_, ?_⟩
    · change Disjoint (Walk.cons ha Walk.nil).edgeSet E
      simp [hf]
    · intro z hz
      rw [ha.support_toWalk, List.mem_cons, List.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Or.inr ⟨hu, le_rfl⟩
      · exact Or.inl rfl
  · obtain ⟨v, ha, hv, hlt, hf⟩ := down u hu h
    obtain ⟨p, hp, hlen, hfree, hs⟩ := descent y level good E hy last down v hv
    have hu' : u ∉ p.support := by
      intro hmem
      rcases hs u hmem with he | ⟨_, hle⟩
      · exact hy u hu he
      · exact hlt.not_ge hle
    refine ⟨Walk.cons ha p, hp.cons hu', ?_, ?_, ?_⟩
    · rw [Walk.length_cons]; omega
    · rw [Walk.edgeSet_cons, Set.disjoint_insert_left]; exact ⟨hf, hfree⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact Or.inr ⟨hu, le_rfl⟩
      · exact (hs z hz).imp_right fun ⟨hg, hl⟩ ↦ ⟨hg, hl.trans hlt.le⟩
termination_by level u

private theorem choice_budget (b : ℕ) (hb : 1000 ≤ b) : b ^ 40 + 2 * b ^ 71 + 2 < b ^ 87 := by
  have hb' : 0 < b := by omega
  have h₁ := Nat.pow_le_pow_right hb' (by decide : 40 ≤ 71)
  have h₂ : 0 < b ^ 71 := pow_pos hb' _
  have h₃ : 6 * b ^ 71 ≤ b ^ 72 :=
    (Nat.mul_le_mul_right _ (show 6 ≤ b by omega)).trans_eq (pow_succ' b 71).symm
  have h₄ := Nat.pow_le_pow_right hb' (by decide : 72 ≤ 87)
  omega

/-- Route one request avoiding old edges `J` and not charging any vertex of
`Z` as an internal vertex. No freeness assumption on the terminals is needed. -/
theorem exists_one (s : Sample G b C F T) {x y : V} (hcell : C.lab x = C.lab y)
    (hb : 1000 ≤ b) (Z : Finset V) (J : Set (Sym2 V)) (hZ : Z.card ≤ b ^ 40)
    (hJ : ∀ v, (joinNeighbors J v).card ≤ b ^ 71) :
    ∃ p : G.Walk x y, IsJoin s p ∧ Disjoint p.edgeSet J ∧
      ∀ v ∈ p.support, v ≠ x → v ≠ y → v ∉ Z := by
  classical
  rcases eq_or_ne x y with rfl | hxy
  · refine ⟨Walk.nil, ⟨Walk.IsPath.nil, ?_, ?_, ?_, by simp, by simp⟩, by simp, ?_⟩ <;> simp
  let W := insert x (insert y (Z ∪ joinNeighbors J y))
  have parts {u : V} (h : u ∉ W) : u ≠ x ∧ u ≠ y ∧ u ∉ Z ∧ u ∉ joinNeighbors J y := by
    simpa only [W, mem_insert, mem_union, not_or] using h
  have pick (u : V) (A : Finset V) (hA : b ^ 87 ≤ A.card) :
      ∃ v ∈ A, v ∉ W ∧ v ∉ joinNeighbors J u := by
    have h₁ := card_insert_le x (insert y (Z ∪ joinNeighbors J y))
    have h₂ := card_insert_le y (Z ∪ joinNeighbors J y)
    have h₃ := card_union_le Z (joinNeighbors J y)
    have h₄ := card_union_le W (joinNeighbors J u)
    have hw : W.card ≤ b ^ 40 + b ^ 71 + 2 := by dsimp [W]; have := hJ y; omega
    have ha : (W ∪ joinNeighbors J u).card < A.card := by
      have := hJ u; have := choice_budget b hb; omega
    obtain ⟨v, hv, hout⟩ := exists_mem_notMem_of_card_lt_card ha
    exact ⟨v, hv, not_or.mp (fun h ↦ hout (mem_union.mpr h))⟩
  let good (u : V) := C.lab u = C.lab y ∧ u ∉ s.S ∧ u ∉ W
  -- Treat old edges and S--S edges as a single set to be avoided by the walk.
  let E : Set (Sym2 V) := J ∪ {e | ∀ v ∈ e, v ∈ s.S}
  have safe {u v : V} (hf : s(u,v) ∉ J) (h : u ∉ s.S ∨ v ∉ s.S) : s(u,v) ∉ E := by
    rintro (he | he)
    · exact hf he
    · exact h.elim (fun hu ↦ hu (he u (Sym2.mem_mk_left u v)))
        (fun hv ↦ hv (he v (Sym2.mem_mk_right u v)))
  have last (u : V) (hu : good u) (hl : F.level y u = 0) : G.Adj u y ∧ s(u,y) ∉ E := by
    have hf := (parts hu.2.2).2.2.2
    refine ⟨F.zero y u hu.1 hl, safe ?_ (Or.inl hu.2.1)⟩
    rwa [Sym2.eq_swap, ← mem_joinNeighbors]
  have down (u : V) (hu : good u) (hl : F.level y u ≠ 0) :
      ∃ v, G.Adj u v ∧ good v ∧ F.level y v < F.level y u ∧ s(u,v) ∉ E := by
    obtain ⟨v, hv, hW, hfree⟩ := pick u _ (s.down_options y u hu.1 hl)
    obtain ⟨hd, hS⟩ := mem_sdiff.mp hv
    obtain ⟨ha, hc, hl'⟩ := F.mem y u v hd
    exact ⟨v, ha, ⟨hc.trans hu.1, hS, hW⟩, hl', safe (mt mem_joinNeighbors.mpr hfree) (.inr hS)⟩
  obtain ⟨u, hu, hW, hfree⟩ := pick x _ (s.start_options x)
  obtain ⟨hn, huS⟩ := mem_sdiff.mp hu
  obtain ⟨hc, ha⟩ := (mem_nb _ _ _ _).mp hn
  have huG : good u := ⟨((mem_fiber _ _ _).mp hc).trans hcell, huS, hW⟩
  obtain ⟨p, hp, hlen, hdis, hsupp⟩ := descent y (F.level y) good E
    (fun _ hu ↦ (parts hu.2.2).2.1) last down u huG
  have hxs : x ∉ p.support := by
    intro hx
    rcases hsupp x hx with he | ⟨hg, _⟩
    · exact hxy he
    · exact (parts hg.2.2).1 rfl
  have dis : Disjoint (Walk.cons ha p).edgeSet E := by
    rw [Walk.edgeSet_cons, Set.disjoint_insert_left]
    exact ⟨safe (mt mem_joinNeighbors.mpr hfree) (.inr huS), hdis⟩
  have supp (v : V) (hv : v ∈ (Walk.cons ha p).support) : v = x ∨ v = y ∨ good v := by
    rcases List.mem_cons.mp hv with h | hv
    · exact .inl h
    · exact .inr ((hsupp v hv).imp_right And.left)
  refine ⟨Walk.cons ha p, ⟨hp.cons hxs, ?_, ?_, ?_, ?_, ?_⟩,
    dis.mono_right (Set.subset_union_left (t := {e | ∀ v ∈ e, v ∈ s.S})), ?_⟩
  · intro v hv
    rcases supp v hv with rfl | rfl | hg
    · rfl
    · exact hcell.symm
    · exact hg.1.trans hcell.symm
  · intro v hv hS
    rcases supp v hv with h | h | hg
    · exact .inl h
    · exact .inr h
    · exact (hg.2.1 hS).elim
  · intro a c haS hcS he
    exact Set.disjoint_left.mp dis he (Or.inr (Sym2.forall_mem_pair.mpr ⟨haS, hcS⟩))
  · rw [Walk.length_cons]
    have := F.bound y u huG.1
    omega
  · intro _
    rw [Walk.length_cons]
    have := Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne (p := p) (parts hW).2.1)
    omega
  · intro v hv hx hy
    exact (parts (((supp v hv).resolve_left hx).resolve_left hy).2.2).2.2.1

end JoinAux
end EGDense
