import Submission.EG184.Defs

/-!
# A separator for graphs with bounded cycle length

We follow a single branch of a depth-first search. A large connected region has all of its
external neighbors on the current path, and meets the path only at its tip. Delete the tip
and look for a suitably sized union of components. If none exists, enter a strictly smaller
large connected component. At the stopping time only a short segment of the path is needed:
an edge further up it would close a long simple cycle through the region.
-/

open SimpleGraph

namespace EG184

variable {V : Type*} {G : SimpleGraph V}

/-- Reachability using only vertices of `S` (with ambient vertex type kept fixed). -/
private def Within (G : SimpleGraph V) (S : Finset V) (a b : V) : Prop :=
  ∃ p : G.Walk a b, ∀ z ∈ p.support, z ∈ S

private def RegionConnected (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, Within G S a b

/-- `C` contains the neighbors in `S` of every vertex of `C`. -/
private def ClosedIn (G : SimpleGraph V) (S C : Finset V) : Prop :=
  ∀ ⦃a b⦄, a ∈ C → b ∈ S → G.Adj a b → b ∈ C

private theorem within_refl {S : Finset V} {a : V} (ha : a ∈ S) : Within G S a a :=
  ⟨.nil, by simpa using ha⟩

private theorem within_step {S : Finset V} {a b c : V} (hab : Within G S a b)
    (hbc : G.Adj b c) (hc : c ∈ S) : Within G S a c := by
  obtain ⟨p, hp⟩ := hab
  refine ⟨p.concat hbc, ?_⟩
  intro z hz
  simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
  rcases hz with hz | rfl
  · exact hp _ hz
  · exact hc

private theorem within_closed {S C : Finset V} (hcl : ClosedIn G S C) {a b : V}
    (hab : Within G S a b) (ha : a ∈ C) : b ∈ C := by
  obtain ⟨p, hp⟩ := hab
  induction p with
  | nil => exact ha
  | cons h p ih =>
    have ht (z) (hz : z ∈ p.support) := hp z (p.support_subset_support_cons h hz)
    exact ih (hcl ha (ht _ p.start_mem_support) h) ht

/-- Among unions of components of order at least `k`, a smallest one has order at most
`2*k` or is itself connected: otherwise split it into two strictly smaller unions. -/
private theorem choose_region (G : SimpleGraph V) (U : Finset V) {k : ℕ} (hk : k ≤ U.card) :
    ∃ C ⊆ U, ClosedIn G U C ∧ k ≤ C.card ∧ (C.card ≤ 2 * k ∨ RegionConnected G C) := by
  classical
  let F := U.powerset.filter fun C ↦ ClosedIn G U C ∧ k ≤ C.card
  have memF (C : Finset V) : C ∈ F ↔ C ⊆ U ∧ ClosedIn G U C ∧ k ≤ C.card := by simp [F]
  have hU : U ∈ F := (memF _).mpr ⟨fun _ h ↦ h, fun {_ _} _ hy _ ↦ hy, hk⟩
  obtain ⟨X, hXF, hmin⟩ := F.exists_min_image Finset.card ⟨U, hU⟩
  obtain ⟨hXU, hcl, hsize⟩ := (memF _).mp hXF
  refine ⟨X, hXU, hcl, hsize, ?_⟩
  by_cases hsmall : X.card ≤ 2 * k
  · exact Or.inl hsmall
  right
  intro a ha b hb
  by_contra hab
  let Y := X.filter (Within G X a)
  have hYX : Y ⊆ X := Finset.filter_subset ..
  have haY : a ∈ Y := Finset.mem_filter.mpr ⟨ha, within_refl ha⟩
  have hbY : b ∉ Y := fun h ↦ hab (Finset.mem_filter.mp h).2
  have hYcl : ClosedIn G U Y := by
    intro x y hx hy hxy
    obtain ⟨hxX, hax⟩ := Finset.mem_filter.mp hx
    have hyX := hcl hxX hy hxy
    exact Finset.mem_filter.mpr ⟨hyX, within_step hax hxy hyX⟩
  have hDcl : ClosedIn G U (X \ Y) := by
    intro x y hx hy hxy
    obtain ⟨hxX, hxY⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨hcl hxX hy hxy, fun hyY ↦ hxY (hYcl hyY (hXU hxX) hxy.symm)⟩
  have hstrict {C : Finset V} (hCX : C ⊆ X) (hc : ClosedIn G U C) (hlt : C.card < X.card) :
      C.card < k := by
    by_contra! hlarge
    exact hlt.not_ge (hmin C ((memF C).mpr ⟨hCX.trans hXU, hc, hlarge⟩))
  have hsum := Finset.card_sdiff_add_card_eq_card hYX
  have hposY := Finset.card_pos.mpr ⟨a, haY⟩
  have hposD : 0 < (X \ Y).card := Finset.card_pos.mpr ⟨b, Finset.mem_sdiff.mpr ⟨hb, hbY⟩⟩
  have := hstrict hYX hYcl (by omega)
  have := hstrict Finset.sdiff_subset hDcl (by omega)
  omega

/-- A nonempty union of components after deleting the tip has a neighbor of the tip. -/
private theorem enter_region [DecidableEq V] {S C : Finset V} {x : V} (hx : x ∈ S)
    (hs : RegionConnected G S) (hC : C ⊆ S.erase x) (hne : C.Nonempty)
    (hcl : ClosedIn G (S.erase x) C) : ∃ y ∈ C, G.Adj y x := by
  by_contra! hn
  have hcl' : ClosedIn G S C := by
    intro a b ha hb hab
    by_cases he : b = x
    · exact False.elim (hn a ha (he ▸ hab))
    · exact hcl ha (Finset.mem_erase.mpr ⟨he, hb⟩) hab
  obtain ⟨a, ha⟩ := hne
  have hax := hs a (Finset.mem_erase.mp (hC ha)).2 x hx
  exact (Finset.mem_erase.mp (hC (within_closed hcl' hax ha))).1 rfl

/-- An edge from `y` in the region to a path vertex `z` reaches at most `t` steps
up the path. The path going first from `y` to the tip inside the region and then up to
`z` is simple, since the two segments meet only at the tip. -/
private theorem short_back_edge [DecidableEq V] {S : Finset V} {x root y z : V} {t : ℕ}
    (hc : ∀ (v : V) (w : G.Walk v v), w.IsCycle → w.length ≤ t)
    (p : G.Walk x root) (hp : p.IsPath) (hmeet : ∀ u ∈ p.support, u ∈ S → u = x)
    (hpath : Within G S y x) (hyx : y ≠ x)
    (hz : z ∈ p.support) (hyz : G.Adj y z) : (p.takeUntil z hz).length ≤ t := by
  obtain ⟨w, hw⟩ := hpath
  let q := w.bypass
  let r := p.takeUntil z hz
  have hq : q.IsPath := w.bypass_isPath
  have hr : r.IsPath := hp.takeUntil hz
  have htail : x ∉ r.support.tail ∧ r.support.tail.Nodup := by
    apply List.nodup_cons.mp
    simpa only [Walk.cons_tail_support] using hr.support_nodup
  have hqr : (q.append r).IsPath := by
    rw [Walk.isPath_def, Walk.support_append, List.nodup_append']
    refine ⟨hq.support_nodup, htail.2, ?_⟩
    intro u hu hv
    have hus := hw u (w.support_bypass_subset_support hu)
    have hup := p.support_takeUntil_subset_support hz (List.mem_of_mem_tail hv)
    exact htail.1 (hmeet u hup hus ▸ hv)
  change r.length ≤ t
  by_contra! hlong
  have hqpos : 0 < q.length := Nat.pos_of_ne_zero fun he ↦ hyx (Walk.length_eq_zero_iff.mp he).eq
  let cycle := Walk.cons hyz.symm (q.append r)
  have hlen : cycle.length = q.length + r.length + 1 := by simp [cycle]
  have hc' : cycle.IsCycle := Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    ⟨by simpa [cycle] using hqr, by omega⟩
  have := hc z cycle hc'
  omega

/-- A piece of the desired order whose neighbors outside itself lie in a small set. -/
private def HasPiece (G : SimpleGraph V) (k t : ℕ) : Prop :=
  ∃ X Z : Finset V, k ≤ X.card ∧ X.card ≤ 2 * k ∧ Z.card ≤ t + 1 ∧
    ∀ ⦃y z⦄, y ∈ X → G.Adj y z → z ∈ X ∨ z ∈ Z

/-- Descend only through large connected regions, counting down their orders rather
than bounding the length of the ancestor path. -/
private theorem descend [DecidableEq V] {k t : ℕ}
    (hc : ∀ (v : V) (w : G.Walk v v), w.IsCycle → w.length ≤ t)
    (S : Finset V) (hbig : 2 * k < S.card) (hs : RegionConnected G S)
    {x root : V} (p : G.Walk x root) (hp : p.IsPath) (hx : x ∈ S)
    (hmeet : ∀ u ∈ p.support, u ∈ S → u = x)
    (hbd : ∀ ⦃y z⦄, y ∈ S → z ∉ S → G.Adj y z → z ∈ p.support) : HasPiece G k t := by
  have hdel := Finset.card_erase_of_mem hx
  obtain ⟨C, hC, hcl, hkC, hchoice⟩ := choose_region G (S.erase x) (k := k) (by omega)
  have hCS : C ⊆ S := hC.trans (Finset.erase_subset ..)
  have hne {y} (hy : y ∈ C) : y ≠ x := (Finset.mem_erase.mp (hC hy)).1
  have hanc {y z} (hy : y ∈ C) (hz : z ∉ C) (he : G.Adj y z) : z ∈ p.support := by
    by_cases hzx : z = x
    · simpa only [hzx] using p.start_mem_support
    by_cases hzS : z ∈ S
    · exact (hz (hcl hy (Finset.mem_erase.mpr ⟨hzx, hzS⟩) he)).elim
    · exact hbd (hCS hy) hzS he
  by_cases hsmall : C.card ≤ 2 * k
  · let Z := (Finset.range (t + 1)).image p.getVert
    refine ⟨C, Z, hkC, hsmall, ?_, ?_⟩
    · simpa only [Finset.card_range] using (Finset.card_image_le (s := Finset.range (t + 1))
          (f := p.getVert))
    · intro y z hy he
      by_cases hz : z ∈ C
      · exact Or.inl hz
      right
      have hz' := hanc hy hz he
      have ht := short_back_edge hc p hp hmeet (hs y (hCS hy) x hx) (hne hy) hz' he
      exact Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr (Nat.lt_succ_of_le ht),
        p.getVert_length_takeUntil hz'⟩
  · obtain ⟨u, hu, hux⟩ := enter_region hx hs hC (Finset.card_pos.mp (by omega)) hcl
    have hu' : u ∉ p.support := fun h ↦ hne hu (hmeet _ h (hCS hu))
    have hlt : C.card < S.card := by have := Finset.card_le_card hC; omega
    refine descend hc C (by omega) (hchoice.resolve_left hsmall) (p.cons hux)
      (hp.cons hu') hu ?_ ?_
    · intro z hz hzC
      rcases List.mem_cons.mp hz with h | h
      · exact h
      · exact (hne hzC (hmeet _ h (hCS hzC))).elim
    · intro y z hy hz he
      exact List.mem_cons_of_mem _ (hanc hy hz he)
termination_by S.card
decreasing_by exact hlt

private theorem find_piece [Fintype V] [DecidableEq V] {k t : ℕ}
    (hc : ∀ (v : V) (w : G.Walk v v), w.IsCycle → w.length ≤ t) (hk : k ≤ Fintype.card V) :
    HasPiece G k t := by
  obtain ⟨S, _, hcl, hsize, hchoice⟩ := choose_region G Finset.univ (k := k) (by simpa using hk)
  by_cases hsmall : S.card ≤ 2 * k
  · refine ⟨S, ∅, hsize, hsmall, by simp, ?_⟩
    intro y z hy he
    exact Or.inl (hcl hy (Finset.mem_univ _) he)
  · obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    refine descend hc S (by omega) (hchoice.resolve_left hsmall) (.nil : G.Walk x x)
      Walk.IsPath.nil hx ?_ ?_
    · exact fun _ h _ ↦ Walk.mem_support_nil_iff.mp h
    · intro y z hy hz he
      exact (hz (hcl hy (Finset.mem_univ _) he)).elim

/-- A finite simple graph whose cycles all have length at most `t` has a balanced binary
separation with overlap at most `t + 1`. The orders count all vertices, including isolates. -/
theorem balanced_separator [Fintype V] [DecidableEq V] (G : SimpleGraph V) (t : ℕ)
    (hn : 20 * (t + 2) ≤ Fintype.card V)
    (hc : ∀ (v : V) (p : G.Walk v v), p.IsCycle → p.length ≤ t) :
    ∃ A B : Finset V, A ∪ B = Finset.univ ∧
      4 * A.card ≤ 3 * Fintype.card V ∧ 4 * B.card ≤ 3 * Fintype.card V ∧
      A.card + B.card ≤ Fintype.card V + (t + 1) ∧
      ∀ x ∈ A \ B, ∀ y ∈ B \ A, ¬ G.Adj x y := by
  let k := (Fintype.card V + 3) / 4
  obtain ⟨X, Z, hkX, hX, hZ, hclosed⟩ := find_piece (k := k) hc (by dsimp [k]; omega)
  have hA := Finset.card_union_le X Z
  have hB := Finset.card_add_card_compl X
  dsimp only [k] at hkX hX
  refine ⟨X ∪ Z, Xᶜ, ?_, by omega, by omega, by omega, ?_⟩
  · ext v
    simp only [Finset.mem_union, Finset.mem_compl, Finset.mem_univ, iff_true]
    tauto
  · intro x hx y hy hxy
    have hxX : x ∈ X := by
      by_contra h
      exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_compl.mpr h)
    exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_union.mpr (hclosed hxX hxy))

end EG184
