import Submission.EGBase

/-!
# A balanced separator from a bound on the length of cycles

Descend along a path into successively smaller connected sets. At each step
only ancestors on the path can have neighbors in the current set. If an old
ancestor has a neighbor other than the entry vertex, a path inside the set
closes a cycle; hence only a short prefix of the ancestor stack matters.
-/

namespace EG
namespace Separator

private abbrev Adj (E : Edges) (x y : ℕ) : Prop := s(x,y) ∈ E

private theorem adj_swap {E : Edges} {x y : ℕ} (h : Adj E x y) : Adj E y x := by
  rwa [Adj, Sym2.eq_swap] at h

/-- `B` is closed under following edges that stay in `U`: if `B ⊆ U`, it
is a union of components of the graph on `U`. -/
private def ClosedIn (E : Edges) (U B : Finset ℕ) : Prop :=
  ∀ a ∈ B, ∀ b ∈ U, Adj E a b → b ∈ B

/-- Cut formulation of connectedness (also true of the empty set). -/
private def Indivisible (E : Edges) (C : Finset ℕ) : Prop :=
  ∀ B ⊆ C, B.Nonempty → ClosedIn E C B → C ⊆ B

private abbrev ShortCycles (E : Edges) (t : ℕ) : Prop :=
  ∀ l : List ℕ, l.Nodup → 3 ≤ l.length → (∀ e ∈ ringEdges l, e ∈ E) → l.length ≤ t

private theorem chain_mem {E : Edges} {l : List ℕ} (h : l.IsChain (Adj E)) :
    ∀ e ∈ chainEdges l, e ∈ E := by
  induction l using List.twoStepInduction with
  | nil => simp [chainEdges]
  | singleton x => simp [chainEdges]
  | cons_cons x y q _ ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact h.rel
    · exact ih y h.of_cons e he

/-- The set of vertices admitting a simple path back to `x` is closed: a
neighbor either already occurs on the path (take the suffix), or can be
prepended to it. -/
private theorem path_inside {E : Edges} {C : Finset ℕ} (hc : Indivisible E C)
    {x y : ℕ} (hx : x ∈ C) (hy : y ∈ C) :
    ∃ q : List ℕ, (y :: q).getLast? = some x ∧ (y :: q).Nodup ∧
      (y :: q).IsChain (Adj E) ∧ ∀ w ∈ y :: q, w ∈ C := by
  classical
  let P (v : ℕ) := ∃ q : List ℕ, (v :: q).getLast? = some x ∧ (v :: q).Nodup ∧
    (v :: q).IsChain (Adj E) ∧ ∀ w ∈ v :: q, w ∈ C
  let B := C.filter P
  have hxB : x ∈ B := Finset.mem_filter.mpr ⟨hx, [], rfl, by simp, .singleton _, by simpa⟩
  have hclosed : ClosedIn E C B := by
    intro a ha b hb he
    obtain ⟨q, hlast, hn, hchain, hin⟩ := (Finset.mem_filter.mp ha).2
    apply Finset.mem_filter.mpr ∘ And.intro hb
    by_cases hmem : b ∈ a :: q
    · obtain ⟨u, v, h⟩ := List.append_of_mem hmem
      rw [h] at hlast hn hchain hin
      exact ⟨v, by simpa [List.getLast?_append_of_ne_nil] using hlast,
        (List.nodup_append.mp hn).2.1, hchain.right_of_append,
        fun w hw => hin w (List.mem_append_right _ hw)⟩
    · exact ⟨a :: q, by simpa using hlast, List.nodup_cons.mpr ⟨hmem, hn⟩,
        .cons_cons (adj_swap he) hchain, by simpa only [List.forall_mem_cons] using And.intro hb hin⟩
  exact (Finset.mem_filter.mp (hc B (Finset.filter_subset ..) ⟨x, hxB⟩ hclosed hy)).2

/-- Ancestors are stored most recent first. An edge from `y ≠ x` inside `C`
back to `z` makes a simple cycle: take the internal path `y ... x`, follow
the ancestor stack as far as `z`, and close with the edge `z y`. -/
private theorem near_ancestor {E : Edges} {t : ℕ} (hcycles : ShortCycles E t)
    {C : Finset ℕ} (hc : Indivisible E C) {x y z : ℕ} (hx : x ∈ C) (hy : y ∈ C)
    (hyx : y ≠ x) {p : List ℕ} (hn : p.Nodup) (hchain : (x :: p).IsChain (Adj E))
    (hout : ∀ a ∈ p, a ∉ C) (hz : z ∈ p) (he : Adj E y z) : z ∈ p.take t := by
  obtain ⟨q, hlast, hqn, hqc, hqin⟩ := path_inside hc hx hy
  cases q with
  | nil => simp_all
  | cons v q =>
    have hlast' : (v :: q).getLast? = some x := by simpa using hlast
    obtain ⟨r, hr⟩ := List.getLast?_eq_some_iff.mp hlast'
    rw [hr] at hqn hqc hqin
    obtain ⟨a, b, rfl⟩ := List.append_of_mem hz
    have hpre : a ++ [z] <+: a ++ z :: b := ⟨b, by simp⟩
    have hs : (x :: (a ++ [z])).IsChain (Adj E) := (List.isChain_cons_split.mp hchain).1
    let l := (y :: (r ++ [x])) ++ (a ++ [z])
    have hnod : l.Nodup := hqn.append (hn.sublist hpre.sublist) (by
      intro w hw hw'
      exact hout w (hpre.subset hw') (hqin w hw))
    have h3 : 3 ≤ l.length := by simp [l]; omega
    have hring : ∀ e ∈ ringEdges l, e ∈ E := by
      have hxy : (x :: (a ++ z :: [y])).IsChain (Adj E) :=
        List.isChain_cons_split.mpr ⟨hs, List.isChain_pair.mpr (adj_swap he)⟩
      have hfull : ((y :: r) ++ x :: (a ++ z :: [y])).IsChain (Adj E) :=
        List.isChain_split.mpr ⟨hqc, hxy⟩
      simpa [l, ringEdges, List.append_assoc] using chain_mem hfull
    have hlen := hcycles l hnod h3 hring
    simp [l] at hlen
    rw [List.take_append]
    apply List.mem_append_right
    cases h : t - a.length with
    | zero => omega
    | succ k => simp

/-- Search state for a nonempty connected region `C`. The only possible
neighbors in `V` outside the region are on the ancestor path. -/
private structure State (V : Finset ℕ) (E : Edges) (C : Finset ℕ) where
  entry : ℕ
  anc : List ℕ
  entry_mem : entry ∈ C
  sub : C ⊆ V
  conn : Indivisible E C
  nodup : anc.Nodup
  path : (entry :: anc).IsChain (Adj E)
  anc_mem : ∀ a ∈ anc, a ∈ V
  outside : ∀ a ∈ anc, a ∉ C
  boundary : ∀ a ∈ C, ∀ b ∈ V, Adj E a b → b ∈ C ∨ b ∈ anc

private theorem descend {V C D : Finset ℕ} {E : Edges} (s : State V E C)
    (hd : D ⊆ C.erase s.entry) (hne : D.Nonempty) (hcl : ClosedIn E (C.erase s.entry) D)
    (hconn : Indivisible E D) : Nonempty (State V E D) := by
  have hDC := hd.trans (Finset.erase_subset _ _)
  have hnot : s.entry ∉ D := fun h => Finset.notMem_erase _ _ (hd h)
  have hat : ∃ w ∈ D, Adj E w s.entry := by
    by_contra! h
    apply hnot
    apply s.conn D hDC hne _ s.entry_mem
    intro a ha b hb he
    rcases eq_or_ne b s.entry with rfl | hne'
    · exact (h a ha he).elim
    · exact hcl a ha b (Finset.mem_erase.mpr ⟨hne', hb⟩) he
  obtain ⟨w, hw, he⟩ := hat
  refine ⟨⟨w, s.entry :: s.anc, hw, hDC.trans s.sub, hconn,
    List.nodup_cons.mpr ⟨fun h => s.outside _ h s.entry_mem, s.nodup⟩,
    .cons_cons he s.path, ?_, ?_, ?_⟩⟩
  · exact List.forall_mem_cons.mpr ⟨s.sub s.entry_mem, s.anc_mem⟩
  · exact List.forall_mem_cons.mpr ⟨hnot, fun a ha h => s.outside a ha (hDC h)⟩
  · intro a ha b hb hab
    rcases s.boundary a (hDC ha) b hb hab with hC | hp
    · rcases eq_or_ne b s.entry with rfl | hne'
      · exact Or.inr (List.mem_cons_self ..)
      · exact Or.inl (hcl a ha b (Finset.mem_erase.mpr ⟨hne', hC⟩) hab)
    · exact Or.inr (List.mem_cons_of_mem _ hp)

/-- A union of components after erasing the entry can be sealed off in the
*original* graph by removing the entry and at most `t` ancestors. -/
private theorem short_boundary {V C A : Finset ℕ} {E : Edges} {t : ℕ} (s : State V E C)
    (hcycles : ShortCycles E t) (ha : A ⊆ C.erase s.entry)
    (hcl : ClosedIn E (C.erase s.entry) A) :
    ∃ S ⊆ V, Disjoint A S ∧ S.card ≤ t + 1 ∧ ClosedIn E (V \ S) A := by
  let S := insert s.entry (s.anc.take t).toFinset
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · intro a h
    rcases Finset.mem_insert.mp h with rfl | h
    · exact s.sub s.entry_mem
    · exact s.anc_mem a (List.mem_of_mem_take (List.mem_toFinset.mp h))
  · apply Finset.disjoint_left.mpr
    intro a ha' hm
    obtain ⟨hne, hC⟩ := Finset.mem_erase.mp (ha ha')
    rcases Finset.mem_insert.mp hm with h | h
    · exact hne h
    · exact s.outside a (List.mem_of_mem_take (List.mem_toFinset.mp h)) hC
  · exact (Finset.card_insert_le ..).trans (Nat.add_le_add_right
      ((s.anc.take t).toFinset_card_le.trans (List.length_take_le ..)) 1)
  · intro a ha' b hb he
    obtain ⟨hbV, hbS⟩ := Finset.mem_sdiff.mp hb
    obtain ⟨hne, hC⟩ := Finset.mem_erase.mp (ha ha')
    rcases s.boundary a hC b hbV he with hbC | hbp
    · have hbe : b ≠ s.entry := fun e => hbS (e ▸ Finset.mem_insert_self ..)
      exact hcl a ha' b (Finset.mem_erase.mpr ⟨hbe, hbC⟩) he
    · have hnear := near_ancestor hcycles s.conn s.entry_mem hC hne s.nodup s.path s.outside hbp he
      exact (hbS (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hnear))).elim

/-- Among the closed sets with at least one third of the target weight,
choose one of minimum cardinality. If it is larger than two thirds, it
cannot split: both pieces of a nontrivial split would be below one third. -/
private theorem select_region (E : Edges) (U : Finset ℕ) (n : ℕ) (hu : n ≤ 3 * U.card) :
    ∃ A ⊆ U, ClosedIn E U A ∧ n ≤ 3 * A.card ∧ (2 * n < 3 * A.card → Indivisible E A) := by
  classical
  let F := U.powerset.filter (fun B => ClosedIn E U B ∧ n ≤ 3 * B.card)
  have memF (B : Finset ℕ) : B ∈ F ↔ B ⊆ U ∧ ClosedIn E U B ∧ n ≤ 3 * B.card := by simp [F]
  have hU : U ∈ F := (memF U).mpr ⟨Finset.Subset.rfl, fun _ _ _ hb _ => hb, hu⟩
  obtain ⟨A, hA, hmin⟩ := F.exists_min_image Finset.card ⟨U, hU⟩
  obtain ⟨hAU, hcl, hsize⟩ := (memF A).mp hA
  refine ⟨A, hAU, hcl, hsize, ?_⟩
  intro hbig B hBA hne hB
  by_contra hnsub
  have small (D : Finset ℕ) (hd : D ⊂ A) (hD : ClosedIn E U D) : 3 * D.card < n := by
    by_contra! h
    have hle := hmin D ((memF D).mpr ⟨hd.subset.trans hAU, hD, h⟩)
    exact (Finset.card_lt_card hd).not_ge hle
  have hbsmall := small B (Finset.ssubset_def.mpr ⟨hBA, hnsub⟩) (by
    intro a ha b hb he
    exact hB a ha b (hcl a (hBA ha) b hb he) he)
  have hdsmall := small (A \ B) (Finset.sdiff_ssubset hBA hne) (by
    intro a ha b hb he
    obtain ⟨haA, haB⟩ := Finset.mem_sdiff.mp ha
    exact Finset.mem_sdiff.mpr ⟨hcl a haA b hb he, fun hbB => haB (hB b hbB a haA (adj_swap he))⟩)
  have hsum := Finset.card_sdiff_add_card_eq_card hBA
  omega

private abbrev HasSeparator (V : Finset ℕ) (E : Edges) (k : ℕ) : Prop :=
  ∃ L R S : Finset ℕ, L ∪ R ∪ S = V ∧ Disjoint L R ∧ Disjoint L S ∧ Disjoint R S ∧
    (∀ x ∈ L, ∀ y ∈ R, s(x,y) ∉ E) ∧
    3 * L.card ≤ 2 * V.card ∧ 3 * R.card ≤ 2 * V.card ∧ S.card ≤ k

private theorem assemble {V L S : Finset ℕ} {E : Edges} {k : ℕ} (hl : L ⊆ V) (hs : S ⊆ V)
    (hd : Disjoint L S) (hk : S.card ≤ k) (hcl : ClosedIn E (V \ S) L)
    (hlo : V.card ≤ 3 * L.card) (hhi : 3 * L.card ≤ 2 * V.card) : HasSeparator V E k := by
  have hlu : L ⊆ V \ S := fun a ha => Finset.mem_sdiff.mpr ⟨hl ha, Finset.disjoint_left.mp hd ha⟩
  refine ⟨L, (V \ S) \ L, S, ?_, Finset.disjoint_sdiff, hd, ?_, ?_, hhi, ?_, hk⟩
  · rw [Finset.union_sdiff_of_subset hlu, Finset.sdiff_union_of_subset hs]
  · exact Finset.disjoint_sdiff.symm.mono_left Finset.sdiff_subset
  · intro x hx y hy he
    obtain ⟨hu, hn⟩ := Finset.mem_sdiff.mp hy
    exact hn (hcl x hx y hu he)
  · have hsum := Finset.card_sdiff_add_card_eq_card hlu
    have hle : (V \ S).card ≤ V.card := Finset.card_le_card Finset.sdiff_subset
    omega

/-- The recursive branch is always a proper subset of `C`: it misses the
old entry. All balancing thresholds refer to the *original* `V.card`. -/
private theorem search {V : Finset ℕ} {E : Edges} {t : ℕ} (hcycles : ShortCycles E t)
    (hn : 2 ≤ V.card) (C : Finset ℕ) (s : State V E C) (hbig : 2 * V.card < 3 * C.card) :
    HasSeparator V E (t + 1) := by
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    have hrem : V.card ≤ 3 * (C.erase s.entry).card := by
      have he := Finset.card_erase_add_one s.entry_mem
      omega
    obtain ⟨A, ha, hcl, hlo, hconn⟩ := select_region E (C.erase s.entry) V.card hrem
    by_cases hbal : 3 * A.card ≤ 2 * V.card
    · obtain ⟨S, hs, hd, hk, hsealed⟩ := short_boundary s hcycles ha hcl
      exact assemble ((ha.trans (Finset.erase_subset ..)).trans s.sub) hs hd hk hsealed hlo hbal
    · have hne : A.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨s'⟩ := descend s ha hne hcl (hconn (by omega))
      exact ih A (Finset.ssubset_of_subset_of_ssubset ha (Finset.erase_ssubset s.entry_mem)) s'
        (by omega)

private theorem separate (V : Finset ℕ) (E : Edges) (t : ℕ) (hcycles : ShortCycles E t) :
    HasSeparator V E (t + 1) := by
  by_cases hn : 2 ≤ V.card
  · obtain ⟨A, ha, hcl, hlo, hconn⟩ := select_region E V V.card (by omega)
    by_cases hbal : 3 * A.card ≤ 2 * V.card
    · exact assemble (S := ∅) ha (by simp) (by simp) (by simp) (by simpa using hcl) hlo hbal
    · obtain ⟨x, hx⟩ : A.Nonempty := Finset.card_pos.mp (by omega)
      let s : State V E A := ⟨x, [], hx, ha, hconn (by omega), by simp, .singleton _, by simp,
        by simp, fun a ha' b hb he => Or.inl (hcl a ha' b hb he)⟩
      exact search hcycles hn A s (by omega)
  · exact ⟨∅, ∅, V, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by omega⟩

end Separator

/-- A bound `t` on simple cycle lengths gives a balanced separator of at
most `t + 1` vertices. No lower bound on the size of `V` is necessary. -/
theorem exists_balanced_separator_of_cycle_bound (V : Finset ℕ) (E : Edges) (t : ℕ)
    (hcycles : ∀ l : List ℕ, l.Nodup → 3 ≤ l.length → (∀ e ∈ ringEdges l, e ∈ E) → l.length ≤ t) :
    ∃ L R S : Finset ℕ, L ∪ R ∪ S = V ∧ Disjoint L R ∧ Disjoint L S ∧ Disjoint R S ∧
      (∀ x ∈ L, ∀ y ∈ R, s(x,y) ∉ E) ∧
      3 * L.card ≤ 2 * V.card ∧ 3 * R.card ≤ 2 * V.card ∧ S.card ≤ t + 1 :=
  Separator.separate V E t hcycles

/-- Large-graph formulation for a valid encoded graph. -/
theorem exists_balanced_separator (V : Finset ℕ) (E : Edges) (t : ℕ) (_hv : Valid V E)
    (_hsize : 100 * (t + 1) ≤ V.card)
    (hcycles : ∀ l : List ℕ, l.Nodup → 3 ≤ l.length → (∀ e ∈ ringEdges l, e ∈ E) → l.length ≤ t) :
    ∃ L R S : Finset ℕ, L ∪ R ∪ S = V ∧ Disjoint L R ∧ Disjoint L S ∧ Disjoint R S ∧
      (∀ x ∈ L, ∀ y ∈ R, s(x,y) ∉ E) ∧
      3 * L.card ≤ 2 * V.card ∧ 3 * R.card ≤ 2 * V.card ∧ S.card ≤ 2 * (t + 1) := by
  obtain ⟨L, R, S, hV, hLR, hLS, hRS, hcut, hL, hR, hS⟩ :=
    exists_balanced_separator_of_cycle_bound V E t hcycles
  exact ⟨L, R, S, hV, hLR, hLS, hRS, hcut, hL, hR, by omega⟩

end EG
