import Submission.EG.Rows

/-! Cyclic gap occurrences, their endpoint counts, and greedy choices of centers. -/

namespace EG.LinkRows

abbrev Gap := List ℕ × List ℕ
abbrev Mark := Gap × ℕ

abbrev src (g : Gap) := g.1.getLastD 0
abbrev dst (g : Gap) := g.2.headD 0

/-- One gap after each path. The last one leads to the supplied closing path. -/
def gaps : Row → List ℕ → List Gap
  | [], _ => []
  | p :: r, z => (p, r.headD z) :: gaps r z

@[simp] theorem paths_gaps (r : Row) (z : List ℕ) : (gaps r z).map Prod.fst = r := by
  induction r with
  | nil => rfl
  | cons p r ih => simp only [gaps, List.map_cons, ih]

@[simp] theorem length_gaps (r : Row) (z : List ℕ) : (gaps r z).length = r.length := by
  simpa only [List.length_map] using congrArg List.length (paths_gaps r z)

theorem targets_gaps (p : List ℕ) (r : Row) (z : List ℕ) :
    (gaps (p :: r) z).map Prod.snd = r ++ [z] := by
  induction r generalizing p with
  | nil => rfl
  | cons q r ih => exact congrArg (q :: ·) (ih q)

theorem chain_gaps {R : List ℕ → List ℕ → Prop} (r : Row) (z : List ℕ)
    (h : (r ++ [z]).IsChain R) : ∀ g ∈ gaps r z, R g.1 g.2 := by
  induction r with
  | nil => simp [gaps]
  | cons p r ih =>
    change (p :: (r ++ [z])).IsChain R at h
    intro g hg
    rcases List.mem_cons.mp hg with rfl | ht
    · exact h.rel_head? (by cases r <;> simp)
    · exact ih h.tail _ ht

theorem first_mem {p : List ℕ} (h : p ≠ []) : p.headD 0 ∈ p := by
  obtain ⟨a,l,rfl⟩ := List.exists_cons_of_ne_nil h
  exact List.mem_cons_self

theorem last_mem {p : List ℕ} (h : p ≠ []) : p.getLastD 0 ∈ p := by
  simpa only [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast h, Option.getD_some] using
    List.getLast_mem h

private theorem last_ne_first {p : List ℕ} (h : p.Nodup) (hl : 2 ≤ p.length) :
    p.getLastD 0 ≠ p.headD 0 := by
  cases p with
  | nil => simp at hl
  | cons a l =>
    have hn : l ≠ [] := by rintro rfl; simp at hl
    have he : (a :: l).getLastD 0 = l.getLastD 0 := by
      obtain ⟨b,t,rfl⟩ := List.exists_cons_of_ne_nil hn
      rfl
    rw [he, List.headD_cons]
    exact fun e => (List.nodup_cons.mp h).1 (e ▸ last_mem hn)

/-- Distinct vertices at both ends, including when a row has just one path. -/
theorem valid_gaps {p : List ℕ} {r : Row} {T : Finset ℕ} {f : ℕ → ℕ}
    (hn : (p :: r).flatten.Nodup) (hj : Joined f (p :: r))
    (hp : ∀ q ∈ p :: r, 2 ≤ q.length ∧ q.toFinset ⊆ T) :
    ∀ g ∈ gaps (p :: r) p, src g ∈ T ∧ dst g ∈ T ∧ src g ≠ dst g ∧ f (src g) = f (dst g) := by
  intro g hg
  have h1 : g.1 ∈ p :: r := paths_gaps (p :: r) p ▸ List.mem_map_of_mem (f := Prod.fst) hg
  have h2 : g.2 ∈ p :: r := by
    have ht : g.2 ∈ r ++ [p] := targets_gaps p r p ▸ List.mem_map_of_mem (f := Prod.snd) hg
    simpa [or_comm] using ht
  have hn1 : g.1 ≠ [] := by have := (hp _ h1).1; rintro e; simp [e] at this
  have hn2 : g.2 ≠ [] := by have := (hp _ h2).1; rintro e; simp [e] at this
  have hx := last_mem hn1
  have hy := first_mem hn2
  refine ⟨(hp _ h1).2 (List.mem_toFinset.mpr hx), (hp _ h2).2 (List.mem_toFinset.mpr hy), ?_,
    chain_gaps (R := fun a b => f (a.getLastD 0) = f (b.headD 0)) (p :: r) p hj g hg⟩
  obtain ⟨nd,dis⟩ := List.nodup_flatten.mp hn
  by_cases he : g.1 = g.2
  · simpa only [src, dst, ← he] using last_ne_first (nd _ h1) (hp _ h1).1
  · let : Std.Symm (List.Disjoint (α := ℕ)) := ⟨fun _ _ h => h.symm⟩
    intro h
    exact dis.forall h1 h2 he hx (show src g ∈ g.2 by rw [h]; exact hy)

/-- The two spokes certified by a marked gap use available edges and do not
reuse a center already used at the corresponding endpoint. -/
structure Fresh (U : Finset ℕ) (E : Edges) (used : ℕ → List ℕ) (b : Mark) : Prop where
  center : b.2 ∈ U
  leftEdge : edge (src b.1) b.2 ∈ E
  rightEdge : edge (dst b.1) b.2 ∈ E
  leftNew : b.2 ∉ used (src b.1)
  rightNew : b.2 ∉ used (dst b.1)

/-- Color the gaps of one row distinctly, avoiding the centers already used
at either endpoint in previously processed rows. -/
theorem mark_gaps {G : List Gap} {used : ℕ → List ℕ} {U : Finset ℕ} {E : Edges}
    {m d L : ℕ} (hlen : G.length ≤ m) (hload : ∀ x, (used x).length ≤ d)
    (hc : ∀ g ∈ G, L ≤ (nbr U E (src g) ∩ nbr U E (dst g)).card) (hsize : m + 2*d < L) :
    ∃ D : List Mark, D.map Prod.fst = G ∧ (D.map Prod.snd).Nodup ∧ ∀ b ∈ D, Fresh U E used b := by
  induction G with
  | nil => exact ⟨[], rfl, .nil, by simp⟩
  | cons g G ih =>
    obtain ⟨D,hD,hn,hf⟩ := ih (by simpa using (Nat.le_of_succ_le hlen))
      fun a ha => hc a (List.mem_cons_of_mem g ha)
    let A := nbr U E (src g) ∩ nbr U E (dst g)
    let bad := D.map Prod.snd ++ used (src g) ++ used (dst g)
    have hb : bad.toFinset.card < A.card := by
      have hlen' : D.length = G.length := by simpa using congrArg List.length hD
      apply lt_of_le_of_lt (List.toFinset_card_le bad)
      simp only [bad, List.length_append, List.length_map, hlen']
      have := hload (src g); have := hload (dst g)
      have hs : L ≤ A.card := hc g List.mem_cons_self
      simp only [List.length_cons] at hlen
      omega
    have hns : ¬ A ⊆ bad.toFinset := fun h => (Finset.card_le_card h).not_gt hb
    obtain ⟨c,hcA,hcb⟩ := Finset.not_subset.mp hns
    have hcf : c ∉ D.map Prod.snd ∧ c ∉ used (src g) ∧ c ∉ used (dst g) := by
      simpa only [bad, List.mem_toFinset, List.mem_append, not_or, and_assoc] using hcb
    obtain ⟨hcx,hcy⟩ := Finset.mem_inter.mp hcA
    refine ⟨(g,c) :: D, congrArg (g :: ·) hD, List.nodup_cons.mpr ⟨hcf.1, hn⟩, ?_⟩
    intro b hb'
    rcases List.mem_cons.mp hb' with rfl | ht
    · exact ⟨(Finset.mem_filter.mp hcx).1, (Finset.mem_filter.mp hcx).2,
        (Finset.mem_filter.mp hcy).2, hcf.2.1, hcf.2.2⟩
    · exact hf _ ht

/-- Incidence ledger of a marked row; two entries per gap, one at each end. -/
def ledger (D : List Mark) (x : ℕ) := D.flatMap fun b =>
  (if src b.1 = x then [b.2] else []) ++ (if dst b.1 = x then [b.2] else [])

theorem mem_ledger {D : List Mark} {b : Mark} (hb : b ∈ D) {x : ℕ}
    (hx : src b.1 = x ∨ dst b.1 = x) : b.2 ∈ ledger D x := by
  apply List.mem_flatMap.mpr
  refine ⟨b, hb, ?_⟩
  rcases hx with h | h
  · exact List.mem_append_left _ (by rw [if_pos h]; exact List.mem_cons_self)
  · exact List.mem_append_right _ (by rw [if_pos h]; exact List.mem_cons_self)

private theorem length_ledger (D : List Mark) (x : ℕ) : (ledger D x).length =
    ((D.map Prod.fst).map src).count x + ((D.map Prod.fst).map dst).count x := by
  induction D with
  | nil => rfl
  | cons b D ih =>
    unfold ledger at ih ⊢
    simp only [List.flatMap_cons, List.length_append, List.map_cons, ih, List.count_cons, beq_iff_eq]
    split_ifs <;> simp only [List.length_nil, List.length_cons] <;> omega

private theorem count_ends (r : Row) (x : ℕ) (hn : ∀ p ∈ r, p ≠ []) :
    (r.flatMap endsList).count x = (r.map fun p => p.getLastD 0).count x +
      (r.map fun p => p.headD 0).count x := by
  induction r with
  | nil => rfl
  | cons p r ih =>
    have hn' := hn p List.mem_cons_self
    have he : endsList p = [p.headD 0, p.getLastD 0] := by
      simp [endsList, List.head?_eq_some_head hn', List.getLast?_eq_some_getLast hn']
    simp only [List.flatMap_cons, he, List.count_append, List.map_cons,
      ih (fun q hq => hn q (List.mem_cons_of_mem p hq)), List.count_cons, List.count_nil]
    omega

/-- Cycling the target paths permutes the heads, so the ledger charges exactly
as many entries at each vertex as the original endpoint list. -/
theorem ledger_count {D : List Mark} {p : List ℕ} {r : Row}
    (hD : D.map Prod.fst = gaps (p :: r) p) (hn : ∀ q ∈ p :: r, q ≠ []) (x : ℕ) :
    (ledger D x).length = ((p :: r).flatMap endsList).count x := by
  rw [length_ledger, hD, count_ends _ _ hn]
  have hs : (gaps (p :: r) p).map src = (p :: r).map (fun q => q.getLastD 0) := by
    simpa only [List.map_map, Function.comp_def] using congrArg
      (List.map fun q : List ℕ => q.getLastD 0) (paths_gaps (p :: r) p)
  have ht : (gaps (p :: r) p).map dst = (r ++ [p]).map (fun q => q.headD 0) := by
    simpa only [List.map_map, Function.comp_def] using congrArg
      (List.map fun q : List ℕ => q.headD 0) (targets_gaps p r p)
  rw [hs, ht]
  simp only [List.map_append, List.map_cons, List.map_nil, List.count_append, List.count_cons,
    List.count_nil, zero_add]

end EG.LinkRows
