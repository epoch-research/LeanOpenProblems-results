import Submission.Chains
import Submission.RoutingAPI
import Submission.Reserve
import Submission.ThickPathGlue

/-! # Closing paths in one core using an absent helper color

Each main word is paired with a simple return path in the reserve. The two
paths meet only at their ends. Across different pairs, edges (not necessarily
vertices) are disjoint. Saturated vertices may still be requested as endpoints;
there a return path adds at most **one** neighbor, not two.
-/

namespace E184.ClosePaths

/-- A main word and a color absent from that word. -/
abbrev MainWord := List ℕ × Fin 3

/-- Both ends are charged, with multiplicity. -/
def endHits (p : List ℕ) (z : ℕ) : ℕ :=
  (if p.head? = some z then 1 else 0) + (if p.getLast? = some z then 1 else 0)

def endLoad (ps : List MainWord) (z : ℕ) : ℕ :=
  (ps.map fun a => endHits a.1 z).sum

@[simp] theorem endLoad_cons (a : MainWord) (ps : List MainWord) (z : ℕ) :
    endLoad (a :: ps) z = endHits a.1 z + endLoad ps z := by simp [endLoad]

/-- The edge set of one completed cycle. -/
def cycleEdges (a : MainWord) (q : List ℕ) : Edges := pedges a.1 ∪ pedges q

/-- The *actual* simple return path for one main word, not just an existence claim. -/
structure Link (v : Nodes) (R : Edges) (χ : ℕ → Fin 3) (d : ℕ) (a : MainWord)
    (q : List ℕ) : Prop where
  nodup : q.Nodup
  start : q.head? = a.1.getLast?
  finish : q.getLast? = a.1.head?
  short : q.length ≤ d + 1
  interior : ∀ z ∈ q, a.1.head? ≠ some z → a.1.getLast? ≠ some z → z ∈ v ∧ χ z = a.2
  edges : pedges q ⊆ R
  cycle : CyclePiece (cycleEdges a q)

/-- A simple word uses at most one edge incident with a prescribed endpoint. -/
theorem nbrs_pedges_endpoint_le_one (v : Nodes) {q : List ℕ} {z : ℕ} (hn : q.Nodup)
    (hend : q.head? = some z ∨ q.getLast? = some z) : (nbrs v (pedges q) z).card ≤ 1 := by
  have head_bound {p : List ℕ} (hp : p.Nodup) (hh : p.head? = some z) :
      (nbrs v (pedges p) z).card ≤ 1 := by
    obtain ⟨r, rfl⟩ := List.head?_eq_some_iff.mp hh
    cases r with
    | nil => simp [nbrs]
    | cons b r =>
      suffices h : nbrs v (pedges (z :: b :: r)) z ⊆ {b} by simpa using Finset.card_le_card h
      intro y hy
      have he := (mem_nbrs.mp hy).2
      rw [pedges_cons_cons, Finset.mem_insert] at he
      rcases he with h | h
      · exact Finset.mem_singleton.mpr (Sym2.congr_right.mp h)
      · exact ((List.nodup_cons.mp hp).1 (Thick.endpoints_of_mem_pedges h).1).elim
  rcases hend with h | h
  · exact head_bound hn h
  · simpa only [pedges_reverse] using head_bound (List.nodup_reverse.mpr hn) (List.head?_reverse.trans h)

variable {v : Nodes} {R e0 used : Edges} {χ : ℕ → Fin 3} {t d M L σ : ℕ}

variable {a : MainWord} {q : List ℕ}

theorem Link.cost (h : Link v R χ d a q) : (pedges q).card ≤ d := by
  rw [pedges_card_of_nodup h.nodup]
  have := h.short
  omega

theorem Link.degree (h : Link v R χ d a q) (z : ℕ) : (nbrs v (pedges q) z).card ≤ 2 :=
  Thick.nbrs_pedges_le_two v h.nodup z

theorem Link.endpoint_degree (h : Link v R χ d a q) {z : ℕ}
    (hend : a.1.head? = some z ∨ a.1.getLast? = some z) : (nbrs v (pedges q) z).card ≤ 1 :=
  nbrs_pedges_endpoint_le_one v h.nodup (hend.elim (fun hh => Or.inr (h.finish.trans hh))
    (fun hl => Or.inl (h.start.trans hl)))

private theorem distinct_ends {p : List ℕ} (hn : p.Nodup) (hl : 2 ≤ p.length) :
    ∃ x y, p.head? = some x ∧ p.getLast? = some y ∧ x ≠ y := by
  match p with
  | [] | [_] => simp at hl
  | x :: b :: r =>
    have hb : b :: r ≠ [] := List.cons_ne_nil b r
    refine ⟨x, (b :: r).getLast hb, rfl, List.getLast?_cons_cons.trans (List.getLast?_eq_some_getLast hb), ?_⟩
    intro heq
    apply (List.nodup_cons.mp hn).1
    rw [heq]
    exact List.getLast_mem hb

private theorem select_link {a : MainWord} {ban : Nodes}
    (hp : a.1.Nodup ∧ 2 ≤ a.1.length ∧ ∀ z ∈ a.1, z ∈ v ∧ χ z ≠ a.2)
    (hsep : Disjoint (pedges a.1) R) (hr : Routes v R (v.filter fun z => χ z = a.2) t d)
    (hb : ban.card ≤ t) (hu : ∀ z ∈ v, (nbrs v used z).card ≤ t) :
    ∃ q, Link v R χ d a q ∧ Disjoint (pedges q) used ∧
      ∀ z ∈ q, a.1.head? ≠ some z → a.1.getLast? ≠ some z → z ∉ ban := by
  obtain ⟨x, y, hx, hy, hxy⟩ := distinct_ends hp.1 hp.2.1
  obtain ⟨q, hqn, hqy, hqx, hlen, hverts, hedges⟩ :=
    hr (hp.2.2 y (List.mem_of_getLast? hy)).1 (hp.2.2 x (List.mem_of_head? hx)).1 ban hb used hu
  have hclass {z : ℕ} (hz : z ∈ q) : z = y ∨ z = x ∨ z ∈ (v.filter fun w => χ w = a.2) \ ban := by
    simpa only [Finset.mem_insert] using hverts (List.mem_toFinset.mpr hz)
  have hinter {z : ℕ} (hz : z ∈ q) (hh : a.1.head? ≠ some z) (hl : a.1.getLast? ≠ some z) :
      z ∈ (v.filter fun w => χ w = a.2) \ ban := by
    rcases hclass hz with rfl | rfl | h
    · exact (hl hy).elim
    · exact (hh hx).elim
    · exact h
  have hqR : pedges q ⊆ R := hedges.trans Finset.sdiff_subset
  refine ⟨q, ⟨hqn, hqy.trans hy.symm, hqx.trans hx.symm, hlen, ?_, hqR, ?_⟩,
    Finset.disjoint_sdiff.symm.mono_left hedges, ?_⟩
  · intro z hz hh hl
    exact Finset.mem_filter.mp (Finset.mem_sdiff.mp (hinter hz hh hl)).1
  · apply Thick.close_two_words hp.1 hqn hx hy hqy hqx hxy (hsep.mono_right hqR)
    intro z hz hzq
    rcases hclass hzq with h | h | h
    · exact Or.inr h
    · exact Or.inl h
    · exact ((hp.2.2 z hz).2 (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).2).elim
  · intro z hz hh hl
    exact (Finset.mem_sdiff.mp (hinter hz hh hl)).2

private theorem extend_degree {a : MainWord} {ps : List MainWord} {q : List ℕ}
    (hold : ∀ z, (nbrs v used z).card ≤ σ + 2 + endLoad ps z) (hq : Link v R χ d a q)
    (havoid : ∀ z ∈ q, a.1.head? ≠ some z → a.1.getLast? ≠ some z →
      z ∉ v.filter (fun w => σ ≤ (nbrs v used w).card)) :
    ∀ z, (nbrs v (pedges q ∪ used) z).card ≤ σ + 2 + endLoad (a :: ps) z := by
  intro z
  have hsplit : nbrs v (pedges q ∪ used) z = nbrs v (pedges q) z ∪ nbrs v used z := by
    ext y
    simp [and_or_left]
  rw [hsplit, endLoad_cons]
  have hsum := Finset.card_union_le (nbrs v (pedges q) z) (nbrs v used z)
  have hprev := hold z
  by_cases hh : a.1.head? = some z
  · have hi := hq.endpoint_degree (Or.inl hh)
    have hc : 1 ≤ endHits a.1 z := by simp [endHits, hh]
    omega
  by_cases hl : a.1.getLast? = some z
  · have hi := hq.endpoint_degree (Or.inr hl)
    have hc : 1 ≤ endHits a.1 z := by simp [endHits, hh, hl]
    omega
  by_cases hzq : z ∈ q
  · have hv := (hq.interior z hzq hh hl).1
    have hlow : (nbrs v used z).card < σ := Nat.lt_of_not_ge fun h =>
      havoid z hzq hh hl (Finset.mem_filter.mpr ⟨hv, h⟩)
    have hi := hq.degree z
    omega
  · have he : nbrs v (pedges q) z = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun _ hy =>
      hzq (Thick.endpoints_of_mem_pedges (mem_nbrs.mp hy).2).1
    rw [he, Finset.empty_union]
    omega

/-- The links and cycles are indexed by the original list (including its order).
`used` contains exactly the link edges. `degree` charges only endpoint occurrences
in the list processed so far. -/
structure Packing (v : Nodes) (e0 R : Edges) (χ : ℕ → Fin 3) (d σ : ℕ)
    (ps : List MainWord) (qs : List (List ℕ)) (used : Edges) : Prop where
  subset : used ⊆ R
  links : List.Forall₂ (Link v R χ d) ps qs
  routeTiles : Tiles (qs.map pedges) used
  cycleTiles : Tiles (List.zipWith cycleEdges ps qs) (e0 ∪ used)
  cost : used.card ≤ ps.length * d
  degree : ∀ z, (nbrs v used z).card ≤ σ + 2 + endLoad ps z

variable {ps : List MainWord} {qs : List (List ℕ)}

/-- A packing uses one cycle per main word, even for single-edge main words. -/
theorem Packing.hasParts (S : Packing v e0 R χ d σ ps qs used) : HasParts (e0 ∪ used) ps.length := by
  refine ⟨_, S.cycleTiles, ?_, List.length_zipWith.le.trans (Nat.min_le_left ..)⟩
  have each {as : List MainWord} {bs : List (List ℕ)} (h : List.Forall₂ (Link v R χ d) as bs) :
      ∀ b ∈ List.zipWith cycleEdges as bs, Piece b := by
    induction h with
    | nil => simp
    | cons hl _ ih =>
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hmem
      · exact Or.inl hl.cycle
      · exact ih b hmem
  exact each S.links

/-- Handshake gives a bound on the size of the ban, not just on the number of
edges. This holds also before the last routing step. -/
theorem Packing.saturated (S : Packing v e0 R χ d σ ps qs used) (hg : IsGraph v R)
    (hσ : 1 ≤ σ) (hM : ps.length ≤ M) :
    (v.filter (fun z => σ ≤ (nbrs v used z).card)).card ≤ 2 * M * d / σ := by
  apply (Nat.le_div_iff_mul_le hσ).mpr
  calc
    _ ≤ 2 * used.card := card_saturated_mul_load_le (fun _ _ he => hg (S.subset he)) σ
    _ ≤ 2 * (M * d) := Nat.mul_le_mul_left _ (S.cost.trans (Nat.mul_le_mul_right _ hM))
    _ = _ := (Nat.mul_assoc ..).symm

/-- Only the endpoint load on the core needs to be bounded: there are no used
edges incident with a vertex outside it. -/
theorem Packing.max_degree (S : Packing v e0 R χ d σ ps qs used) (hg : IsGraph v R)
    (hL : ∀ z ∈ v, endLoad ps z ≤ L) (z : ℕ) : (nbrs v used z).card ≤ σ + 2 + L := by
  by_cases hz : z ∈ v
  · exact (S.degree z).trans (Nat.add_le_add_left (hL z hz) _)
  · have he : nbrs v used z = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun _ hy =>
      hz (hg (S.subset (mem_nbrs.mp hy).2)).1
    simp [he]

private theorem cons_tiles {b f : Edges} {ls : List Edges} (h : Disjoint b f) (ht : Tiles ls f) :
    Tiles (b :: ls) (b ∪ f) := tiles_append (tiles_singleton b) ht h

/-- Greedy closure with witnesses. Route the tail first, then call `Routes` with
all its used edges gone and all its saturated vertices forbidden as interiors. -/
theorem pack (χ : ℕ → Fin 3) (ps : List MainWord) (hR : IsGraph v R) (hdisj : Disjoint e0 R)
    (hr : ∀ c, Routes v R (v.filter fun z => χ z = c) t d)
    (hp : ∀ a ∈ ps, a.1.Nodup ∧ 2 ≤ a.1.length ∧ ∀ z ∈ a.1, z ∈ v ∧ χ z ≠ a.2)
    (htiles : Tiles (ps.map (fun a => pedges a.1)) e0) (hM : ps.length ≤ M)
    (hload : ∀ z ∈ v, endLoad ps z ≤ L) (hσ : 1 ≤ σ)
    (ht : σ + 2 + L ≤ t) (hspace : 2 * M * d ≤ σ * t) :
    ∃ qs used, Packing v e0 R χ d σ ps qs used := by
  induction ps generalizing e0 with
  | nil =>
    have he : e0 = ∅ := htiles.2.symm
    subst e0
    exact ⟨[], ∅, Finset.empty_subset _, .nil, tiles_nil, by simp, by simp, by simp [nbrs]⟩
  | cons a ps ih =>
    have hMt : ps.length ≤ M := by simp only [List.length_cons] at hM; omega
    have hLt (z : ℕ) (hz : z ∈ v) : endLoad ps z ≤ L := by
      have h := hload z hz
      rw [endLoad_cons] at h
      omega
    obtain ⟨qs, U, S⟩ := ih (hdisj.mono_left Finset.sdiff_subset)
      (fun b hb => hp b (List.mem_cons_of_mem _ hb)) htiles.tail hMt hLt
    let ban := v.filter fun z => σ ≤ (nbrs v U z).card
    have hb : ban.card ≤ t := (S.saturated hR hσ hMt).trans (Nat.div_le_of_le_mul hspace)
    have hu (z : ℕ) (hz : z ∈ v) : (nbrs v U z).card ≤ t :=
      (S.degree z).trans ((Nat.add_le_add_left (hLt z hz) _).trans ht)
    have ha : pedges a.1 ⊆ e0 := htiles.subset_of_mem (List.mem_cons_self ..)
    obtain ⟨q, hq, hfresh, havoid⟩ := select_link (hp a (List.mem_cons_self ..))
      (hdisj.mono_left ha) (hr a.2) hb hu
    have hsep : Disjoint (cycleEdges a q) ((e0 \ pedges a.1) ∪ U) :=
      Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr
        ⟨Finset.disjoint_sdiff, hdisj.mono ha S.subset⟩,
        Finset.disjoint_union_right.mpr ⟨hdisj.symm.mono hq.edges Finset.sdiff_subset, hfresh⟩⟩
    have hjoin : cycleEdges a q ∪ ((e0 \ pedges a.1) ∪ U) = e0 ∪ (pedges q ∪ U) := calc
      _ = (pedges a.1 ∪ (e0 \ pedges a.1)) ∪ (pedges q ∪ U) := by unfold cycleEdges; ac_rfl
      _ = _ := by rw [Finset.union_sdiff_of_subset ha]
    refine ⟨q :: qs, pedges q ∪ U, Finset.union_subset hq.edges S.subset, .cons hq S.links,
      cons_tiles hfresh S.routeTiles, hjoin ▸ cons_tiles hsep S.cycleTiles, ?_,
      extend_degree S.degree hq havoid⟩
    simpa only [List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm d] using
      (Finset.card_union_le (pedges q) U).trans (Nat.add_le_add hq.cost S.cost)

end E184.ClosePaths

namespace E184

/-- Single-core path closure. The endpoint budget is exactly the sum of the two
indicators over the list; it is not doubled in either the tolerance or the
conclusion. For the individual return words and the explicit cycle tiling, use
`ClosePaths.pack`. -/
theorem close_paths {v : Nodes} {e0 R : Edges} (χ : ℕ → Fin 3) (ps : List (List ℕ × Fin 3))
    {t d M L σ : ℕ} (_hg : IsGraph v e0) (hR : IsGraph v R) (hdisj : Disjoint e0 R)
    (hr : ∀ c, Routes v R (v.filter fun z => χ z = c) t d)
    (hp : ∀ a ∈ ps, a.1.Nodup ∧ 2 ≤ a.1.length ∧ ∀ z ∈ a.1, z ∈ v ∧ χ z ≠ a.2)
    (htiles : Tiles (ps.map (fun a => pedges a.1)) e0) (hM : ps.length ≤ M)
    (hload : ∀ z : ℕ, (ps.map (fun (p, _) =>
      (if p.head? = some z then 1 else 0) + (if p.getLast? = some z then 1 else 0))).sum ≤ L)
    (hσ : 1 ≤ σ) (ht : σ + 2 + L ≤ t) (hspace : 2 * M * d ≤ σ * t) :
    ∃ used ⊆ R, HasParts (e0 ∪ used) M ∧ ∀ z : ℕ, (nbrs v used z).card ≤ σ + 2 + L := by
  have hl (z : ℕ) (_hz : z ∈ v) : ClosePaths.endLoad ps z ≤ L := hload z
  obtain ⟨qs, used, S⟩ := ClosePaths.pack χ ps hR hdisj hr hp htiles hM hl hσ ht hspace
  exact ⟨used, S.subset, hasParts_mono S.hasParts hM, S.max_degree hR hl⟩

end E184
