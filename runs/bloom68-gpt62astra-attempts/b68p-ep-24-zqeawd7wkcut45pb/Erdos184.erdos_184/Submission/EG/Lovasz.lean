import Submission.EG.LovaszAdd
import Mathlib.Algebra.Ring.Parity

/-! # Path decompositions with prescribed endpoint load

Delete an edge `uv` at a possible uncovered nonisolated vertex `v`, replacing a
required end at `u` by one at `v`. Only `u` can now be uncovered. On restoring
`uv`, every old neighbour of `u` is therefore available for `Lovasz.add_edge`.
At the edgeless base case pairs of ends are supplied by trivial paths.
-/
namespace Lovasz
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V} [DecidableEq V]

/-- At most one nonisolated vertex fails to occur in the requested bag of ends. -/
def OneHole (E : Multiset (Sym2 V)) (B : Multiset V) : Prop :=
  {x | x ∉ B ∧ ∃ y, s(x,y) ∈ E}.Subsingleton

private theorem edgeless (G : SimpleGraph V) (B : Multiset V) (hb : ∀ z, B.count z % 2 = 0) :
    ∃ D : Family G, edges D = 0 ∧ ends D = B := by
  rcases B.empty_or_exists_mem with rfl | ⟨x, hx⟩
  · exact ⟨0, rfl, rfl⟩
  obtain ⟨A, hA⟩ := Multiset.exists_cons_of_mem hx
  have ha : x ∈ A := by
    have := hb x
    rw [hA, Multiset.count_cons_self] at this
    apply Multiset.count_pos.mp; omega
  obtain ⟨C, hC⟩ := Multiset.exists_cons_of_mem ha
  obtain ⟨D, he, ht⟩ := edgeless G C (fun z => by
    have := hb z
    rw [hA, hC] at this
    by_cases h : z = x <;> simp [h] at this ⊢ <;> omega)
  let p : Piece G := ⟨x, x, .nil, .nil⟩
  refine ⟨p ::ₘ D, ?_, ?_⟩
  · simpa only [edges, Multiset.cons_bind, p, Piece.edges, Walk.edges_nil, Multiset.coe_nil,
      zero_add] using he
  · change (p ::ₘ D).bind Piece.ends = B
    change D.bind Piece.ends = C at ht
    rw [Multiset.cons_bind, ht, hA, hC, ← Multiset.singleton_add, ← Multiset.singleton_add]
    change ({x} : Multiset V) + {x} + C = _
    ac_rfl
termination_by B.card
decreasing_by rw [hA, hC, Multiset.card_cons, Multiset.card_cons]; omega

omit [DecidableEq V] in
private theorem choose_spoke {E : Multiset (Sym2 V)} {B : Multiset V}
    (hE : E ≠ 0) (hh : OneHole E B) :
    ∃ u v, s(u,v) ∈ E ∧ ∀ x y, s(x,y) ∈ E → x ≠ v → x ∈ B := by
  classical
  by_cases h : ∃ v, v ∉ B ∧ ∃ u, s(v,u) ∈ E
  · obtain ⟨v, hv, u, he⟩ := h
    exact ⟨u, v, Sym2.eq_swap (a := v) (b := u) ▸ he, fun x y hxy hxv =>
      by_contra fun hx => hxv (hh ⟨hx, y, hxy⟩ ⟨hv, u, he⟩)⟩
  · obtain ⟨u, v, he⟩ := Sym2.exists.mp (Multiset.exists_mem_of_ne_zero hE)
    exact ⟨u, v, he, fun x y hxy _ => by_contra fun hx => h ⟨x, hx, y, hxy⟩⟩

/-- Realize an exact bag of endpoints on a finite simple edge set. Trivial paths
are allowed (and use **two** ends). Parity and `OneHole` suffice. -/
theorem realise (G : SimpleGraph V) (E : Multiset (Sym2 V)) (B : Multiset V)
    (hn : E.Nodup) (hg : ∀ x y, s(x,y) ∈ E → G.Adj x y)
    (hp : ∀ x, B.count x % 2 = E.countP (x ∈ ·) % 2) (hh : OneHole E B) :
    ∃ D : Family G, edges D = E ∧ ends D = B := by
  by_cases h0 : E = 0
  · subst E; exact edgeless G B (by simpa using hp)
  obtain ⟨u, v, he, hcov⟩ := choose_spoke h0 hh
  have h := hg u v he
  obtain ⟨R, hR⟩ := Multiset.exists_cons_of_mem he
  obtain ⟨A, hA⟩ := Multiset.exists_cons_of_mem (hcov u v he h.ne)
  rw [hR, Multiset.nodup_cons] at hn
  have hGR (x y) (hxy : s(x,y) ∈ R) := hg x y (hR ▸ Multiset.mem_cons_of_mem hxy)
  have hBR {x y} (hxy : s(x,y) ∈ R) (hxu : x ≠ u) : x ∈ v ::ₘ A := by
    by_cases hxv : x = v
    · simp [hxv]
    · have := hcov x y (hR ▸ Multiset.mem_cons_of_mem hxy) hxv
      rw [hA, Multiset.mem_cons] at this
      exact Multiset.mem_cons_of_mem (this.resolve_left hxu)
  have hP (x) : (v ::ₘ A).count x % 2 = R.countP (x ∈ ·) % 2 := by
    have := hp x
    rw [hA, hR] at this
    have huv := h.ne
    by_cases hxu : x = u
    · subst x; simp [huv] at this ⊢; omega
    · by_cases hxv : x = v
      · subst x; simp [hxu] at this ⊢; omega
      · simpa [hxu, hxv, Multiset.countP_cons, Sym2.mem_iff] using this
  have hH : OneHole R (v ::ₘ A) := by
    intro x ⟨hx, y, hxy⟩ z ⟨hz, t, hzt⟩
    have hx' : x = u := by_contra fun e => hx (hBR hxy e)
    have hz' : z = u := by_contra fun e => hz (hBR hzt e)
    exact hx'.trans hz'.symm
  obtain ⟨D, hE, hB⟩ := realise G R (v ::ₘ A) hn.2 hGR hP hH
  obtain ⟨D', he', hb'⟩ := add_edge D h (hE.symm ▸ hn.2) (hE.symm ▸ hn.1)
    (hB.symm ▸ Multiset.mem_cons_self ..) (fun w hw => by
      rw [hE] at hw; rw [hB]
      exact hBR (Sym2.eq_swap (a := u) (b := w) ▸ hw) (hGR u w hw).ne.symm)
  refine ⟨D', ?_, ?_⟩
  · rw [he', hE, hR, ← Multiset.singleton_add, add_comm]
  · rw [hB, ← Multiset.singleton_add] at hb'
    rw [hA, ← Multiset.singleton_add]
    apply add_right_cancel (b := ({v} : Multiset V))
    rw [hb']; ac_rfl
termination_by E.card
decreasing_by rw [hR, Multiset.card_cons]; omega

/-- No trivial pieces, and the concatenated **multiset** of edges equals the
edge finset with its original multiplicities (one per edge). -/
structure IsPathPartition (G : SimpleGraph V) [Fintype G.edgeSet] (D : Family G) : Prop where
  cover : edges D = G.edgeFinset.val
  nontrivial : ∀ p ∈ D, p.a ≠ p.b

omit [DecidableEq V] in
theorem card_ends (D : Family G) : (ends D).card = 2 * D.card := by
  induction D using Multiset.induction_on with
  | empty => rfl
  | cons p D ih =>
    simp only [ends] at ih
    simp [ends, Piece.ends, ih, Nat.mul_add]

omit [DecidableEq V] in
private theorem proper_of_nodup {D : Family G} (h : (ends D).Nodup) (p : Piece G) (hp : p ∈ D) :
    p.a ≠ p.b := by
  have := Multiset.nodup_of_le (Multiset.le_bind (f := Piece.ends) D hp) h
  simpa [Piece.ends] using this

private theorem trim (D : Family G) : ∃ F : Family G, edges F = edges D ∧
    ends F ≤ ends D ∧ ∀ p ∈ F, p.a ≠ p.b := by
  induction D using Multiset.induction_on with
  | empty => exact ⟨0, rfl, le_rfl, by simp⟩
  | cons p D ih =>
    obtain ⟨F, he, ht, hn⟩ := ih
    by_cases h : p.a = p.b
    · have hz : p.edges = 0 := by
        simp [Piece.edges, Walk.edges_eq_nil.mpr (p.simple.nil_iff_eq.mpr h)]
      refine ⟨F, ?_, ?_, hn⟩
      · simpa only [edges, Multiset.cons_bind, hz, zero_add] using he
      · simpa only [ends, Multiset.cons_bind] using ht.trans (Multiset.le_add_left (ends D) p.ends)
    · refine ⟨p ::ₘ F, ?_, ?_, fun q hq => (Multiset.mem_cons.mp hq).elim (fun e => e ▸ h) (hn q)⟩
      · simpa only [edges, Multiset.cons_bind] using congrArg (p.edges + ·) he
      · simpa only [ends, Multiset.cons_bind] using add_le_add_right ht p.ends

section Finite
variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem incident_count (x : V) : G.edgeFinset.val.countP (x ∈ ·) = G.degree x := by
  rw [Multiset.countP_eq_card_filter, ← G.card_incidenceFinset_eq_degree x, G.incidenceFinset_eq_filter]
  rfl

/-- Whole-graph specialization of `realise`. -/
theorem realise_graph (B : Multiset V) (hp : ∀ x, B.count x % 2 = G.degree x % 2)
    (hh : OneHole G.edgeFinset.val B) : ∃ D : Family G, edges D = G.edgeFinset.val ∧ ends D = B :=
  realise G _ _ G.edgeFinset.nodup (fun _ _ h => mem_edgeFinset.mp h)
    (fun x => (hp x).trans (congrArg (· % 2) (incident_count G x).symm)) hh

private theorem univ_count (v : V) : (Finset.univ : Finset V).val.count v = 1 :=
  Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ _)

/-- If the odd vertices are the requested terminals and at most one
nonisolated vertex is not a terminal, there is an exact single-use partition. -/
theorem terminal_paths (T : Finset V) (hp : ∀ x, x ∈ T ↔ Odd (G.degree x))
    (hh : OneHole G.edgeFinset.val T.val) :
    ∃ D : Family G, IsPathPartition G D ∧ ends D = T.val ∧ 2 * D.card = T.card := by
  obtain ⟨D, he, hb⟩ := realise_graph G T.val (fun x => by
    by_cases hx : x ∈ T
    · rw [Multiset.count_eq_one_of_mem T.nodup hx, (Nat.odd_iff.mp ((hp x).mp hx))]
    · rw [Multiset.count_eq_zero_of_notMem hx, Nat.not_odd_iff.mp (mt (hp x).mpr hx)]) hh
  exact ⟨D, ⟨he, proper_of_nodup (hb.symm ▸ T.nodup)⟩, hb,
    (card_ends D).symm.trans (congrArg Multiset.card hb)⟩

/-- The all-odd Lovász path decomposition. The endpoint bag is literally the
universe with multiplicity one, so every vertex occurs exactly once as an end. -/
theorem all_odd_paths (ho : ∀ x, Odd (G.degree x)) :
    ∃ D : Family G, IsPathPartition G D ∧ ends D = Finset.univ.val ∧
      2 * D.card = Fintype.card V := by
  apply terminal_paths G Finset.univ (by simp [ho])
  intro x hx; exact (hx.1 (Finset.mem_univ x)).elim

/-- Every finite simple graph admits an edge partition into at most `|V|`
nonempty simple paths with at most two end occurrences at any vertex. -/
theorem bounded_paths : ∃ D : Family G, IsPathPartition G D ∧
    (∀ x, (ends D).count x ≤ 2) ∧ D.card ≤ Fintype.card V := by
  let U := (Finset.univ : Finset V).val
  let A := U.filter (fun x => G.degree x % 2 = 0)
  have hu (x) : U.count x = 1 := univ_count x
  obtain ⟨D, he, hb⟩ := realise_graph G (U + A) (fun x => by
    rw [Multiset.count_add, hu]
    change (1 + (U.filter _).count x) % 2 = _
    rw [Multiset.count_filter, hu]
    split <;> omega) (by intro x hx; exact (hx.1 (Multiset.mem_add.mpr (.inl (Finset.mem_univ x)))).elim)
  obtain ⟨F, hE, hB, hn⟩ := trim D
  have hle : ends F ≤ U + U := hB.trans (hb ▸ add_le_add_right (Multiset.filter_le _ _) U)
  refine ⟨F, ⟨hE.trans he, hn⟩, fun x => ?_, ?_⟩
  · simpa [hu] using Multiset.le_iff_count.mp hle x
  · have h := Multiset.card_le_card hle
    rw [card_ends, Multiset.card_add] at h
    change 2 * F.card ≤ Fintype.card V + Fintype.card V at h
    omega

end Finite
end Lovasz
