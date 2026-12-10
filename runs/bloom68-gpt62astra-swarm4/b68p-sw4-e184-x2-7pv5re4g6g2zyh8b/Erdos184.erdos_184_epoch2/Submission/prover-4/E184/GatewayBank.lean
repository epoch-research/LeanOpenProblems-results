import Submission.E184.Bank
import Submission.RouterFamily

/-! # Realizing a bank by short connections in a robust core -/

namespace Erdos184.EG
open SimpleGraph Erdos184.Router

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- Translate from Mathlib's walk representation to the list edge set. -/
theorem pathEdges_walk_support {x y : V} (w : G.Walk x y) : pathEdges w.support = w.edges.toFinset := by
  induction w with
  | nil => rfl
  | @cons x z y hx w ih =>
    simp only [Walk.support_cons, Walk.edges_cons, List.toFinset_cons, ← ih]
    conv_lhs => rw [← w.cons_tail_support, pathEdges_cons_cons, w.cons_tail_support]

variable {rows : Finset V} {S : Finset (V × V)}

theorem Requests.eq_of_common_row (h : Requests rows S) {a b : V × V}
    (ha : a ∈ S) (hb : b ∈ S) {z : V} (hza : z ∈ ({a.1, a.2} : Finset V))
    (hzb : z ∈ ({b.1, b.2} : Finset V)) : a = b :=
  Classical.byContradiction fun hn ↦ Finset.disjoint_left.mp (h.disj ha hb hn) hza hzb

theorem Requests.card_le (h : Requests rows S) : S.card ≤ rows.card := by
  apply Finset.card_le_card_of_injOn Prod.fst (fun _ ha ↦ (h.mem _ ha).1)
  intro a ha b hb heq
  exact h.eq_of_common_row ha hb (Finset.mem_insert_self ..) (heq ▸ Finset.mem_insert_self ..)

/-- Each request to a given gate can be charged to a different row using that gate. -/
theorem Requests.card_gate_le (h : Requests rows S) (gate : V → V) (v : V) :
    (S.filter fun p ↦ gate p.1 = v ∨ gate p.2 = v).card ≤ (rows.filter fun r ↦ gate r = v).card := by
  let w (p : V × V) := if gate p.1 = v then p.1 else p.2
  have hw (p : V × V) : w p ∈ ({p.1, p.2} : Finset V) := by unfold w; split <;> simp
  apply Finset.card_le_card_of_injOn w
  · intro p hp
    obtain ⟨hp, hv⟩ := Finset.mem_filter.mp hp
    by_cases h1 : gate p.1 = v
    · simpa [w, h1] using (h.mem _ hp).1
    · simpa [w, h1, hv.resolve_left h1] using (h.mem _ hp).2.1
  · intro a ha b hb heq
    exact h.eq_of_common_row (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1
      (hw a) (heq ▸ hw b)

variable [DecidableRel G.Adj]

/-- All within-zone edges that meet a relay (when the relays lie in the zone). -/
def relayPool (G : SimpleGraph V) [DecidableRel G.Adj] (Z R : Finset V) : ESet V :=
  (G.interedges Z R).image fun e ↦ s(e.1, e.2)

theorem relayPool_on {Z R : Finset V} (hR : R ⊆ Z) : On (relayPool G Z R) Z := by
  intro e he
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨h1, h2, ha⟩ := G.mem_interedges_iff.mp hp
  refine ⟨fun h ↦ ha.ne (Sym2.mk_isDiag_iff.mp h), ?_⟩
  intro z hz
  exact (Sym2.mem_iff.mp hz).elim (fun h ↦ h ▸ h1) (fun h ↦ h ▸ hR h2)

theorem relayPool_sub_edgeSet (Z R : Finset V) {e : Sym2 V} (he : e ∈ relayPool G Z R) : e ∈ G.edgeSet := by
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
  exact (G.mem_interedges_iff.mp hp).2.2

theorem subset_relayPool_of_link {x y : V} {Z R B : Finset V} {F : ESet V} {L : ℕ}
    {p : G.Walk x y} (h : Link R B F L p) (hR : R ⊆ Z) (hx : x ∈ Z) (hy : y ∈ Z) :
    p.edges.toFinset ⊆ relayPool G Z R \ F := by
  have hin {v : V} (hv : v ∈ p.support) : v ∈ Z := by
    rcases h.inside v hv with rfl | rfl | hr
    · exact hx
    · exact hy
    · exact hR (Finset.mem_sdiff.mp hr).1
  intro e he
  have he' := List.mem_toFinset.mp he
  obtain ⟨hn, z, hz, hze⟩ := h.edge e he'
  apply Finset.mem_sdiff.mpr ⟨?_, hn⟩
  obtain ⟨w, rfl⟩ := hze
  have hzw := p.adj_of_mem_edges he'
  exact Finset.mem_image.mpr ⟨(w, z), G.mk_mem_interedges_iff.mpr
    ⟨hin (p.snd_mem_support_of_mem_edges he'), (Finset.mem_sdiff.mp hz).1, hzw.symm⟩, Sym2.eq_swap⟩

/-- A robust gateway core and the residual budget suffice for the rank-independent
`Bank.router` obligation, even when multiple rows lead to the same gate. -/
def gatewayBank {Z R P : Finset V} {lev : V → ℕ} {k s L : ℕ}
    (C : GatewayCore G Z R P lev k s) (level : ℕ) (rows : Finset V) (gate : V → V) (F₀ : ESet V)
    (hs : 0 < s) (hsk : s ≤ k) (hsep : Disjoint rows Z) (hgate : ∀ r ∈ rows, gate r ∈ Z \ R)
    (hlen : ∀ a ∈ rows, ∀ b ∈ rows, lev (gate a) + lev (gate b) + 3 * (P.card / (2 * k)) ≤ L)
    (hbatch : L + 1 ≤ s)
    (hload : ∀ v ∈ Z \ R, usedAt F₀ v + (rows.filter fun r ↦ gate r = v).card ≤ s)
    (hf : 2 * (F₀.card + rows.card * L) ≤ s * s)
    (hcut : F₀.card + rows.card * L + P.card * (2 * s) ≤ 8 * k * k) : Bank V where
  zone := Z
  rows := rows
  gate := gate
  reserve := relayPool G Z R \ F₀
  level := level
  enter := fun r hr ↦ (Finset.mem_sdiff.mp (hgate r hr)).1
  sep := hsep
  router S h := by
    classical
    let x (p : S) := gate p.val.1
    let y (p : S) := gate p.val.2
    have hx (p : S) : x p ∈ Z \ R := hgate _ (h.mem p p.property).1
    have hy (p : S) : y p ∈ Z \ R := hgate _ (h.mem p p.property).2.1
    have hcnt : F₀.card + Fintype.card S * L ≤ F₀.card + rows.card * L :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ ((Fintype.card_coe S).trans_le h.card_le)) _
    obtain ⟨q, hq⟩ := C.routeFamily hs hsk id x y hx hy
      (fun p ↦ hlen _ (h.mem p p.property).1 _ (h.mem p p.property).2.1)
      (fun c ↦ by simpa [Finset.filter_eq'] using hbatch)
      (fun v hv ↦ by
        change usedAt F₀ v + (S.attach.filter (fun p : S ↦ gate p.val.1 = v ∨ gate p.val.2 = v)).card ≤ _
        rw [Finset.filter_attach (fun p : V × V ↦ gate p.1 = v ∨ gate p.2 = v), Finset.card_map, Finset.card_attach]
        exact (Nat.add_le_add_left (h.card_gate_le gate v) _).trans (hload v hv))
      ((Nat.mul_le_mul_left 2 hcnt).trans hf) ((Nat.add_le_add_right hcnt _).trans hcut)
    let path (p : V × V) := if hp : p ∈ S then (q ⟨p, hp⟩).support else []
    have hp (p) (h : p ∈ S) : path p = (q ⟨p, h⟩).support := dif_pos h
    have link (p : S) := hq.link p (Finset.mem_univ p)
    refine ⟨path, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hs
      rw [hp p hs, List.head?_eq_some_head (Walk.support_ne_nil _), Walk.head_support]
    · intro p hs
      rw [hp p hs, List.getLast?_eq_some_getLast (Walk.support_ne_nil _), Walk.getLast_support]
    · intro p hs
      rw [hp p hs]; exact (link ⟨p, hs⟩).simple.support_nodup
    · intro p hs z hz
      rw [hp p hs] at hz
      rcases (link ⟨p, hs⟩).inside z hz with hz | hz | hz
      · exact hz ▸ (Finset.mem_sdiff.mp (hx ⟨p, hs⟩)).1
      · exact hz ▸ (Finset.mem_sdiff.mp (hy ⟨p, hs⟩)).1
      · exact C.relay_sub (Finset.mem_sdiff.mp hz).1
    · intro p hs
      rw [hp p hs, pathEdges_walk_support]
      exact subset_relayPool_of_link (link ⟨p, hs⟩) C.relay_sub (Finset.mem_sdiff.mp (hx _)).1 (Finset.mem_sdiff.mp (hy _)).1
    · intro p hs p' hs' hne
      change Disjoint (pathEdges (path p)) (pathEdges (path p'))
      rw [hp p hs, hp p' hs', pathEdges_walk_support, pathEdges_walk_support]
      exact hq.edges (Finset.mem_univ _) (Finset.mem_univ _) (fun h ↦ hne (congrArg Subtype.val h))

end Erdos184.EG
