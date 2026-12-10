import Submission.PathBase
import Submission.RichEmbedFiber
import Submission.RichEmbedTree

/-! Embedding a complete capped shadow using a minimum-degree pair and rich path fibers. -/
namespace Ex571
open Finset RichEmbed

/-- Embed the cap and its branches first. A second packing attaches a backwards rich path
at every leaf, avoiding all vertices of the tree and all previously chosen interiors. -/
theorem reservoir_embed : ReservoirEmbed := by
  classical
  intro k j B h hj hjk
  let r := k-j
  let treeSize := 2*h + 2 + h*h*r
  let total := treeSize + h*h*(j-1)
  let m := total * (j-1) * B^2 + 1
  let S := treeSize + r
  refine ⟨m, S, ?_⟩
  intro V _ G A paths bound res
  obtain ⟨w, X, Y, Z, hX, adjX, hY, hZ, _, dY, dZ, rich⟩ := res
  have hw : w ∉ X := fun hx => G.irrefl (adjX w hx)
  obtain ⟨T⟩ := build_tree (r := r) (S := S) le_rfl hX hw hY hZ dY dZ
  let E := T.L ×ˢ X
  let F := anchors T.s w T.L X
  let D := used F E T.branch
  have hcE : E.card = h*h := by simp [E, T.card_L, hX]
  have hcF : F.card ≤ 2*h+2 := by
    simpa [F, T.card_L, hX, two_mul] using card_anchors T.s w T.L X
  have hcD : D.card ≤ treeSize := calc
    D.card ≤ F.card + E.card*r := T.packing.card_used
    _ ≤ treeSize := by rw [hcE]; exact Nat.add_le_add_right hcF _
  let P (e : V × V) (q : List V) := (e.1 :: (T.branch e ++ q) ++ [e.2]).IsChain G.Adj
  obtain ⟨g, hg, hchain⟩ := pack E D (j-1) P (by
    intro e he U hU
    have hroom : U.card ≤ total := by rw [hcE] at hU; dsimp [total]; omega
    obtain ⟨y, hy, br⟩ := T.reaches e he
    have hrich := rich e.2 (mem_product.mp he).2 y hy
    have hlt : U.card * (j-1) * B^2 < m :=
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hroom)).trans_lt (Nat.lt_succ_self _)
    obtain ⟨q, hlen, hnd, hc, hav⟩ := fresh_link paths bound hj e.2 y U (hlt.trans_le hrich)
    exact ⟨q, ⟨hlen, hnd, hav⟩, by simpa only [P, List.cons_append, List.append_assoc] using br.attach (l := q ++ [e.2]) hc⟩)
  have joined : Packing E F (r+(j-1)) (fun e => T.branch e ++ g e) := T.packing.append hg
  have hlen : r+(j-1) = k-1 := by dsimp [r]; omega
  let H : Caps G k := {
    s := T.s, t := w, st := T.st, L := T.L, R := X, disj := T.separate
    outside := T.outside, leftAdj := T.leftAdj, rightAdj := adjX
    E := E, ends := fun _ he => mem_product.mp he
    mid := fun e => T.branch e ++ g e
    len := fun e he => (joined.piece e he).len.trans hlen
    chain := hchain
    nodup := fun e he => (joined.piece e he).nodup
    privateV := by
      intro e he v hv
      have hF : v ∉ anchors T.s w T.L X := (joined.piece e he).avoid v hv
      simpa only [anchors, mem_insert, not_or] using hF
    privateE := joined.disj }
  exact ⟨H, T.card_L, hX, rfl⟩

end Ex571
