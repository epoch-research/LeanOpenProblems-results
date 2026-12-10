import Submission.PrepMono
import Submission.PrepWeak
import Submission.PrepSparse

/-! # Edge-exact demand preprocessing for a prepared semi-dense graph -/

namespace EG184
open SimpleGraph Finset Erdos184.Semi

variable {V J K : Type*} {G : SimpleGraph V}

/-- Change an auxiliary label back to the original one on the support of a batch. -/
private theorem labelCycle_of_ports {code : V → J} {tag : V → K} {b : List (Demand G)}
    {B : Finset V} (h : LabelCycle code b) (hb : ∀ p ∈ b, p.a ∈ B ∧ p.b ∈ B)
    (onB : ∀ {u v}, u ∈ B → v ∈ B → code u = code v → tag u = tag v) :
    LabelCycle tag b := by
  apply List.IsChain.imp_of_mem_imp (p := h)
  intro p q hp hq he
  have sub (s : Demand G) (hm : s ∈ b ++ b.take 1) : s ∈ b :=
    (List.mem_append.mp hm).elim id List.mem_of_mem_take
  exact onB (hb p (sub p hp)).2 (hb q (sub q hq)).1 he

open scoped Classical in
/-- The strong intra-label and weak inter-label partitions together have linear output
cost after routing, with the required capacities on both ports and individual batches. -/
theorem preprocess [Fintype V] [DecidableEq V] {A : Finset V} {r : ℕ}
    (oracle : BipOracle G) (P : Prepared G A r) (hr : 10000 ≤ r)
    (hnlo : r^1000 ≤ Fintype.card V) (hnhi : Fintype.card V ≤ 2*r^1000) :
    ∃ (D : List (List (Demand G))) (L : List (Piece G)),
      PrepPack P.tag (insideEdges G.edgeFinset P.B) D L ∧ D.length ≤ 15*Fintype.card V ∧
      L.length ≤ 5*Fintype.card V ∧ D.flatten.length ≤ r^1018 ∧ (∀ b∈D,b.length ≤ r^245) ∧
      ∀ v, portLoad D.flatten v ≤ r^611 := by
  let T := P.B.image P.tag
  let code : V → Option T := fun v => if hv : P.tag v ∈ T then some ⟨P.tag v, hv⟩ else none
  have rank : T.card ≤ r^3 := prepared_card_tags P
  have hk : Fintype.card (Option T) ≤ r^4 := by
    rw [Fintype.card_option, Fintype.card_coe]
    calc
      T.card + 1 ≤ r^3 + r^3 := Nat.add_le_add rank (Nat.pow_pos (by omega : 0 < r))
      _ = 2*r^3 := (two_mul _).symm
      _ ≤ r*r^3 := Nat.mul_le_mul_right _ (by omega)
      _ = r^4 := (pow_succ' r 3).symm
  have onB {u v : V} (hu : u ∈ P.B) (hv : v ∈ P.B) (heq : code u = code v) : P.tag u = P.tag v := by
    have hU : P.tag u ∈ T := mem_image_of_mem _ hu
    have hV : P.tag v ∈ T := mem_image_of_mem _ hv
    simpa only [code, dif_pos hU, dif_pos hV, Option.some.injEq, Subtype.mk.injEq] using heq
  let S := insideEdges G.edgeFinset P.B
  let M := monoEdges S P.tag
  let W := S \ M
  have hs (u v : V) (he : s(u,v) ∈ S) : G.Adj u v ∧ u ∈ P.B ∧ v ∈ P.B := by
    obtain ⟨ha, hu, hv⟩ := mem_insideEdges.mp he
    exact ⟨(G.mem_edgeSet).mp (mem_edgeFinset.mp ha),hu,hv⟩
  have hws (u v : V) (he : s(u,v) ∈ W) : G.Adj u v ∧ code u ≠ code v := by
    obtain ⟨hi, hm⟩ := mem_sdiff.mp he
    obtain ⟨ha, hu, hv⟩ := hs _ _ hi
    exact ⟨ha, fun h => hm (mem_monoEdges.mpr ⟨hi,onB hu hv h⟩)⟩
  have hM : M ⊆ S := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ u v => exact (mem_monoEdges.mp he).1
  obtain ⟨D,L,hp,hn,hL,hf,hC,hP⟩ := prep_mono oracle P.tag P.B M r hr hnlo hnhi
    (fun u v h => (hs _ _ (hM h)).1) (fun u v h => (hs _ _ (hM h)).2)
    (fun u v h => (mem_monoEdges.mp h).2)
  obtain ⟨hc, hd⟩ := weakPair_global G P.B P.tag r hr rank P.sparse
  obtain ⟨E,K,hw,hm,hK,hg,hC',hP'⟩ := prep_weak oracle code W r hr hnlo hnhi hk hws hc hd
  have hev (p : Demand G) (he : p ∈ E.flatten) : p.verts ⊆ P.B := by
    apply verts_le_of_cover_inside' (P := E.flatten) _ he
    intro u v h
    have hW : s(u,v) ∈ W := hw.total ▸ Finset.mem_union_right _ h
    exact (hs _ _ (mem_sdiff.mp hW).1).2
  have hw' : PrepPack P.tag W E K := by
    refine ⟨hw.pack,hw.disjointBatch,?_,hw.paid,hw.separate,hw.total⟩
    intro b hb
    apply labelCycle_of_ports (hw.cycleLabel b hb) _ onB
    intro p hp
    have H := hev p (List.mem_flatten_of_mem hb hp)
    exact ⟨H (p.mem_verts.mpr p.walk.start_mem_support),H (p.mem_verts.mpr p.walk.end_mem_support)⟩
  have hadd := hp.append hw' (show Disjoint M W from Finset.disjoint_sdiff)
  have HU : M ∪ W = S := union_sdiff_of_subset hM
  rw [HU] at hadd
  have hrpos : 0 < r := by omega
  have powmono {i j : ℕ} (h : i ≤ j) : r^i ≤ r^j := Nat.pow_le_pow_right hrpos h
  have grow {c : ℕ} {i j : ℕ} (h : c ≤ r) (e : i < j) : c*r^i ≤ r^j := calc
    _ ≤ r*r^i := Nat.mul_le_mul_right _ h
    _ = r^(i+1) := (pow_succ' ..).symm
    _ ≤ _ := powmono e
  refine ⟨D++E,L++K,hadd, ?_,?_,?_,?_,?_⟩
  · simp only [List.length_append]; omega
  · simp only [List.length_append]; omega
  · simp only [List.flatten_append, List.length_append]
    exact (Nat.add_le_add hf hg).trans <| (two_mul (r^1006)).symm.le.trans (grow (by omega) (by decide))
  · intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · exact (hC b hb).trans (powmono (by decide))
    · exact (hC' b hb).trans (grow (by omega) (by decide))
  · intro v
    simp only [List.flatten_append,portLoad_append]
    have h := Nat.add_le_add (hP v) (hP' v)
    exact h.trans <| (show r^600 + r^410 + r^410 ≤ 3*r^600 by have := @powmono 410 600 (by decide); omega).trans
      (grow (by omega) (by decide))

end EG184
