import Submission.EG184.Jobs
import Submission.EG184.BoundaryBudget
import Submission.EG184.BoundaryFibers
import Submission.EG184.BoundaryGroup

/-! # Extraction of the boundary jobs and proxy data

`boundary_decomposition` gives the actual residual graph, one optional tag per
exterior vertex, and short jobs of vertex-disjoint two-edge paths. Its multiset
equality is an edge partition in the original graph, before *any* connectors
are added. The last count identity accounts for the combined end load without
charging a paired or tagged edge twice.
-/

open SimpleGraph

namespace EG184

open Boundary

variable {V : Type*} [Fintype V]

open Classical in
/-- Extract the heavy vertices, pay only the light boundary with pairs and tags,
and keep the heavy-to-outside edges unchanged on the residual vertex type. -/
theorem boundary_decomposition (G : SimpleGraph V) (S P : Finset V) (R : ℕ) :
    let n := Fintype.card V
    let T := n / R^10
    S ⊆ P → 100 ≤ R → R^200 ≤ n → n ≤ R*S.card →
    (∀ y ∉ P, ((nb G y S).card : ℝ) ≤ (n : ℝ)/(R : ℝ)^80) →
    ∃ D : Finset V, D = S.filter (fun x ↦ T < (nb G x Pᶜ).card) ∧
      D ⊆ S ∧ D.card*R^70 ≤ 2*n ∧
      let L := S \ D
      let X := ↥Lᶜ
      Fintype.card X = n - S.card + D.card ∧
      ∃ (H : SimpleGraph X) (a : X → Option V) (js : List (Job V)),
        G.edgeFinset.val = (box G S P).edgeFinset.val +
          H.edgeFinset.val.map (Sym2.map (Subtype.val : X → V)) + tagEdges Subtype.val a + jobEdges js ∧
        (∀ x y : X, H.Adj x y ↔ G.Adj x.val y.val ∧
          ((x.val ∉ S ∧ y.val ∉ S) ∨ (x.val ∈ D ∧ y.val ∉ P) ∨ (y.val ∈ D ∧ x.val ∉ P))) ∧
        (∀ y x, a y = some x → y.val ∉ P ∧ x ∈ L ∧ G.Adj y.val x) ∧
        (∀ x ∈ tagList a, x ∈ L) ∧
        (∀ j ∈ js, j.Fits L ∧ j.segs.length ≤ T ∧
          ∀ b ∈ j.segs, b.walk.length = 2 ∧ Triple G L P b) ∧
        jobSize js * R^80 ≤ n^2 ∧ (tagList a).card * R^80 ≤ n^2 ∧
        (∀ v, (tagList a).count v ≤ T ∧ (jobEnds js).count v ≤ T) ∧
        (∀ v, (tagList a).count v + (jobEnds js).count v = if v ∈ L then (nb G v Pᶜ).card else 0) ∧
        js.length ≤ 3*T + jobSize js/T + 1 ∧ js.length ≤ 10*S.card := by
  classical
  let n := Fintype.card V
  let T := n / R^10
  dsimp only
  intro hSP hR hn hnS hout
  let D := S.filter fun x ↦ T < (nb G x Pᶜ).card
  let L := S \ D
  let X := ↥Lᶜ
  have hDS : D ⊆ S := Finset.filter_subset ..
  have hLS : L ⊆ S := Finset.sdiff_subset
  have hLP : L ⊆ P := fun _ hx ↦ hSP (hLS hx)
  have hlight (v) (hv : v ∈ L) : (nb G v Pᶜ).card ≤ T := by
    obtain ⟨hs, hd⟩ := Finset.mem_sdiff.mp hv
    exact le_of_not_gt (fun h ↦ hd (Finset.mem_filter.mpr ⟨hs,h⟩))
  let E := ∑ y ∈ Pᶜ, (nb G y S).card
  have pos : 0 < R := by omega
  obtain ⟨hrow,hE⟩ := crossing_bound G S P R pos hout
  have hdE : D.card*T ≤ E := calc
    _ = ∑ _x ∈ D, T := by simp
    _ ≤ ∑ x ∈ D, (nb G x Pᶜ).card := Finset.sum_le_sum fun _ hx ↦ (Finset.mem_filter.mp hx).2.le
    _ ≤ ∑ x ∈ S, (nb G x Pᶜ).card := Finset.sum_le_sum_of_subset hDS
    _ = E := transpose_nb G S Pᶜ
  obtain ⟨hT,hd,hjobs⟩ := budget hR hn hnS hE hdE
  have hsmall (y) (hy : y ∉ P) : (nb G y L).card ≤ T := by
    apply (Nat.le_div_iff_mul_le (pow_pos pos 10)).mpr
    exact (Nat.mul_le_mul (nb_card_mono G y hLS) (Nat.pow_le_pow_right pos (by decide : 10 ≤ 80))).trans
      (hrow y hy)
  let p := pool G L P T hLP hlight hsmall
  have htotal : (tagList p.a).card + 2*p.m.card ≤ E :=
    p.sizeLedger.le.trans (Finset.sum_le_sum fun y _ ↦ nb_card_mono G y hLS)
  have hmE : p.m.card ≤ E := by omega
  have haE : (tagList p.a).card ≤ E := by omega
  obtain ⟨js,hpack,hlen,hnum⟩ := group T hT p.m (fun b hb ↦ by
    obtain ⟨y,_,_,_,hy⟩ := (p.triples b hb).center; exact ⟨y,hy⟩) p.load
  have triple {j : Job V} (hj : j ∈ js) {b : Segment V} (hb : b ∈ j.segs) : Triple G L P b :=
    p.triples b (hpack ▸ mem_packed.mpr ⟨j,hj,hb⟩)
  let H : SimpleGraph X := (exterior G S P D).induce (Lᶜ : Finset V)
  have he : G.edgeFinset.val = (box G S P).edgeFinset.val +
      H.edgeFinset.val.map (Sym2.map (Subtype.val : X → V)) +
      ∑ y : X, (fiber G L P y.val).val.map (fun x ↦ s(x,y.val)) := exterior_partition G S P D hSP hDS
  have sizeEq : jobSize js = p.m.card := (card_packed js).symm.trans (congrArg Multiset.card hpack)
  have countEq (v : V) : (tagList p.a).count v + (jobEnds js).count v =
      if v ∈ L then (nb G v Pᶜ).card else 0 := by
    rw [← ends_packed, hpack]; exact p.countLedger v
  refine ⟨D,rfl,hDS,hd,?_,H,p.a,js,?_,fun _ _ ↦ Iff.rfl,p.tagged,?_,?_,?_,?_,?_,countEq,?_,?_⟩
  · rw [Fintype.card_coe, Finset.card_compl, Finset.card_sdiff_of_subset hDS]
    have := Finset.card_le_card hDS; have := Finset.card_le_univ S; omega
  · rw [he, p.edgeLedger, ← edges_packed, hpack]; ac_rfl
  · intro x hx
    obtain ⟨y,_,hy⟩ := (Multiset.mem_filterMap _ _).mp hx
    exact (p.tagged y x hy).2.1
  · intro j hj
    refine ⟨?_,hlen j hj,fun b hb ↦ ⟨(triple hj hb).length_eq,triple hj hb⟩⟩
    intro b hb
    have h := triple hj hb
    refine ⟨h.start_mem,h.finish_mem,?_⟩
    obtain ⟨y,hy,_,_,hs⟩ := h.center
    intro v hv hvL
    simp only [hs, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with h|rfl|h
    · exact .inl h
    · exact (hy (hLP hvL)).elim
    · exact .inr h
  · rw [sizeEq]; exact (Nat.mul_le_mul_right _ hmE).trans hE
  · exact (Nat.mul_le_mul_right _ haE).trans hE
  · intro v
    have h : (tagList p.a).count v + (jobEnds js).count v ≤ T := by
      rw [countEq]; split_ifs with hv
      · exact hlight v hv
      · exact Nat.zero_le _
    exact ⟨(Nat.le_add_right ..).trans h, (Nat.le_add_left ..).trans h⟩
  · rw [sizeEq]; exact hnum
  · have := Nat.div_le_div_right (c := T) hmE
    exact hnum.trans ((Nat.add_le_add_right (Nat.add_le_add_left this (3*T)) 1).trans hjobs)

end EG184
