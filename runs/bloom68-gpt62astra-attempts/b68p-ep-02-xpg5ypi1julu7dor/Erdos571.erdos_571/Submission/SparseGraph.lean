import Submission.SparsePack
import Submission.SparseDensity

/-! Project a packed family to a simple bipartite graph and pull a pattern
model back to its hubs, branches and distinct path representatives. -/

namespace E571.Sparse
open Finset SimpleGraph

variable {V P : Type} {G : SimpleGraph V} {k : ℕ}

/-- The original vertices and hubs have been embedded, and each original edge
has a distinct representative. `ends` is intentionally *unordered*. -/
structure Selection (B : Packed G k P) (F : Pattern) where
  old : (Bool ⊕ F.V) ↪ V
  spoke : ∀ w, G.Adj (old (.inl (F.side w))) (old (.inr w))
  rep : F.E ↪ P
  ends : ∀ e, s(old (.inr (F.src e)), old (.inr (F.dst e))) = s(B.left (rep e), B.right (rep e))
  avoid : ∀ w p i, old w ≠ B.mid p i

namespace Packed
variable (B : Packed G k P)

private theorem lr_ne (hk : 0 < k) (p q : P) : B.left p ≠ B.right q := by
  intro h
  have he := congrArg B.color h
  rw [B.colL,B.colR] at he
  omega

private def pin : Bool → V
  | false => B.u
  | true => B.v

private theorem pin_color (b : Bool) : B.color (B.pin b) = 0 ∨ B.color (B.pin b) = k+2 := by
  cases b
  · exact Or.inl B.colU
  · exact Or.inr B.colV

private theorem pin_inj : Function.Injective B.pin := by
  have hn : B.u ≠ B.v := by
    intro he
    have hh := B.colU
    rw [he,B.colV] at hh; omega
  rintro (_|_) (_|_) h <;> simp_all [pin,Ne.symm hn]

variable [Fintype P]

/-- The vertex set is the union of the two images, not all vertices of `G`. -/
noncomputable def nodes : Finset V := by classical exact univ.image B.left ∪ univ.image B.right

private theorem node_cases (a : B.nodes) : (∃ p, a.val = B.left p) ∨ ∃ p, a.val = B.right p := by
  classical
  have h := a.property
  rcases mem_union.mp h with hl | hr
  · obtain ⟨p,_,hp⟩ := mem_image.mp hl; exact Or.inl ⟨p,hp.symm⟩
  · obtain ⟨p,_,hp⟩ := mem_image.mp hr; exact Or.inr ⟨p,hp.symm⟩

private def leftNode (p : P) : B.nodes := by
  classical exact ⟨B.left p,mem_union_left _ (mem_image_of_mem _ (mem_univ p))⟩

private def rightNode (p : P) : B.nodes := by
  classical exact ⟨B.right p,mem_union_right _ (mem_image_of_mem _ (mem_univ p))⟩

/-- Each packed tag is an unordered edge on the branch vertices. -/
def graph (hk : 0 < k) : SimpleGraph B.nodes where
  Adj a b := ∃ p : P, s(a.val,b.val) = s(B.left p,B.right p)
  symm := ⟨fun _ _ ⟨p,h⟩ ↦ ⟨p,Sym2.eq_swap.trans h⟩⟩
  loopless := ⟨fun _ ⟨p,h⟩ ↦ by
    rcases Sym2.eq_iff.mp h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact B.lr_ne hk p p (h₁.symm.trans h₂)
    · exact B.lr_ne hk p p (h₂.symm.trans h₁)⟩

/-- Both image sets lie in the respective hub neighborhoods. -/
theorem card_nodes [Fintype V] [DecidableRel G.Adj] {K d : ℕ} (hd : ∀ w, G.degree w ≤ K*d) :
    Fintype.card B.nodes ≤ 2*K*d := by
  classical
  have hL : univ.image B.left ⊆ G.neighborFinset B.u := by
    intro a ha
    obtain ⟨p,_,rfl⟩ := mem_image.mp ha
    exact (G.mem_neighborFinset _ _).mpr (B.spokeL p)
  have hR : univ.image B.right ⊆ G.neighborFinset B.v := by
    intro a ha
    obtain ⟨p,_,rfl⟩ := mem_image.mp ha
    exact (G.mem_neighborFinset _ _).mpr (B.spokeR p)
  calc
    _ = B.nodes.card := Fintype.card_coe _
    _ ≤ _ := card_union_le _ _
    _ ≤ G.degree B.u + G.degree B.v := Nat.add_le_add (card_le_card hL) (card_le_card hR)
    _ ≤ K*d + K*d := Nat.add_le_add (hd _) (hd _)
    _ = _ := by ring

open scoped Classical in
/-- Distinct ordered tags remain distinct as *unordered* edges, because the
left and right color classes do not overlap. -/
theorem card_edges (hk : 0 < k) : Fintype.card P ≤ (B.graph hk).edgeFinset.card := by
  classical
  let edge (p : P) := s(B.leftNode p,B.rightNode p)
  have hi : Function.Injective edge := by
    intro p q he
    rcases Sym2.eq_iff.mp he with ⟨hl,hr⟩ | ⟨hl,_⟩
    · exact B.tags (Prod.ext (congrArg Subtype.val hl) (congrArg Subtype.val hr))
    · exact (B.lr_ne hk p q (congrArg Subtype.val hl)).elim
  exact card_le_card_of_injOn edge (s := univ) (fun p _ ↦ (B.graph hk).mem_edgeFinset.mpr
    ((B.graph hk).mem_edgeSet.mpr ⟨p,rfl⟩)) hi.injOn

private def part (a : B.nodes) : Bool := decide (B.color a.val = k+1)

private theorem part_ne (hk : 0 < k) {a b : B.nodes} (h : (B.graph hk).Adj a b) : B.part a ≠ B.part b := by
  obtain ⟨p,he⟩ := h
  rcases Sym2.eq_iff.mp he with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> simp [part,ha,hb,B.colL,B.colR,hk.ne']

private theorem node_color (a : B.nodes) : B.color a.val = 1 ∨ B.color a.val = k+1 := by
  rcases B.node_cases a with ⟨p,hp⟩ | ⟨p,hp⟩
  · exact Or.inl (hp ▸ B.colL p)
  · exact Or.inr (hp ▸ B.colR p)

private theorem node_spoke (hk : 0 < k) (a : B.nodes) : G.Adj (B.pin (B.part a)) a.val := by
  have hne : 1 ≠ k+1 := by omega
  rcases B.node_cases a with ⟨p,hp⟩ | ⟨p,hp⟩
  · simpa only [part,hp,B.colL,decide_eq_false hne,pin] using B.spokeL p
  · simpa only [part,hp,B.colR,decide_true,pin] using B.spokeR p

/-- Rigidity allows a *single* hub swap. Separately, injectivity on unordered
pattern edges supplies distinct representatives, without assuming uniform edge
orientations in `F`. -/
theorem select {F : Pattern} (hk : 0 < k) (hr : Rigid F) (model : Models F (B.graph hk)) :
    Nonempty (Selection B F) := by
  classical
  obtain ⟨f,adj⟩ := model
  let br : F.V ↪ V := f.trans (Function.Embedding.subtype _)
  have hσ : ∃ σ : Bool ↪ Bool, ∀ w, B.part (f w) = σ (F.side w) := by
    rcases hr (fun w ↦ B.part (f w)) (fun e ↦ B.part_ne hk (adj e)) with h | h
    · exact ⟨Function.Embedding.refl Bool,h⟩
    · exact ⟨⟨Bool.not,Bool.not_injective⟩,h⟩
  obtain ⟨σ,hσ⟩ := hσ
  let hub (b : Bool) := B.pin (σ b)
  have old_dis (b w) : hub b ≠ br w := by
    intro h
    have hc := congrArg B.color h
    change B.color (B.pin (σ b)) = B.color (f w).val at hc
    rcases B.pin_color (σ b) with hh | hh <;> rcases B.node_color (f w) with hv | hv <;> omega
  let old : (Bool ⊕ F.V) ↪ V := ⟨Sum.elim hub br,Sum.elim_injective.mpr
    ⟨B.pin_inj.comp σ.injective,br.injective,old_dis⟩⟩
  have exists_rep (e : F.E) : ∃ p : P, s(br (F.src e),br (F.dst e)) = s(B.left p,B.right p) := adj e
  choose rep he using exists_rep
  have hrp : Function.Injective rep := by
    intro i j h
    apply F.simple
    apply Sym2.map.injective br.injective
    exact (he i).trans (h ▸ (he j).symm)
  refine ⟨{ old := old, rep := ⟨rep,hrp⟩, ends := he, spoke := ?_, avoid := ?_ }⟩
  · intro w
    change G.Adj (B.pin (σ (F.side w))) (f w).val
    rw [← hσ]; exact B.node_spoke hk _
  · intro a p i h
    have hc := congrArg B.color h
    rw [B.colM] at hc
    have hi := i.isLt
    rcases a with b | w
    · change B.color (B.pin (σ b)) = i.val+2 at hc
      rcases B.pin_color (σ b) with hh | hh <;> omega
    · change B.color (f w).val = i.val+2 at hc
      rcases B.node_color (f w) with hh | hh <;> omega

end Packed

/-- Uniformly over packed families, the degree scale forces a compatible
selection. Only the original upper constant and the packing loss `M` enter
the choice of the scale constant (as well as `k`, `K` and `x`). -/
theorem packed_threshold (F : Pattern) (k K M : ℕ) (hk : 0 < k) (x : ℝ) (hx : 0 ≤ x)
    (hx' : x < 1) (hu : Upper F x) (hr : Rigid F) :
    ∃ U : ℝ, 0 < U ∧ ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (d : ℕ), 0 < Fintype.card V → 1 ≤ d → U*(Fintype.card V : ℝ)^(1/((k : ℝ)+1-x)) ≤ d →
      (∀ v, G.degree v ≤ K*d) → ∀ {P : Type} [Fintype P] (B : Packed G k P),
        d^(k+2) ≤ M * Fintype.card V * Fintype.card P → Nonempty (Selection B F) := by
  classical
  obtain ⟨C,hC,hupper⟩ := hu
  obtain ⟨U,hU,hscale⟩ := density_threshold k K M hx hx' hC
  refine ⟨U,hU,?_⟩
  intro V _ G _ d hn hd hu' hdeg P _ B hcount
  apply B.select hk hr (hupper (B.graph hk) ?_)
  exact (hscale _ d _ _ hn hd hu' (B.card_nodes hdeg) hcount).trans_le
    (by exact_mod_cast B.card_edges hk)

end E571.Sparse
