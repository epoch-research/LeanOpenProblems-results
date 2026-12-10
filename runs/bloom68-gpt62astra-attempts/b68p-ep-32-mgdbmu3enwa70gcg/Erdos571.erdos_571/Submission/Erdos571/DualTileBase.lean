import Submission.Erdos571.DualTileFrame

/-! The one-edge rooted tile. Its powers are clean stars at a vertex of a
*specified* side, for arbitrary bounded edge lists and bounded mark stars. -/
namespace E571Work.Dual
open Finset Function SimpleGraph
noncomputable section
open scoped Classical
variable {V M : Type} [Fintype V] (H : Host V M)

private lemma high_false (k : ℕ) (hd : k * Fintype.card V < Nat.card H.G.edgeSet) :
    ∃ x, H.side x = false ∧ k ≤ H.G.degree x := by
  let S := univ.filter (fun x ↦ H.side x = false)
  let T := univ.filter (fun x ↦ H.side x = true)
  have bip : H.G.IsBipartiteWith S T := by
    refine ⟨Set.disjoint_left.mpr (by simp [S,T]),?_⟩
    intro x y h; have hn := H.proper h
    cases hx : H.side x <;> cases hy : H.side y <;> simp_all [S,T]
  by_contra! h
  rw [Nat.card_eq_fintype_card,H.G.card_edgeSet,← isBipartiteWith_sum_degrees_eq_card_edges bip] at hd
  have small : (∑ x ∈ S, H.G.degree x) ≤ S.card*k := by
    simpa using sum_le_sum (s := S) (g := fun _ ↦ k) (fun x hx ↦ (h x (mem_filter.mp hx).2).le)
  exact (not_lt_of_ge (small.trans ((Nat.mul_le_mul_right k (card_le_univ S)).trans_eq (Nat.mul_comm ..)))) hd

/-- One chosen leaf consumes itself and at most `b*B` further neighbors. -/
private lemma clean_leaves {b B : ℕ} (hb : Bounded H b B) (x : V) (t : ℕ) (N : Finset V)
    (hN : N ⊆ H.G.neighborFinset x) (hd : t*(1+b*B) ≤ N.card) :
    ∃ S ⊆ N, S.card = t ∧ (S : Set V).PairwiseDisjoint (H.marks x) := by
  induction t generalizing N with
  | zero => exact ⟨∅,empty_subset _,rfl,by simp⟩
  | succ t ih =>
    rw [Nat.succ_mul] at hd
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < N.card by omega)
    let fibre (c : M) := univ.filter fun z ↦ H.G.Adj x z ∧ c ∈ H.marks x z
    let Z := insert y ((H.marks x y).biUnion fibre)
    have hxy : H.G.Adj x y := (H.G.mem_neighborFinset ..).mp (hN hy)
    have hz : Z.card ≤ 1+b*B := calc
      _ ≤ ((H.marks x y).biUnion fibre).card + 1 := card_insert_le ..
      _ ≤ (H.marks x y).card * B + 1 := Nat.add_le_add_right (card_biUnion_le_card_mul _ _ B (fun c _ ↦ hb.2 x c)) _
      _ ≤ _ := by have := Nat.mul_le_mul_right B (hb.1 x y hxy); omega
    have hk := card_sdiff_add_card_inter N Z
    have hi := (card_le_card (inter_subset_right (s₁ := N) (s₂ := Z))).trans hz
    obtain ⟨S,hS,hcard,hpair⟩ := ih (N \ Z) ((sdiff_subset ..).trans hN) (by omega)
    have fresh (z) (hz : z ∈ S) : z ∉ Z := (mem_sdiff.mp (hS hz)).2
    have hyS : y ∉ S := fun h ↦ fresh y h (mem_insert_self ..)
    refine ⟨insert y S,insert_subset hy (hS.trans (sdiff_subset ..)),by simp [hyS,hcard],?_⟩
    rw [coe_insert]; apply hpair.insert_of_notMem hyS
    intro z hz; apply Finset.disjoint_left.mpr; intro c hc hc'
    exact fresh z hz (mem_insert_of_mem (mem_biUnion.mpr ⟨c,hc,mem_filter.mpr ⟨mem_univ _,
      (H.G.mem_neighborFinset ..).mp (hN (mem_sdiff.mp (hS hz)).1),hc'⟩⟩))

end
end E571Work.Dual

namespace E571Work.Tile
open Function Finset E571Work.Dual
noncomputable section
open scoped Classical

def starTile : Tile 1 0 1 where
  left _ := .inl 0
  right _ := .inr 0
  tag := Sum.isRight
  tag_left _ := rfl
  tag_right _ := rfl
  injective _ _ _ := Subsingleton.elim (α := Fin 1) ..
  private_end _ := ⟨0,.inr rfl⟩
  covered := by rintro (x|x) <;> exact ⟨0,by simp [Fin.eq_zero x]⟩

theorem starTile_robust (t : ℕ) : Robust (starTile.powerFrame t) 0 := by
  intro b B
  let k := t*(1+b*B)+1
  refine ⟨k,by exact_mod_cast Nat.succ_pos _,?_⟩
  intro V M _ _ H hb hd
  rw [add_zero,Real.rpow_one] at hd
  obtain ⟨x,hx,hdeg⟩ := high_false H k (by exact_mod_cast hd)
  obtain ⟨S,hS,hcard,hpair⟩ := clean_leaves H hb x t (H.G.neighborFinset x) Subset.rfl
    ((Nat.le_succ _).trans hdeg)
  let g : Fin t ≃ S := (Fintype.equivFinOfCardEq (by simpa using hcard)).symm
  let leaves (p : Fin t × Fin 1) : V := g p.1
  have adj (p) : H.G.Adj x (leaves p) := (H.G.mem_neighborFinset ..).mp (hS (g p.1).prop)
  have inj : Injective leaves := fun _ _ h ↦ Prod.ext (g.injective (Subtype.ext h)) (Subsingleton.elim (α := Fin 1) ..)
  refine ⟨Sum.elim (fun _ ↦ x) leaves, Injective.sumElim (fun _ _ _ ↦ Subsingleton.elim (α := Fin 1) ..) inj
    (fun _ p ↦ (adj p).ne),?_,fun i ↦ adj (i.1,0),?_⟩
  · rintro (u|p)
    · exact hx
    · have hn := H.proper (adj p); rw [hx] at hn
      cases h : H.side (leaves p) <;> simp_all [powerFrame,starTile,role]
  · intro i j hij
    change Disjoint (H.marks x (leaves (i.1,0))) (H.marks x (leaves (j.1,0)))
    exact hpair (g i.1).prop (g j.1).prop (fun h ↦ hij (Prod.ext (congrArg Prod.fst (inj h)) (Subsingleton.elim (α := Fin 1) ..)))

end
end E571Work.Tile
