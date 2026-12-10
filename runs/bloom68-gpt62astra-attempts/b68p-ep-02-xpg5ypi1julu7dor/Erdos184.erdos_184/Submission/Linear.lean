import Submission.Clearing

/-! Linear cycle/edge decomposition. The cleared vertices are independent in the
residual graph, so their entire cut has a bipartite payment. Only the complement
is used in the recursive call. -/
namespace EG
open Finset

private theorem on_empty {E : Edges} (ho : On E ∅) : E = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro e
  induction e using Sym2.ind with
  | h x y => exact fun he => notMem_empty x (ho x y he).1

/-- The absolute constant is `32768 * 148`: clearing costs `146 * |V|`,
the bipartite cut costs `2 * |V|`, and at least `|V| / 32768` vertices leave. -/
theorem linear_pay (V : Finset ℕ) (E : Edges) (ho : On E V) : Pay E (4849664 * V.card) := by
  classical
  induction V using Finset.strongInductionOn generalizing E with
  | _ V ih =>
    rcases V.eq_empty_or_nonempty with rfl | hn
    · simpa only [on_empty ho, card_empty, Nat.mul_zero] using Pay.empty
    obtain ⟨R,sub,hsize,H,hH,paid,cleared⟩ := clear ho
    let G := E \ H
    let B := G.filter (fun e => ∃ x ∈ R, x ∈ e)
    have rest {x y : ℕ} (h : s(x,y) ∈ G) : ¬(x ∈ R ∧ y ∈ R) :=
      fun ⟨hx,hy⟩ => (mem_sdiff.mp h).2 (cleared x hx y hy (mem_sdiff.mp h).1)
    have onG : On G V := fun x y h => ho x y (mem_sdiff.mp h).1
    have onB : On B V := fun x y h => onG x y (mem_filter.mp h).1
    have col : ∀ x y, s(x,y) ∈ B → decide (x ∈ R) ≠ decide (y ∈ R) := by
      intro x y h
      obtain ⟨hg,z,hz,he⟩ := mem_filter.mp h
      have hnot := rest hg
      rcases Sym2.mem_iff.mp he with rfl | rfl
      · have hy : y ∉ R := fun hy => hnot ⟨hz,hy⟩
        simp [hz,hy]
      · have hx : x ∉ R := fun hx => hnot ⟨hx,hz⟩
        simp [hz,hx]
    have onL : On (G \ B) (V \ R) := by
      intro x y he
      obtain ⟨hg,hnB⟩ := mem_sdiff.mp he
      obtain ⟨hx,hy,hd⟩ := onG x y hg
      exact ⟨mem_sdiff.mpr ⟨hx,fun h => hnB (mem_filter.mpr ⟨hg,x,h,Sym2.mem_mk_left ..⟩)⟩,
        mem_sdiff.mpr ⟨hy,fun h => hnB (mem_filter.mpr ⟨hg,y,h,Sym2.mem_mk_right ..⟩)⟩,hd⟩
    have rn : R.Nonempty := card_pos.mp (by have := card_pos.mpr hn; omega)
    have pc := pay_bipartite onB (fun x => decide (x ∈ R)) col
    have lower := ih _ (sdiff_ssubset sub rn) _ onL
    have all := Pay.add disjoint_sdiff pc lower
    rw [union_sdiff_of_subset (filter_subset .. : B ⊆ G)] at all
    have eq : H ∪ G = E := union_sdiff_of_subset hH
    rw [← eq]
    apply (Pay.add disjoint_sdiff paid all).weaken
    have := card_sdiff_add_card_eq_card sub
    omega

end EG
