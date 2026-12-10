import Submission.Lower.Defs

/-! # Edge records and coordinate counts in the function graph -/

namespace Erdos571.Alg

/-- Forget which side of the model a vertex lies on. -/
def untag {K : Type} {u v : ℕ} : Vert K u v → Coord u v → K := Sum.elim id id

/-- Orient an unordered edge so that its image runs from the left side to the right. -/
private theorem orient_copy_edge {K V : Type} {u v : ℕ} {F : (Inp u v → K) → Fin u → K}
    {H : SimpleGraph V} (g : SimpleGraph.Copy H (model F)) (e : H.edgeSet) :
    ∃ (a b : V) (x y : Coord u v → K),
      (e : Sym2 V) = s(a, b) ∧ g a = .inl x ∧ g b = .inr y ∧
      ∀ i, y (.inr i) = F (input x y) i := by
  obtain ⟨⟨a, b⟩, hab⟩ := e
  have hadj : (model F).Adj (g a) (g b) := g.toHom.map_adj (show H.Adj a b from hab)
  cases ha : g a <;> cases hb : g b <;> rw [ha, hb] at hadj
  · exact False.elim hadj
  · exact ⟨a, b, _, _, rfl, ha, hb, hadj⟩
  · exact ⟨b, a, _, _, Sym2.eq_swap, hb, ha, hadj⟩
  · exact False.elim hadj

/-- Distinct copied edges have distinct inputs: the input gives the entire left
vertex and the free right coordinates, and `F` gives the remaining coordinates. -/
theorem copy_edge_records {K V : Type} [Fintype V] {u v m : ℕ}
    {F : (Inp u v → K) → Fin u → K} {H : SimpleGraph V} [DecidableRel H.Adj]
    (g : SimpleGraph.Copy H (model F)) (hm : m ≤ H.edgeFinset.card) :
    ∃ l r : Fin m → V,
      Function.Injective (fun e => input (untag (g (l e))) (untag (g (r e)))) ∧
      (∀ e i, untag (g (r e)) (.inr i) = F (input (untag (g (l e))) (untag (g (r e)))) i) := by
  obtain ⟨E⟩ := Function.Embedding.nonempty_of_card_le (α := Fin m) (β := H.edgeSet)
    (by simpa only [Fintype.card_fin, H.card_edgeSet] using hm)
  choose l r x y hedge hl hr hy using fun e : Fin m => orient_copy_edge g (E e)
  refine ⟨l, r, ?_⟩
  simp only [hl, hr, untag, Sum.elim_inl, Sum.elim_inr, id_eq]
  refine ⟨?_, hy⟩
  intro a b hab
  change input (x a) (y a) = input (x b) (y b) at hab
  have hx : x a = x b := funext fun j => congrFun hab (.inl j)
  have hy' : y a = y b := by
    funext j
    cases j with
    | inl j => exact congrFun hab (.inr j)
    | inr i => rw [hy a i, hy b i, hab]
  apply E.injective
  apply Subtype.ext
  rw [hedge a, hedge b]
  apply congrArg₂ Sym2.mk
  · apply g.injective
    simp only [SimpleGraph.Copy.toHom_apply, hl, hx]
  · apply g.injective
    simp only [SimpleGraph.Copy.toHom_apply, hr, hy']

open Classical in
/-- The side tag and one value from each coordinate image determine a vertex. -/
theorem marker_bound {K : Type} [Fintype K] {u v t D : ℕ} (g : Fin t ↪ Vert K u v)
    (h : ∀ j : Coord u v, (Finset.univ.image (fun i : Fin t => untag (g i) j)).card ≤ D) :
    t ≤ 2 * D ^ (v + u) := by
  let A (j : Coord u v) := Finset.univ.image (fun i : Fin t => untag (g i) j)
  let encode (i : Fin t) : Bool × ((j : Coord u v) → A j) :=
    ((g i).isLeft, fun j => ⟨untag (g i) j, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
  have hinj : Function.Injective encode := by
    intro a b hab
    apply g.injective
    have ht : (g a).isLeft = (g b).isLeft := congrArg Prod.fst hab
    have hx : untag (g a) = untag (g b) := funext fun j =>
      congrArg Subtype.val (congrFun (congrArg Prod.snd hab) j)
    revert ht hx
    cases g a <;> cases g b <;> simp [untag]
  calc
    t ≤ Fintype.card (Bool × ((j : Coord u v) → A j)) := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective encode hinj
    _ = 2 * ∏ j, (A j).card := by
      simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_pi, Fintype.card_coe]
    _ ≤ 2 * D ^ (v + u) := Nat.mul_le_mul_left 2 (by
      simpa only [Finset.card_univ, Coord, Fintype.card_sum, Fintype.card_fin] using
        Finset.prod_le_pow_card Finset.univ (fun j => (A j).card) D (fun j _ => h j))

end Erdos571.Alg
