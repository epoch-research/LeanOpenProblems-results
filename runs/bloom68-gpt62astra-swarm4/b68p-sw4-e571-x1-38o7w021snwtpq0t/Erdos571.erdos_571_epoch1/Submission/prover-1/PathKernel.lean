import Submission.SoupForest
import Submission.CommonRows

/-! Quantitative rich endpoint reservoirs after deleting heavy proper subpaths. -/
namespace Erdos571.SP
open SimpleGraph Finset Function Fintype
variable {V : Type*} {G : SimpleGraph V}

def Path.reverse {j : ℕ} (p : Path G j) : Path G j :=
  ⟨Fin.revPerm.toEmbedding.trans p.val, fun k => by
    change G.Adj (p.val k.castSucc.rev) (p.val k.succ.rev)
    simpa only [Fin.rev_castSucc, Fin.rev_succ] using (p.property k.rev).symm⟩

@[simp] lemma Path.reverse_apply {j : ℕ} (p : Path G j) (a : Fin (j+1)) :
    p.reverse.val a = p.val a.rev := rfl
@[simp] lemma Path.reverse_start {j : ℕ} (p : Path G j) : p.reverse.start = p.finish := by
  simp only [Path.start,Path.finish,Path.reverse_apply,Fin.rev_zero]
@[simp] lemma Path.reverse_finish {j : ℕ} (p : Path G j) : p.reverse.finish = p.start := by
  simp only [Path.start,Path.finish,Path.reverse_apply,Fin.rev_last]
@[simp] lemma Path.reverse_reverse {j : ℕ} (p : Path G j) : p.reverse.reverse = p := by
  exact Path.ext fun a => by simp [Fin.rev_involutive a]
lemma avoids_reverse {j : ℕ} (p : Path G j) {S : Finset V} (h : p.Avoids S) : p.reverse.Avoids S := by
  intro i hi hi'
  apply h i.rev
  · change 0 < j+1-(i.val+1); omega
  · change j+1-(i.val+1) < j; omega
lemma Rich.symm {j A : ℕ} {x y : V} (hr : Rich G j A x y) : Rich G j A y x := by
  intro F hf
  obtain ⟨p,hx,hy,hp⟩ := hr F hf
  exact ⟨p.reverse, p.reverse_start.trans hy, p.reverse_finish.trans hx, avoids_reverse p hp⟩

variable [Fintype V]

/-- When a path is clean and the position `t` is pinned, projection to the ordered ends
has bounded fibers independent of the maximum degree. -/
lemma path_fiber_light {j : ℕ} (A : ℕ → ℕ) (P : Finset (Path G j))
    (hc : ∀ p ∈ P, ¬ HasRichProperSubpath G A p)
    (t : Fin (j+1)) (ht : 0 < t.val) (ht' : t.val < j)
    (v x y : V) (hpin : ∀ p ∈ P, p.val t = v ∧ p.start = x ∧ p.finish = y) :
    P.card ≤ M A t.val * M A (j-t.val) := by
  classical
  apply le_trans _ (Nat.mul_le_mul (card_lightPaths_le (G:=G) A t.val x v) (card_lightPaths_le (G:=G) A (j-t.val) v y))
  rw [← card_product]
  apply card_le_card_of_injOn (fun p : Path G j => (p.take t, p.drop t))
  · intro p hp
    rcases hpin p hp with ⟨hv,hx,hy⟩
    rw [Finset.mem_coe,mem_product,mem_lightPaths,mem_lightPaths]
    simp only [Path.take_start,Path.take_finish,Path.drop_start,Path.drop_finish]
    exact ⟨⟨hx,hv,light_subpath_of_no_rich_proper (hc p hp) _ _ _ ht'⟩,
      ⟨hv,hy,light_subpath_of_no_rich_proper (hc p hp) _ _ _ (by omega)⟩⟩
  · intro p _ q _ he
    exact Path.eq_of_take_drop_eq t (congrArg Prod.fst he) (congrArg Prod.snd he)

open scoped Classical in
/-- Existence of a center supporting at least the average number of configurations. -/
lemma exists_dense_fiber {α β : Type*} [Fintype β] [Nonempty β] (S : Finset α) (f : α → β)
    {C Z : ℕ} (hS : Fintype.card β * Z ≤ C*S.card) :
    ∃ b, Z ≤ C*(S.filter (fun p => f p = b)).card := by
  have hs : ∑ _ : β, Z ≤ ∑ b : β, C*(S.filter fun p => f p=b).card := by
    simp only [sum_const,nsmul_eq_mul,card_univ,← mul_sum]
    rwa [← card_eq_sum_card_fiberwise (show Set.MapsTo f (↑S) ((↑(univ : Finset β)) : Set β)
        from fun _ _ => mem_univ _)]
  obtain ⟨b, _, hb⟩ := exists_le_of_sum_le univ_nonempty hs
  exact ⟨b,hb⟩

lemma kernel_local_count {j : ℕ} (A : ℕ → ℕ) (P : Finset (Path G j))
    (hc : ∀ p ∈ P, ¬ HasRichProperSubpath G A p)
    (t : Fin (j+1)) (ht : 0 < t.val) (ht' : t.val < j) {v : V}
    (hpin : ∀ p ∈ P, p.val t = v) {B : ℕ}
    (hr : ∀ p ∈ P, Rich G j B p.start p.finish) :
    P.card ≤ (M A t.val * M A (j-t.val)) *
      (eligiblePairs (pathEnds G t.val v) (pathEnds G (j-t.val) v) (Rich G j B)).card := by
  classical
  let f (p : Path G j) := (p.start,p.finish)
  have hsub : P.image f ⊆ eligiblePairs (pathEnds G t.val v) (pathEnds G (j-t.val) v) (Rich G j B) := by
    apply image_subset_iff.mpr
    intro p hp
    apply mem_eligiblePairs.mpr
    refine ⟨mem_pathEnds.mpr ⟨(p.take t).reverse, by simpa only [Path.reverse_start,Path.take_finish] using hpin p hp, by simp [f]⟩,
      mem_pathEnds.mpr ⟨p.drop t,by simpa only [Path.drop_start] using hpin p hp,Path.drop_finish p t⟩,hr p hp⟩
  apply (card_le_mul_card_image P (M A t.val * M A (j-t.val)) ?_).trans (Nat.mul_le_mul_left _ (card_le_card hsub))
  intro q _
  apply path_fiber_light A _ (fun p hp => hc p (mem_filter.mp hp).1) t ht ht' v q.1 q.2
  intro p hp
  obtain ⟨hp,he⟩ := mem_filter.mp hp
  exact ⟨hpin p hp, congrArg Prod.fst he, congrArg Prod.snd he⟩

/-- Positive mass of clean paths gives arbitrarily many roots with a common positive-density
reservoir of rich endpoints. The connector index `t` is allowed to range strictly between
both endpoints. In applications `t=1` or `t=2`. -/
theorem rich_kernel [Nonempty V] [DecidableRel G.Adj] {D C j B l : ℕ} (A : ℕ → ℕ)
    (P : Finset (Path G j)) (hc : ∀ p ∈ P, ¬ HasRichProperSubpath G A p)
    (hr : ∀ p ∈ P, Rich G j B p.start p.finish) (t : Fin (j+1)) (ht : 0 < t.val) (ht' : t.val < j)
    (hm : Fintype.card V * D^j ≤ C * P.card) (hΔ : G.maxDegree ≤ D)
    (hD : 0 < D) (hC : 0 < C) (hl : 0 < l)
    (hlarge : 2 * (C*(M A t.val*M A (j-t.val))) * l ≤ D^t.val) :
    ∃ (v : V) (X Y : Finset V), X ⊆ pathEnds G t.val v ∧ X.card = l ∧
      Y ⊆ pathEnds G (j-t.val) v ∧ D^(j-t.val) ≤ (2*(C*(M A t.val*M A (j-t.val))))^l * Y.card ∧
      ∀ x ∈ X, ∀ y ∈ Y, Rich G j B x y := by
  classical
  obtain ⟨v,hv⟩ := exists_dense_fiber P (fun p => p.val t) hm
  let P' := P.filter (fun p => p.val t = v)
  have hsec := kernel_local_count A P' (fun p hp => hc p (mem_filter.mp hp).1) t ht ht'
    (fun _ hp => (mem_filter.mp hp).2) (fun p hp => hr p (mem_filter.mp hp).1)
  have hsum : t.val + (j-t.val) = j := by omega
  have hm' := hv.trans (Nat.mul_le_mul_left C hsec)
  have hmass : D^t.val * D^(j-t.val) ≤ C*(M A t.val*M A (j-t.val)) *
      (eligiblePairs (pathEnds G t.val v) (pathEnds G (j-t.val) v) (Rich G j B)).card := by
    simpa only [← pow_add,hsum,Nat.mul_assoc] using hm'
  obtain ⟨X,hX,hx,hy⟩ := exists_commonRows_of_dense (pathEnds G t.val v) (pathEnds G (j-t.val) v)
    (Rich G j B) hl (Nat.mul_pos hC (Nat.mul_pos (one_le_M ..) (one_le_M ..))) hlarge
    (Nat.pow_pos hD) (card_pathEnds_le_of_maxDegree hΔ _ _) (card_pathEnds_le_of_maxDegree hΔ _ _) hmass
  exact ⟨v,X,_,hX,hx,fun _ y => (mem_commonColumns.mp y).1,hy,fun x hx y hy => (mem_commonColumns.mp hy).2 _ hx⟩

end Erdos571.SP
