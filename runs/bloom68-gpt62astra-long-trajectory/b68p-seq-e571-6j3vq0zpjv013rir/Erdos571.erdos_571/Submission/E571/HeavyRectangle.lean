import Submission.E571.HeavyCount
import Submission.E571.HeavyTuple

/-! Count by the second vertex, then expose one common rich tuple. -/

namespace E571.Heavy
open Finset Function SimpleGraph
variable {V : Type} {G : SimpleGraph V} [Fintype V] [Nonempty V] [DecidableRel G.Adj]

abbrev Rich {i : ℕ} (S : Finset (PathN G i)) (F : ℕ) (x z : V) := F < (PathN.fiber S x z).card

def den (B m M : ℕ) := 2*(m*B)*(4*(m*B))^M

lemma rectangle {n B m F D M : ℕ} (hn : 0 < n) (hD : 0 < D) (hDM : 4*(m*B)*M ≤ D)
    (hd : ∀ u, G.degree u ≤ D) (S : Finset (PathN G (n+1))) (hb : PathN.PieceBound S B)
    (hh : Fintype.card V * D^(n+1) ≤ m*(PathN.heavy S F).card) :
    ∃ v : V, ∃ X Y : Finset V, X ⊆ G.neighborFinset v ∧ X.card = M ∧
      D^n ≤ den B m M * Y.card ∧ ∀ x ∈ X, ∀ z ∈ Y, Rich S F x z := by
  classical
  let H := PathN.heavy S F
  let sec := fun v => (H.filter (fun p : PathN G (n+1) => second p = v)).card
  have hsum : H.card = ∑ v, sec v := card_eq_sum_card_fiberwise (fun p _ => mem_univ (second p))
  obtain ⟨v,_,hv⟩ := pick_avg (univ_nonempty : (univ : Finset V).Nonempty) sec Fintype.card_pos
    (le_of_eq card_univ) (b := D^(n+1)) (c := m) (hsum ▸ hh : _)
  let T := H.filter fun p : PathN G (n+1) => second p = v
  let A := T.image tail
  let W := A.image PathN.finish
  let U := G.neighborFinset v
  let R := Rich S F
  change D^(n+1) ≤ m*T.card at hv
  have hw : W.card ≤ D^n := by
    apply card_image_le.trans ((paths_le_ways univ A v ?_ (fun p _ => mem_univ _)).trans (ways_le hd _ _ _))
    intro a ha; obtain ⟨p,hp,rfl⟩ := mem_image.mp ha; exact (mem_filter.mp hp).2
  have hwmem (p : PathN G (n+1)) (hp : p ∈ T) : p.finish ∈ W := by
    simpa only [finish_tail] using (mem_image_of_mem PathN.finish (mem_image_of_mem tail hp) : (tail p).finish ∈ W)
  have hcol (z : V) : (T.filter (fun p : PathN G (n+1) => p.finish = z)).card ≤ B*(U.filter (R · z)).card := by
    let L := T.filter fun p : PathN G (n+1) => p.finish = z
    apply card_le_mul_card_image_of_maps_to (f := PathN.start)
    · intro p hp
      obtain ⟨ht,hz⟩ := mem_filter.mp hp
      obtain ⟨hh,hv'⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr (hv' ▸ (adj_second p).symm), hz ▸ (mem_filter.mp hh).2⟩
    · intro x _
      refine le_trans ?_ (hb 1 n (by omega) hn (by omega) v z)
      apply card_le_card_of_injOn tail
      · intro p hp
        obtain ⟨hl,_⟩ := mem_filter.mp hp
        obtain ⟨ht,hz⟩ := mem_filter.mp hl
        obtain ⟨hh,hv'⟩ := mem_filter.mp ht
        exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hh).1,hv',by simpa using hz⟩
      · intro p hp q hq he
        exact ext_tail ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) he
  have hT : T.card ≤ B * ∑ z ∈ W, (U.filter (R · z)).card := by
    rw [card_eq_sum_card_fiberwise hwmem, mul_sum]; exact sum_le_sum fun z _ => hcol z
  have hp : D*D^n ≤ m*B * ∑ z ∈ W, (U.filter (R · z)).card := by
    simpa [pow_succ, Nat.mul_comm D, mul_assoc] using hv.trans (Nat.mul_le_mul_left m hT)
  obtain ⟨X,Y,hx,_,hm,hy,hr⟩ := common_tuple U W R (m*B) D (D^n) M hD (pow_pos hD _)
    (by simpa [U] using hd v) hw hDM (by convert! hp using 1; congr!)
  exact ⟨v,X,Y,hx,hm,hy,hr⟩

end E571.Heavy
