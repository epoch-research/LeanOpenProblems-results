import Submission.E571.HeavyCount

/-! Bushy vertices of height `j`: there are many choices for the first edge,
all retaining bushiness of height `j-1`. Choices need not be committed to a tree in advance. -/

namespace E571.Heavy
open Finset SimpleGraph
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

open scoped Classical in
noncomputable def Bush (G : SimpleGraph V) [DecidableRel G.Adj] (Y : Finset V) (L : ℕ) : ℕ → V → Prop
  | 0, x => x ∈ Y
  | j+1, x => L < ((G.neighborFinset x).filter (Bush G Y L j)).card

lemma bush_child {Y Z : Finset V} {L j : ℕ} {x : V} (h : Bush G Y L (j+1) x) (hz : Z.card ≤ L) :
    ∃ y ∉ Z, G.Adj x y ∧ Bush G Y L j y := by
  classical
  obtain ⟨y,hy,hz'⟩ := exists_mem_notMem_of_card_lt_card (hz.trans_lt h)
  exact ⟨y,hz',(G.mem_neighborFinset _ _).mp (mem_filter.mp hy).1,(mem_filter.mp hy).2⟩

lemma bush_descend {Y Z : Finset V} {L i j : ℕ} {x : V}
    (hx : Bush G Y L i x) (hx' : x ∉ Z) (hj : j ≤ i) (hz : Z.card ≤ L) :
    ∃ u ∉ Z, Bush G Y L j u := by
  induction i generalizing x with
  | zero =>
    obtain rfl : j = 0 := by omega
    exact ⟨x,hx',hx⟩
  | succ i ih =>
    rcases eq_or_lt_of_le hj with rfl|hh
    · exact ⟨x,hx',hx⟩
    · obtain ⟨y,hy,_,hy'⟩ := bush_child hx hz
      exact ih hy' hy (by omega)

/-- Failure of bushiness costs one power of the degree. -/
lemma ways_of_not_bush {D : ℕ} (hd : ∀ x, G.degree x ≤ D) (Y : Finset V) (L j : ℕ) (x : V)
    (h : ¬Bush G Y L j x) : ways G Y j x ≤ j*L*D^(j-1) := by
  classical
  induction j generalizing x with
  | zero => simpa [Bush] using (show ways G Y 0 x = 0 from if_neg h)
  | succ j ih =>
    let U := G.neighborFinset x
    let Q := U.filter (Bush G Y L j)
    have hQ : Q.card ≤ L := Nat.le_of_not_gt h
    have hs (y : V) (_ : y ∈ U) : ways G Y j y ≤ (if Bush G Y L j y then D^j else 0) + j*L*D^(j-1) := by
      split_ifs with hh
      · exact (ways_le hd Y j y).trans (Nat.le_add_right _ _)
      · simpa using ih y hh
    have he := sum_le_sum hs
    rw [sum_add_distrib, ← sum_filter] at he
    simp only [sum_const, nsmul_eq_mul] at he
    change ways G Y (j+1) x ≤ Q.card*D^j + U.card*(j*L*D^(j-1)) at he
    have hu : U.card ≤ D := by simpa [U] using hd x
    have haux : D*(j*L*D^(j-1)) = j*L*D^j := by cases j with
      | zero => simp
      | succ t => simp only [Nat.add_sub_cancel, pow_succ]; ring
    calc ways G Y (j+1) x ≤ _ := he
         _ ≤ L*D^j + D*(j*L*D^(j-1)) := Nat.add_le_add (Nat.mul_le_mul_right _ hQ) (Nat.mul_le_mul_right _ hu)
         _ = _ := by rw [haux]; simp only [Nat.add_sub_cancel]; ring

/-- Sum richness over the terminal set to get a bushy seed. -/
lemma bush_of_rich {D F C i L : ℕ} (hd : ∀ x, G.degree x ≤ D) (S : Finset (PathN G i))
    (Y : Finset V) (x : V) (hy : 0 < Y.card) (hC : D^(i-1) ≤ C*Y.card)
    (hF : i*L*C ≤ F) (hr : ∀ y ∈ Y, F < (PathN.fiber S x y).card) : Bush G Y L i x := by
  classical
  by_contra hh
  let T := S.filter fun p : PathN G i => p.start = x ∧ p.finish ∈ Y
  have hm (y : V) (hy : y ∈ Y) : F+1 ≤ (T.filter (fun p : PathN G i => p.finish = y)).card := by
    apply (hr y hy).trans_le
    apply card_le_card; intro p hp
    obtain ⟨hp,hx,he⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hp,hx,he ▸ hy⟩,he⟩
  have hT : (F+1)*Y.card ≤ T.card :=
    mul_card_image_le_card_of_maps_to (fun p hp => (mem_filter.mp hp).2.2) _ hm
  have he := (paths_le_ways Y T x (fun p hp => (mem_filter.mp hp).2.1) (fun p hp => (mem_filter.mp hp).2.2)).trans
    (ways_of_not_bush hd Y L i x hh)
  have hbad := (hT.trans he).trans (Nat.mul_le_mul_left (i*L) hC)
  nlinarith [Nat.mul_le_mul_right Y.card hF]

end E571.Heavy
