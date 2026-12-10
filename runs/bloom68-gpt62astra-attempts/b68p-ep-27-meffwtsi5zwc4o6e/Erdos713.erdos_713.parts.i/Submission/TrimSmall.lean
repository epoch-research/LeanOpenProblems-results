import Submission.FrameMoments

/-! Deterministic small-set estimates at a record coefficient. The block argument
partitions the whole host (the blocks need not avoid the exceptional set). -/
namespace E713.Trim
open Finset SimpleGraph E713.Frame
noncomputable section

variable {X W : Type*} [Fintype X]

theorem arcs_twice_edges (G : SimpleGraph X) [DecidableRel G.Adj] :
    arcs G = 2 * G.edgeFinset.card := by
  classical
  have h (x : X) : nb G x = G.neighborFinset x := by ext; simp
  simp only [arcs, h, card_neighborFinset_eq_degree]
  exact G.sum_degrees_eq_twice_card_edges

theorem arcs_le_extremal {G : SimpleGraph X} {F : SimpleGraph W} (hf : F.Free G) :
    arcs G ≤ 2 * extremalNumber (Fintype.card X) F := by
  classical
  rw [arcs_twice_edges]; exact Nat.mul_le_mul_left _ (card_edgeFinset_le_extremalNumber hf)

theorem arcs_le_sq {n : ℕ} (G : SimpleGraph (Fin n)) : arcs G ≤ n^2 := by
  classical
  calc _ ≤ ∑ _ : Fin n, n := sum_le_sum fun x _ => by simpa using card_le_univ (nb G x)
       _ = _ := by simp [sq]

omit [Fintype X] in
/-- Peel off blocks of exactly `b` vertices until the remainder has size at most `b`.
This division-free formulation also pays for the last, possibly incomplete block. -/
private theorem blocks (w : X → ℝ) {b : ℕ} (hb : 0 < b) {M : ℝ} (hM : 0 ≤ M)
    (bound : ∀ T : Finset X, T.card ≤ b → ∑ x ∈ T, w x ≤ M) (U : Finset X) :
    b * (∑ x ∈ U, w x) ≤ ((U.card:ℝ) + b) * M := by
  classical
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases h : U.card ≤ b
    · nlinarith only [mul_le_mul_of_nonneg_left (bound U h) (Nat.cast_nonneg (α := ℝ) b),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) U.card) hM]
    obtain ⟨T,hT,hbT⟩ := exists_subset_card_eq (le_of_not_ge h)
    have hc := card_sdiff_add_card_eq_card hT
    rw [hbT] at hc
    have hlt : U \ T ⊂ U := Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset, fun e => by rw [e] at hc; omega⟩
    have hcr : ((U \ T).card : ℝ) + b = U.card := by exact_mod_cast hc
    have hi := ih _ hlt
    rw [hcr] at hi
    rw [← sum_sdiff (f := w) hT]
    nlinarith only [hi, mul_le_mul_of_nonneg_left (bound T hbT.le) (Nat.cast_nonneg (α := ℝ) b)]

omit [Fintype X] in
private theorem arcs_induce_sum (G : SimpleGraph X) (U : Finset X) :
    arcs (G.induce (U : Set X)) = ∑ x ∈ U, ∑ y ∈ U, edgeBit G x y := by
  classical
  calc _ = ∑ x : U, ∑ y : U, edgeBit G x.val y.val := by
             unfold arcs
             apply sum_congr rfl; intro x _
             exact (sum_bit (G.induce (U : Set X)) x).symm
       _ = _ := by simp_rw [sum_coe_sort]; exact sum_coe_sort U (fun x => ∑ y ∈ U, edgeBit G x y)

/-- Degrees on `S` cost at most `8 c n √|S|` provided all orders up to `2|S|`
obey the arc coefficient `c`. Each rectangular block counts only arcs of the
induced graph on `S ∪ T`, so internal edges need no separate correction. -/
theorem small_set {n : ℕ} {F : SimpleGraph W} {G : SimpleGraph (Fin n)}
    (hf : F.Free G) (S : Finset (Fin n)) {c : ℝ} (hc : 0 ≤ c)
    (record : ∀ m ≤ 2*S.card, (2:ℝ)*extremalNumber m F ≤ c*scale m) :
    (∑ x ∈ S, deg G x : ℕ) ≤ 8*c*n*Real.sqrt S.card := by
  classical
  by_cases hS : S.card = 0
  · simp [card_eq_zero.mp hS]
  have hb : 0 < S.card := Nat.pos_of_ne_zero hS
  let w (y : Fin n) : ℝ := ∑ x ∈ S, (edgeBit G x y : ℝ)
  have bound (T : Finset (Fin n)) (ht : T.card ≤ S.card) :
      ∑ y ∈ T, w y ≤ 4*c*S.card*Real.sqrt S.card := by
    let U := S ∪ T
    have hu : U.card ≤ 2*S.card := by dsimp [U]; linarith [card_union_le S T]
    have hind : F.Free (G.induce (U : Set (Fin n))) := fun h => hf (h.trans ⟨Copy.induce G _⟩)
    have haar := arcs_le_extremal hind
    have hcard : Fintype.card (U : Set (Fin n)) = U.card := Fintype.card_coe U
    rw [hcard, arcs_induce_sum] at haar
    have he : ∑ y ∈ T, ∑ x ∈ S, edgeBit G x y ≤ 2*extremalNumber U.card F := by
      rw [sum_comm]
      refine le_trans ?_ haar
      calc _ ≤ ∑ x ∈ S, ∑ y ∈ U, edgeBit G x y := sum_le_sum fun _ _ => sum_le_sum_of_subset subset_union_right
           _ ≤ _ := sum_le_sum_of_subset subset_union_left
    have hreal : ∑ y ∈ T, w y ≤ 2 * (extremalNumber U.card F : ℝ) := by dsimp [w]; exact_mod_cast he
    refine hreal.trans ((record _ hu).trans ?_)
    have hur : (U.card : ℝ) ≤ 2 * S.card := by exact_mod_cast hu
    have hsr : Real.sqrt U.card ≤ 2*Real.sqrt S.card := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      nlinarith only [hur, Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) S.card), Nat.cast_nonneg (α := ℝ) S.card]
    calc c * scale U.card ≤ c * ((2*S.card)*(2*Real.sqrt S.card)) :=
           mul_le_mul_of_nonneg_left (mul_le_mul hur hsr (Real.sqrt_nonneg _) (by positivity)) hc
         _ = _ := by ring
  have hs := blocks w hb (by positivity) bound univ
  simp only [card_univ,Fintype.card_fin] at hs
  have he : ∑ y, w y = (∑ x ∈ S, deg G x : ℕ) := by
    dsimp [w]; rw [sum_comm]; exact_mod_cast (by simp only [sum_bit] :
      ∑ x ∈ S, ∑ y, edgeBit G x y = ∑ x ∈ S, deg G x)
  rw [he] at hs
  have hn : (S.card:ℝ) ≤ n := by exact_mod_cast (by simpa using card_le_univ S : S.card ≤ n)
  apply le_of_mul_le_mul_left (a := (S.card:ℝ)) _ (by exact_mod_cast hb)
  nlinarith only [hs, mul_le_mul_of_nonneg_right hn (show 0 ≤ 4*c*S.card*Real.sqrt S.card by positivity)]

/-- Isolate vertices above `L² c √n`. Markov bounds their number by `n/L²`;
the small-set estimate turns this into an arc loss of at most `(16c/L) scale n`.
Only *strictly smaller* orders need to satisfy the record bound. -/
theorem isolate_record {n : ℕ} (hn : 0 < n) {F : SimpleGraph W} {G : SimpleGraph (Fin n)}
    (hf : F.Free G) {c L : ℝ} (hc : 0 < c) (hL : 2 ≤ L) (total : (arcs G:ℝ) ≤ c*scale n)
    (record : ∀ m < n, (2:ℝ)*extremalNumber m F ≤ c*scale m) :
    ∃ H : SimpleGraph (Fin n), H ≤ G ∧ (∀ x, (deg H x : ℝ) ≤ L^2*c*Real.sqrt n) ∧
      (arcs G:ℝ) ≤ arcs H + (16*c/L)*scale n := by
  classical
  have hl : 0 < L := by linarith
  have nn : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hm := Real.sqrt_pos.mpr nn
  let u := L^2*c*Real.sqrt n
  let D := ⌊u⌋₊
  let S := univ.filter fun x => D < deg G x
  have markov : (S.card:ℝ)*u ≤ arcs G := by
    calc _ = ∑ _ ∈ S, u := by simp
         _ ≤ ∑ x ∈ S, (deg G x:ℝ) := sum_le_sum fun x hx => (Nat.lt_of_floor_lt (mem_filter.mp hx).2).le
         _ ≤ _ := by exact_mod_cast (sum_le_sum_of_subset (f := deg G) (subset_univ S))
  have small : (S.card:ℝ)*L^2 ≤ n := by
    apply le_of_mul_le_mul_right (a := c*Real.sqrt n) _ (by positivity)
    calc _ = (S.card:ℝ)*u := by dsimp [u]; ring
         _ ≤ _ := markov.trans total
         _ = _ := by unfold scale; ring
  have h2 : 2*S.card < n := by
    by_cases he : S.card = 0
    · simpa [he] using hn
    have h4 : 4 ≤ L^2 := by nlinarith only [sq_nonneg (L-2),hL]
    have hp : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero he)
    have : 2 * (S.card:ℝ) < n := by
      nlinarith only [small, mul_le_mul_of_nonneg_left h4 hp.le, hp]
    exact_mod_cast this
  have hsqrt : L*Real.sqrt S.card ≤ Real.sqrt n := by
    apply (Real.le_sqrt (by positivity) nn.le).mpr
    rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith only [small]
  have hs := small_set hf S hc.le fun m hm' => record m (lt_of_le_of_lt hm' h2)
  have hloss := isolate_loss G D
  rw [← sum_filter] at hloss
  have loss : (arcs G:ℝ) ≤ arcs (isolate G D) + 2*((∑ x ∈ S, deg G x : ℕ):ℝ) := by exact_mod_cast hloss
  refine ⟨isolate G D,isolate_le _ _,fun x => ?_,?_⟩
  · have h : (deg (isolate G D) x : ℝ) ≤ D := by exact_mod_cast isolate_cap G D x
    exact h.trans (Nat.floor_le (by dsimp [u]; positivity))
  · have charge : 2*((∑ x ∈ S, deg G x : ℕ):ℝ) ≤ (16*c/L)*scale n := by
      calc _ ≤ 16*c*n*Real.sqrt S.card := by linarith only [hs]
           _ ≤ _ := by
             apply le_of_mul_le_mul_left (a := L) _ hl
             calc _ = (16*c*n)*(L*Real.sqrt S.card) := by ring
                  _ ≤ _ := mul_le_mul_of_nonneg_left hsqrt (show 0 ≤ 16*c*n by positivity)
                  _ = _ := by unfold scale; field_simp
    linarith only [loss,charge]

end
end E713.Trim
