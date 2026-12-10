import Submission.AbsDefs

/-!
# Deterministic balls and tests for the connector

At stage zero a ball is the closed neighborhood of its center in the cluster. Each
subsequent stage takes all outside vertices having at least `q^78` neighbors in the
previous ball. Until the ball covers three quarters of the cluster, one step adds
at least `q^90 / 4` vertices (the bound is proved without rounding).
-/

namespace Erdos184Aux.ConnectorProof

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The possible predecessors of `z` in `B`. -/
def nbrs (B : Finset V) (z : V) : Finset V := B.filter (G.Adj z)

/-- The vertices entering at the next stage. -/
def fresh (q : ℕ) (C B : Finset V) : Finset V :=
  (C \ B).filter (fun z ↦ q ^ 78 ≤ (nbrs G B z).card)

/-- Iteration does not have to stop when a ball first becomes large. -/
def ball (q : ℕ) (C : Finset V) (x : V) : ℕ → Finset V
  | 0 => C.filter (fun z ↦ z = x ∨ G.Adj x z)
  | i + 1 => let B := ball q C x i; B ∪ fresh G q C B

private theorem fresh_subset (q : ℕ) (C B : Finset V) : fresh G q C B ⊆ C \ B :=
  filter_subset ..

theorem ball_subset (q : ℕ) (C : Finset V) (x : V) (i : ℕ) : ball G q C x i ⊆ C := by
  induction i with
  | zero => exact filter_subset ..
  | succ i ih => exact union_subset ih ((fresh_subset G ..).trans sdiff_subset)

private theorem card_ball_succ (q : ℕ) (C : Finset V) (x : V) (i : ℕ) :
    (ball G q C x (i + 1)).card = (ball G q C x i).card + (fresh G q C (ball G q C x i)).card :=
  card_union_of_disjoint (disjoint_of_subset_right (fresh_subset G ..) disjoint_sdiff)

omit [DecidableEq V] in
/-- Count oriented cut edges by their first vertex. -/
private theorem count_cut (S B : Finset V) :
    (G.interedges S B).card = ∑ z ∈ S, (nbrs G B z).card := by
  rw [G.interedges_def, card_filter, sum_product]
  simp only [sum_boole, Nat.cast_id, nbrs]

omit [DecidableEq V] in
private theorem swap_cut (S B : Finset V) :
    (G.interedges S B).card = (G.interedges B S).card := by
  have := G.symm
  exact Rel.card_interedges_comm S B

private theorem initial_card {q : ℕ} {C : Finset V} {x : V} (hx : x ∈ C)
    (hc : 2 ≤ C.card) (hexp : HasCutExpansion G (q ^ 90) C) :
    q ^ 90 ≤ (ball G q C x 0).card := by
  have he := hexp {x} (singleton_subset_iff.mpr hx) (by simp; omega)
  rw [count_cut] at he
  simp only [card_singleton, mul_one, sum_singleton] at he
  apply he.trans (card_le_card ?_)
  intro z hz
  obtain ⟨hz', h⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨(mem_sdiff.mp hz').1, Or.inr h⟩

/-- Convert the smaller-shore expansion hypothesis to the estimate `h*b ≤ 3*cut`. -/
private theorem cut_lower {K : ℕ} {C B : Finset V} (hB : B ⊆ C)
    (hexp : HasCutExpansion G K C) (hsmall : 4 * B.card < 3 * C.card) :
    K * B.card ≤ 3 * (G.interedges (C \ B) B).card := by
  by_cases hs : B.card ≤ C.card / 2
  · have h := hexp B hB hs
    rw [swap_cut G B] at h
    omega
  · have hn := card_sdiff_add_card_eq_card hB
    have h := hexp (C \ B) sdiff_subset (by omega)
    rw [Finset.sdiff_sdiff_eq_self hB] at h
    calc
      K * B.card ≤ K * (3 * (C \ B).card) := Nat.mul_le_mul_left _ (by omega)
      _ = 3 * (K * (C \ B).card) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h

/-- Light outside vertices contribute at most `|C|*τ`; a heavy one contributes at most `|B|`. -/
private theorem cut_upper (q : ℕ) (C B : Finset V) :
    (G.interedges (C \ B) B).card ≤ (fresh G q C B).card * B.card + C.card * q ^ 78 := by
  let f := fun z ↦ (nbrs G B z).card
  let S := C \ B
  let light := S.filter (fun z ↦ ¬ q ^ 78 ≤ f z)
  have hl : light.card ≤ C.card := card_le_card ((filter_subset ..).trans sdiff_subset)
  rw [count_cut]
  calc
    ∑ z ∈ S, f z = (∑ z ∈ fresh G q C B, f z) + ∑ z ∈ light, f z :=
      (sum_filter_add_sum_filter_not S (fun z ↦ q ^ 78 ≤ f z) f).symm
    _ ≤ (fresh G q C B).card * B.card + light.card * q ^ 78 := by
      apply Nat.add_le_add
      · exact sum_le_card_nsmul _ _ _ (fun z _ ↦ card_filter_le ..)
      · exact sum_le_card_nsmul _ _ _ (fun z hz ↦ le_of_lt (lt_of_not_ge (mem_filter.mp hz).2))
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) _

private theorem growth {q : ℕ} (hq : 32 ≤ q) {C B : Finset V} (hB : B ⊆ C)
    (hc : C.card ≤ q ^ 101) (hexp : HasCutExpansion G (q ^ 90) C)
    (hmin : q ^ 90 ≤ B.card) (hsmall : 4 * B.card < 3 * C.card) :
    q ^ 90 ≤ 4 * (fresh G q C B).card := by
  have hlo := cut_lower G hB hexp hsmall
  have hup := cut_upper G q C B
  have hbudget : 12 * (C.card * q ^ 78) ≤ q ^ 90 * B.card := calc
    12 * (C.card * q ^ 78) ≤ 12 * (q ^ 101 * q ^ 78) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hc)
    _ = 12 * q ^ 179 := by rw [← pow_add]
    _ ≤ q * q ^ 179 := Nat.mul_le_mul_right _ (by omega)
    _ = q ^ 180 := (pow_succ' q 179).symm
    _ = q ^ 90 * q ^ 90 := pow_add q 90 90
    _ ≤ _ := Nat.mul_le_mul_left _ hmin
  have hb : 0 < B.card := lt_of_lt_of_le (Nat.pow_pos (by omega : 0 < q)) hmin
  apply Nat.le_of_mul_le_mul_right _ hb
  rw [Nat.mul_assoc]
  omega

/-- A single depth works for every center. -/
def depth (q : ℕ) : ℕ := 4 * q ^ 11

private theorem large_ball {q : ℕ} (hq : 32 ≤ q) {C : Finset V}
    (hc₀ : q ^ 98 ≤ C.card) (hc₁ : C.card ≤ q ^ 101) (hexp : HasCutExpansion G (q ^ 90) C)
    {x : V} (hx : x ∈ C) : 3 * C.card ≤ 4 * (ball G q C x (depth q)).card := by
  have hc : 2 ≤ C.card := (show 2 ≤ q by omega).trans ((Nat.le_self_pow (by decide) q).trans hc₀)
  have hmin (i : ℕ) : q ^ 90 ≤ (ball G q C x i).card := by
    induction i with
    | zero => exact initial_card G hx hc hexp
    | succ i ih => rw [card_ball_succ]; omega
  have hprogress (i : ℕ) : 3 * C.card ≤ 4 * (ball G q C x i).card ∨
      i * q ^ 90 ≤ 4 * (ball G q C x i).card := by
    induction i with
    | zero => exact Or.inr (by simp)
    | succ i ih =>
      rw [card_ball_succ, Nat.succ_mul i]
      by_cases hlarge : 3 * C.card ≤ 4 * (ball G q C x i).card
      · exact Or.inl (by omega)
      · have hgain := growth G hq (ball_subset G q C x i) hc₁ hexp (hmin i) (lt_of_not_ge hlarge)
        have := ih.resolve_left hlarge
        exact Or.inr (by omega)
  rcases hprogress (depth q) with h | h
  · exact h
  · have hd : depth q * q ^ 90 = 4 * q ^ 101 := by rw [depth, Nat.mul_assoc, ← pow_add]
    rw [hd] at h
    omega

def meeting (q : ℕ) (C : Finset V) (x y : V) : Finset V :=
  ball G q C x (depth q) ∩ ball G q C y (depth q)

/-- The two final balls overlap in at least half the cluster, hence in at least `q^78` vertices. -/
theorem meeting_large {q : ℕ} (hq : 32 ≤ q) {C : Finset V} (hc₀ : q ^ 98 ≤ C.card)
    (hc₁ : C.card ≤ q ^ 101) (hexp : HasCutExpansion G (q ^ 90) C) {x y : V}
    (hx : x ∈ C) (hy : y ∈ C) : q ^ 78 ≤ (meeting G q C x y).card := by
  have h₁ := large_ball G hq hc₀ hc₁ hexp hx
  have h₂ := large_ball G hq hc₀ hc₁ hexp hy
  have hu := card_le_card (union_subset (ball_subset G q C x (depth q))
    (ball_subset G q C y (depth q)))
  have hi := card_inter_add_card_union (ball G q C x (depth q)) (ball G q C y (depth q))
  have hpow : 2 * q ^ 78 ≤ q ^ 98 := calc
    _ ≤ q * q ^ 78 := Nat.mul_le_mul_right _ (by omega)
    _ = q ^ 79 := (pow_succ' q 78).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  unfold meeting
  omega

/-- All tests are indexed only by the cluster and the depth, not by the ambient graph. -/
def deck (q : ℕ) (C : Finset V) : Finset (Finset V) :=
  ((range (depth q) ×ˢ (C ×ˢ C)).image (fun p ↦ nbrs G (ball G q C p.2.1 p.1) p.2.2)) ∪
    ((C ×ˢ C).image (fun p ↦ meeting G q C p.1 p.2))

theorem nbrs_mem_deck {q i : ℕ} {C : Finset V} {r z : V} (hi : i < depth q) (hr : r ∈ C)
    (hz : z ∈ C) : nbrs G (ball G q C r i) z ∈ deck G q C :=
  mem_union_left _ (mem_image.mpr ⟨(i, r, z), mem_product.mpr
    ⟨mem_range.mpr hi, mem_product.mpr ⟨hr, hz⟩⟩, rfl⟩)

theorem meeting_mem_deck {q : ℕ} {C : Finset V} {x y : V} (hx : x ∈ C) (hy : y ∈ C) :
    meeting G q C x y ∈ deck G q C :=
  mem_union_right _ (mem_image.mpr ⟨(x, y), mem_product.mpr ⟨hx, hy⟩, rfl⟩)

theorem length_budget {q : ℕ} (hq : 32 ≤ q) : 2 * (depth q + 1) ≤ q ^ 12 := by
  have h := Nat.mul_le_mul_right (q ^ 11) hq
  have hpos := Nat.pow_pos (n := 11) (by omega : 0 < q)
  rw [pow_succ' q 11]
  unfold depth
  omega

set_option exponentiation.threshold 1000 in
theorem deck_card {q : ℕ} (hq : 32 ≤ q) (C : Finset V) (hc : C.card ≤ q ^ 101) :
    (deck G q C).card ≤ q ^ 1000 := calc
  _ ≤ _ := card_union_le _ _
  _ ≤ (range (depth q) ×ˢ (C ×ˢ C)).card + (C ×ˢ C).card :=
    Nat.add_le_add card_image_le card_image_le
  _ = (depth q + 1) * (C.card * C.card) := by simp [add_mul]
  _ ≤ q ^ 12 * (q ^ 101 * q ^ 101) := Nat.mul_le_mul (by have := length_budget hq; omega)
    (Nat.mul_le_mul hc hc)
  _ = q ^ 214 := by rw [← pow_add, ← pow_add]
  _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)

end Erdos184Aux.ConnectorProof
