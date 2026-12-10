import Submission.HeavyFrame

/-! Extract a frame by averaging over the second vertex and pruning sparse endpoint fibers. -/

namespace Erdos571.Heavy
open SimpleGraph Finset

/-- Discarding columns below the threshold costs at most the size of the rectangle,
when the column weights are scaled by `2 * A`. -/
private theorem mass_after_filter {ι : Type*} (S : Finset ι) (r : ι → ℕ) (A x m : ℕ)
    (hdense : m ≤ A * ∑ y ∈ S, r y) (hrect : S.card * x ≤ m) :
    m ≤ (2 * A) * ∑ y ∈ S with x ≤ (2 * A) * r y, r y := by
  let Z := S.filter fun y ↦ ¬ x ≤ (2 * A) * r y
  have hbad : (2 * A) * ∑ y ∈ Z, r y ≤ m := calc
    _ = ∑ y ∈ Z, (2 * A) * r y := mul_sum ..
    _ ≤ Z.card * x := Z.sum_le_card_nsmul _ _ fun y hy ↦ (not_le.mp (mem_filter.mp hy).2).le
    _ ≤ S.card * x := Nat.mul_le_mul_right _ (card_filter_le ..)
    _ ≤ m := hrect
  have htotal : 2 * m ≤ (2 * A) * ∑ y ∈ S, r y :=
    (Nat.mul_le_mul_left 2 hdense).trans_eq (Nat.mul_assoc ..).symm
  have hsplit := sum_filter_add_sum_filter_not S (fun y ↦ x ≤ (2 * A) * r y) r
  rw [← hsplit, Nat.mul_add] at htotal
  dsimp only [Z] at hbad
  omega

open scoped Classical in
/-- A sufficiently large path family with bounded triple fibers and rich endpoints
contains a dense frame around some second vertex. -/
theorem exists_frame (l B₀ K : ℕ) (hl : 2 ≤ l) :
    ∃ E : ℕ, 1 ≤ E ∧ ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (D : ℕ), 1 ≤ D → (∀ w, G.degree w ≤ D) → ∀ (P : Finset (Seq V l)) (C : ℕ),
      (∀ p ∈ P, Follows G p ∧ Function.Injective p) →
      (∀ u v y : V, (P.filter fun p ↦ p 0 = u ∧ p 1 = v ∧ p (Fin.last l) = y).card ≤ B₀) →
      (∀ p ∈ P, Rich G l C (p 0) (p (Fin.last l))) →
      Fintype.card V * D^l < K * P.card → Nonempty (Frame G l C E D) := by
  classical
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  let A := max 1 (K * B₀)
  let E := 2 * A
  refine ⟨E, by dsimp [E, A]; omega, ?_⟩
  intro V _ G _ D hDpos hD P C hP hB hRich hdense
  -- Average the path count over all possible second vertices.
  let paths (v : V) := P.filter fun p ↦ p 1 = v
  have hsum : ∑ v, (paths v).card = P.card :=
    (card_eq_sum_card_fiberwise (s := P) (t := univ) (f := fun p ↦ p 1)
      (fun _ _ ↦ mem_univ _)).symm
  have havg : (∑ _v : V, D^(n+1)) < ∑ v : V, K * (paths v).card := by
    rwa [sum_const, card_univ, nsmul_eq_mul, ← mul_sum, hsum]
  obtain ⟨v, _, hv⟩ := exists_lt_of_sum_lt havg
  let X := G.neighborFinset v
  let Y₀ := univ.filter fun y : V ↦
    ∃ q : Seq V n, Follows G q ∧ q 0 = v ∧ q (Fin.last n) = y
  have hx : X.card ≤ D := hD v
  have hy₀ : Y₀.card ≤ D^n := count_reach G D hD n v
  have hcoords (p : Seq V (n+1)) (hp : p ∈ paths v) :
      p 0 ∈ X ∧ p (Fin.last (n+1)) ∈ Y₀ := by
    obtain ⟨hp, hvp⟩ := mem_filter.mp hp
    have hF := (hP p hp).1
    constructor
    · apply (G.mem_neighborFinset v _).mpr
      rw [← hvp]
      simpa using (hF 0).symm
    · refine mem_filter.mpr ⟨mem_univ _, fun i ↦ p i.succ, fun i ↦ hF i.succ, ?_, rfl⟩
      simpa using hvp
  -- For each fixed endpoint, count the paths by their rich starting vertices.
  let r (y : V) := (X.filter fun x ↦ Rich G (n+1) C x y).card
  have hfiber (y : V) : ((paths v).filter fun p ↦ p (Fin.last (n+1)) = y).card ≤ B₀ * r y := by
    refine card_le_mul_card_image_of_maps_to (f := fun p ↦ p 0) ?_ B₀ ?_
    · intro p hp
      obtain ⟨hp, hpy⟩ := mem_filter.mp hp
      refine mem_filter.mpr ⟨(hcoords p hp).1, ?_⟩
      rw [← hpy]
      exact hRich p (mem_filter.mp hp).1
    · intro x _
      refine (card_le_card ?_).trans (hB x v y)
      intro p hp
      obtain ⟨hp, hpx⟩ := mem_filter.mp hp
      obtain ⟨hp, hpy⟩ := mem_filter.mp hp
      obtain ⟨hp, hpv⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨hp, hpx, hpv, hpy⟩
  have hcount : (paths v).card ≤ B₀ * ∑ y ∈ Y₀, r y := calc
    _ = ∑ y ∈ Y₀, ((paths v).filter fun p ↦ p (Fin.last (n+1)) = y).card :=
      card_eq_sum_card_fiberwise (fun p hp ↦ (hcoords p hp).2)
    _ ≤ ∑ y ∈ Y₀, B₀ * r y := sum_le_sum fun y _ ↦ hfiber y
    _ = _ := (mul_sum ..).symm
  have hweight : D^(n+1) ≤ A * ∑ y ∈ Y₀, r y := calc
    _ ≤ K * (paths v).card := hv.le
    _ ≤ K * (B₀ * ∑ y ∈ Y₀, r y) := Nat.mul_le_mul_left K hcount
    _ = (K * B₀) * ∑ y ∈ Y₀, r y := (Nat.mul_assoc ..).symm
    _ ≤ _ := Nat.mul_le_mul_right _ (le_max_right ..)
  let Y := Y₀.filter fun y ↦ X.card ≤ E * r y
  have hy : Y.card ≤ D^n := (card_filter_le ..).trans hy₀
  have hrect : Y₀.card * X.card ≤ D^(n+1) := (Nat.mul_le_mul hy₀ hx).trans_eq (pow_succ ..).symm
  have hmass : D^(n+1) ≤ E * ∑ y ∈ Y, r y := mass_after_filter Y₀ r A X.card _ hweight hrect
  have hcap : (∑ y ∈ Y, r y) ≤ Y.card * X.card :=
    Y.sum_le_card_nsmul r X.card fun _ _ ↦ card_filter_le ..
  have hmul : D * D^n ≤ (E * X.card) * D^n := calc
    _ = D^(n+1) := (pow_succ' ..).symm
    _ ≤ E * ∑ y ∈ Y, r y := hmass
    _ ≤ E * (D^n * X.card) := Nat.mul_le_mul_left E (hcap.trans (Nat.mul_le_mul_right _ hy))
    _ = _ := by ac_rfl
  exact ⟨{ hub := v, X := X, Y := Y, neighbors := fun x hx ↦ (G.mem_neighborFinset v x).mp hx,
           x_upper := hx, y_upper := hy, x_lower := Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos hDpos),
           uniform := fun _ hy ↦ (mem_filter.mp hy).2, mass := hmass }⟩

end Erdos571.Heavy
