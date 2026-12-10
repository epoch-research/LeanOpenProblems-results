import Submission.Upper.Interface

/-! Finite counting and integral row pruning for the heavy-path argument. -/
set_option backward.isDefEq.respectTransparency false

namespace Erdos571.Upper
open Finset Function

namespace FPath
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- With the first two vertices and the final vertex fixed, an admissible
path has at most `C (j-1)` possibilities: its good suffix determines it. -/
theorem fixed_second_bound (C : ℕ → ℕ) (j : ℕ) (hj : 2 ≤ j)
    (x v y : V) (s : Finset (FPath G j))
    (hs : ∀ p ∈ s, Admissible C j p ∧ p.val.start = x ∧
      p.vertex ⟨1, by omega⟩ = v ∧ p.val.finish = y) :
    s.card ≤ C (j - 1) := by
  classical
  by_cases hne : s.Nonempty
  · obtain ⟨p₀, hp₀⟩ := hne
    let B := admissiblePaths (G := G) C (j - 1) v y
    have hg (p : FPath G j) (hp : p ∈ s) :
        Good C (j - 1) (p.segment 1 (j - 1) (by omega)) :=
      (hs p hp).1 1 (j - 1) (by omega) (by omega) (by omega)
    have hstart (p : FPath G j) (hp : p ∈ s) :
        (p.segment 1 (j - 1) (by omega)).val.start = v := (hs p hp).2.2.1
    have hfinish (p : FPath G j) (hp : p ∈ s) :
        (p.segment 1 (j - 1) (by omega)).val.finish = y := by
      simpa [segment, FWalk.segment, FWalk.finish, Fin.last, show 1 + (j - 1) = j by omega]
        using (hs p hp).2.2.2
    let f : s → B := fun p => ⟨p.val.segment 1 (j - 1) (by omega),
      (mem_admissiblePaths _ _ _ _ _).mpr
        ⟨(hg p.val p.property).admissible, hstart p.val p.property, hfinish p.val p.property⟩⟩
    have hf : Injective f := by
      intro p q hpq
      apply Subtype.ext
      apply eq_of_segments p.val q.val 1 (by omega)
      · apply eq_of_endpoints_one
        · exact (hs p.val p.property).2.1.trans (hs q.val q.property).2.1.symm
        · exact (hs p.val p.property).2.2.1.trans (hs q.val q.property).2.2.1.symm
      · exact congrArg (fun b : B => b.val) hpq
    have hcard : s.card ≤ B.card := by
      simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf
    exact hcard.trans (by
      simpa only [hstart p₀ hp₀, hfinish p₀ hp₀] using (hg p₀ hp₀).count_le)
  · simp [not_nonempty_iff_eq_empty.mp hne]
end FPath

/-- Terminals reachable by walks of a fixed length; this set has a degree-power
bound even when many walks have the same endpoint. -/
noncomputable def walkTerminals {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (v : V) : Finset V := by
  classical
  exact univ.image (fun p : FWalk.From G k v => p.val.finish)

theorem card_walkTerminals_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (v : V)
    (D : ℕ) (hD : ∀ w, G.degree w ≤ D) :
    (walkTerminals G k v).card ≤ D ^ k := by
  classical
  calc
    _ ≤ Fintype.card (FWalk.From G k v) := by
      simpa only [walkTerminals, card_univ] using
        (card_image_le (s := (univ : Finset (FWalk.From G k v)))
          (f := fun p : FWalk.From G k v => p.val.finish))
    _ ≤ D ^ k := FWalk.card_from_le D hD k v

/-- Count a relation by its row sizes. -/
theorem card_relation {V W : Type*} [DecidableEq V] [DecidableEq W]
    (X : Finset V) (Y : Finset W) (R : V → W → Prop) [DecidableRel R] :
    ((X ×ˢ Y).filter (fun xy => R xy.1 xy.2)).card =
      ∑ x ∈ X, (Y.filter (R x)).card := by
  simp only [card_filter, sum_product]

/-- Delete all rows not satisfying a reciprocal-density condition. Scaling
before pruning avoids divisions and rounding losses. -/
theorem weighted_row_pruning {V W : Type*} [DecidableEq V] [DecidableEq W]
    (X : Finset V) (Y : Finset W) (R : V → W → Prop) [DecidableRel R]
    (A D : ℕ) :
    A * (∑ x ∈ X, (Y.filter (R x)).card) ≤
      X.card * D + A * (X.filter (fun x => D ≤ A * (Y.filter (R x)).card)).card * Y.card := by
  classical
  let P := fun x => D ≤ A * (Y.filter (R x)).card
  have hgood : (∑ x ∈ X.filter P, A * (Y.filter (R x)).card) ≤
      A * (X.filter P).card * Y.card := by
    calc
      _ ≤ ∑ _x ∈ X.filter P, A * Y.card := sum_le_sum fun _ _ =>
        Nat.mul_le_mul_left A (card_filter_le _ _)
      _ = _ := by simp; ring
  have hbad : (∑ x ∈ X.filter (fun x => ¬ P x), A * (Y.filter (R x)).card) ≤
      X.card * D := by
    calc
      _ ≤ ∑ _x ∈ X.filter (fun x => ¬ P x), D := by
        apply sum_le_sum
        intro x hx
        exact (Nat.lt_of_not_ge (mem_filter.mp hx).2).le
      _ = (X.filter (fun x => ¬ P x)).card * D := by simp
      _ ≤ X.card * D := Nat.mul_le_mul_right D (card_filter_le _ _)
  have he : A * (∑ x ∈ X, (Y.filter (R x)).card) =
      (∑ x ∈ X.filter P, A * (Y.filter (R x)).card) +
        ∑ x ∈ X.filter (fun x => ¬ P x), A * (Y.filter (R x)).card := by
    rw [mul_sum]
    exact (sum_filter_add_sum_filter_not X P _).symm
  dsimp [P] at hgood hbad he
  omega

/-- Integral density accounting: after pruning, the number of surviving rows
is at least a fixed positive multiple of the degree parameter. -/
theorem rich_rows_large {V W : Type*} [DecidableEq V] [DecidableEq W]
    (X : Finset V) (Y : Finset W) (R : V → W → Prop) [DecidableRel R]
    (K T M d j : ℕ) (hK : 1 ≤ K) (hT : 1 ≤ T) (hM : 1 ≤ M) (hj : 1 ≤ j)
    (hX : X.card ≤ K * d) (hY : Y.card ≤ (K * d) ^ (j - 1))
    (hmass : d ^ j < T * M * (∑ x ∈ X, (Y.filter (R x)).card)) :
    d < (2 * T * M * K ^ (j - 1)) *
      (X.filter (fun x => d ^ (j - 1) ≤ (2 * K * T * M) * (Y.filter (R x)).card)).card := by
  classical
  let A := 2 * K * T * M
  let D := d ^ (j - 1)
  let U := X.filter (fun x => D ≤ A * (Y.filter (R x)).card)
  let E := K * T * M
  let B := 2 * T * M * K ^ (j - 1)
  have hA : 0 < A := by dsimp [A]; positivity
  have hpow : d ^ j = d * D := by
    dsimp [D]
    conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ']
  have hY' : Y.card ≤ K ^ (j - 1) * D := by simpa only [mul_pow] using hY
  have hprune := weighted_row_pruning X Y R A D
  have hbound : A * (∑ x ∈ X, (Y.filter (R x)).card) ≤
      K * d * D + A * U.card * (K ^ (j - 1) * D) :=
    hprune.trans (Nat.add_le_add (Nat.mul_le_mul_right D hX)
      (Nat.mul_le_mul_left _ hY'))
  have hscaled := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hmass hA)
    (show A * (T * M * (∑ x ∈ X, (Y.filter (R x)).card)) ≤
      T * M * (K * d * D + A * U.card * (K ^ (j - 1) * D)) by
        simpa only [mul_assoc, mul_left_comm, mul_comm] using Nat.mul_le_mul_left (T * M) hbound)
  rw [hpow] at hscaled
  have heq₁ : A * (d * D) = 2 * (E * (d * D)) := by dsimp [A, E]; ring
  have heq₂ : T * M * (K * d * D + A * U.card * (K ^ (j - 1) * D)) =
      E * (d * D) + E * ((B * U.card) * D) := by dsimp [A, E, B]; ring
  rw [heq₁, heq₂] at hscaled
  have hcancel : E * (d * D) < E * ((B * U.card) * D) := by omega
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_mul_lt_mul_left hcancel)
end Erdos571.Upper
