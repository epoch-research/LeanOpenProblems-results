import Submission.HeavyCountDensity
import Submission.HeavyCountWeights
import Submission.HeavyCountPrune
import Submission.Reservoir

namespace Erdos571
open Paths
open scoped Classical
open Finset HeavyCount

/-- A positive proportion of heavy paths yields a last-edge reservoir. -/
theorem heavy_reservoir (i K A L : ℕ) (hi : 0 < i) (hK : 0 < K) (hA : 0 < A) (hL : 0 < L) :
    ∃ C : ℕ, 0 < C ∧ ∀ B M : ℕ, ∃ T d₀ : ℕ, L ≤ T ∧ 0 < d₀ ∧
    ∀ {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (d : ℕ) (hd : d₀ ≤ d) (hG : BetweenDegrees G d (K*d)) (S : ℕ → Finset (List V)),
      bounded S L (i+1) → Fintype.card V * d^(i+1) ≤ A * (heavy G S (i+1) T).card →
        Nonempty (Reservoir G i C B M) := by
  let C := 2 * (A*L) * K^(i+1)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro B M
  let Q := M * (1+L) * K^(i+1)
  let T := Q * (2 * (A*L)) + B * i * L^2 + L + 1
  let d₀ := 2 * C * (B+1) + 1
  refine ⟨T, d₀, by dsimp [T]; omega, by dsimp [d₀]; omega, ?_⟩
  intro V _ _ G dec d hd hG S hb hmany
  -- Use the same adjacency decision procedure as the path counting lemmas.
  have e : dec = (fun u v => Classical.propDecidable (G.Adj u v)) := Subsingleton.elim ..
  subst dec
  let a : V := Classical.choice ‹Nonempty V›
  obtain ⟨w, Y₀, hY₀, hkeep, hpairs⟩ := dense_ends hi hK hG hb a hmany
  let X := G.neighborFinset w
  let R := rich (adm G S (i+1)) T
  let pairs := ∑ y ∈ Y₀, (partners R X y).card
  change d^(i+1) ≤ 2 * (A*L) * pairs at hpairs
  have hpos : 0 < pairs := by
    have hdpos : 0 < d := by dsimp [d₀] at hd; omega
    by_contra! hn
    have hz : pairs = 0 := by omega
    rw [hz, mul_zero] at hpairs
    exact (not_lt_of_ge hpairs) (pow_pos hdpos _)
  obtain ⟨m, row, hr, hc, hadj, hsum, hmass⟩ := last_edge_matrix (T := T) hi hb hG a X Y₀
  have hX : X.card ≤ K*d := (hG w).2
  have hbudgets : (∑ z, M * row z) + (∑ _y ∈ Y₀, M * (L * X.card)) ≤ Q * d^(i+1) := calc
    _ = M * (∑ z, row z) + Y₀.card * (M * (L * X.card)) := by
      rw [← mul_sum, sum_const, Nat.nsmul_eq_mul]
    _ ≤ M * ((K*d) * (K*d)^i) + (K*d)^i * (M * (L * (K*d))) := by
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (hsum.trans (Nat.mul_le_mul_right _ hX)))
        (Nat.mul_le_mul hY₀ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hX)))
    _ = M * (1+L) * (K*d)^(i+1) := by rw [pow_succ]; ring
    _ = Q * d^(i+1) := by rw [mul_pow]; dsimp [Q]; ring
  have hsurplus : (∑ z, M * row z) + (∑ _y ∈ Y₀, M * (L * X.card)) < ∑ z, ∑ y ∈ Y₀, m z y := calc
    _ ≤ Q * d^(i+1) := hbudgets
    _ ≤ Q * (2 * (A*L) * pairs) := Nat.mul_le_mul_left _ hpairs
    _ = (Q * (2 * (A*L))) * pairs := (mul_assoc ..).symm
    _ < T * pairs := Nat.mul_lt_mul_of_pos_right (by dsimp [T]; omega) hpos
    _ ≤ _ := hmass
  obtain ⟨Z, _, Y, hY, hn, hz, hy⟩ := prune m row (fun _ => L * X.card) M hr hc univ Y₀ hsurplus
  refine ⟨{ w := w, X := X, Y := Y, Z := Z, Rich := R
            wAdj := fun x hx => (G.mem_neighborFinset w x).mp hx
            manyX := le_trans (show 2*C*(B+1) ≤ d by dsimp [d₀] at hd; omega) (hG w).1
            nonempty := hn
            fromY := ?_
            fromZ := ?_
            richCount := fun y hy' => hkeep y (hY hy')
            join := fun _ _ _ _ hxy F hF => join_of_rich hb (by dsimp [T]; omega) hxy F hF }⟩
  · intro y hy'
    apply (hy y hy').trans (card_le_card ?_)
    intro z h
    exact mem_filter.mpr ⟨(mem_filter.mp h).1, (hadj z y (mem_filter.mp h).2).symm⟩
  · intro z hz'
    apply (hz z hz').trans (card_le_card ?_)
    intro y h
    exact mem_filter.mpr ⟨(mem_filter.mp h).1, hadj z y (mem_filter.mp h).2⟩

end Erdos571
