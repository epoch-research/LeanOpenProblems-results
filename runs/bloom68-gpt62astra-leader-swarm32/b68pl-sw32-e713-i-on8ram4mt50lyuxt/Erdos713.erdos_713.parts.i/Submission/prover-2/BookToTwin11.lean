import Submission.BookNormalize29
import Submission.TwinHam11

/-! # From normalized book counts to near-twin balls on the host graph

The only input beyond book-freeness is a lower bound on twice the number
of edges. A single deficit works uniformly in the book size and graph order
(in that order). All ball radii are real, with no rounding.
-/

open Finset Filter
open scoped Classical

namespace Erdos713.BookStability

private theorem row_mass_eq_edges {n : ℕ} (G : SimpleGraph (Fin n)) :
    mass (BookCount.nbr G) = 2 * (G.edgeFinset.card : ℝ) := by
  simpa [mass, drow, BookCount.esum] using esum_one_real G

/-- For each prescribed row tolerance `e`, a sufficiently near-extremal
`(2*b+C)`-book-free graph has the degree, complement, and closed-ball bounds
at `4*e*D` and `8*e*D`. The variance and both oriented edge-count bounds are
included for applications. The neighborhoods are those of `G` itself. -/
theorem book_to_twin_eventually (C : ℕ) {e : ℝ} (he : 0 < e) (he' : e ≤ 1/100) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ e ∧
      ∀ᶠ b : ℕ in atTop, ∀ᶠ n : ℕ in atTop, let D := Real.sqrt ((b : ℝ) * n)
        ∀ G : SimpleGraph (Fin n), BookCount.BookFree G (2*b+C) →
          (1-δ) * n * D ≤ 2 * (G.edgeFinset.card : ℝ) →
          (1-e) * n * D ≤ 2 * (G.edgeFinset.card : ℝ) ∧
          2 * (G.edgeFinset.card : ℝ) ≤ (1+e) * n * D ∧
          (∑ i, ((G.degree i : ℝ) - D)^2) ≤ e^8 * n * D^2 ∧
          ∃ U : Finset (Fin n), (Uᶜ.card : ℝ) ≤ e * n ∧
            (∀ i ∈ U, |(G.degree i : ℝ) - D| ≤ e * D) ∧
            ∀ i ∈ U,
              (1-4*e) * (b : ℝ) ≤ ((univ.filter (fun j =>
                (Clustering.labelDist (fun v => G.neighborFinset v) i j : ℝ) ≤ 4*e*D)).card : ℝ) ∧
              ((univ.filter (fun j =>
                (Clustering.labelDist (fun v => G.neighborFinset v) i j : ℝ) ≤ 8*e*D)).card : ℝ) ≤
                (1+10*e) * (b : ℝ) := by
  let a := e^8 / 20000
  have ha : 0 < a := by dsimp [a]; positivity
  have he1 : e ≤ 1 := by linarith
  have he8 : e^8 ≤ e := by
    simpa only [pow_one] using pow_le_pow_of_le_one he.le he1 (show 1 ≤ 8 by decide)
  have hae : a ≤ e := by dsimp [a]; linarith
  have hδe : a^2 ≤ e := by nlinarith [mul_nonneg ha.le (sub_nonneg.mpr (hae.trans he1))]
  have hδ : 0 < a^2 := sq_pos_of_pos ha
  refine ⟨a^2, hδ, hδe, ?_⟩
  filter_upwards [BookCount.normalized_book_counts C hδ] with b hCountsB
  filter_upwards [hCountsB] with n hCountsN
  intro D G hf hnear
  let T := BookUpper.Params.cutoff (2*b+C)
  let S := BookCount.nbr G
  let P := BookCount.partners G T
  obtain ⟨hb, hn, hinc, hw, hhi, hws, _, hbad⟩ := hCountsN G hf
  have hb1 : 1 ≤ (b : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hb
  have hD : 0 < D := by dsimp [D]; positivity
  have hDD : D^2 = (b : ℝ) * (Fintype.card (Fin n) : ℝ) := by
    rw [Fintype.card_fin]; exact Real.sq_sqrt (by positivity)
  have hs : IsSymmRow S := by
    intro i x
    simpa only [S, BookCount.mem_nbr] using G.adj_comm i x
  have hmass : mass S = 2 * (G.edgeFinset.card : ℝ) := row_mass_eq_edges G
  have hhi' : mass S ≤ (1+a^2) * n * D := hhi
  have hws' : total S (wingW S P (b : ℝ)) ≤ (1+a^2) * n * D := by
    simpa only [S, P, T, total, wingW] using hws
  have hbad' : total S (badW S P) ≤ a^2 * (n : ℝ)^2 := by
    simpa only [total, badW, Nat.cast_sum] using hbad
  obtain ⟨hvar, U, hU, hrow⟩ := twin_estimate S P hs (BookCount.mem_partners_comm G T)
    b D e a hb1 hD hDD he he' ha le_rfl (BookCount.center_mem_partners G T)
    hinc (fun i x hx => (hw i x hx).2)
    (by simpa only [Fintype.card_fin, hmass] using hnear)
    (by simpa only [Fintype.card_fin] using hhi')
    (by simpa only [Fintype.card_fin] using hws')
    (by simpa only [Fintype.card_fin] using hbad')
  refine ⟨le_trans ?_ hnear, ?_, ?_, U, ?_, ?_, ?_⟩
  · gcongr
  · rw [← hmass]
    exact hhi'.trans (by gcongr)
  · simpa only [S, drow, card_nbr_eq_degree, Fintype.card_fin] using hvar
  · simpa only [compl_eq_univ_sdiff, Fintype.card_fin] using hU
  · intro i hi
    simpa only [S, drow, card_nbr_eq_degree] using (hrow i hi).1
  · intro i hi
    exact fin_ball_bounds_4_8 G i (hrow i hi).2

end Erdos713.BookStability
