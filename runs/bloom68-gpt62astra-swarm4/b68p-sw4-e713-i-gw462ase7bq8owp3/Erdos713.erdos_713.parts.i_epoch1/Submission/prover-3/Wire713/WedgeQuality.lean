import Submission.Wire713.WedgeBasics

/-!
# Quantitative control of degrees and wedge quality

We count ordered two-walks with multiplicity, including walks with equal endpoints.
`codeg_tail_le_failedWedges` charges the *whole mass* above a partner cap to failed
wedges. `wedge_quality` bounds the degree variance and the number of missed wedges.
-/

open Finset SimpleGraph
open scoped Classical

namespace Wire713
noncomputable section

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Count walks whose ordered endpoints satisfy `P`, first by their endpoints, then
by their middle vertex. In particular, there is no off-diagonal restriction. -/
theorem sum_codeg_filter_eq_wedges (P : V → V → Prop) :
    (∑ x, ∑ z ∈ univ.filter (P x), codeg G x z) =
      ∑ y, ∑ x ∈ G.neighborFinset y, ((G.neighborFinset y).filter (P x)).card := by
  have row (x : V) : (∑ z ∈ univ.filter (P x), codeg G x z) =
      ∑ y ∈ G.neighborFinset x, ((G.neighborFinset y).filter (P x)).card := by
    simp_rw [codeg, card_eq_sum_ones]
    exact sum_comm' (by simp [adj_comm, and_comm, and_left_comm])
  calc
    _ = ∑ x, ∑ y ∈ G.neighborFinset x, ((G.neighborFinset y).filter (P x)).card := by
      simp_rw [row]
    _ = _ := sum_comm' (by simp [adj_comm])

/-- The total codegree is the degree second moment, with no factors of two. -/
theorem sum_codeg_eq_sum_degree_sq : (∑ x, ∑ z, codeg G x z) = ∑ y, G.degree y ^ 2 := by
  simpa [pow_two] using sum_codeg_filter_eq_wedges G (fun _ _ ↦ True)

/-- If codegree exceeds the partner cap, every middle vertex gives a failed wedge. -/
theorem codeg_tail_le_failedWedges (M : ℕ) (t : ℝ)
    (hpartners : ∀ y x, G.Adj y x → ((partners G M y x).card : ℝ) ≤ t) :
    (∑ x, ∑ z ∈ univ.filter (fun z ↦ t < (codeg G x z : ℝ)), codeg G x z) ≤
      failedWedges G M := by
  rw [sum_codeg_filter_eq_wedges G (fun x z ↦ t < (codeg G x z : ℝ))]
  refine sum_le_sum fun y _ ↦ sum_le_sum fun x hx ↦ card_le_card ?_
  intro z hz
  obtain ⟨hzy, htail⟩ := mem_filter.mp hz
  refine mem_filter.mpr ⟨hzy, fun hsub ↦ ?_⟩
  have hc : codeg G x z ≤ (partners G M y x).card := card_le_card hsub
  have hc' : (codeg G x z : ℝ) ≤ ((partners G M y x).card : ℝ) := by exact_mod_cast hc
  exact not_lt_of_ge (hc'.trans (hpartners y x ((G.mem_neighborFinset y x).mp hx))) htail

/-- A missed wedge either fails the inclusion test or has a low endpoint codegree.
The low-codegree term counts wedges, not just pairs. -/
theorem missedWedges_le_failed_add_low (M : ℕ) (A : ℝ) :
    missedWedges G M A ≤ failedWedges G M +
      ∑ x, ∑ z ∈ univ.filter (fun z ↦ (codeg G x z : ℝ) < A), codeg G x z := by
  rw [sum_codeg_filter_eq_wedges G (fun x z ↦ (codeg G x z : ℝ) < A)]
  unfold missedWedges failedWedges
  rw [← sum_add_distrib]
  refine sum_le_sum fun y _ ↦ ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ ↦ (card_le_card ?_).trans (card_union_le _ _)
  intro z hz
  obtain ⟨hzy, hnot⟩ := mem_filter.mp hz
  by_cases h : G.neighborFinset x ∩ G.neighborFinset z ⊆ partners G M y x
  · exact mem_union_right _ (mem_filter.mpr ⟨hzy, lt_of_not_ge (fun hA ↦ hnot ⟨hA, h⟩)⟩)
  · exact mem_union_left _ (mem_filter.mpr ⟨hzy, h⟩)

/-- Joint upper bound on the total codegree and its deficit below the cap. Above the
cap we use the whole-tail estimate; at or below the cap the two summands total `t`. -/
theorem sum_codeg_add_deficit_le (M : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (hpartners : ∀ y x, G.Adj y x → ((partners G M y x).card : ℝ) ≤ t) :
    (∑ x, ∑ z, (codeg G x z : ℝ)) + (∑ x, ∑ z, max 0 (t - (codeg G x z : ℝ))) ≤
      t * (Fintype.card V : ℝ) ^ 2 + (failedWedges G M : ℝ) := by
  have point (x z : V) : (codeg G x z : ℝ) + max 0 (t - (codeg G x z : ℝ)) ≤
      t + (if t < (codeg G x z : ℝ) then (codeg G x z : ℝ) else 0) := by
    split_ifs with h
    · rw [max_eq_left (sub_nonpos.mpr h.le)]
      linarith only [ht]
    · rw [max_eq_right (sub_nonneg.mpr (le_of_not_gt h))]
      linarith only
  have hsum := sum_le_sum (s := univ) fun x _ ↦ sum_le_sum (s := univ) fun z _ ↦ point x z
  have htail : (∑ x, ∑ z ∈ univ.filter (fun z ↦ t < (codeg G x z : ℝ)), (codeg G x z : ℝ)) ≤
      (failedWedges G M : ℝ) := by exact_mod_cast codeg_tail_le_failedWedges G M t hpartners
  simp only [sum_add_distrib] at hsum
  have hconst : (∑ _x : V, ∑ _z : V, t) = t * (Fintype.card V : ℝ) ^ 2 := by
    simp only [sum_const, card_univ, nsmul_eq_mul]
    ring
  rw [hconst] at hsum
  simp only [sum_filter] at htail
  exact hsum.trans (add_le_add_right htail _)

/-- A pair below `(1 - a) * s` contributes at least `a` times its codegree to
the deficit under any cap `t ≥ s`. Summation gives a *weighted* low-tail bound. -/
theorem low_codeg_mass_mul_le_deficit {a s t : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) (ht : s ≤ t) :
    a * (∑ x, ∑ z ∈ univ.filter (fun z ↦ (codeg G x z : ℝ) < (1 - a) * s),
      (codeg G x z : ℝ)) ≤ ∑ x, ∑ z, max 0 (t - (codeg G x z : ℝ)) := by
  simp only [sum_filter, mul_sum, mul_ite, mul_zero]
  refine sum_le_sum fun x _ ↦ sum_le_sum fun z _ ↦ ?_
  split_ifs with h
  · have hl : (codeg G x z : ℝ) ≤ s := h.le.trans (by nlinarith only [mul_nonneg ha hs])
    calc
      _ ≤ a * s := mul_le_mul_of_nonneg_left hl ha
      _ ≤ t - (codeg G x z : ℝ) := by nlinarith only [ht, h.le]
      _ ≤ _ := le_max_right ..
  · exact le_max_left ..

/-- Lower degree second moment from the edge-density lower bound, by Cauchy–Schwarz. -/
theorem sum_degree_sq_ge_of_sum_degree_ge {d e : ℝ} (hn : 0 < (Fintype.card V : ℝ))
    (hd : 0 ≤ d) (he : e ≤ 1)
    (hdeg : (1 - e) * (Fintype.card V : ℝ) * d ≤ ∑ v, (G.degree v : ℝ)) :
    (1 - 2 * e) * (Fintype.card V : ℝ) * d ^ 2 ≤ ∑ v, (G.degree v : ℝ) ^ 2 := by
  let n : ℝ := Fintype.card V
  apply le_of_mul_le_mul_left (a := n) _ hn
  calc
    n * ((1 - 2 * e) * n * d ^ 2) ≤ ((1 - e) * n * d) ^ 2 := by
      nlinarith only [sq_nonneg (e * n * d)]
    _ ≤ (∑ v, (G.degree v : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (mul_nonneg (sub_nonneg.mpr he) hn.le) hd) hdeg 2
    _ ≤ _ := by simpa only [n, card_univ] using
                  (sq_sum_le_card_mul_sum_sq (s := univ) (f := fun v ↦ (G.degree v : ℝ)))

/-- Under a relative error `e`, the total codegree is nearly `s * n²`, the degree
second moment is at most `(1 + 2 * e) * n * d²`, and the summed deficit below the
partner cap is at most `4 * e * s * n²`. -/
theorem wedge_moment_bounds (M : ℕ) {d s e : ℝ}
    (hn : 0 < (Fintype.card V : ℝ)) (hd : 0 ≤ d) (hs : 0 ≤ s)
    (hscale : d ^ 2 = s * (Fintype.card V : ℝ)) (he : 0 ≤ e) (he1 : e ≤ 1)
    (hdeg : (1 - e) * (Fintype.card V : ℝ) * d ≤ ∑ v, (G.degree v : ℝ))
    (hpartners : ∀ y x, G.Adj y x → ((partners G M y x).card : ℝ) ≤ (1 + e) * s)
    (hfail : (failedWedges G M : ℝ) ≤ e * (Fintype.card V : ℝ) * d ^ 2) :
    (1 - 2 * e) * s * (Fintype.card V : ℝ) ^ 2 ≤ (∑ x, ∑ z, (codeg G x z : ℝ)) ∧
    (∑ v, (G.degree v : ℝ) ^ 2) ≤ (1 + 2 * e) * (Fintype.card V : ℝ) * d ^ 2 ∧
    (∑ x, ∑ z, max 0 ((1 + e) * s - (codeg G x z : ℝ))) ≤
      4 * e * s * (Fintype.card V : ℝ) ^ 2 := by
  let n : ℝ := Fintype.card V
  let Q := ∑ v, (G.degree v : ℝ) ^ 2
  let F := ∑ x, ∑ z, max 0 ((1 + e) * s - (codeg G x z : ℝ))
  change d ^ 2 = s * n at hscale
  have hmass : s * n ^ 2 = n * d ^ 2 := by rw [hscale]; ring
  have hcodeg : (∑ x, ∑ z, (codeg G x z : ℝ)) = Q := by
    dsimp only [Q]
    exact_mod_cast sum_codeg_eq_sum_degree_sq G
  have hcap : (∑ x, ∑ z, (codeg G x z : ℝ)) + F ≤ (1 + e) * s * n ^ 2 + (failedWedges G M : ℝ) :=
    sum_codeg_add_deficit_le G M (by positivity) hpartners
  rw [hcodeg] at hcap
  have hb : Q + F ≤ (1 + 2 * e) * (n * d ^ 2) := calc
    _ ≤ (1 + e) * s * n ^ 2 + e * n * d ^ 2 := hcap.trans (add_le_add_right hfail _)
    _ = _ := by rw [mul_assoc (1 + e) s _, hmass]; ring
  have hQlo : (1 - 2 * e) * n * d ^ 2 ≤ Q :=
    sum_degree_sq_ge_of_sum_degree_ge G hn hd he1 hdeg
  have hF0 : 0 ≤ F := sum_nonneg fun x _ ↦ sum_nonneg fun z _ ↦ le_max_left ..
  refine ⟨?_, ?_, ?_⟩
  · rw [hcodeg, mul_assoc, hmass, ← mul_assoc]
    exact hQlo
  · rw [mul_assoc]
    exact (le_add_of_nonneg_right hF0).trans hb
  · change F ≤ 4 * e * s * n ^ 2
    rw [mul_assoc (4 * e) s _, hmass]
    nlinarith only [hQlo, hb]

private lemma sum_degree_variance_eq (d : ℝ) :
    (∑ v, ((G.degree v : ℝ) - d) ^ 2) = (∑ v, (G.degree v : ℝ) ^ 2) -
      (∑ v, (G.degree v : ℝ)) * (2 * d) + (Fintype.card V : ℝ) * d ^ 2 := by
  calc
    _ = ∑ v, ((G.degree v : ℝ) ^ 2 - (G.degree v : ℝ) * (2 * d) + d ^ 2) := by
      apply sum_congr rfl
      intro v _
      ring
    _ = _ := by simp only [sum_add_distrib, sum_sub_distrib, ← sum_mul, sum_const, card_univ,
                  nsmul_eq_mul]

/-- Degree stability and wedge quality for the cleaned graph. The variance and wedge
count are both normalized by `n * d²`, with relative errors `6 * δ¹⁰` and `10 * δ⁸`. -/
theorem wedge_quality (M : ℕ) {d s δ : ℝ}
    (hn : 0 < (Fintype.card V : ℝ)) (hd : 0 < d) (hs : 0 < s)
    (hscale : d ^ 2 = s * (Fintype.card V : ℝ))
    (hδ : 0 < δ) (hδmax : δ ≤ 1 / 100)
    (hedge : (1 - δ ^ 10) * (Fintype.card V : ℝ) * d ≤ 2 * (G.edgeFinset.card : ℝ))
    (hpartners : ∀ y x, G.Adj y x → ((partners G M y x).card : ℝ) ≤ (1 + δ ^ 10) * s)
    (hfail : (failedWedges G M : ℝ) ≤ δ ^ 10 * (Fintype.card V : ℝ) * d ^ 2) :
    (∑ v, ((G.degree v : ℝ) - d) ^ 2) ≤ 6 * δ ^ 10 * (Fintype.card V : ℝ) * d ^ 2 ∧
    (missedWedges G M ((1 - δ ^ 2) * s) : ℝ) ≤ 10 * δ ^ 8 * (Fintype.card V : ℝ) * d ^ 2 := by
  let n : ℝ := Fintype.card V
  let e := δ ^ 10
  have hδ1 : δ ≤ 1 := by linarith only [hδmax]
  have he : 0 ≤ e := pow_nonneg hδ.le _
  have he1 : e ≤ 1 := pow_le_one₀ hδ.le hδ1
  have hsum : (∑ v, (G.degree v : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hdeg : (1 - e) * n * d ≤ ∑ v, (G.degree v : ℝ) := hedge.trans_eq hsum.symm
  obtain ⟨_, hQ, hF⟩ := wedge_moment_bounds G M hn hd.le hs.le hscale he he1 hdeg hpartners hfail
  constructor
  · rw [sum_degree_variance_eq]
    have hlin := mul_le_mul_of_nonneg_right hdeg (by positivity : 0 ≤ 2 * d)
    calc
      _ ≤ (1 + 2 * e) * n * d ^ 2 - (1 - e) * n * d * (2 * d) + n * d ^ 2 :=
        add_le_add_left (sub_le_sub hQ hlin) _
      _ = 4 * e * n * d ^ 2 := by ring
      _ ≤ 6 * e * n * d ^ 2 := by
        have hpos : 0 ≤ e * n * d ^ 2 := mul_nonneg (mul_nonneg he hn.le) (sq_nonneg d)
        linarith only [hpos]
  · let A := (1 - δ ^ 2) * s
    let L := ∑ x, ∑ z ∈ univ.filter (fun z ↦ (codeg G x z : ℝ) < A), (codeg G x z : ℝ)
    have hst : s ≤ (1 + e) * s := by nlinarith only [mul_nonneg he hs.le]
    have hlow : δ ^ 2 * L ≤ 4 * e * s * n ^ 2 :=
      (low_codeg_mass_mul_le_deficit G (sq_nonneg δ) hs.le hst).trans hF
    have hL : L ≤ 4 * δ ^ 8 * n * d ^ 2 := by
      apply le_of_mul_le_mul_left (a := δ ^ 2) _ (sq_pos_of_pos hδ)
      calc
        _ ≤ 4 * e * s * n ^ 2 := hlow
        _ = _ := by rw [hscale]; dsimp only [e, n]; ring
    have hmiss : (missedWedges G M A : ℝ) ≤ (failedWedges G M : ℝ) + L := by
      dsimp only [L]
      exact_mod_cast missedWedges_le_failed_add_low G M A
    have he8 : e ≤ δ ^ 8 := pow_le_pow_of_le_one hδ.le hδ1 (by decide : 8 ≤ 10)
    calc
      (missedWedges G M A : ℝ) ≤ _ := hmiss
      _ ≤ e * n * d ^ 2 + 4 * δ ^ 8 * n * d ^ 2 := add_le_add hfail hL
      _ ≤ 10 * δ ^ 8 * n * d ^ 2 := by
        have hstep : e * n * d ^ 2 ≤ δ ^ 8 * n * d ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he8 hn.le) (sq_nonneg d)
        have hpos : 0 ≤ δ ^ 8 * n * d ^ 2 :=
          mul_nonneg (mul_nonneg (pow_nonneg hδ.le _) hn.le) (sq_nonneg d)
        linarith only [hstep, hpos]

end
end Wire713
