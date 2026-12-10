import Submission.Mask713
import Submission.QRepeat713
import Submission.Twin713

/-!
# Quantitative bounds for the mask quotient of a packing

`compressed_of_packing` combines a packing and a saturation certificate for the
original graph. The quotient is the actual density mask `Q G P.C η` on the
packing centers. Its order, dart count and repeated-join mass are estimated in
terms of the *unrounded* reference order `n / s`, where `n = Fintype.card V`.
-/

namespace Erdos713.Compress

open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

local notation "nR" => (Fintype.card V : ℝ)

/-- Bounds for the partial partition `P.C` and its density mask at tolerance `η`.
The packing itself supplies disjointness, nonemptiness, and membership of each
center in its cluster. `degree_ge` applies also to non-good cluster members. -/
structure Compressed {good : Finset V} {rad lo hi : ℝ} (P : Packing G good rad lo hi)
    (s d η : ℝ) : Prop where
  size_bounds : ∀ i, (1 - η) * s ≤ ((P.C i).card : ℝ) ∧ ((P.C i).card : ℝ) ≤ (1 + η) * s
  diam_le : ∀ i ⦃x y⦄, x ∈ P.C i → y ∈ P.C i → ndist G x y ≤ η * d
  degree_ge : ∀ i ⦃x⦄, x ∈ P.C i → d / 2 ≤ (G.degree x : ℝ)
  order_bounds : (1 - η) * (nR / s) ≤ (P.centers.card : ℝ) ∧
    (P.centers.card : ℝ) ≤ (1 + η) * (nR / s)
  darts_ge : (1 - η) * (nR / s) * (d / s) ≤ (Fintype.card (Q G P.C η).Dart : ℝ)
  repeatedMass_le : qrepRepeatedMass (Q G P.C η) ≤ η * (nR / s) ^ 2

variable {G} in
/-- In particular the chosen representatives have degree at least `d / 2`. -/
theorem Compressed.center_degree_ge {good : Finset V} {rad lo hi s d η : ℝ}
    {P : Packing G good rad lo hi} (H : Compressed G P s d η) (i : ↑P.centers) :
    d / 2 ≤ (G.degree (i : V) : ℝ) := H.degree_ge i (P.center_mem i)

variable {G} in
/-- Optional actual-order form, with a common error `10*η` and no rounding of
`sqrt k`. The quotient graph and its mask threshold are unchanged. -/
theorem Compressed.bounds_at_order {good : Finset V} {rad lo hi s d η : ℝ}
    {P : Packing G good rad lo hi} (H : Compressed G P s d η)
    (hs : 0 < s) (hd : 0 ≤ d) (hη : 0 ≤ η) (hη1 : η ≤ 1 / 100) (hscale : d ^ 2 = s * nR) :
    (1 - 10 * η) * (P.centers.card : ℝ) * Real.sqrt P.centers.card ≤
        (Fintype.card (Q G P.C η).Dart : ℝ) ∧
      qrepRepeatedMass (Q G P.C η) ≤ 10 * η * (P.centers.card : ℝ) ^ 2 := by
  let k : ℝ := P.centers.card
  let m := nR / s
  let D := d / s
  have hm : 0 ≤ m := div_nonneg (Nat.cast_nonneg _) hs.le
  have hD : 0 ≤ D := div_nonneg hd hs.le
  have hk : k ≤ (1 + η) * m := H.order_bounds.2
  have hscale' : D ^ 2 = m := by dsimp [D, m]; rw [div_pow, hscale]; field_simp
  have hsqrt : Real.sqrt k ≤ (1 + η) * D := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    rw [mul_pow, hscale']
    exact hk.trans (mul_le_mul_of_nonneg_right (by linarith only [hη, sq_nonneg η]) hm)
  constructor
  · have hf : 0 ≤ 1 - 10 * η := by linarith only [hη1]
    have hcoef : (1 - 10 * η) * (1 + η) ^ 2 ≤ 1 - η := by
      linarith only [hη, sq_nonneg η, pow_nonneg hη 3]
    calc
      (1 - 10 * η) * k * Real.sqrt k ≤ ((1 - 10 * η) * ((1 + η) * m)) * ((1 + η) * D) := by gcongr
      _ = ((1 - 10 * η) * (1 + η) ^ 2) * m * D := by ring
      _ ≤ (1 - η) * m * D := by gcongr
      _ ≤ _ := H.darts_ge
  · have hm' : m ≤ 2 * k := by
      have h := mul_le_mul_of_nonneg_right (show 1 / 2 ≤ 1 - η by linarith only [hη1]) hm
      linarith only [h.trans H.order_bounds.1]
    calc
      _ ≤ η * m ^ 2 := H.repeatedMass_le
      _ ≤ η * (2 * k) ^ 2 := by gcongr
      _ ≤ 10 * η * k ^ 2 := by linarith only [mul_nonneg hη (sq_nonneg k)]

variable {s d u η : ℝ} {good : Finset V}
variable (P : Packing G good (5 * u * d) ((1 - 30 * u) * s) ((1 + 100 * u) * s))

/-- Before thresholding, errors of order `u` are much smaller than `η`. -/
private theorem linear_budget (hu : 0 ≤ u) (hη : 0 ≤ η) (hη1 : η ≤ 1 / 100)
    (huη : u ≤ η ^ 2 / 100000) : 1000 * u ≤ η := by
  have h := mul_le_mul_of_nonneg_left (show η ≤ 1 by linarith only [hη1]) hη
  linarith only [huη, h, hu]

private theorem packing_sizes (hs : 0 ≤ s) (hu : 0 ≤ u) (hb : 1000 * u ≤ η) (i : ↑P.centers) :
    (1 - η) * s ≤ ((P.C i).card : ℝ) ∧ ((P.C i).card : ℝ) ≤ (1 + η) * s :=
  ⟨(mul_le_mul_of_nonneg_right (by linarith only [hu, hb]) hs).trans (P.size_lo i),
    (P.size_hi i).trans (mul_le_mul_of_nonneg_right (by linarith only [hu, hb]) hs)⟩

private theorem packing_diam (hd : 0 ≤ d) (hr : 30 * u ≤ η) (i : ↑P.centers) {x y : V}
    (hx : x ∈ P.C i) (hy : y ∈ P.C i) : ndist G x y ≤ η * d :=
  (P.diam_le i hx hy).trans (by linarith only [mul_le_mul_of_nonneg_right hr hd])

private theorem packing_degree (hd : 0 ≤ d) (herr : 16 * u ≤ 1 / 2)
    (hdeg : ∀ x ∈ good, |(G.degree x : ℝ) - d| ≤ u * d)
    (i : ↑P.centers) {x : V} (hx : x ∈ P.C i) : d / 2 ≤ (G.degree x : ℝ) := by
  linarith only [(abs_le.mp (P.degree_close hdeg i hx)).1, mul_le_mul_of_nonneg_right herr hd]

private theorem packing_order_bounds (hs : 0 < s) (hu : 0 ≤ u) (hη : 0 ≤ η) (hη1 : η ≤ 1 / 100)
    (hb : 1000 * u ≤ η) (hbad : ((Finset.univ \ good).card : ℝ) ≤ 30 * u * nR) :
    (1 - η) * (nR / s) ≤ (P.centers.card : ℝ) ∧ (P.centers.card : ℝ) ≤ (1 + η) * (nR / s) := by
  have hsum : ((Finset.univ \ good).card : ℝ) + good.card = nR := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card (Finset.subset_univ good)
  have hgood : (1 - 30 * u) * nR ≤ good.card := by linarith only [hsum, hbad]
  obtain ⟨hlo, hhi⟩ := P.centers_card_bounds
  have h₁ : (1 - η) * (1 + 100 * u) ≤ 1 - 30 * u := by
    linarith only [hb, hu, mul_nonneg hη hu]
  have h₂ : 1 ≤ (1 + η) * (1 - 30 * u) := by
    linarith only [hb, hu, mul_le_mul_of_nonneg_right (show η ≤ 1 by linarith only [hη1]) hu]
  constructor
  · apply le_of_mul_le_mul_right (a := (1 + 100 * u) * s) _ (by positivity)
    calc
      _ = ((1 - η) * (1 + 100 * u)) * nR := by field_simp
      _ ≤ (1 - 30 * u) * nR := mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg _)
      _ ≤ _ := hgood.trans hlo
  · apply le_of_mul_le_mul_right (a := (1 - 30 * u) * s) _
      (mul_pos (by linarith only [hb, hu, hη1]) hs)
    calc
      _ ≤ nR := hhi
      _ ≤ ((1 + η) * (1 - 30 * u)) * nR := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (Fintype.card V) : 0 ≤ nR)
      _ = _ := by field_simp

/-- Discarding the uncovered vertices costs at most `120*u*n*d` ordered edges.
Coarsen the variance fraction to `30*u`, the same as the bad-vertex fraction,
so that the square root in the degree-volume bound is exactly `30*u`. -/
private theorem packing_covered_ge (B : SatBounds G s d (u ^ 10)) (hd : 0 ≤ d) (hu : 0 ≤ u)
    (hu10 : u ^ 10 ≤ u) (hscale : d ^ 2 = s * nR)
    (hmean : (1 - u ^ 10) * nR * d ≤ ∑ x, (G.degree x : ℝ))
    (hbad : ((Finset.univ \ good).card : ℝ) ≤ 30 * u * nR) :
    (1 - 121 * u) * nR * d ≤ ∑ i, ∑ j, (Eij G P.C i j : ℝ) := by
  have hn : 0 ≤ nR := Nat.cast_nonneg _
  have hu30 : 0 ≤ 30 * u := by positivity
  have hvar : (∑ x, ((G.degree x : ℝ) - d) ^ 2) ≤ 30 * u * nR * d ^ 2 :=
    (B.variance_degree_scale hscale).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [hu, hu10]) hn) (sq_nonneg d))
  have hdrop := P.dropped_volume_le hd hu30 hu30 hbad hvar
  rw [Real.sqrt_mul_self hu30] at hdrop
  have htotal : (1 - u) * nR * d ≤ ∑ x, (G.degree x : ℝ) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (sub_le_sub_left hu10 1) hn) hd).trans hmean
  calc
    _ ≤ (∑ x, (G.degree x : ℝ)) - 2 * ∑ x ∈ Finset.univ \ P.covered, (G.degree x : ℝ) := by
      linarith only [htotal, hdrop]
    _ ≤ _ := covered_edges_ge G P.C P.disjoint

/-- Use the original `30*u*d` diameter in `covered_edges_le`, *before* weakening
it to the output diameter. The variance charge then has fraction `30*u/η`.
The diagonal charge is at most `2*u*n*d`, since `s ≤ u*d`. -/
private theorem packing_darts (hs : 0 < s) (hd : 0 ≤ d) (hu : 0 ≤ u)
    (hη : 0 < η) (hη1 : η ≤ 1 / 100) (hb : 1000 * u ≤ η) (huη : u ≤ η ^ 2 / 100000)
    (hsd : s ≤ u * d) (hcovered : (1 - 121 * u) * nR * d ≤ ∑ i, ∑ j, (Eij G P.C i j : ℝ)) :
    (1 - η) * (nR / s) * (d / s) ≤ (Fintype.card (Q G P.C η).Dart : ℝ) := by
  have hn : 0 ≤ nR := Nat.cast_nonneg _
  have hmask := covered_edges_le G P.C P.disjoint P.nonempty
    (by positivity : 0 ≤ 6 * (5 * u * d)) (fun i _ _ hx hy => P.diam_le i hx hy)
    (by positivity : 0 ≤ (1 + 100 * u) * s) P.size_hi hη
  have hu100 : 100 * u ≤ 1 := by linarith only [hb, hη1, hu]
  have hint : (1 + 100 * u) * s ≤ 2 * (u * d) := calc
    _ ≤ 2 * s := mul_le_mul_of_nonneg_right (by linarith only [hu100]) hs.le
    _ ≤ _ := mul_le_mul_of_nonneg_left hsd (by norm_num)
  have hthresh : 30 * u / η ≤ η / 2 := (div_le_iff₀ hη).mpr (by linarith only [huη, sq_nonneg η])
  have hloss : nR * (6 * (5 * u * d)) / η ≤ η / 2 * nR * d := calc
    _ = (30 * u / η) * nR * d := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hthresh hn) hd
  have hnet : (1 - 123 * u - η / 2) * nR * d ≤
      (Fintype.card (Q G P.C η).Dart : ℝ) * ((1 + 100 * u) * s) ^ 2 := by
    linarith only [hcovered.trans hmask, mul_le_mul_of_nonneg_left hint hn, hloss]
  -- Each retained dart was charged up to `hi²`; absorb that size inflation too.
  have hsquare : (1 + 100 * u) ^ 2 ≤ 1 + 300 * u := by
    linarith only [mul_nonneg (show 0 ≤ 100 * u by positivity) (sub_nonneg.mpr hu100)]
  have hfactor : (1 - η) * (1 + 100 * u) ^ 2 ≤ 1 - 123 * u - η / 2 := by
    linarith only [mul_le_mul_of_nonneg_left hsquare (show 0 ≤ 1 - η by linarith only [hη1]),
      mul_nonneg hη.le hu, hb, hu]
  apply le_of_mul_le_mul_right (a := ((1 + 100 * u) * s) ^ 2) _ (by positivity)
  calc
    _ = ((1 - η) * (1 + 100 * u) ^ 2) * nR * d := by field_simp
    _ ≤ (1 - 123 * u - η / 2) * nR * d :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfactor hn) hd
    _ ≤ _ := hnet

/-- The closed path tail used for repeated joins is the saturation API's
selection by the same closed cutoff (not its strict `satTailMass`). -/
theorem qrepTailMass_eq_satSelectedMass (t : ℝ) : qrepTailMass G t =
    satSelectedMass G (fun x y => t ≤ (satCodeg G x y : ℝ)) := rfl

private theorem packing_repeated (B : SatBounds G s d (u ^ 10)) (hs : 0 < s) (hu : 0 ≤ u)
    (hu10 : u ^ 10 ≤ u) (hη1 : η ≤ 1 / 100) (hb : 1000 * u ≤ η) :
    qrepRepeatedMass (Q G P.C η) ≤ η * (nR / s) ^ 2 := by
  have hlo (i : ↑P.centers) : 19 / 20 * s ≤ ((P.C i).card : ℝ) :=
    (mul_le_mul_of_nonneg_right (by linarith only [hη1] : 19 / 20 ≤ 1 - η) hs.le).trans
      (packing_sizes G P hs.le hu hb i).1
  have hrep := qrep_repeatedMass_le G (Q G P.C η) P.C P.disjoint hs hlo hη1
    (fun _ _ hij => Q_adj_missing_le G P.C hij)
  have htail := B.tail_three_halves hs (show u ^ 10 ≤ 1 / 10 by linarith only [hu10, hb, hη1])
  rw [← qrepTailMass_eq_satSelectedMass] at htail
  have hcoef : 20 / 3 * u ^ 10 ≤ η := by linarith only [hu10, hb, hu]
  apply le_of_mul_le_mul_left (a := s ^ 3) _ (by positivity)
  calc
    _ ≤ 20 / 3 * qrepTailMass G (3 / 2 * s) := hrep
    _ ≤ 20 / 3 * (u ^ 10 * s * nR ^ 2) := mul_le_mul_of_nonneg_left htail (by norm_num)
    _ = (20 / 3 * u ^ 10) * (s * nR ^ 2) := by ring
    _ ≤ η * (s * nR ^ 2) := mul_le_mul_of_nonneg_right hcoef (by positivity)
    _ = _ := by field_simp

/-- Finite compression at the unrounded scales `n / s` and `d / s`.
The absorption assumption `1 ≤ u^10 * d` used upstream to produce `B` and the
packing is not needed again. The adjacency and missing-incidence guarantees for
the output graph are `Q_adj` and `Q_adj_missing_le G P.C` from `Mask713`. -/
theorem compressed_of_packing (B : SatBounds G s d (u ^ 10))
    (hs : 0 < s) (hd : 0 < d) (hu : 0 < u) (hη : 0 < η) (hη1 : η ≤ 1 / 100)
    (huη : u ≤ η ^ 2 / 100000) (hscale : d ^ 2 = s * nR) (hsd : s ≤ u * d)
    (hmean : (1 - u ^ 10) * nR * d ≤ ∑ x, (G.degree x : ℝ))
    (hbad : ((Finset.univ \ good).card : ℝ) ≤ 30 * u * nR)
    (hdeg : ∀ x ∈ good, |(G.degree x : ℝ) - d| ≤ u * d) : Compressed G P s d η := by
  have hb := linear_budget hu.le hη.le hη1 huη
  have hu10 : u ^ 10 ≤ u := pow_le_of_le_one hu.le (by linarith only [hb, hη1]) (by decide)
  exact {
    size_bounds := packing_sizes G P hs.le hu.le hb
    diam_le := packing_diam G P hd.le (by linarith only [hb, hu])
    degree_ge := packing_degree G P hd.le (by linarith only [hb, hη1]) hdeg
    order_bounds := packing_order_bounds G P hs hu.le hη.le hη1 hb hbad
    darts_ge := packing_darts G P hs hd.le hu.le hη hη1 hb huη hsd
      (packing_covered_ge G P B hd.le hu.le hu10 hscale hmean hbad)
    repeatedMass_le := packing_repeated G P B hs hu.le hu10 hη1 hb }

end Erdos713.Compress
