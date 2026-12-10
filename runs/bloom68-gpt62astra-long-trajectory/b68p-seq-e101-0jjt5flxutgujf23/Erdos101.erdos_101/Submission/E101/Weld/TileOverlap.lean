import Submission.E101.Weld.TileDyadic
import Mathlib.Data.Nat.Log

/-!
# Opposite-seed obstruction in a finite crop

The two seeds are tested with the **same** coloring. At the first dyadic radius
at least `2*R`, the squares have a common rectangle of at least `(n+1)²` tiles.
Two different nearly-full labels cannot both pay for this overlap.
-/

namespace E101.Weld

open Finset

/-- If the centers have sup-distance at most `n`, each coordinate intersection
contains a segment of `n+1` consecutive integers. -/
theorem overlap_card_lower {z w : Tile} {n : ℕ} (hw : w ∈ square z n) :
    (n+1)^2 ≤ (square z n ∩ square w n).card := by
  let x := min z.1 w.1
  let y := min z.2 w.2
  let box := Icc x (x + n) ×ˢ Icc y (y + n)
  have hbox : box ⊆ square z n ∩ square w n := by
    intro u hu
    rw [mem_square] at hw
    simp only [box, mem_product, mem_Icc, x, y] at hu
    simp only [mem_inter, mem_square]
    omega
  have side (a : ℤ) : (Icc a (a + n)).card = n+1 := by rw [Int.card_Icc]; omega
  calc
    (n+1)^2 = box.card := by simp only [box, card_product, side, pow_two]
    _ ≤ _ := card_le_card hbox

theorem quarter_le_overlap {z w : Tile} {n : ℕ} (hw : w ∈ square z n) :
    (square z n).card ≤ 4 * (square z n ∩ square w n).card := by
  calc
    _ = (2*n+1)^2 := card_square ..
    _ ≤ 4 * (n+1)^2 := by ring_nf; omega
    _ ≤ _ := Nat.mul_le_mul_left _ (overlap_card_lower hw)

/-- With distinct labels, every point of the overlap misses at least one of
the labels. This is a count of the actual filtered sets, not independence. -/
theorem overlap_charge (c : Coloring) (z w : Tile) (n : ℕ) {a b : Option Bool} (hab : a ≠ b) :
    (square z n ∩ square w n).card + count c z n a + count c w n b ≤
      (square z n).card + (square w n).card := by
  have hsub : square z n ∩ square w n ⊆
      (square z n).filter (fun u => ¬ c u = a) ∪ (square w n).filter (fun u => ¬ c u = b) := by
    intro u hu
    obtain ⟨hz, hw⟩ := mem_inter.mp hu
    by_cases ha : c u = a
    · exact mem_union_right _ (mem_filter.mpr ⟨hw, fun hb => hab (ha.symm.trans hb)⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hz, ha⟩)
  have hi := (card_le_card hsub).trans (card_union_le ..)
  have hz := card_filter_add_card_filter_not (s := square z n) (fun u => c u = a)
  have hw := card_filter_add_card_filter_not (s := square w n) (fun u => c u = b)
  unfold count
  omega

/-- For centers at distance at most `n`, two labels each missing at most an
`e`-fraction of their own square agree as soon as `2*e < 1/4`. -/
theorem labels_eq_of_dense_squares {c : Coloring} {z w : Tile} {n : ℕ} {a b : Option Bool}
    (hnear : w ∈ square z n) {e : ℝ} (he : 2*e < 1/4)
    (hz : 1 - e ≤ fraction c z n a) (hw : 1 - e ≤ fraction c w n b) : a = b := by
  by_contra hne
  have same : (square w n).card = (square z n).card := by simp only [card_square]
  have hzpos : (0 : ℝ) < (square z n).card := by exact_mod_cast card_square_pos z n
  have hwpos : (0 : ℝ) < (square w n).card := by rwa [same]
  have hquarter : ((square z n).card : ℝ) ≤ 4 * (square z n ∩ square w n).card := by
    exact_mod_cast quarter_le_overlap hnear
  have hcharge : ((square z n ∩ square w n).card : ℝ) + count c z n a + count c w n b ≤
      ((square z n).card : ℝ) + (square w n).card := by exact_mod_cast overlap_charge c z w n hne
  have hzc := mul_le_mul_of_nonneg_right hz hzpos.le
  have hwc := mul_le_mul_of_nonneg_right hw hwpos.le
  rw [fraction_mul_card] at hzc hwc
  rw [same] at hcharge hwc
  nlinarith only [hquarter, hcharge, hzc, hwc, mul_lt_mul_of_pos_right he hzpos]

/-- General separation-scale form. The hypotheses on `γ,η` are just the
numerical costs of the singleton step, doubling, and the common rectangle. -/
theorem signs_eq_of_dyadic_tests {c : Coloring} {z w : Tile} {k : ℕ} {b b' : Bool} {η γ : ℝ}
    (hnear : w ∈ square z (2^k)) (hz : c z = some b) (hw : c w = some b')
    (hγ : 0 ≤ γ) (hstart : 9*γ ≤ 1) (hstep : 4*γ ≤ 1 - η - γ) (hgap : 2*(η+γ) < 1/4)
    (tz : ∀ j ≤ k, ScaleTest c z (2^j) η γ) (tw : ∀ j ≤ k, ScaleTest c w (2^j) η γ) :
    b = b' := by
  apply Option.some.inj
  apply labels_eq_of_dense_squares hnear hgap
  · linarith only [dyadic_amplification hz hγ hstart hstep tz]
  · linarith only [dyadic_amplification hw hγ hstart hstep tw]

/-- The first dyadic radius at least `2*R` is within the tested range. -/
theorem dyadic_cover {R : ℕ} (hR : 0 < R) :
    2*R ≤ 2 ^ Nat.clog 2 (2*R) ∧ 2 ^ Nat.clog 2 (2*R) ≤ 4*R := by
  have hx : 1 < 2*R := by omega
  have hk := Nat.clog_pos (by decide : 1 < 2) hx
  have hp := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hx
  refine ⟨Nat.le_pow_clog (by decide) _, ?_⟩
  calc
    _ = 2 ^ (Nat.clog 2 (2*R)).pred * 2 := by
      rw [← pow_succ]
      exact congrArg (2 ^ ·) (Nat.succ_pred_eq_of_pos hk).symm
    _ ≤ 4*R := by omega

theorem mem_square_of_common_crop {o z w : Tile} {R n : ℕ} (hz : z ∈ square o R)
    (hw : w ∈ square o R) (hn : 2*R ≤ n) : w ∈ square z n := by
  rw [mem_square] at hz hw ⊢
  omega

/-- Only the singleton and dyadic subfamily of the tests `0 ≤ n ≤ 4R` are needed. -/
def TestRadius (R n : ℕ) : Prop :=
  n ≤ 4*R ∧ (n = 0 ∨ ∃ j : ℕ, n = 2^j)

/-- Finite-crop obstruction with the note's `γ = 1/32`. Test (3) at each
seed, at each tested radius. The seeds are good and have the same sign.
The center `o` of the crop is arbitrary (use `(0,0)` for `I_R`). -/
theorem seeds_agree_of_tests {c : Coloring} {o z w : Tile} {R : ℕ} {η : ℝ} (hR : 0 < R)
    (hz : z ∈ square o R) (hw : w ∈ square o R) (hη : η ≤ 1/32)
    (tz : ∀ n, TestRadius R n → ScaleTest c z n η (1/32))
    (tw : ∀ n, TestRadius R n → ScaleTest c w n η (1/32)) :
    ∃ b : Bool, c z = some b ∧ c w = some b := by
  have t0 : TestRadius R 0 := ⟨Nat.zero_le _, Or.inl rfl⟩
  obtain ⟨b, hb⟩ := (tz 0 t0).good_seed (by linarith)
  obtain ⟨b', hb'⟩ := (tw 0 t0).good_seed (by linarith)
  obtain ⟨hlo, hhi⟩ := dyadic_cover hR
  have tested (j : ℕ) (hj : j ≤ Nat.clog 2 (2*R)) : TestRadius R (2^j) :=
    ⟨(Nat.pow_le_pow_right (by decide) hj).trans hhi, Or.inr ⟨j, rfl⟩⟩
  have eq := signs_eq_of_dyadic_tests (mem_square_of_common_crop hz hw hlo) hb hb'
    (η := η) (γ := 1/32) (by norm_num) (by norm_num) (by linarith) (by linarith)
    (fun j hj => tz _ (tested j hj)) (fun j hj => tw _ (tested j hj))
  exact ⟨b, hb, eq ▸ hb'⟩

/-- Direct entry point in terms of (3) at all radii through `4*R`. Here `d a`
is literally the count of label `a` divided by `(2n+1)²`; no majority,
initial seed sign, dyadic family, or geometric lemma is a hypothesis. -/
theorem seeds_agree_of_density_counts {c : Coloring} {o z w : Tile} {R : ℕ} {η δ : ℝ}
    (hR : 0 < R) (hz : z ∈ square o R) (hw : w ∈ square o R) (hη : η ≤ 1/32)
    (hδ : δ < (1-η)/64)
    (tests : ∀ v ∈ ({z, w} : Finset Tile), ∀ n ≤ 4*R,
      let d := fun a : Option Bool =>
        (((square v n).filter (fun u => c u = a)).card : ℝ) / (2*(n : ℝ)+1)^2
      d none ≤ η ∧ d (some true) * d (some false) ≤ δ) :
    ∃ b : Bool, c z = some b ∧ c w = some b := by
  have test {v} (hv : v ∈ ({z, w} : Finset Tile)) (n) (hn : TestRadius R n) :
      ScaleTest c v n η (1/32) := by
    have ⟨bad, prod⟩ : fraction c v n none ≤ η ∧
        fraction c v n (some true) * fraction c v n (some false) ≤ δ := by
      simpa [fraction, count, card_square] using tests v hv n hn.1
    exact ⟨bad, by linarith⟩
  exact seeds_agree_of_tests hR hz hw hη (test (by simp)) (test (by simp))

end E101.Weld
