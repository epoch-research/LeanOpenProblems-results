import Submission.Twin713

/-!
# Simultaneously good twin rows

Reversing the symmetric twin relation charges `twinBad` to the degree volume of
outliers, rather than to a maximum degree. The other row exceptions are charged
to the degree variance, the low-codegree path mass, and the leakage budget.
-/

namespace Erdos713.Compress

open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (T : V → Finset V)

local notation "nR" => (Fintype.card V : ℝ)

/-- Reverse the ordered twin pairs to move the degree-outlier test to the outer sum.
The diagonal is included on both sides. -/
theorem sum_twinBad_eq_sum_twinMass (hsym : ∀ x y, y ∈ T x ↔ x ∈ T y) (d h : ℝ) :
    (∑ x, twinBad G T d h x) = ∑ y ∈ satDegreeOutliers G d h, twinMass G T y := by
  calc
    _ = ∑ y ∈ satDegreeOutliers G d h, ∑ x ∈ T y, (satCodeg G x y : ℝ) := by
      unfold twinBad
      apply Finset.sum_comm'
      intro x y
      simp only [Finset.mem_univ, true_and, Finset.mem_inter, hsym x y]
    _ = _ := Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by
      rw [satCodeg_comm G x y]

/-- Total contribution from degree outliers, using the cap only on the outlying rows. -/
theorem sum_twinBad_le {s d u : ℝ} (H : TwinInputs G T s d u) (h : ℝ) :
    (∑ x, twinBad G T d h x) ≤ s * (∑ y ∈ satDegreeOutliers G d h, (G.degree y : ℝ)) +
      ((satDegreeOutliers G d h).card : ℝ) * (u ^ 2 * s * d) := by
  rw [sum_twinBad_eq_sum_twinMass G T H.sym]
  calc
    _ ≤ ∑ y ∈ satDegreeOutliers G d h, (s * (G.degree y : ℝ) + u ^ 2 * s * d) :=
      Finset.sum_le_sum fun y _ => H.cap y
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp

omit [DecidableEq V] in
private theorem card_large_le {w : V → ℝ} {t b : ℝ} (ht : 0 < t) (hw : ∀ x, 0 ≤ w x)
    (hsum : (∑ x, w x) ≤ b * t) :
    ((Finset.univ.filter fun x => t ≤ w x).card : ℝ) ≤ b := by
  apply le_of_mul_le_mul_right (a := t) _ ht
  exact (sat_markov_on w _ hw fun _ hx => (Finset.mem_filter.mp hx).2).trans hsum

/-- At most `2*u*n` rows have twin mass from degree outliers reaching `u*s*d`. -/
theorem twinBad_outliers_le {s d u : ℝ} (B : SatBounds G s d (u ^ 10))
    (H : TwinInputs G T s d u) (hscale : d ^ 2 = s * nR)
    (hs : 0 < s) (hd : 0 < d) (hu : 0 < u) (hu1 : u ≤ 1 / 1000) :
    ((Finset.univ.filter fun x => u * s * d ≤ twinBad G T d (u * d) x).card : ℝ) ≤
      2 * u * nR := by
  let out := satDegreeOutliers G d (u * d)
  have hcard : (out.card : ℝ) ≤ nR := by exact_mod_cast out.card_le_univ
  have hu' : u ≤ 1 := by linarith only [hu1]
  have hcoeff : 5 * u ^ 10 * (1 + u) / u ^ 2 ≤ u ^ 2 := by
    apply (div_le_iff₀ (sq_pos_of_pos hu)).mpr
    calc
      _ ≤ 5 * u ^ 5 * (1 + u) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hu.le hu' (show 5 ≤ 10 by decide)) (by norm_num)) (by positivity)
      _ = (5 * u * (1 + u)) * u ^ 4 := by ring
      _ ≤ 1 * u ^ 4 := mul_le_mul_of_nonneg_right
        (by nlinarith only [sq_le hu.le hu', hu1]) (pow_nonneg hu.le 4)
      _ = _ := by ring
  have hvol : (∑ y ∈ out, (G.degree y : ℝ)) ≤ u ^ 2 * nR * d :=
    (B.degree_outlier_volume_le hd hu hscale).trans (by gcongr)
  apply card_large_le (by positivity) (fun x => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
  calc
    _ ≤ s * (∑ y ∈ out, (G.degree y : ℝ)) + (out.card : ℝ) * (u ^ 2 * s * d) :=
      sum_twinBad_le G T H _
    _ ≤ s * (u ^ 2 * nR * d) + nR * (u ^ 2 * s * d) :=
      add_le_add (mul_le_mul_of_nonneg_left hvol hs.le) (mul_le_mul_of_nonneg_right hcard (by positivity))
    _ = _ := by ring

/-- The relative `u²` cutoff is used twice: first on endpoint codegrees and then
on the number of low-codegree paths at a middle vertex. -/
theorem twin_low_local_outliers_le {s d u : ℝ} (B : SatBounds G s d (u ^ 10))
    (hscale : d ^ 2 = s * nR) (hs : 0 ≤ s) (hd : 0 < d) (hu : 0 < u) :
    ((Finset.univ.filter fun x => u ^ 2 * d ^ 2 ≤ satLocalMass G
      (fun b c => (satCodeg G b c : ℝ) < (1 - u ^ 2) * s) x).card : ℝ) ≤ 5 * u ^ 6 * nR := by
  calc
    _ ≤ (5 * u ^ 10 / u ^ 2 / u ^ 2) * nR :=
      sat_local_outliers_le G _ hd (sq_pos_of_pos hu) hscale (B.lowMass_le hs (sq_pos_of_pos hu))
    _ = _ := by field_simp

/-- The global outside-palette budget bounds the number of leaking rows. -/
theorem twinLeak_outliers_le {s d u : ℝ} (H : TwinInputs G T s d u)
    (hscale : d ^ 2 = s * nR) (hd : 0 < d) (hu : 0 < u) :
    ((Finset.univ.filter fun x => u ^ 2 * d ^ 2 ≤ twinLeak G T (u ^ 2 * s) x).card : ℝ) ≤
      u ^ 8 * nR := by
  apply card_large_le (by positivity) (fun x => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => by split <;> norm_num)
  calc
    _ ≤ u ^ 10 * s * nR ^ 2 := H.leak
    _ = _ := by rw [hscale]; ring

/-- Except on at most `30*u*n` vertices, all four row estimates hold at once.
This selection uses no lower bound on `u²*d`. -/
theorem twin_good_rows {s d u : ℝ} (B : SatBounds G s d (u ^ 10)) (H : TwinInputs G T s d u)
    (hscale : d ^ 2 = s * nR) (hs : 0 < s) (hd : 0 < d) (hu : 0 < u) (hu1 : u ≤ 1 / 1000) :
    ∃ good : Finset V, ((Finset.univ \ good).card : ℝ) ≤ 30 * u * nR ∧
      ∀ x ∈ good, |(G.degree x : ℝ) - d| ≤ u * d ∧
        twinBad G T d (u * d) x ≤ u * s * d ∧
        satLocalMass G (fun b c => (satCodeg G b c : ℝ) < (1 - u ^ 2) * s) x ≤ u ^ 2 * d ^ 2 ∧
        twinLeak G T (u ^ 2 * s) x ≤ u ^ 2 * d ^ 2 := by
  let degRows := satDegreeOutliers G d (u * d)
  let badRows := Finset.univ.filter fun x => u * s * d ≤ twinBad G T d (u * d) x
  let lowRows := Finset.univ.filter fun x => u ^ 2 * d ^ 2 ≤
    satLocalMass G (fun b c => (satCodeg G b c : ℝ) < (1 - u ^ 2) * s) x
  let leakRows := Finset.univ.filter fun x => u ^ 2 * d ^ 2 ≤ twinLeak G T (u ^ 2 * s) x
  refine ⟨Finset.univ \ ((degRows ∪ badRows) ∪ (lowRows ∪ leakRows)), ?_, ?_⟩
  · rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)]
    have hdeg : (degRows.card : ℝ) ≤ 5 * u ^ 8 * nR :=
      (B.degree_outliers_le hd hu hscale).trans_eq (by field_simp)
    have hbad := twinBad_outliers_le G T B H hscale hs hd hu hu1
    have hlow := twin_low_local_outliers_le G B hscale hs.le hd hu
    have hleak := twinLeak_outliers_le G T H hscale hd hu
    have hu' : u ≤ 1 := by linarith only [hu1]
    have h6 : u ^ 6 ≤ u := pow_le_of_le_one hu.le hu' (by decide)
    have h8 : u ^ 8 ≤ u := pow_le_of_le_one hu.le hu' (by decide)
    calc
      _ ≤ (degRows.card : ℝ) + badRows.card + ((lowRows.card : ℝ) + leakRows.card) := by
        exact_mod_cast (Finset.card_union_le (degRows ∪ badRows) (lowRows ∪ leakRows)).trans
          (add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _))
      _ ≤ 5 * u ^ 8 * nR + 2 * u * nR + (5 * u ^ 6 * nR + u ^ 8 * nR) :=
        add_le_add (add_le_add hdeg hbad) (add_le_add hlow hleak)
      _ = (6 * u ^ 8 + 2 * u + 5 * u ^ 6) * nR := by ring
      _ ≤ 30 * u * nR := mul_le_mul_of_nonneg_right (by linarith only [h6, h8, hu]) (Nat.cast_nonneg _)
  · intro x hx
    simp only [degRows, badRows, lowRows, leakRows, satDegreeOutliers, Finset.mem_sdiff,
      Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_le] at hx
    exact ⟨hx.1.1.le, hx.1.2.le, hx.2.1.le, hx.2.2.le⟩

end Erdos713.Compress
