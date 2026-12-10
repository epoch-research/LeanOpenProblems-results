import Submission.Proof.Work8.LongLine
import Submission.Proof.Work8.Packing

/-! # Aggregating finite line catalogs and bounding overlaps of their centers

The line count is taken after union over the catalog, and a line's length counts
*distinct abscissae in `D`*. No per-word secant construction is assumed here.
- `catalog_centers` extracts rational centers and retained points from any catalog cover.
- `Catalog` gives the explicit finite sets and reusable bounds for an already combined cover.
-/

namespace Sec8
namespace Catalog

/-- Local test for the reduced rational `c`; no denominator inverse is needed. -/
abbrev Matches (A : ℤ) (c : ℚ) (p : ℕ) : Prop := (p : ℤ) ∣ (c.den : ℤ) * A - c.num

/-- The two scaled, integral height bounds. -/
abbrev Height (X M : ℕ) (c : ℚ) : Prop :=
  c.den * (M - 1) ≤ X ∧ c.num.natAbs * (M - 1) ≤ X * X

/-- All accepted abscissae on `l`, not just the ones assigned to it by a cover witness. -/
def points (D : Finset ℕ) (y : ℕ → ℤ) (l : Line) : Finset ℕ :=
  D.filter fun d => (y d : ℚ) = l.1 + l.2 * d

@[simp] theorem mem_points {D : Finset ℕ} {y : ℕ → ℤ} {l : Line} {d : ℕ} :
    d ∈ points D y l ↔ d ∈ D ∧ OnLine y l d := Finset.mem_filter

/-- Keep a line with at least `M` distinct hits. -/
def longLines (D : Finset ℕ) (y : ℕ → ℤ) (L : Finset Line) (M : ℕ) : Finset Line :=
  L.filter fun l => M ≤ (points D y l).card

/-- Canonical reduced intercepts: distinct slopes with one intercept give just one center. -/
def centers (D : Finset ℕ) (y : ℕ → ℤ) (L : Finset Line) (M : ℕ) : Finset ℚ :=
  (longLines D y L M).image Prod.fst

/-- Discard every exception and every point incident to *any* short catalog line. -/
def retained (D : Finset ℕ) (y : ℕ → ℤ) (L : Finset Line) (F : Finset ℕ) (M : ℕ) : Finset ℕ :=
  D \ (F ∪ (L \ longLines D y L M).biUnion (points D y))

variable {D : Finset ℕ} {y : ℕ → ℤ} {L : Finset Line} {F : Finset ℕ}
  {X M : ℕ} {A : ℤ} {c : ℚ}

theorem centers_card_le : (centers D y L M).card ≤ L.card :=
  Finset.card_image_le.trans (Finset.card_filter_le _ _)

theorem retained_subset : retained D y L F M ⊆ D := Finset.sdiff_subset

/-- Union bound, with no disjointness assumption. The actual short-fiber cost is at
most `M - 1` per line, even if lines or word fits overlap. -/
theorem rejected_card_le : (D \ retained D y L F M).card ≤ F.card + L.card * (M - 1) := by
  let S := L \ longLines D y L M
  have hsub : D \ retained D y L F M ⊆ F ∪ S.biUnion (points D y) := by
    intro d hd
    obtain ⟨hdD, hn⟩ := Finset.mem_sdiff.mp hd
    by_contra h
    exact hn (Finset.mem_sdiff.mpr ⟨hdD, h⟩)
  have hshort (l : Line) (hl : l ∈ S) : (points D y l).card ≤ M - 1 := by
    obtain ⟨hlL, hn⟩ := Finset.mem_sdiff.mp hl
    have h : ¬ M ≤ (points D y l).card := fun h => hn (Finset.mem_filter.mpr ⟨hlL, h⟩)
    omega
  have hS : S.card ≤ L.card := Finset.card_le_card Finset.sdiff_subset
  calc
    _ ≤ (F ∪ S.biUnion (points D y)).card := Finset.card_le_card hsub
    _ ≤ F.card + (S.biUnion (points D y)).card := Finset.card_union_le _ _
    _ ≤ F.card + S.card * (M - 1) := Nat.add_le_add_left
      (Finset.card_biUnion_le_card_mul S _ _ hshort) _
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ hS) _

/-- Heights hold for every selected center, whether or not it is used at a retained point. -/
theorem height_of_mem (hx : ∀ d ∈ D, d ≤ X) (hy : ∀ d ∈ D, 0 ≤ y d ∧ y d ≤ (X : ℤ))
    (hc : c ∈ centers D y L M) : Height X M c := by
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hc
  have hcard : M ≤ (points D y l).card := (Finset.mem_filter.mp hl).2
  have hgap := Nat.sub_le_sub_right hcard 1
  have hx' (d : ℕ) (hd : d ∈ points D y l) := hx d (mem_points.mp hd).1
  have hy' (d : ℕ) (hd : d ∈ points D y l) := hy d (mem_points.mp hd).1
  have hon (d : ℕ) (hd : d ∈ points D y l) := (mem_points.mp hd).2
  exact ⟨(Nat.mul_le_mul_left _ hgap).trans (longLine_center_den_mul_le _ hx' hon),
    (Nat.mul_le_mul_left _ hgap).trans (longLine_num_mul_le _ hx' hy' hon)⟩

/-- There is one center for the point, before the universal quantifier over its primes.
Only the abscissa bound and local congruence (not the ordinate bound) are needed here. -/
theorem align_of_mem (hcover : ∀ d ∈ D, d ∈ F ∨ ∃ l ∈ L, OnLine y l d) (hM : 2 ≤ M)
    (hx : ∀ d ∈ D, d ≤ X) (hr : ∀ d ∈ D, (d : ℤ) ∣ A - y d) {d : ℕ}
    (hd : d ∈ retained D y L F M) :
    ∃ c ∈ centers D y L M, ∀ p : ℕ, p.Prime → X / (M - 1) < p → p ∣ d → Matches A c p := by
  obtain ⟨hdD, hkeep⟩ := Finset.mem_sdiff.mp hd
  obtain he | ⟨l, hl, hon⟩ := hcover d hdD
  · exact False.elim (hkeep (Finset.mem_union_left _ he))
  have hdl := mem_points.mpr ⟨hdD, hon⟩
  have hlong : l ∈ longLines D y L M := by
    by_contra hn
    exact hkeep (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨l, Finset.mem_sdiff.mpr ⟨hl, hn⟩, hdl⟩))
  have hcard : M ≤ (points D y l).card := (Finset.mem_filter.mp hlong).2
  refine ⟨l.1, Finset.mem_image_of_mem Prod.fst hlong, fun p hp hlarge hpd => ?_⟩
  exact longLine_prime_dvd_center (points D y l) (hM.trans hcard)
    (fun t ht => hx t (mem_points.mp ht).1) (fun _ ht => (mem_points.mp ht).2) hdl hp
    ((Nat.div_le_div_left (Nat.sub_le_sub_right hcard 1) (by omega)).trans_lt hlarge)
    hpd (hr d hdD)

end Catalog

/-- **Catalog extraction.** The hypotheses about each word are just a finite cover and
uniform cardinality bounds. `U`, `E` and the fitting word need not be unique. -/
theorem catalog_centers {ι : Type*} (J : Finset ι) (U : ι → Finset Line) (E : ι → Finset ℕ)
    (D : Finset ℕ) {y : ℕ → ℤ} {A : ℤ} {X M n m : ℕ}
    (hfit : ∀ d ∈ D, ∃ j ∈ J, d ∈ E j ∨ ∃ l ∈ U j, OnLine y l d)
    (hU : ∀ j ∈ J, (U j).card ≤ n) (hE : ∀ j ∈ J, (E j).card ≤ m) (hM : 2 ≤ M)
    (hx : ∀ d ∈ D, d ≤ X) (hy : ∀ d ∈ D, 0 ≤ y d ∧ y d ≤ (X : ℤ))
    (hr : ∀ d ∈ D, (d : ℤ) ∣ A - y d) :
    ∃ (C : Finset ℚ) (G : Finset ℕ), G ⊆ D ∧ C.card ≤ J.card * n ∧
      (D \ G).card ≤ J.card * (m + n * M) ∧ (∀ c ∈ C, Catalog.Height X M c) ∧
      ∀ d ∈ G, ∃ c ∈ C, ∀ p : ℕ, p.Prime → X / (M - 1) < p → p ∣ d → Catalog.Matches A c p := by
  let L := J.biUnion U
  let F := J.biUnion E
  have hL : L.card ≤ J.card * n := Finset.card_biUnion_le_card_mul J U n hU
  have hF : F.card ≤ J.card * m := Finset.card_biUnion_le_card_mul J E m hE
  have hcover (d : ℕ) (hd : d ∈ D) : d ∈ F ∨ ∃ l ∈ L, OnLine y l d := by
    obtain ⟨j, hj, he | ⟨l, hl, ho⟩⟩ := hfit d hd
    · exact Or.inl (Finset.mem_biUnion.mpr ⟨j, hj, he⟩)
    · exact Or.inr ⟨l, Finset.mem_biUnion.mpr ⟨j, hj, hl⟩, ho⟩
  refine ⟨Catalog.centers D y L M, Catalog.retained D y L F M, Catalog.retained_subset,
    Catalog.centers_card_le.trans hL, ?_, fun _ => Catalog.height_of_mem hx hy,
    fun _ => Catalog.align_of_mem hcover hM hx hr⟩
  calc
    _ ≤ F.card + L.card * (M - 1) := Catalog.rejected_card_le
    _ ≤ J.card * m + J.card * n * M := Nat.add_le_add hF (Nat.mul_le_mul hL (Nat.sub_le M 1))
    _ = _ := by rw [Nat.mul_add, Nat.mul_assoc]

namespace Catalog

/-- Cross determinant of the two canonical reduced fractions. -/
def det (c e : ℚ) : ℤ := c.num * (e.den : ℤ) - e.num * (c.den : ℤ)

@[simp] theorem det_eq_zero_iff {c e : ℚ} : det c e = 0 ↔ c = e :=
  sub_eq_zero.trans Rat.eq_iff_mul_eq_mul.symm

/-- Eliminate the common target `A`. No primality or size condition on `q` is needed. -/
theorem dvd_det_of_matches {A : ℤ} {c e : ℚ} {q : ℕ} (hc : Matches A c q) (he : Matches A e q) :
    (q : ℤ) ∣ det c e := calc
  _ ∣ (c.den : ℤ) * ((e.den : ℤ) * A - e.num) - (e.den : ℤ) * ((c.den : ℤ) * A - c.num) :=
    dvd_sub (dvd_mul_of_dvd_right he _) (dvd_mul_of_dvd_right hc _)
  _ = det c e := by unfold det; ring

/-- Keep both factors of the line-length saving when bounding the determinant. -/
theorem det_natAbs_mul_le {X M : ℕ} {c e : ℚ} (hc : Height X M c) (he : Height X M e) :
    (det c e).natAbs * (M - 1) ^ 2 ≤ 2 * X ^ 3 := by
  have htri : (det c e).natAbs ≤ c.num.natAbs * e.den + e.num.natAbs * c.den := by
    simpa only [det, Int.natAbs_mul, Int.natAbs_natCast] using
      Int.natAbs_sub_le (c.num * (e.den : ℤ)) (e.num * (c.den : ℤ))
  calc
    _ ≤ (c.num.natAbs * e.den + e.num.natAbs * c.den) * (M - 1) ^ 2 := Nat.mul_le_mul_right _ htri
    _ = (c.num.natAbs * (M - 1)) * (e.den * (M - 1)) +
        (e.num.natAbs * (M - 1)) * (c.den * (M - 1)) := by ring
    _ ≤ X * X * X + X * X * X := Nat.add_le_add (Nat.mul_le_mul hc.2 he.1) (Nat.mul_le_mul he.2 hc.1)
    _ = _ := by ring

/-- Coarse height independent of `M`, for use on prime bands. -/
theorem det_natAbs_le {X M : ℕ} {c e : ℚ} (hM : 2 ≤ M) (hc : Height X M c) (he : Height X M e) :
    (det c e).natAbs ≤ 2 * X ^ 3 :=
  (Nat.le_mul_of_pos_right _ (pow_pos (by omega : 0 < M - 1) _)).trans (det_natAbs_mul_le hc he)

variable {A : ℤ} {c e : ℚ} {K H c0 : ℝ} {X M : ℕ}

/-- Pairwise overlap for any supplied determinant height. Restricting the divisor bound
to the actual intersection avoids any nonnegativity or normalization assumption on `w`. -/
theorem overlap_mass_le_of_det (Q : Finset ℕ) (w : ℕ → ℝ) (hne : c ≠ e) (hH : |(det c e : ℝ)| ≤ H)
    (hK : 1 < K) (hc0 : 0 ≤ c0) (hprime : ∀ q ∈ Q, q.Prime) (hlower : ∀ q ∈ Q, K ≤ (q : ℝ))
    (hw : ∀ q ∈ Q, w q ≤ c0 / (q : ℝ)) :
    mass Q w (fun q => Matches A c q ∧ Matches A e q) ≤ (c0 / K) * (Real.log H / Real.log K) := by
  let S := Q.filter fun q => Matches A c q ∧ Matches A e q
  have hmem {q : ℕ} (hq : q ∈ S) : q ∈ Q ∧ Matches A c q ∧ Matches A e q := Finset.mem_filter.mp hq
  calc
    _ = ∑ q ∈ S, w q := mass_eq_sum_filter Q w _
    _ = mass S w (fun q => (q : ℤ) ∣ det c e) := by
      apply Finset.sum_congr rfl
      intro q hq
      exact (if_pos (dvd_det_of_matches (hmem hq).2.1 (hmem hq).2.2)).symm
    _ ≤ _ := divisor_mass_le S w hK hc0 (mt det_eq_zero_iff.mp hne) hH
      (fun q hq => hprime q (hmem hq).1) (fun q hq => hlower q (hmem hq).1)
      (fun q hq => hw q (hmem hq).1)

/-- **Distinct-center overlap on a finite prime band.** The height inputs are precisely
the certificates from `catalog_centers`. The logarithmic cost has no dependence on `A`. -/
theorem overlap_mass_le (Q : Finset ℕ) (w : ℕ → ℝ) (hne : c ≠ e) (hM : 2 ≤ M)
    (hc : Height X M c) (he : Height X M e) (hK : 1 < K) (hc0 : 0 ≤ c0)
    (hprime : ∀ q ∈ Q, q.Prime) (hlower : ∀ q ∈ Q, K ≤ (q : ℝ))
    (hw : ∀ q ∈ Q, w q ≤ c0 / (q : ℝ)) :
    mass Q w (fun q => Matches A c q ∧ Matches A e q) ≤
      (c0 / K) * (Real.log (2 * (X : ℝ) ^ 3) / Real.log K) := by
  apply overlap_mass_le_of_det Q w hne ?_ hK hc0 hprime hlower hw
  rw [← Int.cast_abs, ← Nat.cast_natAbs]
  exact_mod_cast det_natAbs_le hM hc he

end Catalog
end Sec8
