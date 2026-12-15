import Submission.Separation
import Submission.Normalization

/-!
# Extracting separated meetings

An adaptive disjoint mesh in the rank plane yields many events separated at a common
physical scale. Row estimates and planar packing control the first and second moments
of the associated radii. A bracketing argument bounds the number of participating
lines. After rescaling, `reduction` takes any quadratic-density counterexample to the
uniformly separated setting needed for compactness.
-/

/- From good centers in rank space to discrete packing. -/
namespace Four
noncomputable section
open Filter Topology MeasureTheory Finset

/-- Adaptive rank squares. `a` assigns a nearby regular center to each site. -/
structure Mesh (G : Set Z) (K n : ℕ) where
  a : Z → Z
  R : Z → ℕ
  I : Finset Z
  sub : I ⊆ sq n
  near : ∀ x ∈ sq n, a x ∈ G ∧ ‖a x - x‖ ≤ (n:ℝ)/4
  pos : ∀ i ∈ I, 1 ≤ R i
  far : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (K:ℝ) ≤ ‖a j - a i‖ ∧ (R i:ℝ) ≤ 2 * ‖a j - a i‖
  close : ∀ i ∈ I, ∀ z ∈ sq n, ‖z-i‖ ≤ 2*(R i:ℝ)+1 → ‖a z - a i‖ ≤ 10 * (R i:ℝ)
  cover : ∀ x ∈ sq n, ∃ i ∈ I, ‖x-i‖ ≤ 2 * (R i:ℝ)

def MeshLemma := ∀ G, (0:Z) ∈ G → BulkCovers G → ∀ K : ℕ,
  ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, 1 ≤ B ∧ ∀ᶠ n : ℕ in atTop,
    ∃ M : Mesh G K n, ∑ i ∈ M.I.filter (fun i => B < M.R i), (M.R i:ℝ)^2 ≤ ε * (n:ℝ)^2

def RowLemma := ∀ (n : ℕ) (I : Finset Z) (R : Z → ℕ),
    (∀ i ∈ I, 1 ≤ R i) → (∀ x ∈ sq n, ∃ i ∈ I, ‖x-i‖ ≤ 2 * (R i:ℝ)) →
    ∀ (f : Z → P) (D : Z → ℝ) (b : ℝ), 0 < b → (∀ i ∈ I, 0 ≤ D i) →
    (∀ i ∈ I, ∀ z ∈ sq n, ‖z-i‖ ≤ 2*(R i:ℝ)+1 → ‖f z - f i‖ ≤ D i) →
    (∀ z ∈ sq n, ∀ w ∈ sq n, (n:ℝ) ≤ ‖z-w‖ → b ≤ ‖f z - f w‖) →
    b * n ≤ 10 * ∑ i ∈ I, (R i:ℝ) * D i

def DiskLemma := ∀ (C : ℝ), 1 ≤ C → ∀ (I : Finset Z) (f : Z → P) (D : Z → ℝ) (n : ℕ),
    0 < n → (∀ i ∈ I, 0 ≤ D i ∧ D i ≤ (n:ℝ)) →
    (∀ i ∈ I, ∀ j ∈ I, ‖f i - f j‖ ≤ (n:ℝ)) →
    (∀ i ∈ I, ∀ j ∈ I, i ≠ j → D i ≤ C * ‖f i - f j‖) →
    ∑ i ∈ I, (D i)^2 ≤ 100*C^2 * (n:ℝ)^2

def ManyLemma := ∀ C : ℝ, 1 ≤ C → ∃ ε : ℝ, 0 < ε ∧
    ∀ B : ℕ, 1 ≤ B → ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ) (I : Finset Z) (R : Z → ℕ) (D : Z → ℝ),
    (∀ i ∈ I, 0 ≤ D i) → ((n:ℝ)/(2*C))*n ≤ 10 * ∑ i ∈ I, (R i:ℝ)*D i →
    (∑ i ∈ I, (D i)^2) ≤ 100*C^2 * (n:ℝ)^2 → I ⊆ sq n → 1 ≤ n →
    (∑ i ∈ I.filter (fun i => B < R i), (R i:ℝ)^2) ≤ ε * (n:ℝ)^2 →
    δ * (n:ℝ)^2 ≤ (I.filter (fun i => δ ≤ D i)).card

open scoped Classical in
def BracketLemma := ∀ t : Trace, ∃ B : ℕ, ∀ᶠ n : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
    ∀ S : Finset P, (∀ x ∈ S, ∃ i ∈ sq (2*n), t.m i = true ∧ x = t.p m i) → ∀ k : Slot,
      (((t.T m).F k).filter fun l => ∃ x ∈ S, Hits l x).card ≤ B*n

def PackLemma := ∀ t : Trace, t.QS → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
    ∃ (S : Finset P) (s : ℝ), 0 < s ∧ δ * (n:ℝ)^2 ≤ S.card ∧
      (∀ x ∈ S, ∃ i ∈ sq (2*n), t.m i = true ∧ x = t.p m i) ∧
      (∀ x ∈ S, ∀ y ∈ S, s * ‖x-y‖ ≤ n ∧ (x ≠ y → δ ≤ s * ‖x-y‖))

end
end Four

/-
# An adaptive mesh of regular centers

Choose nearest points in `G` and take disjoint squares with radii proportional to
the nearest-point distance, subject to a fixed lower cutoff. A large distance
forces an entire smaller square to lie outside a fixed neighborhood of `G`.
Counting these smaller squares controls both the maximum distance and the tail
of the squared radii.
-/

namespace Four
noncomputable section
open Filter Finset

namespace Mesh

private lemma norm_nat (x : Z) : ∃ d : ℕ, ‖x‖ = (d : ℝ) := by
  have cast (t : ℤ) : (t.natAbs : ℝ) = |(t : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  refine ⟨max x.1.natAbs x.2.natAbs, ?_⟩
  rw [Prod.norm_def, Nat.cast_max, cast, cast, Int.norm_eq_abs, Int.norm_eq_abs]

private lemma nearest {G : Set Z} (h0 : (0 : Z) ∈ G) (x : Z) :
    ∃ (a : Z) (d : ℕ), a ∈ G ∧ ‖x - a‖ = (d : ℝ) ∧ ∀ b ∈ G, (d : ℝ) ≤ ‖x - b‖ := by
  classical
  have H : ∃ m : ℕ, ∃ y ∈ G, ‖x - y‖ = (m : ℝ) := by
    obtain ⟨m, hm⟩ := norm_nat (x - 0)
    exact ⟨m, 0, h0, hm⟩
  obtain ⟨a, ha, hxa⟩ := Nat.find_spec H
  refine ⟨a, Nat.find H, ha, hxa, ?_⟩
  intro b hb
  obtain ⟨k, hk⟩ := norm_nat (x - b)
  rw [hk]
  exact Nat.cast_le.mpr (Nat.find_min' H ⟨b, hb, hk⟩)

private lemma triangle (x y z : Z) : ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by
  simpa only [dist_eq_norm] using dist_triangle x y z

open scoped Classical in
/-- A site at distance `d > 2*k` contributes a square entirely missed at scale `k`. -/
private lemma hole_subset {G : Set Z} (h0 : (0 : Z) ∈ G) {k n d : ℕ} {i : Z}
    (hi : i ∈ sq n) (hmin : ∀ b ∈ G, (d : ℝ) ≤ ‖i - b‖) (hd : 2*k < d) :
    sqAt i (d / 2) ⊆ (sq (2*n)).filter fun z => ∀ b ∈ G, (k : ℝ) < ‖z - b‖ := by
  have hdn : d ≤ n := by
    have h := hmin 0 h0
    rw [sub_zero] at h
    exact Nat.cast_le.mp (h.trans (mem_sq.mp hi))
  intro z hz
  refine mem_filter.mpr ⟨sqAt_subset_sq_double hi (show d / 2 ≤ n by omega) hz, ?_⟩
  intro b hb
  have hz' := mem_sq.mp (mem_sqAt.mp hz)
  rw [norm_sub_rev] at hz'
  have hkd : (k : ℝ) + ((d / 2 : ℕ) : ℝ) < d := by
    exact_mod_cast (show k + d / 2 < d by omega)
  linarith only [hkd, hz', hmin b hb, triangle i z b]

private lemma hole_card (i : Z) (d : ℕ) : (d : ℝ)^2 ≤ ((sqAt i (d / 2)).card : ℝ) := by
  rw [sqAt_card, sq_card]
  exact_mod_cast Nat.pow_le_pow_left (show d ≤ 2 * (d / 2) + 1 by omega) 2

/-- Charge the squared radii of disjoint large squares to the sites in their holes. -/
private lemma cost {I S : Finset Z} {R d : Z → ℕ}
    (hdis : (I : Set Z).PairwiseDisjoint fun i => sqAt i (R i))
    (h : ∀ i ∈ I, R i = 8 * d i ∧ sqAt i (d i / 2) ⊆ S) :
    ∑ i ∈ I, (R i : ℝ)^2 ≤ 64 * S.card := by
  let t (i : Z) := sqAt i (d i / 2)
  have hsmall (i : Z) (hi : i ∈ I) : t i ⊆ sqAt i (R i) := by
    intro z hz
    rw [(h i hi).1, mem_sqAt, mem_sq]
    exact (mem_sq.mp (mem_sqAt.mp hz)).trans (Nat.cast_le.mpr (by omega))
  have hdt : (I : Set Z).PairwiseDisjoint t := by
    intro i hi j hj hij
    exact Disjoint.mono (hsmall i hi) (hsmall j hj) (hdis hi hj hij)
  have hu : I.biUnion t ⊆ S := by
    intro z hz
    obtain ⟨i, hi, hzi⟩ := mem_biUnion.mp hz
    exact (h i hi).2 hzi
  calc
    _ ≤ ∑ i ∈ I, 64 * ((t i).card : ℝ) := by
      refine sum_le_sum fun i hi => ?_
      rw [(h i hi).1, Nat.cast_mul, Nat.cast_ofNat]
      dsimp only [t]
      linarith only [hole_card i (d i)]
    _ = 64 * ((I.biUnion t).card : ℝ) := by rw [← mul_sum, card_biUnion hdt, Nat.cast_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hu)) (by norm_num)

private lemma separated {i j : Z} {r s : ℕ} (h : Disjoint (sqAt i r) (sqAt j s)) :
    (r : ℝ) < ‖j - i‖ := by
  refine lt_of_not_ge fun hj => disjoint_left.mp h (mem_sqAt.mpr (mem_sq.mpr hj)) ?_
  simp [mem_sqAt, mem_sq]

/-- The fixed radius floor ensures separation even after moving to the nearest points. -/
private lemma select {G : Set Z} {K n : ℕ} {a : Z → Z} (R : Z → ℕ)
    (hnear : ∀ x ∈ sq n, a x ∈ G ∧ ‖a x - x‖ ≤ (n : ℝ) / 4)
    (hmin : ∀ x, ∀ b ∈ G, ‖x - a x‖ ≤ ‖x - b‖)
    (hR : ∀ i, 1 ≤ R i ∧ 8*K ≤ R i ∧ 8 * ‖i - a i‖ ≤ R i) :
    ∃ M : Mesh G K n, M.R = R ∧ (M.I : Set Z).PairwiseDisjoint (fun i => sqAt i (R i)) := by
  obtain ⟨I, hI, hdis, hcov⟩ := sq_disjoint_cover (sq n) R
  refine ⟨⟨a, R, I, hI, hnear, fun i _ => (hR i).1, ?_, ?_, ?_⟩, rfl, hdis⟩
  · intro i hi j hj hij
    have h := hdis hi hj hij
    have hj' := separated h.symm
    rw [norm_sub_rev] at hj'
    have ht := triangle (a j) (a i) i
    rw [norm_sub_rev (a i) i] at ht
    have hK : 8 * (K : ℝ) ≤ R i := by exact_mod_cast (hR i).2.1
    constructor <;> linarith only [hK, separated h, hj', (hR i).2.2, (hR j).2.2,
      triangle j (a j) i, ht, norm_nonneg (j - i)]
  · intro i hi z _ hz
    have ht := triangle (a z) z (a i)
    rw [norm_sub_rev (a z) z] at ht
    have hpos : (1 : ℝ) ≤ R i := by exact_mod_cast (hR i).1
    linarith only [hz, hpos, (hR i).2.2, hmin z (a i) (hnear i (hI hi)).1, ht,
      triangle z i (a i)]
  · intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp (hcov hx)
    refine ⟨i, hi, ?_⟩
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using mem_sq.mp (mem_sqAt.mp hxi)

end Mesh

theorem meshLemma : MeshLemma := by
  classical
  intro G h0 hc K ε hε
  choose a d ha hd hmin using Mesh.nearest h0
  obtain ⟨k, hk⟩ := hc (min (ε / 256) (1 / 64)) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hk
  let L := k + K + 1
  let R (i : Z) := 8 * max L (d i)
  refine ⟨16 * L, by unfold L; omega, ?_⟩
  filter_upwards [eventually_ge_atTop (8*L), eventually_ge_atTop N] with n hn hn'
  let S := (sq (2*n)).filter fun z => ∀ b ∈ G, (k : ℝ) < ‖z - b‖
  have hS : (S.card : ℝ) ≤ min (ε / 256) (1 / 64) * (2 * (n : ℝ))^2 := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hN (2*n) (by omega)
  have hsmall : (S.card : ℝ) ≤ ((n : ℝ) / 4)^2 := by
    calc
      _ ≤ (1 / 64 : ℝ) * (2 * (n : ℝ))^2 :=
        hS.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
      _ = _ := by ring
  have hnear : ∀ i ∈ sq n, a i ∈ G ∧ ‖a i - i‖ ≤ (n : ℝ) / 4 := by
    intro i hi
    refine ⟨ha i, ?_⟩
    rw [norm_sub_rev, hd]
    by_cases h : 2*L < d i
    · have hs : sqAt i (d i / 2) ⊆ S := Mesh.hole_subset h0 hi (hmin i) (by unfold L at h; omega)
      apply (sq_le_sq₀ (by positivity) (by positivity)).mp
      exact (Mesh.hole_card i (d i)).trans ((Nat.cast_le.mpr (card_le_card hs)).trans hsmall)
    · have h' : 4 * (d i : ℝ) ≤ n := by exact_mod_cast (show 4 * d i ≤ n by omega)
      linarith only [h']
  have hR (i : Z) : 1 ≤ R i ∧ 8*K ≤ R i ∧ 8 * ‖i - a i‖ ≤ R i := by
    rw [hd]
    norm_cast
    unfold R L
    omega
  obtain ⟨M, hMR, hdis⟩ := Mesh.select R hnear
    (fun x b hb => (hd x).le.trans (hmin x b hb)) hR
  refine ⟨M, ?_⟩
  rw [hMR]
  refine (Mesh.cost (S := S) (d := d) (hdis.subset (coe_subset.mpr (filter_subset _ _))) ?_).trans ?_
  · intro i hi
    obtain ⟨hi', hlarge⟩ := mem_filter.mp hi
    have h : 2*L < d i := by unfold R at hlarge; omega
    refine ⟨by unfold R; omega, Mesh.hole_subset h0 (M.sub hi') (hmin i) ?_⟩
    unfold L at h
    omega
  · have h := hS.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
    linarith only [h]

end
end Four

/-
# Endpoint separation along rows

A chain of steps covered by disks has endpoint distance at most the sum of
*distinct* disk diameters. Apply this to the images of horizontal lattice
segments, then count the rows to which each disk contributes.
-/

namespace Four
noncomputable section
open Finset

/-- Jump from the first vertex to the last vertex in the disk covering the
first step. The remaining steps can then be covered without this disk. -/
private lemma rowPathBound {E : Type*} [PseudoMetricSpace E]
    (p : ℤ → E) (c : Z → E) (D : Z → ℝ) (s : Finset Z) (a b : ℤ) (hab : a ≤ b)
    (hD : ∀ i ∈ s, 0 ≤ D i)
    (hstep : ∀ x : ℤ, a ≤ x → x < b → ∃ i ∈ s,
      dist (p x) (c i) ≤ D i ∧ dist (p (x + 1)) (c i) ≤ D i) :
    dist (p a) (p b) ≤ ∑ i ∈ s, 2 * D i := by
  induction s using Finset.eraseInduction generalizing a with | _ s ih
  rcases hab.eq_or_lt with rfl | hlt
  · rw [dist_self]
    exact sum_nonneg fun i hi => mul_nonneg (by norm_num) (hD i hi)
  obtain ⟨i, hi, hai, _⟩ := hstep a le_rfl hlt
  let t := (Icc a b).filter fun x => dist (p x) (c i) ≤ D i
  have ht : t.Nonempty := ⟨a, mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, hab⟩, hai⟩⟩
  let m := t.max' ht
  obtain ⟨hm, hmi⟩ := mem_filter.mp (t.max'_mem ht)
  obtain ⟨ham, hmb⟩ := mem_Icc.mp hm
  have htail : dist (p m) (p b) ≤ ∑ j ∈ s.erase i, 2 * D j := by
    refine ih i hi m hmb (fun j hj => hD j (mem_of_mem_erase hj)) ?_
    intro x hmx hxb
    have hax : a ≤ x := ham.trans hmx
    obtain ⟨j, hj, hx, hx'⟩ := hstep x hax hxb
    refine ⟨j, mem_erase.mpr ⟨?_, hj⟩, hx, hx'⟩
    rintro rfl
    have hm' : x + 1 ≤ m := t.le_max' _ (mem_filter.mpr ⟨mem_Icc.mpr (by omega), hx'⟩)
    omega
  rw [← add_sum_erase s _ hi]
  refine (dist_triangle (p a) (p m) (p b)).trans (add_le_add ?_ htail)
  rw [two_mul]
  exact (dist_triangle_right (p a) (p m) (c i)).trans (add_le_add hai hmi)

private def rowSpan (R : Z → ℕ) (i : Z) : Finset ℤ :=
  Icc (i.2 - 2 * (R i : ℤ)) (i.2 + 2 * (R i : ℤ))

private lemma mem_rowSpan {R : Z → ℕ} {i : Z} {x y : ℤ}
    (h : ‖((x, y) : Z) - i‖ ≤ 2 * (R i : ℝ)) : y ∈ rowSpan R i := by
  have hy : ‖y - i.2‖ ≤ 2 * (R i : ℝ) := (norm_snd_le (((x, y) : Z) - i)).trans h
  rw [Int.norm_eq_abs] at hy
  have hy' : |y - i.2| ≤ 2 * (R i : ℤ) := by exact_mod_cast hy
  rw [abs_le] at hy'
  rw [rowSpan, mem_Icc]
  omega

private lemma rowBound {n : ℕ} {I : Finset Z} {R : Z → ℕ} {f : Z → P} {D : Z → ℝ} {b : ℝ}
    (hcover : ∀ x ∈ sq n, ∃ i ∈ I, ‖x - i‖ ≤ 2 * (R i : ℝ))
    (hD : ∀ i ∈ I, 0 ≤ D i)
    (hdisk : ∀ i ∈ I, ∀ z ∈ sq n, ‖z - i‖ ≤ 2 * (R i : ℝ) + 1 → ‖f z - f i‖ ≤ D i)
    (hsep : ∀ z ∈ sq n, ∀ w ∈ sq n, (n : ℝ) ≤ ‖z - w‖ → b ≤ ‖f z - f w‖)
    (y : ℤ) (hy : y ∈ Ico (0 : ℤ) n) :
    b ≤ ∑ i ∈ I, if y ∈ rowSpan R i then 2 * D i else 0 := by
  rw [mem_Ico] at hy
  have mem (x : ℤ) (hx : 0 ≤ x) (hxn : x ≤ n) : ((x, y) : Z) ∈ sq n := by
    simp only [sq, mem_Icc, Prod.le_def]
    omega
  have h := hsep (0, y) (mem _ le_rfl (by omega)) (n, y) (mem _ (by omega) le_rfl)
    (by simp [Prod.norm_def])
  rw [← dist_eq_norm] at h
  rw [← sum_filter]
  refine h.trans (rowPathBound (fun x => f (x, y)) f D _ 0 n (by omega)
    (fun i hi => hD i (mem_filter.mp hi).1) ?_)
  intro x hx hxn
  obtain ⟨i, hi, hxi⟩ := hcover (x, y) (mem _ hx hxn.le)
  refine ⟨i, mem_filter.mpr ⟨hi, mem_rowSpan hxi⟩, ?_, ?_⟩
  · rw [dist_eq_norm]
    exact hdisk i hi (x, y) (mem _ hx hxn.le) (hxi.trans (le_add_of_nonneg_right zero_le_one))
  · rw [dist_eq_norm]
    apply hdisk i hi (x + 1, y) (mem _ (by omega) (by omega))
    have step := dist_triangle ((x + 1, y) : Z) (x, y) i
    simp only [dist_eq_norm] at step
    have unit : ‖((x + 1, y) : Z) - (x, y)‖ = 1 := by simp [Prod.norm_def]
    rw [unit, add_comm (1 : ℝ)] at step
    exact step.trans (add_le_add_left hxi _)

/-- Sum the crossing bounds over `n` horizontal segments. A center of
radius parameter `R i` is counted on at most `4 * R i + 1` rows. -/
theorem rowLemma : RowLemma := by
  intro n I R hR hcover f D b _ hD hdisk hsep
  let Y := Ico (0 : ℤ) n
  calc
    b * n = ∑ _ ∈ Y, b := by simp [Y, Int.card_Ico, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ y ∈ Y, ∑ i ∈ I, if y ∈ rowSpan R i then 2 * D i else 0 :=
      sum_le_sum (rowBound hcover hD hdisk hsep)
    _ ≤ 10 * ∑ i ∈ I, (R i : ℝ) * D i := by
      rw [sum_comm, mul_sum]
      refine sum_le_sum fun i hi => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have hsub : (Y.filter fun y => y ∈ rowSpan R i) ⊆ rowSpan R i :=
        fun _ hy => (mem_filter.mp hy).2
      have hc : (Y.filter fun y => y ∈ rowSpan R i).card ≤ 5 * R i := by
        refine (card_le_card hsub).trans ?_
        rw [rowSpan, Int.card_Icc]
        have := hR i hi
        omega
      have hc' : ((Y.filter fun y => y ∈ rowSpan R i).card : ℝ) ≤ 5 * (R i : ℝ) := by
        exact_mod_cast hc
      exact (mul_le_mul_of_nonneg_right hc' (mul_nonneg (by norm_num) (hD i hi))).trans_eq
        (by ring)

end
end Four

/- A planar packing bound for separated centers with variable radii. -/
namespace Four
noncomputable section
open MeasureTheory Metric

private theorem disk_volume (x : P) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (ball x r) = r ^ 2 * volume.real (ball (0 : P) 1) := by
  have hdim : Module.finrank ℝ P = 2 := by simp [P, Module.finrank_prod]
  rw [measureReal_def, Measure.addHaar_ball volume x hr, hdim, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sq_nonneg r), measureReal_def]

/-- Pack balls of radii `D i / (5 * C)` into a single ball of radius `2 * n`. -/
theorem diskLemma : DiskLemma := by
  intro C hC I f D n _hn hD hdist hsep
  rcases I.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · rw [Finset.sum_empty]
    positivity
  have hs : 1 ≤ 5 * C := by linarith
  have hspos : 0 < 5 * C := zero_lt_one.trans_le hs
  let B : Z → Set P := fun i => ball (f i) (D i / (5 * C))
  have hdis : Set.PairwiseDisjoint (↑I : Set Z) B := by
    intro i hi j hj hij
    apply ball_disjoint_ball
    rw [← add_div, div_le_iff₀ hspos, dist_eq_norm]
    have hji := hsep j hj i hi hij.symm
    rw [norm_sub_rev] at hji
    linarith only [hsep i hi j hj hij, hji, (hD i hi).1]
  have hsub : (⋃ i ∈ I, B i) ⊆ ball (f i₀) (2 * (n : ℝ)) := by
    refine Set.iUnion₂_subset fun i hi => ?_
    apply ball_subset_ball'
    have hr := (div_le_self (hD i hi).1 hs).trans (hD i hi).2
    rw [dist_eq_norm]
    linarith only [hr, hdist i hi i₀ hi₀]
  have hunit : 0 < volume.real (ball (0 : P) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_ne_top
  have hsum : (∑ i ∈ I, (D i) ^ 2) / (5 * C) ^ 2 ≤ (2 * (n : ℝ)) ^ 2 := by
    apply (mul_le_mul_iff_left₀ hunit).mp
    calc
      _ = ∑ i ∈ I, volume.real (B i) := by
        rw [Finset.sum_div, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [← div_pow]
        exact (disk_volume (f i) (div_nonneg (hD i hi).1 hspos.le)).symm
      _ = volume.real (⋃ i ∈ I, B i) :=
        (measureReal_biUnion_finset hdis (fun _ _ => measurableSet_ball)
          (fun _ _ => measure_ball_ne_top)).symm
      _ ≤ volume.real (ball (f i₀) (2 * (n : ℝ))) := measureReal_mono hsub measure_ball_ne_top
      _ = _ := disk_volume _ (by positivity)
  calc
    _ ≤ (2 * (n : ℝ)) ^ 2 * (5 * C) ^ 2 := (div_le_iff₀ (sq_pos_of_pos hspos)).mp hsum
    _ = _ := by ring

end
end Four

/- A density estimate from the first and second moment bounds on the mesh. -/
namespace Four
noncomputable section
open Finset

/-- Charge the square of the radius to the tail or to an index with large `D`.
When both parameters are small we can instead bound the product directly. -/
private theorem many_term (B r : ℕ) {L δ d : ℝ} (hL : 0 < L) (hδ : 0 < δ) (hd : 0 ≤ d) :
    L * ((r : ℝ) * d) ≤ L^2 * ((if B < r then (r : ℝ)^2 else 0) +
      (if δ ≤ d then (B : ℝ)^2 else 0)) + d^2 + L * B * δ := by
  have hsq (t : ℝ) (ht : (r : ℝ)^2 ≤ t) :
      L * ((r : ℝ) * d) ≤ L^2 * t + d^2 + L * B * δ := by
    have hb : 0 ≤ L * B * δ := by positivity
    linarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg L), hb,
      sq_nonneg (L * r - d), sq_nonneg (L * r), sq_nonneg d]
  by_cases h : B < r
  · rw [if_pos h]
    exact hsq _ (le_add_of_nonneg_right (by split <;> positivity))
  rw [if_neg h, zero_add]
  have hr : (r : ℝ) ≤ B := Nat.cast_le.mpr (not_lt.mp h)
  by_cases h' : δ ≤ d
  · rw [if_pos h']
    apply hsq
    gcongr
  rw [if_neg h', mul_zero, zero_add, mul_assoc L (B : ℝ)]
  refine le_trans ?_ (le_add_of_nonneg_left (sq_nonneg d))
  exact mul_le_mul_of_nonneg_left (mul_le_mul hr (not_le.mp h').le hd (Nat.cast_nonneg B)) hL.le

private theorem many_sum (B : ℕ) (I : Finset Z) (R : Z → ℕ) (D : Z → ℝ)
    {L δ : ℝ} (hL : 0 < L) (hδ : 0 < δ) (hD : ∀ i ∈ I, 0 ≤ D i) :
    L * (∑ i ∈ I, (R i : ℝ) * D i) ≤
      L^2 * ((∑ i ∈ I.filter (fun i => B < R i), (R i : ℝ)^2) +
        ((I.filter (fun i => δ ≤ D i)).card : ℝ) * (B : ℝ)^2) +
      (∑ i ∈ I, (D i)^2) + I.card * (L * B * δ) := by
  calc
    _ ≤ ∑ i ∈ I, (L^2 * ((if B < R i then (R i : ℝ)^2 else 0) +
        (if δ ≤ D i then (B : ℝ)^2 else 0)) + (D i)^2 + L * B * δ) := by
      rw [mul_sum]
      exact sum_le_sum fun i hi => many_term B (R i) hL hδ (hD i hi)
    _ = _ := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_add_distrib,
        ← sum_filter, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]

/-- The product lower bound forces a positive density of indices with large `D`. -/
theorem manyLemma : ManyLemma := by
  intro C hC
  have hC' : 0 < C := lt_of_lt_of_le zero_lt_one hC
  let A := 100 * C^2
  let L := 80 * C * A
  have hA : 0 < A := by unfold A; positivity
  have hL : 0 < L := by unfold L; positivity
  let ε := A / L^2
  have hε : L^2 * ε = A := mul_div_cancel₀ _ (by positivity)
  refine ⟨ε, by unfold ε; positivity, ?_⟩
  intro B hB
  have hB' : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  let δ := A / (L^2 * (B : ℝ)^2 + 9 * (L * B))
  have hδ : 0 < δ := by unfold δ; positivity
  have hδeq : (L^2 * (B : ℝ)^2 + 9 * (L * B)) * δ = A := mul_div_cancel₀ _ (by positivity)
  refine ⟨δ, hδ, ?_⟩
  intro n I R D hD hlo hsq hsub hn htail
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsize : (I.card : ℝ) ≤ 9 * (n : ℝ)^2 := by
    refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
    rw [sq_card]
    push_cast
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    calc
      (2 * (n : ℝ) + 1)^2 ≤ (3 * (n : ℝ))^2 := by gcongr; linarith
      _ = _ := by ring
  by_contra! hfew
  have hcount := hfew.le
  -- The square sum, radius tail and small-index contributions each cost at most A n².
  have hbad : 4 * A * (n : ℝ)^2 ≤ 3 * A * (n : ℝ)^2 := by
    calc
      _ = 8 * C * A * (((n : ℝ) / (2 * C)) * n) := by field_simp; ring
      _ ≤ 8 * C * A * (10 * ∑ i ∈ I, (R i : ℝ) * D i) :=
        mul_le_mul_of_nonneg_left hlo (by positivity)
      _ = L * (∑ i ∈ I, (R i : ℝ) * D i) := by unfold L; ring
      _ ≤ _ := many_sum B I R D hL hδ hD
      _ ≤ L^2 * (ε * (n : ℝ)^2 + δ * (n : ℝ)^2 * (B : ℝ)^2) +
          A * (n : ℝ)^2 + 9 * (n : ℝ)^2 * (L * B * δ) := by gcongr
      _ = (L^2 * ε + (L^2 * (B : ℝ)^2 + 9 * (L * B)) * δ + A) * (n : ℝ)^2 := by ring
      _ = _ := by rw [hε, hδeq]; ring
  exact (not_lt_of_ge hbad) (by gcongr; norm_num)

end
end Four

/- Packing the marked points of a trace using a mesh of regular centers. -/
namespace Four
noncomputable section
open Filter Finset

section
variable {G : Set Z} {K n : ℕ} {C : ℝ}

private lemma pack_center_mem (M : Mesh G K n) {z : Z} (hz : z ∈ sq n) :
    M.a z ∈ sq (2*n) := by
  rw [mem_sq, Nat.cast_mul, Nat.cast_ofNat]
  linarith only [norm_le_norm_sub_add (M.a z) z, (M.near z hz).2, mem_sq.mp hz,
    Nat.cast_nonneg (α := ℝ) n]

private lemma pack_center_dist (M : Mesh G K n) {z w : Z} (hz : z ∈ sq n) (hw : w ∈ sq n)
    (h : (n:ℝ) ≤ ‖z-w‖) : (n:ℝ)/2 ≤ ‖M.a w - M.a z‖ := by
  rw [norm_sub_rev] at h
  have hw' := (M.near w hw).2
  rw [norm_sub_rev] at hw'
  linarith only [h, hw', (M.near z hz).2, norm_sub_le_norm_sub_add_norm_sub w (M.a w) z,
    norm_sub_le_norm_sub_add_norm_sub (M.a w) (M.a z) z]

/-- The quasisymmetry inequalities restricted to the centers used by the mesh. -/
private def PackControl (M : Mesh G K n) (C : ℝ) (h : Z → P) : Prop :=
  ∀ i ∈ sq n, ∀ j ∈ sq n, ∀ z ∈ sq n, (K:ℝ) ≤ ‖M.a j - M.a i‖ →
    ‖M.a z - M.a i‖ ≤ 100 * ‖M.a j - M.a i‖ → ‖h z - h i‖ ≤ C * ‖h j - h i‖

private lemma pack_eventually {t : Trace} (M : Mesh t.G K n) (hn : 0 < n)
    (hqs : ∀ a ∈ t.G, ∀ b c : Z, t.m b = true → t.m c = true → (K:ℝ) ≤ ‖b-a‖ →
      ‖c-a‖ ≤ 100 * ‖b-a‖ → ∀ᶠ m : ℕ in atTop, ‖t.p m c - t.p m a‖ ≤ C * ‖t.p m b - t.p m a‖) :
    ∀ᶠ m : ℕ in atTop, PackControl M C (t.p m ∘ M.a) ∧
      ∃ u ∈ sq n, ∃ v ∈ sq n, t.p m (M.a u) ≠ t.p m (M.a v) := by
  have hev : ∀ᶠ m : ℕ in atTop, PackControl M C (t.p m ∘ M.a) := by
    simp only [PackControl, eventually_all_finset, eventually_all]
    intro i hi j hj z hz hK hd
    exact hqs _ (M.near i hi).1 _ _ (t.marks _ (M.near j hj).1) (t.marks _ (M.near z hz).1) hK hd
  filter_upwards [hev, eventually_ge_atTop (2*n)] with m hm hnm
  have patch (z : Z) (hz : z ∈ sq n) : (t.T m).ab (t.p m (M.a z)) = M.a z + t.ofst m :=
    (t.patch m _ (mem_sq.mpr ((mem_sq.mp (pack_center_mem M hz)).trans (Nat.cast_le.mpr hnm)))
      (t.marks _ (M.near z hz).1)).2.1
  let u : Z := (n, 0)
  have hu : ‖u‖ = (n:ℝ) := by simp [u, Prod.norm_def]
  have hus : u ∈ sq n := mem_sq.mpr hu.le
  have h0 : (0:Z) ∈ sq n := by simp [mem_sq]
  refine ⟨hm, u, hus, 0, h0, fun he => ?_⟩
  have he' := congrArg (t.T m).ab he
  rw [patch _ hus, patch _ h0, add_left_inj] at he'
  have hd := pack_center_dist M hus h0 (by rw [sub_zero, hu])
  rw [he', sub_self, norm_zero] at hd
  exact (not_le.mpr (by positivity : (0:ℝ) < n/2)) hd

/-- Scale the image to diameter `n`. The relative distance inequalities survive scaling. -/
private lemma pack_normalize {M : Mesh G K n} {h : Z → P} (hn : 0 < n)
    (hc : PackControl M C h) (hne : ∃ u ∈ sq n, ∃ v ∈ sq n, h u ≠ h v) :
    ∃ (s : ℝ) (f : Z → P), 0 < s ∧ (∀ i j, ‖f i - f j‖ = s * ‖h i - h j‖) ∧
      PackControl M C f ∧ (∀ i ∈ sq n, ∀ j ∈ sq n, ‖f i - f j‖ ≤ (n:ℝ)) ∧
      ∃ x ∈ sq n, ∃ y ∈ sq n, ‖f x - f y‖ = (n:ℝ) := by
  obtain ⟨u, hu, v, hv, huv⟩ := hne
  obtain ⟨⟨x, y⟩, hxy, hmax⟩ := (sq n ×ˢ sq n).exists_max_image
    (fun p => ‖h p.1 - h p.2‖) ⟨(u, v), mem_product.mpr ⟨hu, hv⟩⟩
  obtain ⟨hx, hy⟩ := mem_product.mp hxy
  have hle (i : Z) (hi : i ∈ sq n) (j : Z) (hj : j ∈ sq n) : ‖h i - h j‖ ≤ ‖h x - h y‖ :=
    hmax (i, j) (mem_product.mpr ⟨hi, hj⟩)
  have hd := (norm_sub_pos_iff.mpr huv).trans_le (hle u hu v hv)
  let s := (n:ℝ) / ‖h x - h y‖
  have hs : 0 < s := div_pos (Nat.cast_pos.mpr hn) hd
  have hsn : s * ‖h x - h y‖ = n := div_mul_cancel₀ _ hd.ne'
  let f := fun i => s • h i
  have hdist (i j : Z) : ‖f i - f j‖ = s * ‖h i - h j‖ := by
    simp only [f, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  refine ⟨s, f, hs, hdist, ?_, ?_, x, hx, y, hy, (hdist x y).trans hsn⟩
  · intro i hi j hj z hz hK hd'
    rw [hdist, hdist, mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (hc i hi j hj z hz hK hd') hs.le
  · intro i hi j hj
    rw [hdist]
    exact (mul_le_mul_of_nonneg_left (hle i hi j hj) hs.le).trans_eq hsn

/-- A pair far apart in rank controls both ends of a diameter from the first endpoint. -/
private lemma pack_lower {M : Mesh G K n} {f : Z → P} (hC : 1 ≤ C) (hkn : 2*K ≤ n)
    (hc : PackControl M C f) (hd : ∃ x ∈ sq n, ∃ y ∈ sq n, ‖f x - f y‖ = (n:ℝ)) :
    ∀ z ∈ sq n, ∀ w ∈ sq n, (n:ℝ) ≤ ‖z-w‖ → (n:ℝ)/(2*C) ≤ ‖f z - f w‖ := by
  intro z hz w hw hzw
  have ha := pack_center_dist M hz hw hzw
  have hK : (K:ℝ) ≤ ‖M.a w - M.a z‖ := by
    have hk : (2:ℝ)*K ≤ n := by exact_mod_cast hkn
    linarith only [hk, ha]
  have hall (u : Z) (hu : u ∈ sq n) : ‖f u - f z‖ ≤ C * ‖f w - f z‖ := by
    apply hc z hz w hw u hu hK
    have hu' := norm_sub_le_of_le (mem_sq.mp (pack_center_mem M hu)) (mem_sq.mp (pack_center_mem M hz))
    push_cast at hu'
    linarith only [ha, hu', Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨x, hx, y, hy, hxy⟩ := hd
  have htri := norm_sub_le_norm_sub_add_norm_sub (f x) (f z) (f y)
  rw [norm_sub_rev (f z) (f y)] at htri
  rw [norm_sub_rev (f z) (f w), div_le_iff₀ (by linarith : 0 < 2*C)]
  linarith only [htri, hall x hx, hall y hy, hxy]

/-- Take the maximum displacement on each enlarged mesh square. For distinct mesh
indices, the separation of centers allows comparison with this maximum. -/
private lemma pack_radii {M : Mesh G K n} {f : Z → P} (hc : PackControl M C f)
    (hle : ∀ i ∈ sq n, ∀ j ∈ sq n, ‖f i - f j‖ ≤ (n:ℝ)) :
    ∃ D : Z → ℝ, (∀ i ∈ M.I, 0 ≤ D i ∧ D i ≤ (n:ℝ)) ∧
      (∀ i ∈ M.I, ∀ z ∈ sq n, ‖z-i‖ ≤ 2*(M.R i:ℝ)+1 → ‖f z - f i‖ ≤ D i) ∧
      (∀ i ∈ M.I, ∀ j ∈ M.I, i ≠ j → D i ≤ C * ‖f i - f j‖) := by
  have hmax : ∀ i ∈ M.I, ∃ u ∈ sq n, ‖u-i‖ ≤ 2*(M.R i:ℝ)+1 ∧
      ∀ z ∈ sq n, ‖z-i‖ ≤ 2*(M.R i:ℝ)+1 → ‖f z - f i‖ ≤ ‖f u - f i‖ := by
    intro i hi
    let A := (sq n).filter (fun z => ‖z-i‖ ≤ 2*(M.R i:ℝ)+1)
    have hiA : i ∈ A := mem_filter.mpr ⟨M.sub hi, by rw [sub_self, norm_zero]; positivity⟩
    obtain ⟨u, hu, humax⟩ := A.exists_max_image (fun z => ‖f z - f i‖) ⟨i, hiA⟩
    exact ⟨u, (mem_filter.mp hu).1, (mem_filter.mp hu).2,
      fun z hz hzi => humax z (mem_filter.mpr ⟨hz, hzi⟩)⟩
  choose! u hu hu' hmax' using hmax
  refine ⟨fun i => ‖f (u i) - f i‖,
    fun i hi => ⟨norm_nonneg _, hle _ (hu i hi) i (M.sub hi)⟩, hmax', ?_⟩
  intro i hi j hj hij
  obtain ⟨hK, hR⟩ := M.far i hi j hj hij
  rw [norm_sub_rev (f i) (f j)]
  apply hc i (M.sub hi) j (M.sub hj) (u i) (hu i hi) hK
  linarith only [hR, M.close i hi _ (hu i hi) (hu' i hi), norm_nonneg (M.a j - M.a i)]

end

/-- A quasisymmetric trace contains quadratically many separated marked points
in every sufficiently large rank square, after a common change of scale. -/
theorem packLemma (hm : MeshLemma) (hr : RowLemma) (hd : DiskLemma) (hb : ManyLemma) : PackLemma := by
  intro t ht
  obtain ⟨C, hC, K, hK, hqs⟩ := ht
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  obtain ⟨ε, hε, hmany⟩ := hb C hC
  obtain ⟨B, hB, hmesh⟩ := hm t.G t.zero t.cover K ε hε
  obtain ⟨δ, hδ, hcount⟩ := hmany B hB
  have hδC := div_pos hδ hC0
  refine ⟨δ/C, hδC, ?_⟩
  filter_upwards [hmesh, eventually_ge_atTop (2*K)] with n hmeshn hkn
  obtain ⟨M, htail⟩ := hmeshn
  have hn : 0 < n := by omega
  filter_upwards [pack_eventually M hn hqs] with m htrace
  let h := t.p m ∘ M.a
  obtain ⟨s, f, hs, hdist, hc, hle, hdiam⟩ := pack_normalize (h := h) hn htrace.1 htrace.2
  obtain ⟨D, hD, hlocal, hsep⟩ := pack_radii hc hle
  have hD0 (i : Z) (hi : i ∈ M.I) := (hD i hi).1
  have hrow := hr n M.I M.R M.pos M.cover f D ((n:ℝ)/(2*C)) (by positivity) hD0 hlocal
    (pack_lower hC hkn hc hdiam)
  have hdisk := hd C hC M.I f D n hn hD
    (fun i hi j hj => hle i (M.sub hi) j (M.sub hj)) hsep
  let J := M.I.filter (fun i => δ ≤ D i)
  have hJ : δ * (n:ℝ)^2 ≤ J.card := hcount n M.I M.R D hD0 hrow hdisk M.sub hn htail
  have hsub : J ⊆ M.I := filter_subset _ _
  have hsep' (i : Z) (hi : i ∈ J) (j : Z) (hj : j ∈ J) (hij : i ≠ j) :
      δ/C ≤ ‖f i - f j‖ := by
    rw [div_le_iff₀ hC0, mul_comm]
    exact le_trans (mem_filter.mp hi).2 (hsep i (hsub hi) j (hsub hj) hij)
  have hinj : Set.InjOn h ↑J := by
    intro i hi j hj he
    by_contra hij
    have hbound := hsep' i hi j hj hij
    rw [hdist, he, sub_self, norm_zero, mul_zero] at hbound
    exact hδC.not_ge hbound
  refine ⟨J.image h, s, hs, ?_, ?_, ?_⟩
  · rw [card_image_iff.mpr hinj]
    exact (mul_le_mul_of_nonneg_right (div_le_self hδ.le hC) (sq_nonneg _)).trans hJ
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    have hi' := M.sub (hsub hi)
    exact ⟨M.a i, pack_center_mem M hi', t.marks _ (M.near i hi').1, rfl⟩
  · intro x hx y hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
    rw [← hdist]
    exact ⟨hle i (M.sub (hsub hi)) j (M.sub (hsub hj)),
      fun hne => hsep' i hi j hj (fun hij => hne (congrArg h hij))⟩

end
end Four

/- Bounding the number of participating lines by bracketing a rank square. -/

namespace Four
noncomputable section
open Filter Topology

namespace Bracket

private def Between (p x q : P) : Prop :=
  p.1 < x.1 ∧ x.1 < q.1 ∧ q.2 < x.2 ∧ x.2 < p.2

private def Limit (f : Z → P) (p : ℕ → Z) (y : P) : Prop :=
  Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • (f (p n) - f 0)) atTop (𝓝 y)

private lemma joint_limit (t : Trace) (y : P) :
    ∃ p, (∀ n, t.m (p n) = true) ∧ Limit up p y ∧ Limit t.u p (t.L y) := by
  obtain ⟨⟨p, hm, hp⟩, hu⟩ := t.profile.2 (fun _ => 0) Nat.cast (fun _ => t.zero)
    tendsto_natCast_atTop_atTop y
  refine ⟨p, hm, ?_, hu p hp⟩
  simpa only [Limit, Trace.Goes, up_sub] using hp

/-- Choose endpoints bracketing the entire square in the `f` ranks. Their separation
in the complementary `g` ranks is at most linear, by simultaneous convergence. -/
private lemma endpoints (t : Trace) (f g : Z → P)
    (hf : ∀ i, ‖f i - f 0‖ ≤ t.B * ‖i‖)
    (h : ∀ y, ∃ p z, (∀ n, t.m (p n) = true) ∧ Limit f p y ∧ Limit g p z) :
    ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∃ p q : Z, t.m p = true ∧ t.m q = true ∧
      ‖g p - g q‖ ≤ (↑(C*n) : ℝ) ∧ ∀ i ∈ sq (2*n), Between (f p) (f i) (f q) := by
  let R := 2 * t.B
  obtain ⟨p, u, hmp, hfp, hgp⟩ := h (-(R+1), R+1)
  obtain ⟨q, v, hmq, hfq, hgq⟩ := h (R+1, -(R+1))
  unfold Limit at hfp hgp hfq hgq
  have hd : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • (g (p n) - g (q n))) atTop (𝓝 (u - v)) := by
    simpa only [← smul_sub, sub_sub_sub_cancel_right] using hgp.sub hgq
  obtain ⟨C, hC⟩ := exists_nat_gt ‖u - v‖
  refine ⟨C, ?_⟩
  have hpos : ∀ᶠ n : ℕ in atTop, (0 : ℝ) < n :=
    tendsto_natCast_atTop_atTop.eventually_gt_atTop _
  filter_upwards [hpos, hd.norm.eventually_le_const hC,
    hfp.fst_nhds.eventually_lt_const (neg_lt_neg (lt_add_one R)),
    hfp.snd_nhds.eventually_const_lt (lt_add_one R),
    hfq.fst_nhds.eventually_const_lt (lt_add_one R),
    hfq.snd_nhds.eventually_lt_const (neg_lt_neg (lt_add_one R))] with n hn hd hp₁ hp₂ hq₁ hq₂
  refine ⟨p n, q n, hmp n, hmq n, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_le_iff₀ hn,
      mul_comm] at hd
    rwa [Nat.cast_mul]
  · intro i hi
    have hle : ‖f i - f 0‖ ≤ (n : ℝ) * R := calc
      _ ≤ t.B * ‖i‖ := hf i
      _ ≤ t.B * ↑(2*n) := mul_le_mul_of_nonneg_left (mem_sq.mp hi) (zero_le_one.trans t.B1)
      _ = _ := by unfold R; push_cast; ring
    simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, max_le_iff,
      abs_le] at hle
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul,
      inv_mul_lt_iff₀ hn, lt_inv_mul_iff₀ hn, mul_neg] at hp₁ hp₂ hq₁ hq₂
    exact ⟨(sub_lt_sub_iff_right _).mp (hp₁.trans_le hle.1.1),
      (sub_lt_sub_iff_right _).mp (hle.1.2.trans_lt hq₁),
      (sub_lt_sub_iff_right _).mp (hq₂.trans_le hle.2.1),
      (sub_lt_sub_iff_right _).mp (hle.2.2.trans_lt hp₂)⟩

private def coords (T : Table) (i j : Slot) (p : P) : P :=
  up (T.rk i p, T.rk j p)

private def Ranks (t : Trace) (i j : Slot) (f : Z → P) (u : ℕ → P) : Prop :=
  ∀ m z, z ∈ sq m → t.m z = true → coords (t.T m) i j (t.p m z) = f z + u m

private lemma slot_le {T : Table} {i j k : Slot} {p q : P} {C : ℕ} (hk : k = i ∨ k = j)
    (h : ‖coords T i j p - coords T i j q‖ ≤ (C : ℝ)) :
    (T.rk k p - T.rk k q).natAbs ≤ C := by
  unfold coords at h
  rw [← up_sub, up_norm, Prod.norm_def, max_le_iff] at h
  simp only [Int.norm_eq_abs, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast,
    Nat.cast_le] at h
  rcases hk with rfl | rfl
  · exact h.1
  · exact h.2

open scoped Classical in
/-- Bracket in slots `i,j` and count actual lines in either of the other slots `a,b`
by the rank difference between the endpoints. -/
private lemma pair_bound {t : Trace} {i j a b : Slot} {f g : Z → P} {u v : ℕ → P}
    (hF : Ranks t i j f u) (hG : Ranks t a b g v) (hij : i < j)
    (hf : ∀ i, ‖f i - f 0‖ ≤ t.B * ‖i‖)
    (h : ∀ y, ∃ p z, (∀ n, t.m (p n) = true) ∧ Limit f p y ∧ Limit g p z) :
    ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∀ᶠ m : ℕ in atTop, ∀ S : Finset P,
      (∀ x ∈ S, ∃ i ∈ sq (2*n), t.m i = true ∧ x = t.p m i) →
      ∀ k : Slot, (k = a ∨ k = b) → (k < i ∨ j < k) →
        (((t.T m).F k).filter fun l => ∃ x ∈ S, Hits l x).card ≤ C*n := by
  obtain ⟨C, hC⟩ := endpoints t f g hf h
  refine ⟨C, ?_⟩
  filter_upwards [hC] with n hn
  obtain ⟨p, q, hmp, hmq, hd, hpq⟩ := hn
  have hin (z : Z) : ∀ᶠ m : ℕ in atTop, z ∈ sq m := by
    simp only [mem_sq]
    exact tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [hin p, hin q, eventually_ge_atTop (2*n)] with m hp hq hnm S hS k hk hout
  have inc (z : Z) (hz : z ∈ sq (2*n)) : z ∈ sq m :=
    mem_sq.mpr ((mem_sq.mp hz).trans (Nat.cast_le.mpr hnm))
  have hs : S ⊆ (t.T m).E := by
    intro x hx
    obtain ⟨z, hz, hmz, rfl⟩ := hS x hx
    exact (t.patch m z (inc z hz) hmz).1
  refine ((t.T m).bracket_count hij hout (t.patch m p hp hmp).1 (t.patch m q hq hmq).1
    S hs ?_).trans ?_
  · intro x hx
    have hx' : Between (coords (t.T m) i j (t.p m p)) (coords (t.T m) i j x)
        (coords (t.T m) i j (t.p m q)) := by
      obtain ⟨z, hz, hmz, rfl⟩ := hS x hx
      rw [hF m p hp hmp, hF m z (inc z hz) hmz, hF m q hq hmq]
      simpa only [Between, Prod.fst_add, Prod.snd_add, add_lt_add_iff_right] using hpq z hz
    simpa only [Between, coords, up, Int.cast_lt] using hx'
  · apply slot_le hk
    rwa [hG m p hp hmp, hG m q hq hmq, add_sub_add_right_eq_sub]

end Bracket

open Four.Bracket in
theorem bracketLemma : BracketLemma := by
  intro t
  have ab : Ranks t 0 1 up (fun m => up (t.ofst m)) := by
    intro m z hz hm
    exact (congrArg up (t.patch m z hz hm).2.1).trans (up_add ..)
  have cd : Ranks t 2 3 t.u t.orig := fun m z hz hm => (t.patch m z hz hm).2.2
  obtain ⟨C, hC⟩ := pair_bound ab cd (by decide) (by
    intro i
    rw [up_zero, sub_zero, up_norm]
    exact le_mul_of_one_le_left (norm_nonneg _) t.B1) (by
    intro y
    obtain ⟨p, hm, hp, hu⟩ := joint_limit t y
    exact ⟨p, t.L y, hm, hp, hu⟩)
  obtain ⟨D, hD⟩ := pair_bound cd ab (by decide) (by
    intro i
    simpa only [sub_zero] using t.hi i 0) (by
    intro y
    obtain ⟨z, rfl⟩ := t.profile.1.surjective y
    obtain ⟨p, hm, hp, hu⟩ := joint_limit t z
    exact ⟨p, z, hm, hu, hp⟩)
  refine ⟨max C D, ?_⟩
  filter_upwards [hC, hD] with n hc hd
  filter_upwards [hc, hd] with m hc' hd' S hS k
  have slots : ∀ k : Slot, ((k = 0 ∨ k = 1) ∧ k < 2) ∨ ((k = 2 ∨ k = 3) ∧ 1 < k) := by
    decide
  rcases slots k with ⟨hk, hlt⟩ | ⟨hk, hgt⟩
  · exact (hd' S hS k hk (.inl hlt)).trans (Nat.mul_le_mul_right n (le_max_right C D))
  · exact (hc' S hS k hk (.inr hgt)).trans (Nat.mul_le_mul_right n (le_max_left C D))

end
end Four

/- Restricting a table to a packed set of events and rescaling to unit-order spacing. -/
namespace Four
noncomputable section
open Finset Filter

/-- The line corresponding to `l` in the coordinates `p ↦ r • (p - a)`. -/
private def zoomLine (a : P) (r : ℝ) (l : P) : P :=
  (l.1, r * (l.2 + a.1 * l.1 - a.2))

private lemma zoom_hits (a : P) {r : ℝ} (hr : 0 < r) (l p : P) :
    Hits (zoomLine a r l) (r • (p - a)) ↔ Hits l p := by
  change r * (p.2 - a.2) = r * (l.2 + a.1 * l.1 - a.2) + r * (p.1 - a.1) * l.1 ↔
    p.2 = l.2 + p.1 * l.1
  rw [mul_assoc r (p.1 - a.1), ← mul_add, mul_right_inj' hr.ne']
  constructor <;> intro h <;> linarith

/-- A subset of the transformed lines is clean: every concurrence pulls back to a
concurrence at the inverse image of the point. -/
private lemma clean_zoom {L U : Finset P} (hL : Clean L) (a : P) {r : ℝ} (hr : 0 < r)
    (hU : U ⊆ L.image (zoomLine a r)) : Clean U := by
  classical
  constructor
  · intro l hl m hm h
    obtain ⟨l', hl', rfl⟩ := mem_image.mp (hU hl)
    obtain ⟨m', hm', rfl⟩ := mem_image.mp (hU hm)
    exact congrArg (zoomLine a r) (hL.1 hl' hm' h)
  · intro q
    let p := r⁻¹ • q + a
    have hp : r • (p - a) = q := by
      dsimp [p]
      rw [add_sub_cancel_right, smul_inv_smul₀ hr.ne']
    have hsub : U.filter (Hits · q) ⊆ (L.filter (Hits · p)).image (zoomLine a r) := by
      intro l hl
      obtain ⟨hlU, hit⟩ := mem_filter.mp hl
      obtain ⟨m, hm, rfl⟩ := mem_image.mp (hU hlU)
      rw [← hp] at hit
      exact mem_image.mpr ⟨m, mem_filter.mpr ⟨hm, (zoom_hits a hr m p).mp hit⟩, rfl⟩
    exact (card_le_card hsub).trans (card_image_le.trans (hL.2 p))

open scoped Classical in
/-- Keep exactly the events in `S` and only lines incident with one of these events,
then apply a translation and a positive dilation. Slopes do not change. -/
private lemma table_zoom {T : Table} {g : ℝ} (hT : T.Bands g) {S : Finset P} (hS : S ⊆ T.E)
    (a : P) {r : ℝ} (hr : 0 < r) :
    ∃ U : Table, U.E = S.image (fun p => r • (p - a)) ∧ U.Bands g ∧
      ∀ i, (U.F i).card ≤ ((T.F i).filter fun l => ∃ x ∈ S, Hits l x).card := by
  let F := fun i => ((T.F i).filter fun l => ∃ x ∈ S, Hits l x).image (zoomLine a r)
  have pull : ∀ i, ∀ l ∈ F i, ∃ m ∈ T.F i, zoomLine a r m = l := by
    intro i l hl
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hl
    exact ⟨m, (mem_filter.mp hm).1, rfl⟩
  refine ⟨⟨F, S.image (fun p => r • (p - a)), ?_, ?_, ?_⟩, rfl, ⟨?_, ?_⟩,
    fun _ => card_image_le⟩
  · apply clean_zoom T.clean a hr
    intro l hl
    obtain ⟨i, hi, hli⟩ := mem_biUnion.mp hl
    obtain ⟨m, hm, rfl⟩ := pull i l hli
    exact mem_image.mpr ⟨m, mem_biUnion.mpr ⟨i, hi, hm⟩, rfl⟩
  · intro i j hij l hl m hm
    obtain ⟨l', hl', rfl⟩ := pull i l hl
    obtain ⟨m', hm', rfl⟩ := pull j m hm
    exact T.ordered i j hij l' hl' m' hm'
  · intro p hp i
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
    obtain ⟨l, hl, hlq⟩ := T.hit q (hS hq) i
    exact ⟨zoomLine a r l, mem_image.mpr ⟨l, mem_filter.mpr ⟨hl, q, hq, hlq⟩, rfl⟩,
      (zoom_hits a hr l q).mpr hlq⟩
  · intro i l hl
    obtain ⟨m, hm, rfl⟩ := pull i l hl
    exact hT.1 i m hm
  · intro i j hij l hl m hm
    obtain ⟨l', hl', rfl⟩ := pull i l hl
    obtain ⟨m', hm', rfl⟩ := pull j m hm
    exact hT.2 i j hij l' hl' m' hm'

/-- A dense sequence with separated slope bands yields one whose events are
uniformly spaced on the scale of the family size. -/
theorem spaced (ht : TraceLemma) (hq : QSLemma) (hb : BracketLemma) (hp : PackLemma) :
    DenseBands → DenseSpaced := by
  rintro ⟨d, g, hd, hg, hseq⟩
  have huge : Huge (fun _ T => T.Bands g) := by
    refine ⟨fun _ _ _ => le_rfl, d, hd, ?_⟩
    intro N
    obtain ⟨n, hn, T, hbig, hbands⟩ := hseq N
    exact ⟨n, hn, T, hbands, hbig⟩
  obtain ⟨t, hbands⟩ := ht _ huge
  have hmid : ∀ m, (t.T m).Mid g := fun m =>
    ⟨(hbands m).1, (hbands m).2 1 2 (by decide)⟩
  obtain ⟨B, hbr⟩ := hb t
  obtain ⟨δ, hδ, hpack⟩ := hp t (hq g hg t hmid)
  -- One dilation constant suffices for both the number of lines and the spacing.
  obtain ⟨C, hC⟩ := exists_nat_ge (max (1 : ℝ) (max (B : ℝ) (3 / δ)))
  obtain ⟨hC1, hC'⟩ := max_le_iff.mp hC
  obtain ⟨hBC, hsep⟩ := max_le_iff.mp hC'
  have hCpos : 0 < C := Nat.cast_pos.mp (zero_lt_one.trans_le hC1)
  refine ⟨δ / (C : ℝ)^2, g, by positivity, hg, ?_⟩
  intro N
  obtain ⟨n, hn, hnB, hnP⟩ := ((eventually_ge_atTop (max N 1)).and (hbr.and hpack)).exists
  obtain ⟨hN, hn1⟩ := max_le_iff.mp hn
  obtain ⟨m, hm, hmB, S, s, hs, hcard, hS, hdist⟩ :=
    ((eventually_ge_atTop (2*n)).and (hnB.and hnP)).exists
  have hsub : S ⊆ (t.T m).E := by
    intro x hx
    obtain ⟨i, hi, hmark, rfl⟩ := hS x hx
    have him := mem_sq.mpr ((mem_sq.mp hi).trans (Nat.cast_le.mpr hm))
    exact (t.patch m i him hmark).1
  have hnpos : 0 < n := hn1
  have hne : 0 < (S.card : ℝ) := lt_of_lt_of_le (by positivity) hcard
  obtain ⟨a, ha⟩ := card_pos.mp (Nat.cast_pos.mp hne)
  have hr : 0 < (C : ℝ) * s := by positivity
  obtain ⟨U, hE, hband, hF⟩ := table_zoom (hbands m) hsub a hr
  refine ⟨C*n, hN.trans (Nat.le_mul_of_pos_left _ hCpos), U, ⟨?_, ?_⟩, hband, ?_⟩
  · intro i
    exact (hF i).trans ((hmB S hS i).trans (Nat.mul_le_mul_right n (Nat.cast_le.mp hBC)))
  · have hinj : Function.Injective (fun x : P => ((C : ℝ) * s) • (x - a)) :=
      fun _ _ h => sub_left_inj.mp (smul_right_injective P hr.ne' h)
    rw [hE, card_image_of_injective S hinj, Nat.cast_mul, mul_pow, ← mul_assoc,
      div_mul_cancel₀ _ (by positivity)]
    exact hcard
  · unfold Table.Spaced
    rw [hE]
    constructor
    · intro p hp
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
      rw [norm_smul, Real.norm_of_nonneg hr.le, mul_assoc, Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left (hdist x hx a ha).1 (by positivity)
    · intro p hp q hq hpq
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hq
      have hxy : x ≠ y := fun h => hpq (by rw [h])
      rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_of_nonneg hr.le, mul_assoc]
      exact ((div_le_iff₀ hδ).mp hsep).trans
        (mul_le_mul_of_nonneg_left ((hdist x hx y hy).2 hxy) (by positivity))

end
end Four

/- Reduction to bounded velocities with uniform angular and spatial gaps. -/
namespace Four

theorem reduction : DenseRaw → DenseSpaced := by
  have tr := traceLemma (lawLemma (plantLemma seedLemma)) (centerLemma macroLemma)
    (cocycleLemma macroLemma)
  exact (spaced tr qsLemma bracketLemma (packLemma meshLemma rowLemma diskLemma manyLemma)).comp
    (denseBands farLemma closeLemma (noCollapse tr qsLemma))

end Four
