import Submission.RadiusExceptional
import Submission.RadiusGeometry
import Submission.GridSubset

/-! # Finite energy bound for the exceptional complementary-circle relation

Off-diagonal pairs of squared site parameters give nonsingular Möbius codes,
each of multiplicity at most two. We charge these codes to the angular grid and
retain all diagonal contributions to the energy. Scaling back to the original
circles and undoing coordinate-wise squaring costs at most `8²` in the energy.
-/

namespace Erdos104.RadiusExceptional

noncomputable section
open Finset AngularGrid ExceptionalMobius

/- Polynomial trace estimate

The chart and chain lemmas are exactly those of `AngularGrid`. In a cell with `B`
points, tag each heavy curve by just `D+1` of those points, not by its entire
trace. Distinct curves receive distinct tags, so the heavy contribution is at
most `B^(D+1) * B` rather than `2^B * B`. We record this strengthened bound
locally so this module also works with the original version of `sum_trace_bound`.
-/
section PolynomialTrace
open private chartTrace encode encode_inj mem_chartTrace rank_lt_card real_equation
  bilinear_chain_cover chart_inter_card_le coord trace_le_chart from Submission.AngularGrid

private lemma exceptionalChartCount (B : Finset ℝ) (H : Finset MobCode) (b : ℕ) (hb : 0 < b)
    (hd : ∀ h ∈ H, h.a*h.b+h.c ≠ 0) :
    ∑ h ∈ H, (chartTrace B h).card ≤ H.card * (3 * (2 * (B.card/b+1))) * 2 +
      (B.card/b+1)^2 * ((b^2)^(2+1)*b^2) := by
  classical
  let T (h : MobCode) := (chartTrace B h).image (encode B)
  have hcount (h : MobCode) : (chartTrace B h).card = (T h).card :=
    (card_image_of_injOn ((encode_inj B).mono (fun _ hp ↦ (mem_chartTrace.mp hp).1))).symm
  simp_rw [hcount]
  apply gridIncidence_rank_subset_bound B.card b hb H T 2 3
  · intro h _ i hi; obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    obtain ⟨h1,h2⟩ := mem_product.mp (mem_chartTrace.mp hp).1
    exact ⟨rank_lt_card h1,rank_lt_card h2⟩
  · intro h _
    obtain ⟨l,m,n,r,hn,he⟩ := real_equation h
    exact bilinear_chain_cover B (chartTrace B h) hn (fun p hp ↦ he _ _ (mem_chartTrace.mp hp).2)
  · intro h hh k _ hne
    let S := chartTrace B h ∩ chartTrace B k
    have hsub : T h ∩ T k ⊆ S.image (encode B) := by
      intro i hi
      obtain ⟨h1,h2⟩ := mem_inter.mp hi
      obtain ⟨p,hp,rfl⟩ := mem_image.mp h1
      obtain ⟨q,hq,heq⟩ := mem_image.mp h2
      obtain rfl := encode_inj B (mem_chartTrace.mp hq).1 (mem_chartTrace.mp hp).1 heq
      exact mem_image_of_mem _ (mem_inter.mpr ⟨hp,hq⟩)
    exact (card_le_card hsub).trans (card_image_le.trans (chart_inter_card_le B hne (hd h hh)))

private theorem exceptionalTraceCount (A : Finset ℂ) (H : Finset MobCode) (b : ℕ) (hb : 0 < b)
    (hA : ∀ z ∈ A, ‖z‖ = 1) (hd : ∀ h ∈ H, h.a*h.b+h.c ≠ 0) :
    ∑ h ∈ H, (trace A h).card ≤ 2 * H.card + H.card * (3 * (2 * (A.card/b+1))) * 2 +
      (A.card/b+1)^2 * ((b^2)^(2+1)*b^2) := by
  classical
  let B := A.image coord
  have hB : B.card ≤ A.card := card_image_le
  calc
    _ ≤ ∑ h ∈ H, (2 + (chartTrace B h).card) := sum_le_sum fun h hh ↦ trace_le_chart A h hA (hd h hh)
    _ = 2 * H.card + ∑ h ∈ H, (chartTrace B h).card := by simp [sum_add_distrib,Nat.mul_comm]
    _ ≤ 2 * H.card + (H.card * (3 * (2 * (B.card/b+1))) * 2 + (B.card/b+1)^2 * ((b^2)^(2+1)*b^2)) :=
      Nat.add_le_add_left (exceptionalChartCount B H b hb hd) _
    _ ≤ _ := by simp only [Nat.add_assoc]; gcongr

end PolynomialTrace

/-- Extract the family of composition codes, keeping the diagonal term separate. -/
private lemma square_composition_energy (A U : Finset ℂ) (R S : ℂ)
    (hu : ∀ u ∈ U, u ≠ 0) (hR : R ≠ 0) (hS : S ≠ 0) (hne : R ^ 2 ≠ S ^ 2) :
    ∃ H : Finset MobCode, H.card ≤ U.card ^ 2 ∧ (∀ h ∈ H, h.a * h.b + h.c ≠ 0) ∧
      (squareEdges R S A U).card ^ 2 ≤
        A.card * (U.card * A.card + 2 * ∑ h ∈ H, (trace A h).card) := by
  classical
  let c (p : ℂ × ℂ) := comp R S p.1 p.2
  let H := U.offDiag.image c
  have hH : H.card ≤ U.card ^ 2 := calc
    _ ≤ U.offDiag.card := card_image_le
    _ ≤ (U ×ˢ U).card := card_le_card fun _ hp ↦
      mem_product.mpr ⟨(mem_offDiag.mp hp).1, (mem_offDiag.mp hp).2.1⟩
    _ = U.card ^ 2 := by rw [card_product, sq]
  refine ⟨H, hH, ?_, ?_⟩
  · intro h hh
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hh
    obtain ⟨hp, hq, hd⟩ := mem_offDiag.mp hp
    exact comp_det_ne hR hS (hu _ hp) (hu _ hq) hd hne
  let T (p : ℂ × ℂ) := trace A (c p)
  have ht : RelEnergy.traceTotal U T ≤ 2 * ∑ h ∈ H, (trace A h).card := by
    have hf : ∀ u ∈ U.offDiag, c u ∈ H := fun u hu ↦ mem_image_of_mem _ hu
    rw [RelEnergy.traceTotal, mul_sum, ← sum_fiberwise_of_maps_to hf]
    apply sum_le_sum
    intro h _
    calc
      _ = ∑ _u ∈ U.offDiag.filter (c · = h), (trace A h).card := by
        apply sum_congr rfl
        intro u hu'
        dsimp only [T]
        rw [(mem_filter.mp hu').2]
      _ ≤ _ := by
        simpa using Nat.mul_le_mul_right (trace A h).card (comp_fiber U R S hR hS h)
  let F (u t : ℂ) := A.filter (rel R S u t)
  have he : (squareEdges R S A U).card = RelEnergy.triples A U F :=
    RelEnergy.card_edges_eq_triples A U A (fun t u x ↦ rel R S u t x)
  rw [he]
  apply le_trans _ (Nat.mul_le_mul_left _ (Nat.add_le_add_left ht _))
  suffices h : (RelEnergy.triples A U F)^2 ≤
      A.card * (U.card * A.card * 1^2 + 1 * RelEnergy.traceTotal U T) by simpa using h
  apply RelEnergy.sq_triples_le A U F T 1 1
  · intro u hu' t _
    apply card_le_one.mpr
    intro x hx y hy
    exact rel_unique (hu _ hu') hne (mem_filter.mp hx).2 (mem_filter.mp hy).2
  · intro u hu' x
    apply card_le_one.mpr
    intro t ht' s hs
    exact rel_unique (hu _ hu') hne (rel_comm.mp (mem_filter.mp (mem_filter.mp ht').2).2)
      (rel_comm.mp (mem_filter.mp (mem_filter.mp hs).2).2)
  · intro p hp t _ w hw
    obtain ⟨hx, hy⟩ := mem_product.mp hw
    obtain ⟨hx, hx'⟩ := mem_filter.mp hx
    obtain ⟨hy, hy'⟩ := mem_filter.mp hy
    exact mem_trace.mpr ⟨mem_product.mpr ⟨hx, hy⟩,
      comp_rel hR hS (mem_offDiag.mp hp).2.2 hx' hy'⟩

/-- Apply the polynomial trace estimate to the squared parameters.  Here the
actual exponent needed on `b` in the error term is only nine. -/
private lemma square_energy_of_grid (A U : Finset ℂ) (R S : ℂ) {n b : ℕ}
    (hn : 1 ≤ n) (hA : A.card ≤ n) (hU : U.card ≤ n) (hu : ∀ u ∈ U, u ≠ 0)
    (hR : R ≠ 0) (hS : S ≠ 0) (hne : R ^ 2 ≠ S ^ 2)
    (hgrid : ∀ H : Finset MobCode, (∀ h ∈ H, h.a * h.b + h.c ≠ 0) →
      ∑ h ∈ H, (trace A h).card ≤ 2 * H.card + H.card * (3 * (2 * (A.card / b + 1))) * 2 +
        (A.card / b + 1)^2 * b^8) :
    b * (squareEdges R S A U).card ^ 2 ≤ 24 * n^4 + 37 * b^9 * n^3 := by
  obtain ⟨H, hH, hd, he⟩ := square_composition_energy A U R S hu hR hS hne
  have hc : H.card ≤ n^2 := hH.trans (Nat.pow_le_pow_left hU 2)
  let q := A.card / b + 1
  have hq : q ≤ 2*n := by
    dsimp [q]; have := Nat.div_le_self A.card b; omega
  have hbq : b*q ≤ n+b := by
    apply le_trans _ (Nat.add_le_add_right hA b)
    simpa [q, Nat.mul_add] using Nat.add_le_add_right (Nat.mul_div_le A.card b) b
  have hb9 : b ≤ b^9 := Nat.le_pow (by decide)
  calc
    b * (squareEdges R S A U).card ^ 2 ≤
        b * (n * (n*n + 2 * (2*n^2 + n^2 * (3 * (2*q)) * 2 + q^2 * b^8))) := by
      apply Nat.mul_le_mul_left
      apply he.trans
      have ht := hgrid H hd
      apply Nat.mul_le_mul hA
      apply Nat.add_le_add (Nat.mul_le_mul hU hA)
      apply Nat.mul_le_mul_left
      exact ht.trans (by dsimp only [q]; gcongr)
    _ = 5*b*n^3 + 24*(b*q)*n^3 + 2*q^2*b^9*n := by ring
    _ ≤ 5*b*n^3 + 24*(n+b)*n^3 + 2*(2*n)^2*b^9*n := by gcongr
    _ = 24*n^4 + (29*b + 8*b^9)*n^3 := by ring
    _ ≤ 24*n^4 + (29*b^9 + 8*b^9)*n^3 := by gcongr
    _ = _ := by ring

open private common_radius unitImage norm_unitImage card_le_edges from Submission.RadiusExceptional

private lemma triples_energy_of_grid (A B : Finset ℂ) {r : ℝ} {n b : ℕ}
    (hr : 0 < r) (hn : 1 ≤ n) (hA : A.card ≤ n) (hB : B.card ≤ n)
    (hnorm : ∀ x ∈ A, ‖x‖ = r)
    (hP : ∀ p ∈ B, p ≠ 0 ∧ ‖p‖ ≠ r ∧ p * star p + (r : ℂ)^2 = 2)
    (hgrid : ∀ (X : Finset ℂ) (H : Finset MobCode), (∀ z ∈ X, ‖z‖ = 1) →
      (∀ h ∈ H, h.a * h.b + h.c ≠ 0) →
      ∑ h ∈ H, (trace X h).card ≤ 2 * H.card + H.card * (3 * (2 * (X.card / b + 1))) * 2 +
        (X.card / b + 1)^2 * b^8) :
    b * (RadiusGeometry.triples ((r : ℂ)^2) A B).card ^ 2 ≤ 1536 * n^4 + 2368 * b^9 * n^3 := by
  classical
  obtain ⟨s, hs, hrs, hnormB⟩ := common_radius hr hP
  have hdiff : r^2 ≠ s^2 := fun h ↦ hrs ((sq_eq_sq₀ hr.le hs.le).mp h)
  let X := unitImage A r
  let U := unitImage B s
  let X' := X.image (·^2)
  let U' := U.image (·^2)
  let R : ℂ := ↑(r^2)
  let S : ℂ := ↑(s^2)
  have hRS : R^2 ≠ S^2 := by
    intro h
    change (↑(r^2) : ℂ)^2 = (↑(s^2) : ℂ)^2 at h
    norm_cast at h
    exact hdiff ((sq_eq_sq₀ (sq_nonneg r) (sq_nonneg s)).mp h)
  have hunit : ∀ z ∈ X', ‖z‖ = 1 := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    rw [norm_pow, norm_unitImage hr hnorm hx, one_pow]
  have hnonzero : ∀ u ∈ U', u ≠ 0 := by
    intro u hu
    obtain ⟨e, he, rfl⟩ := mem_image.mp hu
    apply pow_ne_zero
    exact norm_pos_iff.mp ((norm_unitImage hs hnormB he).symm ▸ zero_lt_one)
  have hsq := square_energy_of_grid X' U' R S hn
    (card_image_le.trans (card_image_le.trans hA)) (card_image_le.trans (card_image_le.trans hB))
    hnonzero (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hr.ne'))
    (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hs.ne')) hRS (fun H ↦ hgrid X' H hunit)
  have hlift : (RadiusGeometry.triples ((r : ℂ)^2) A B).card ≤ 8 * (squareEdges R S X' U').card :=
    (card_le_edges A B hr hs hdiff hnormB (fun p hp ↦ (hP p hp).2.2)).trans (edges_le R S X U)
  calc
    _ ≤ b * (8 * (squareEdges R S X' U').card)^2 :=
      Nat.mul_le_mul_left b (Nat.pow_le_pow_left hlift 2)
    _ = 64 * (b * (squareEdges R S X' U').card ^ 2) := by ring
    _ ≤ 64 * (24 * n^4 + 37 * b^9 * n^3) := Nat.mul_le_mul_left 64 hsq
    _ = _ := by ring

/-- Uniform constant for the exceptional-site energy estimate. -/
def energyK : ℕ := 2368

/-- Sharper form specific to the exceptional branch: three marked points determine
a nonsingular composition, so the grid error grows only as `b^9` after charging. -/
theorem energy_bound_ninth (A B : Finset ℂ) {r : ℝ} {n : ℕ}
    (hr : 0 < r) (hn : 1 ≤ n) (hA : A.card ≤ n) (hB : B.card ≤ n)
    (hnorm : ∀ x ∈ A, ‖x‖ = r)
    (hP : ∀ p ∈ B, p ≠ 0 ∧ ‖p‖ ≠ r ∧ p * star p + (r : ℂ)^2 = 2)
    (b : ℕ) (hb : 0 < b) :
    b * (RadiusGeometry.triples ((r : ℂ)^2) A B).card ^ 2 ≤ 1536 * n^4 + 2368 * b^9 * n^3 := by
  apply triples_energy_of_grid A B hr hn hA hB hnorm hP
  intro X H hu hd
  apply (exceptionalTraceCount X H b hb hu hd).trans_eq
  ring

set_option exponentiation.threshold 261 in
/-- Single-configuration energy bound for nonzero exceptional third sites off the
source circle. This uses the same exponent `261` as the regular branch. -/
theorem energy_bound (A B : Finset ℂ) {r : ℝ} {n : ℕ}
    (hr : 0 < r) (hn : 1 ≤ n) (hA : A.card ≤ n) (hB : B.card ≤ n)
    (hnorm : ∀ x ∈ A, ‖x‖ = r)
    (hP : ∀ p ∈ B, p ≠ 0 ∧ ‖p‖ ≠ r ∧ p * star p + (r : ℂ)^2 = 2)
    (b : ℕ) (hb : 0 < b) :
    b * (RadiusGeometry.triples ((r : ℂ)^2) A B).card ^ 2 ≤
      energyK * n^4 + energyK * b^261 * n^3 := by
  apply (energy_bound_ninth A B hr hn hA hB hnorm hP b hb).trans
  apply Nat.add_le_add (Nat.mul_le_mul_right _ (by decide))
  apply Nat.mul_le_mul_right
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb (by decide))

end
end Erdos104.RadiusExceptional
