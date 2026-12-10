import Submission.RadiusIncidence
import Submission.RadiusGeometry
import Submission.RelEnergy

/-! # Subquadratic triple count for regular off-circle sites

Encode each complex label as a `Site` without changing the triple count. Symmetry of
`RadiusPair.F` bounds both degrees of each site's relation by two, and the uniform
trace estimate supplies the remaining input to the incidence energy bound.
-/

namespace Erdos104.RadiusRegular

open Finset Filter Asymptotics RadiusPair

/-- On the encoded finset, projection to the label is a bijection onto `B`. -/
private lemma exists_sites {r : ℝ} (hr : 0 < r) (B : Finset ℂ)
    (hB : ∀ p ∈ B, p ≠ 0 ∧ ‖p‖ ≠ r) :
    ∃ S : Finset Site, S.image Site.p = B ∧ Set.InjOn Site.p S ∧
      ∀ s ∈ S, s.R = (r : ℂ)^2 ∧ s.P = star s.p := by
  classical
  let f (p : B) : Site :=
    ⟨(r : ℂ)^2, p.val, star p.val, pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr.ne'),
      (hB p p.property).1, (sub_ne_zero.mp (RadiusGeometry.off_factor hr (hB p p.property).2)).symm⟩
  refine ⟨B.attach.image f, ?_, ?_, ?_⟩
  · rw [image_image]
    exact attach_image_val
  · intro s hs t ht he
    obtain ⟨x, _, rfl⟩ := mem_image.mp hs
    obtain ⟨y, _, rfl⟩ := mem_image.mp ht
    exact congrArg f (Subtype.ext he)
  · intro s hs
    obtain ⟨p, _, rfl⟩ := mem_image.mp hs
    exact ⟨rfl, rfl⟩

private lemma card_triples_eq {R : ℂ} (A B : Finset ℂ) (S : Finset Site)
    (him : S.image Site.p = B) (hinj : Set.InjOn Site.p S)
    (hdata : ∀ s ∈ S, s.R = R ∧ s.P = star s.p) :
    (RadiusGeometry.triples R A B).card = RelEnergy.triples A S (Site.row A) := by
  classical
  calc
    _ = RelEnergy.triples A B (fun p x ↦ A.filter (fun y ↦ F R p (star p) x y = 0)) :=
      RelEnergy.card_edges_eq_triples A B A (fun x p y ↦ F R p (star p) x y = 0)
    _ = _ := by
      rw [← him]
      unfold RelEnergy.triples
      apply sum_congr rfl
      intro x _
      rw [sum_image hinj]
      apply sum_congr rfl
      intro s hs
      apply congrArg Finset.card
      ext y
      simp only [Site.row, mem_filter, (hdata s hs).1, (hdata s hs).2,
        F_swap R s.p (star s.p) x y]

/-- Columns outside `A` are empty; inside `A` the reflected column lies in the row. -/
private lemma col_le_two (A : Finset ℂ) (s : Site) (hnz : ∀ x ∈ A, x ≠ 0) (x : ℂ) :
    (A.filter (x ∈ Site.row A s ·)).card ≤ 2 := by
  classical
  by_cases hx : x ∈ A
  · apply (card_le_card (t := Site.row A s x) ?_).trans (s.row_le_two A (hnz x hx))
    intro z hz
    obtain ⟨hz, hxz⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hz, (F_swap ..).trans (mem_filter.mp hxz).2⟩
  · simp [Site.row, hx]

open scoped Classical in
/-- After multiplying by the block size `b`, the cubic coefficient is absolute;
all terms still depending on `b` can be charged to `n²`. -/
private lemma traceTotal_isLittleO (A : ℕ → Finset ℂ) (S : ℕ → Finset Site)
    (hA : ∀ n, (A n).card ≤ n) (hS : ∀ n, (S n).card ≤ n)
    (hc : ∀ n, Chart (A n)) (hnz : ∀ n, ∀ x ∈ A n, x ≠ 0)
    (hD : ∀ n, ∀ s ∈ S n, ∀ t ∈ S n, s.R = t.R)
    (hP : ∀ n, ∀ s ∈ S n, s.p * s.P + s.R ≠ 2) (hi : ∀ n, Set.InjOn Site.p (S n)) :
    (fun n ↦ (RelEnergy.traceTotal (S n) (Site.trace (A n)) : ℝ))
      =o[atTop] (fun n : ℕ ↦ (n : ℝ)^3) := by
  let C : ℕ := 128 * 9216 * 128
  apply isLittleO_cube_of_mul_bound _ C
  intro b hb
  let H := (b^2)^129*b^2
  refine ⟨16*b + C*b + 512*b*H, ?_⟩
  intro n hn
  let q := (A n).card / b + 1
  have hq : q ≤ 2*n := by
    dsimp only [q]
    have := Nat.div_le_self (A n).card b
    have := hA n
    omega
  have hbq : b*q ≤ n+b := by
    apply le_trans _ (Nat.add_le_add_right (hA n) b)
    simpa [q, Nat.mul_add] using Nat.add_le_add_right (Nat.mul_div_le (A n).card b) b
  have ht := Site.trace_total (hc n) (hnz n) (S n) b hb (hD n) (hP n) (hi n)
  calc
    b * RelEnergy.traceTotal (S n) (Site.trace (A n)) ≤
        b * (4*(S n).card*((A n).card*4) + 128*((S n).card^2*(q*9216)*128 + q^2*H)) :=
      Nat.mul_le_mul_left _ ht
    _ ≤ b * (4*n*(n*4) + 128*(n^2*(q*9216)*128 + q^2*H)) := by
      gcongr <;> first | exact hS n | exact hA n
    _ = 16*b*n^2 + C*n^2*(b*q) + 128*b*q^2*H := by dsimp only [C]; ring
    _ ≤ 16*b*n^2 + C*n^2*(n+b) + 128*b*(2*n)^2*H := by gcongr
    _ = _ := by ring

/-- The regular, nonzero off-circle labels contribute `o(n²)` ordered triples. -/
theorem triples_isLittleO (A B : ℕ → Finset ℂ) (r : ℕ → ℝ)
    (hr : ∀ n, 0 < r n) (hA : ∀ n, (A n).card ≤ n) (hB : ∀ n, (B n).card ≤ n)
    (hc : ∀ n, RadiusPair.Chart (A n)) (hNorm : ∀ n, ∀ x ∈ A n, ‖x‖ = r n)
    (hP : ∀ n, ∀ p ∈ B n, p ≠ 0 ∧ ‖p‖ ≠ r n ∧ p * star p + (r n : ℂ)^2 ≠ 2) :
    (fun n ↦ ((RadiusGeometry.triples ((r n : ℂ)^2) (A n) (B n)).card : ℝ))
      =o[atTop] (fun n : ℕ ↦ (n : ℝ)^2) := by
  classical
  choose S him hinj hdata using fun n ↦ exists_sites (hr n) (B n)
    (fun p hp ↦ ⟨(hP n p hp).1, (hP n p hp).2.1⟩)
  have hS n : (S n).card ≤ n := by
    rw [← card_image_of_injOn (hinj n), him n]
    exact hB n
  have hnz n x (hx : x ∈ A n) : x ≠ 0 :=
    norm_pos_iff.mp ((hr n).trans_eq (hNorm n x hx).symm)
  have hreg n s (hs : s ∈ S n) : s.p * s.P + s.R ≠ 2 := by
    have hp : s.p ∈ B n := him n ▸ mem_image_of_mem Site.p hs
    rw [(hdata n s hs).2, (hdata n s hs).1]
    exact (hP n s.p hp).2.2
  have hcount n := card_triples_eq (A n) (B n) (S n) (him n) (hinj n) (hdata n)
  simp_rw [hcount]
  refine RelEnergy.triples_isLittleO A S (fun n ↦ Site.row (A n)) (fun n ↦ Site.trace (A n))
    2 2 hA hS (fun n s _ x hx ↦ s.row_le_two (A n) (hnz n x hx))
    (fun n s _ x ↦ col_le_two (A n) s (hnz n) x) ?_ ?_
  · intro n u _ x hx w hw
    exact mem_biUnion.mpr ⟨x, hx, hw⟩
  · exact traceTotal_isLittleO A S hA hS hc hnz
      (fun n s hs t ht ↦ (hdata n s hs).1.trans (hdata n t ht).1.symm) hreg hinj

end Erdos104.RadiusRegular
