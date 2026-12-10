import Submission.E773.ProjAtom5

/-! Real, supported quadratic-chirp approximants in the signed-root normalization. -/
noncomputable section
namespace E773
open Finset Complex
open scoped ComplexConjugate

/-- An expansion on the root box. Clipping outside the box is expressed by `Supported`. -/
def ChirpRep (Y : ℕ) (g : Wave) (B : ℝ) : Prop :=
  ∃ (k : ℕ) (c : Fin k → ℂ) (α β : Fin k → ℝ), (∑ i, ‖c i‖) ≤ B ∧
    ∀ z ∈ rootBox Y, g z = ∑ i, c i * chirp (α i) (β i) z

private lemma norm_c (a b : ℝ) (z : ℤ) : ‖chirp a b z‖ = 1 := norm_exp_ofReal_mul_I _

lemma ChirpRep.norm_le {Y : ℕ} {g : Wave} {B : ℝ} (h : ChirpRep Y g B)
    (hs : Supported Y g) (z : ℤ) : ‖g z‖ ≤ B := by
  obtain ⟨k,c,α,β,hc,hrep⟩ := h
  by_cases hz : z ∈ rootBox Y
  · rw [hrep z hz]
    exact (norm_sum_le ..).trans (by simpa only [norm_mul, norm_c, mul_one] using hc)
  · rw [hs z hz,norm_zero]; exact (sum_nonneg fun i _ ↦ norm_nonneg _).trans hc

private structure Phase where
  a : ℝ
  b : ℝ
  s : ℂ
  unit : ‖s‖ = 1

private def realD (t : Phase) (z : ℤ) : ℝ := (t.s * chirp t.a t.b z).re

private theorem neg_chirp (a b : ℝ) (z : ℤ) : conj (chirp a b z) = chirp (-a) (-b) z := by
  unfold chirp e; rw [← Complex.exp_conj, map_mul, conj_ofReal, conj_I]; congr 1
  push_cast; ring

private theorem phase_expand (t : Phase) (c : ℝ) (z : ℤ) :
    ((c * realD t z : ℝ) : ℂ) = (((c:ℂ)*t.s)/2)*chirp t.a t.b z +
      (((c:ℂ)*(conj t.s))/2)*chirp (-t.a) (-t.b) z := by
  have h := add_conj (t.s * chirp t.a t.b z)
  rw [map_mul, neg_chirp] at h
  unfold realD; push_cast at h ⊢
  linear_combination -(c:ℂ)/2*h

private lemma expansion_rep {Y n : ℕ} {B : ℝ} {g : Wave} (c : Fin n → ℝ) (j : Fin n → Phase)
    (hc : (∑ i, |c i|) ≤ B) (hg : ∀ z ∈ rootBox Y, g z = ((∑ i, c i * realD (j i) z : ℝ) : ℂ)) :
    ChirpRep Y g B := by
  let C (i : Fin (n+n)) : ℂ := Fin.addCases (fun i => ((c i:ℂ)*(j i).s)/2)
    (fun i => ((c i:ℂ)*(conj (j i).s))/2) i
  let α (i : Fin (n+n)) : ℝ := Fin.addCases (fun i => (j i).a) (fun i => -(j i).a) i
  let β (i : Fin (n+n)) : ℝ := Fin.addCases (fun i => (j i).b) (fun i => -(j i).b) i
  refine ⟨n+n,C,α,β,?_,?_⟩
  · rw [Fin.sum_univ_add]
    simp only [C,Fin.addCases_left,Fin.addCases_right,norm_div,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,Complex.norm_conj,Phase.unit,mul_one,Complex.norm_ofNat,← sum_div]
    linarith
  · intro z hz; rw [hg z hz, Complex.ofReal_sum, Fin.sum_univ_add]
    simp only [C,α,β,Fin.addCases_left,Fin.addCases_right,← sum_add_distrib]
    exact sum_congr rfl fun i _ => phase_expand ..

private theorem dual_to_flat {Y : ℕ} {w : Wave} {r : ℤ → ℝ} {D : ℝ}
    (hwr : ∀ z ∈ rootBox Y, w z = (r z : ℂ))
    (hdual : ∀ t : Phase, |∑ z ∈ rootBox Y, r z * realD t z| ≤ D) :
    Flat Y w (D/(rootN Y:ℝ)) := by
  intro α β
  let v : ℂ := ∑ z ∈ rootBox Y, w z * chirp α β z
  obtain ⟨s, hs, hmul⟩ : ∃ s : ℂ, ‖s‖ = 1 ∧ s*v = (‖v‖:ℂ) := by
    by_cases h : v=0
    · exact ⟨1, norm_one, by simp [h]⟩
    have hpos := norm_pos_iff.mpr h
    refine ⟨conj v / (‖v‖:ℂ), ?_, ?_⟩
    · simp [Complex.norm_real,h]
    · rw [div_mul_eq_mul_div, conj_mul']; field_simp
  have hh := hdual ⟨α,β,s,hs⟩
  have h_eq : (s*v).re = ∑ z ∈ rootBox Y, r z * realD ⟨α,β,s,hs⟩ z := by
    dsimp only [v]; rw [Finset.mul_sum, Complex.re_sum]
    refine sum_congr rfl fun z hz => ?_
    rw [hwr z hz, mul_left_comm]; exact Complex.re_ofReal_mul _ _
  rw [← h_eq,hmul,ofReal_re,abs_of_nonneg (norm_nonneg _)] at hh
  change ‖v / (rootN Y : ℂ)‖ ≤ _
  rw [norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right hh (Nat.cast_nonneg _)

/-- A finite-budget real approximant. Both squared masses are bounded by the
input mass in the same root normalization, and flatness tests all real phases. -/
theorem exists_chirp_approx {Y : ℕ} {f : Wave} {B : ℝ} (hB : 0 < B)
    (hf : ∀ z ∈ rootBox Y, (f z).im = 0) :
    ∃ g : Wave, Supported Y g ∧ (∀ z, (g z).im=0) ∧ ChirpRep Y g B ∧
      massSq Y g ≤ massSq Y f ∧ massSq Y (f-g) ≤ massSq Y f ∧ Flat Y (f-g) (massSq Y f / B) := by
  obtain ⟨n,j,c,hc,hg,hh,hd⟩ := ProjAtom5.exists_real_finset_sum (rootBox Y) realD hB (C:=1)
    (fun t z _ => (Complex.abs_re_le_norm _).trans (by rw [norm_mul,t.unit,norm_c,mul_one]))
    (fun z => (f z).re)
  let G (z : ℤ) : ℝ := ∑ i, c i * realD (j i) z
  let R (z : ℤ) : ℝ := (f z).re-G z
  let g : Wave := fun z => if z ∈ rootBox Y then (G z:ℂ) else 0
  have hrep (z : ℤ) (hz : z ∈ rootBox Y) : g z = (G z:ℂ) := if_pos hz
  have hfr (z : ℤ) (hz : z ∈ rootBox Y) : f z = ((f z).re:ℂ) := Complex.ext rfl (by simpa only [Complex.ofReal_im] using hf z hz)
  have hr (z : ℤ) (hz : z ∈ rootBox Y) : (f-g) z = (R z:ℂ) := by
    simp only [Pi.sub_apply,hrep z hz,R,Complex.ofReal_sub]; rw [← hfr z hz]
  have hs (w : Wave) (u : ℤ → ℝ) (h : ∀ z ∈ rootBox Y, w z = (u z:ℂ)) :
      massSq Y w = (∑ z ∈ rootBox Y, u z ^ 2) / (rootN Y:ℝ) := by
    unfold massSq; congr 1; exact sum_congr rfl fun z hz => by simp [h z hz, Complex.norm_real,sq_abs]
  refine ⟨g, (fun z hz => if_neg hz), (by intro z; by_cases hz : z ∈ rootBox Y <;> simp [g,hz]), expansion_rep c j hc hrep, ?_, ?_, ?_⟩
  · rw [hs g G hrep,hs f _ hfr]; exact div_le_div_of_nonneg_right hg (Nat.cast_nonneg _)
  · rw [hs (f-g) R hr,hs f _ hfr]; exact div_le_div_of_nonneg_right hh (Nat.cast_nonneg _)
  · rw [hs f _ hfr, div_right_comm]; exact dual_to_flat hr hd

end E773
