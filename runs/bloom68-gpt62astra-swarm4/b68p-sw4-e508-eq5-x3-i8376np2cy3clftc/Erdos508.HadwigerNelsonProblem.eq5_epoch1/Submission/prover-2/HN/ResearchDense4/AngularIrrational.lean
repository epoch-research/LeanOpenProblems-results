import Submission.HN.ResearchDense4.AngularBinary
import Mathlib.NumberTheory.Niven
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Baire.LocallyCompactRegular


namespace HN4.Angular
open Set Filter Real
open scoped Topology
noncomputable section


theorem dense_full_good_orbits (g : Circle) {G : Set Circle} (ho : IsOpen G) (hd : Dense G) :
    Dense {x : Circle | ∀ n : ℤ, g^n*x ∈ G} := by
  have h := dense_iInter_of_isOpen (ι := ℤ) (f := fun n => (Homeomorph.mulLeft (g^n)) ⁻¹' G)
    (fun _ => ho.preimage (Homeomorph.mulLeft _).continuous) fun n => dense_preimage _ hd
  exact h.mono fun _ hx n => mem_iInter.mp hx n


theorem no_dense_even_flip (g : Circle) (hg : DenseRange (fun n : ℕ => (g^2)^n))
    (T : BinaryTrace (Homeomorph.mulLeft g)) : False := by
  obtain ⟨x,hx⟩ := T.switch_orbit
  have H (n : ℕ) : (g^2)^n*x ∈ closure (T.s false) := by
    induction n with
    | zero => simpa using hx 0 false
    | succ n ih =>
      have h := T.advance true (T.advance false ih)
      change g*(g*((g^2)^n*x)) ∈ closure (T.s false) at h
      rw [pow_succ',pow_two,mul_assoc,mul_assoc]; simpa only [pow_two] using h
  have D := (Homeomorph.mulRight x).surjective.denseRange.comp hg (Homeomorph.mulRight x).continuous
  have hd : Dense (T.s false) := fun y =>
    closure_minimal (range_subset_iff.mpr H) isClosed_closure (D y)
  obtain ⟨z,hz,hz'⟩ := (hd.inter_of_isOpen_left (dense_preimage (Homeomorph.mulLeft g) hd) (T.opened false)).nonempty
  exact T.flip false z hz hz'


def chordAngle := Real.arccos (5/6)
lemma cos_chordAngle : Real.cos chordAngle = 5/6 := Real.cos_arccos (by norm_num) (by norm_num)
lemma irrational_chordAngle : Irrational (chordAngle / π) := by
  rintro ⟨q,hq⟩
  have H : chordAngle = (q:ℝ)*π := (div_eq_iff pi_ne_zero).mp hq.symm
  have h := niven ⟨q,H⟩ ⟨5/6,by norm_num [cos_chordAngle]⟩
  norm_num [cos_chordAngle] at h

lemma dense_chord_even : DenseRange (fun n : ℕ => ((Circle.exp chordAngle)^2)^n) := by
  apply denseRange_zpow_iff_pow.mp
  have H : Irrational ((2*chordAngle)/(2*π)) := by
    rw [mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]; exact irrational_chordAngle
  have hd := AddCircle.denseRange_zsmul_coe_iff.mpr H
  have K := AddCircle.homeomorphCircle'.surjective.denseRange.comp hd AddCircle.homeomorphCircle'.continuous
  convert K using 1
  funext n
  change (Circle.exp chordAngle^2)^(n : ℤ) = AddCircle.homeomorphCircle' (n • ((2*chordAngle:ℝ) : AddCircle (2*π)))
  rw [← AddCircle.coe_zsmul,AddCircle.homeomorphCircle'_apply_mk,Circle.exp_zsmul]
  congr 1
  simp only [two_mul,Circle.exp_add,pow_two]

lemma big_chord_distance (p A : Plane) (hA : ‖A‖^2 = 3) (u : Circle) :
    dist (p+A*↑u) (p+A*↑(Circle.exp chordAngle*u)) = 1 := by
  let g := Circle.exp chordAngle
  have hre : (g:ℂ).re = 5/6 := (Complex.exp_ofReal_mul_I_re _).trans cos_chordAngle
  have hn := Circle.normSq_coe g
  simp only [Complex.normSq_apply] at hn
  have hv : ‖(g:ℂ)-1‖^2 = 1/3 := by
    rw [Complex.sq_norm,Complex.normSq_apply]; simp only [Complex.sub_re, Complex.sub_im,
      Complex.one_re,Complex.one_im,sub_zero]; nlinarith
  rw [dist_comm,Complex.dist_eq,Circle.coe_mul,show p+A*(↑g*↑u)-(p+A*↑u)=A*(↑g-1)*↑u by ring,
    norm_mul,norm_mul,Circle.norm_coe,mul_one]
  apply (sq_eq_sq₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one).mp
  rw [mul_pow,hA,hv]; norm_num
end
end HN4.Angular

namespace HN4.Chart
open Set Filter Angular
open scoped Topology
noncomputable section
variable (C : Chart)


theorem not_two_name_big_circle (p A : Plane) (hA : ‖A‖^2 = 3) (a b : Label)
    {G : Set Circle} (ho : IsOpen G) (hd : Dense G)
    (hL : ∀ u ∈ G, C.L (p+A*↑u) ⊆ {a,b}) : False := by
  let g := Circle.exp chordAngle
  let γ (u : Circle) := p+A*↑u
  let e := Homeomorph.mulLeft g
  have hc : Continuous γ := continuous_const.add (continuous_const.mul continuous_subtype_val)
  apply no_dense_even_flip g dense_chord_even
  refine {s := fun t => γ ⁻¹' C.U (if t then b else a), opened := fun _ => (C.opened _).preimage hc,
          dense := ?_, flip := ?_}
  · apply (hd.inter_of_isOpen_left (dense_preimage e hd) ho).mono
    intro x hx
    exact C.two_name_transport_open (big_chord_distance p A hA x) (hL x hx.1) (hL _ hx.2)
  · intro t x hx hy
    exact C.proper (i := if t then b else a) hx hy (big_chord_distance p A hA x)
end
end HN4.Chart
