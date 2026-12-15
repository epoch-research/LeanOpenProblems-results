import Submission.X.Jet
noncomputable section
namespace Erdos104.Flex
open Erdos104 D A M W T Z H P L B G I J U Ve Filter Topology
open scoped Classical
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι : Type} [Fintype ι] {h : Lab Y ι} {l : Line z} {p : Dots} {j : R} {t : R → Face}

private lemma jet_first {G Z A B E : ℝ} (h : jets G Z A B) (hn : 1 - B*G ≠ 0) :
    (Z/E + Z/E * Z * A * (1+G)) / (1 - B*G) = G/E := by
  apply (div_eq_iff hn).mpr
  unfold jets at h
  linear_combination -h/E

private lemma jet_second {G Z A B E : ℝ} (h : jets G Z A B) :
    (Z/E)^2 * A * (1+G) + B * (G/E)^2 = (G-Z)/E^2 := by
  rw [div_pow, div_pow]
  unfold jets at h
  linear_combination -h/E^2

private lemma jet_remainder {G Z A B E D : ℝ} (h : jets G Z A B) (he : 0 < E) (hd : 0 < D) :
    (Z/E)^2 * ((A+B-3/4)/D) + E/D *
      ((Z/E)^2 * A * (G/E) + B * ((G-Z)/E^2) * (G/E+Z/E) - 3/4 * (Z/E)^3) =
      (G - warp Z)/(E^2 * D) := by
  unfold jets at h
  conv_rhs => lhs; lhs; rw [h]
  unfold warp
  field_simp
  ring

lemma jet_limit (b : Blend z) {G Z A B : ℕ → ℝ} {u c : ℝ}
    (hg : Tendsto G z.U (𝓝 0)) (hz : Tendsto (fun i => Z i / gapScale z i) z.U (𝓝 u))
    (ha : Tendsto A z.U (𝓝 (1/4))) (hb : Tendsto B z.U (𝓝 (1/2)))
    (hc : Tendsto (fun i => (A i + B i - 3/4) / depth z i) z.U (𝓝 c))
    (he : ∀ᶠ i in z.U, jets (G i) (Z i) (A i) (B i)) :
    Tendsto (fun i => G i/gapScale z i) z.U (𝓝 u) ∧
    Tendsto (fun i => (G i - warp (Z i))/distance z i) z.U (𝓝 (u^2*c + 1/4 * b.J * u^3)) := by
  have hn : Tendsto (fun i => 1 - B i * G i) z.U (𝓝 1) := by
    simpa only [mul_zero, sub_zero] using (hb.mul hg).const_sub 1
  have hg' : Tendsto (fun i => G i / gapScale z i) z.U (𝓝 u) := by
    have h := (hz.add (((hz.mul (zlim hz)).mul ha).mul (hg.const_add 1))).div hn one_ne_zero
    rw [mul_zero, zero_mul, zero_mul, add_zero, div_one] at h
    refine h.congr' ?_
    filter_upwards [he, hn.eventually_ne one_ne_zero] with i hi hi'
    exact jet_first hi hi'
  refine ⟨hg', ?_⟩
  have h₂ : Tendsto (fun i => (G i - Z i)/(gapScale z i)^2) z.U (𝓝 (3/4*u^2)) := by
    have h := (((hz.pow 2).mul ha).mul (hg.const_add 1)).add (hb.mul (hg'.pow 2))
    convert h.congr' (f₂ := fun i => (G i - Z i)/(gapScale z i)^2) ?_ using 2
    · ring
    · filter_upwards [he] with i hi
      exact jet_second hi
  have h₃ := ((((hz.pow 2).mul ha).mul hg').add
    ((hb.mul h₂).mul (hg'.add hz))).sub ((hz.pow 3).const_mul (3/4))
  have h := ((hz.pow 2).mul hc).add (b.jlim.mul h₃)
  convert h.congr' (f₂ := fun i => (G i - warp (Z i))/distance z i) ?_ using 2
  · ring
  · filter_upwards [he] with i hi
    exact jet_remainder hi (gapPos _ _) (depthPos _ _)

end Erdos104.Flex
