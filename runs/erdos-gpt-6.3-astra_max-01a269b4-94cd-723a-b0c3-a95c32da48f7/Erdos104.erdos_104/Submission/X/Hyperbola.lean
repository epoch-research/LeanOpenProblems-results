import Submission.X.Vertical
noncomputable section
namespace Erdos104.Flex
open Erdos104 D A M W T Z H P L B G I J U Ve Filter Topology
open scoped Classical
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι : Type} [Fintype ι] {h : Lab Y ι} {l : Line z} {p : Dots} {j : R} {t : R → Face}
namespace Pole

abbrev tau (A B w : ℝ) := para A + B*w/2
abbrev lden (u : ℝ) := 1-u^2
abbrev num (A w u : ℝ) := w * factor A u
abbrev cubic (E v Y D : ℝ) := E*Y*D^2 + 3/4*(E*Y)^2*D + 3/4*(E*Y)^3 - v*D^3
abbrev numer (a E v u D Y : ℝ) :=
  let b := cubic E v Y D
  a*(2*u)*D^6 + b*D^4 - (1+u^2)*((a*D^3)^2 + b^2)/2
abbrev func (a v E A B w : ℝ) :=
  let u := tau A B w
  numer a E v u (lden u) (num A w u)

lemma para_cont : Continuous para := by
  exact continuous_id.div (continuous_const.add cosh_cont) (fun x => (add_pos one_pos (coshPos x)).ne')
@[simp] lemma para_zero : para 0 = 0 := by simp [para]
lemma denom_cont : Continuous denom := continuous_const.sub (para_cont.pow _)
@[simp] lemma denom_zero : denom 0 = 1 := by simp [denom]

/-- Along chords near the pole, this rational substitution is an asymptotic
identity in the vertical variable and removes the square root exactly. -/
lemma coord_limit {s : Filter ℕ} {A B y : ℕ → ℝ} {Y : ℝ} (ha : Tendsto A s (𝓝 0))
    (hb : Tendsto B s (𝓝 0)) (hy : Tendsto y s (𝓝 Y)) :
    Tendsto (fun i => coord (A i) (B i) (y i)) s (𝓝 Y) ∧
    Tendsto (fun i => denom (A i + B i * y i)) s (𝓝 1) ∧
    ∀ᶠ i in s, factor (A i) (para (A i + B i*y i)) ≠ 0 := by
  have ht := ha.add (hb.mul hy)
  rw [zero_mul,add_zero] at ht
  have hd := (denom_cont.tendsto _).comp ht
  rw [denom_zero] at hd
  have hu := (para_cont.tendsto _).comp ht
  have hv := (para_cont.tendsto _).comp ha
  have hf := ((ha.mul (hu.add hv)).div_const 2).const_add 1
  rw [zero_mul,zero_div,add_zero] at hf
  have hc := (hy.mul hd).div hf one_ne_zero
  rw [mul_one,div_one] at hc
  exact ⟨hc,hd,hf.eventually_ne one_ne_zero⟩
end Pole
end Erdos104.Flex
