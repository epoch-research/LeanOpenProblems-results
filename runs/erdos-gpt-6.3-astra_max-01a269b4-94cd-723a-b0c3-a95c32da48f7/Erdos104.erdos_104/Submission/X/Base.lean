import Submission.V.Ordinary
noncomputable section
namespace Erdos104.Flex
open Erdos104 D A M W T Z H P L B G I J U Ve Filter Topology
open scoped Classical
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι : Type} [Fintype ι] {h : Lab Y ι} {l : Line z} {p : Dots} {j : R} {t : R → Face}

/-- Normalization of the common tangent chart. -/
def warp (u : ℝ) := u + (3:ℝ)/4*u^2 + (3:ℝ)/4*u^3
def undo (x : ℝ) := Function.invFun warp x
abbrev wall (u : ℝ) := Real.sqrt (1-u^2)
abbrev cosh (t : ℝ) := Real.sqrt (1+t^2)
abbrev sag (p : Pt) := p.2 - (1 - wall p.1)

abbrev north : Pt := (0,1)
abbrev distN (z : Lens Y C F) (i : ℕ) := len (north-root z i)
abbrev axis (z : Lens Y C F) (i : ℕ) : Pt := (distN z i)⁻¹ • (north-root z i)
abbrev turn (z : Lens Y C F) (i : ℕ) (b : Pt) := M.RoughAux.place (root z i) (axis z i) b
abbrev rot (z : Lens Y C F) (i : ℕ) (e : Edge) := turn z i (pt z i e)
abbrev centerAt (l : Line z) (i : ℕ) := turn z i (ctrOf l i)

abbrev gapScale (z : Lens Y C F) (i : ℕ) := q z i * z.r i
abbrev depth (z : Lens Y C F) (i : ℕ) := (q z i)^2 + (z.r i)^2
abbrev scale (z : Lens Y C F) (i : ℕ) := gapScale z i * depth z i

def bent (z : Lens Y C F) : Dots := fun i e =>
  let x := rot z i e
  shear a.s (x.1 / wall x.1 / z.r i, undo (sag x) / gapScale z i)

abbrev tangent (p : Dots) (f : Touch l) (i : ℕ) := z.r i * rawAt p f i
abbrev offset (p : Dots) (f : Touch l) (i : ℕ) := gapScale z i * yAt p f i
abbrev elev (p : Dots) (f : Touch l) (i : ℕ) := warp (offset p f i)

/-- The implicit circle equation in terms of the new horizontal parameter `t`
and the vertical displacement `b` from the translated reference arc. -/
abbrev rad2 (a b : ℝ) := a^2 + b^2
abbrev arcEq (a b t : ℝ) := a*t + b = cosh t * rad2 a b / 2
abbrev sine (a b t : ℝ) := (a - t*b) / cosh t
abbrev gap (p : Dots) (A V : ℕ → ℝ) (f : Touch l) (i : ℕ) := sine (A i) (elev p f i - V i) (tangent p f i)

/-- Data on a limiting row in the near-pole regime, allowing a vertical
third family on either side of the reference arc. -/
structure Row (l : Line z) (p : Dots) where
  A : ℕ → ℝ
  V : ℕ → ℝ
  a₀ : ℝ
  v₀ : ℝ
  hor : Tendsto A z.U (𝓝 a₀)
  vert : Tendsto V z.U (𝓝 v₀)
  eq : ∀ f : Touch l, ∀ᶠ i in z.U, arcEq (A i) (elev p f i - V i) (tangent p f i)
  face : den a.s l.m ≠ 0 → a₀ = 0 ∧ v₀ = 0 ∧ Tendsto (fun i => -A i / q z i) z.U (𝓝 (l.m / den a.s l.m))
  sign : den a.s l.m = 0 → ∀ f g : Touch l, ∀ᶠ i in z.U, 0 < gap p A V f i * gap p A V g i

structure Blend (z : Lens Y C F) where
  Q : ℝ
  J : ℝ
  R : ℝ
  qlim : Tendsto (fun i => (q z i)^2 / depth z i) z.U (𝓝 Q)
  jlim : Tendsto (fun i => gapScale z i / depth z i) z.U (𝓝 J)
  rlim : Tendsto (fun i => (z.r i)^2 / depth z i) z.U (𝓝 R)
  good : Q ≠ 0 ∨ J = 0 ∧ R ≠ 0

abbrev mainTerm (Q J R m X : ℝ) := (3:ℝ)/16 * (m * X)^2 * (Q * m^2 + R * X^2) + (1:ℝ)/4 * J * (m*X)^3

def tune (s Q J R : ℝ) : Tune :=
  ⟨fun _ m => 3/8 * Q * m^4 / den s m,
   fun _ m => 3/2 * J * m^3,
   fun _ m => 9/4 * R * m^2 * den s m⟩

lemma gapPos (z : Lens Y C F) (i : ℕ) : 0 < gapScale z i := mul_pos (qpos _ _) (z.pos _)
lemma depthPos (z : Lens Y C F) (i : ℕ) : 0 < depth z i := add_pos (sq_pos_of_pos (qpos z i)) (sq_pos_of_pos (z.pos i))
lemma scalePos (z : Lens Y C F) (i : ℕ) : 0 < scale z i := mul_pos (gapPos _ _) (depthPos _ _)
lemma coshPos (t : ℝ) : 0 < cosh t := by unfold cosh;positivity
lemma coshSq (t : ℝ) : cosh t ^ 2 = 1 + t^2 := Real.sq_sqrt (by positivity)

lemma warp_cont : Continuous warp := by unfold warp;fun_prop
lemma cosh_cont : Continuous cosh := by unfold cosh;fun_prop
@[simp] lemma warp_zero : warp 0 = 0 := by norm_num [warp]
@[simp] lemma cosh_zero : cosh 0 = 1 := by norm_num [cosh]

lemma gap_zero (z : Lens Y C F) : Tendsto (gapScale z) z.U (𝓝 0) := by
  have h := (Bd.of_le (t := z.time) (f := q z) (Eventually.of_forall fun i => (qpos z i).le)
    (Eventually.of_forall (qle z))).tend.mul z.tiny
  rw [mul_zero] at h;exact h

lemma tangent_zero (hp : Correct z p) (f : Touch l) : Tendsto (tangent p f) z.U (𝓝 0) := by
  simpa only [zero_mul] using z.tiny.mul (raw_pos f hp)
lemma offset_zero (hp : Correct z p) (f : Touch l) : Tendsto (offset p f) z.U (𝓝 0) := by
  simpa only [zero_mul] using (gap_zero z).mul (f.position hp).snd_nhds
lemma elev_zero (hp : Correct z p) (f : Touch l) : Tendsto (elev p f) z.U (𝓝 0) := by
  simpa only [warp_zero] using! (warp_cont.tendsto _).comp (offset_zero hp f)
lemma cosh_one (hp : Correct z p) (f : Touch l) : Tendsto (fun i => cosh (tangent p f i)) z.U (𝓝 1) := by
  simpa only [cosh_zero] using! (cosh_cont.tendsto _).comp (tangent_zero hp f)

end Erdos104.Flex
