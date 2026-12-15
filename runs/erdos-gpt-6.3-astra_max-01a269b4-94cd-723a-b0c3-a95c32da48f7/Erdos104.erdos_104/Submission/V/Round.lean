import Submission.V.Points
noncomputable section
namespace Erdos104.Ve
open Erdos104 D A M W T Z H P L B G I J U Filter Topology
open scoped Classical
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι : Type} [Fintype ι] {h : Lab Y ι} {l : Line z} {p : Dots} {j : R} {t : R → Face}
variable {Q : ℝ} {u : R → ℝ}

-- Subtract the two unit circle equations, measuring the chord from p to v.
private lemma chord {c p v : Pt} {dx dy : ℝ} (hp : Cu.eqOne c p) (hv : Cu.eqOne c v)
    (hx : v.1 - p.1 = dx) (hy : v.2 - p.2 = dy) :
    2 * ((c-p).1 * dx + (c-p).2 * dy) = dx^2 + dy^2 := by
  rw [← hx, ← hy, Prod.fst_sub, Prod.snd_sub]
  unfold Cu.eqOne at hp hv
  linear_combination hp - hv

private lemma scale_chord (s : ℝ) (v p : Pt) {q r d A D nx ny : ℝ}
    (hq : q ≠ 0) (hr : r ≠ 0) (hd : d ≠ 0) (hD : D ≠ 0)
    (ha : A = -nx / d) (hb : D = q/d * ny + s*A)
    (hc : 2 * (nx * (r * (raw s v - raw s p)) + ny * (q*r * (v.2-p.2))) =
      (r * (raw s v - raw s p))^2 + (q*r * (v.2-p.2))^2) :
    q/d * ((raw s v - raw s p)^2 + (q * (v.2-p.2))^2) / 2 / D =
      (v.2 - (p.2 - A/D * p.1) - A/D * v.1) / (r/q) := by
  apply (div_eq_div_iff hD (div_ne_zero hr hq)).mpr
  rw [show (v.2 - (p.2 - A/D * p.1) - A/D * v.1) * D =
      D * (v.2-p.2) - A * (v.1-p.1) by field_simp; ring, hb, ha]
  unfold raw at hc ⊢
  field_simp
  apply mul_left_cancel₀ hr
  linear_combination -hc

private lemma chord_limit (s q g m b x y : ℝ) :
    g * ((raw s (x,m*x+b) - raw s (y,m*y+b))^2 + (q * (m*x+b - (m*y+b)))^2) / 2 =
      g * form s q m / 2 * (x-y)^2 := by
  unfold raw form den
  ring

lemma round_lift (hp : Correct z (Ve.flat z)) (hq : Tendsto (q z) z.U (𝓝 Q)) (f : Touch l)
    (hx : Tendsto (fun i => -(normal f i).1 / divr f i) z.U (𝓝 l.m))
    (hg : Tendsto (gam f) z.U (𝓝 (signRoot a.s Q (u l.role) l.m))) :
    Lift l (Ve.flat z) (roundScale z) (fun X => (roundTune a.s Q u).c l.role l.m / 2 * (X - f.X)^2) := by
  let A (i : ℕ) := -(normal f i).1 / divr f i
  let D (i : ℕ) := gam f i * (normal f i).2 + a.s * A i
  have hD : Tendsto D z.U (𝓝 1) := by
    simpa only [den, sub_add_cancel] using (normalY f).add (hx.const_mul a.s)
  -- The line through the reference contact with slope A/D removes the linear term.
  refine ⟨fun i => yAt (Ve.flat z) f i - A i/D i * xAt (Ve.flat z) f i, fun i => A i/D i, ?_⟩
  intro t
  have hr := (raw_pos t hp).sub (raw_pos f hp)
  have hy := (t.position hp).snd_nhds.sub (f.position hp).snd_nhds
  have hl := ((hg.mul ((hr.pow 2).add ((hq.mul hy).pow 2))).div_const 2).div hD one_ne_zero
  rw [div_one, Line.point, Line.point, chord_limit] at hl
  refine hl.congr' ?_
  filter_upwards [inc f, inc t, divr_ne f, hD.eventually_ne one_ne_zero] with i hf ht hd hi
  have hqi := (qpos z i).ne'
  have hri := (z.pos i).ne'
  refine scale_chord a.s (Ve.flat z i (t.e i)) (Ve.flat z i (f.e i))
    (nx := (normal f i).1) (ny := (normal f i).2) (A := A i) hqi hri hd hi rfl rfl
    (chord hf ht ?_ ?_)
  · simp only [atTouch, raw, Ve.flat, shear, add_sub_cancel_right, ← sub_div,
      mul_div_cancel₀ _ hri, sub_sub_sub_cancel_right]
  · simp only [atTouch, Ve.flat, shear, ← sub_div, mul_div_cancel₀ _ (mul_ne_zero hqi hri),
      sub_sub_sub_cancel_right]

end Erdos104.Ve
