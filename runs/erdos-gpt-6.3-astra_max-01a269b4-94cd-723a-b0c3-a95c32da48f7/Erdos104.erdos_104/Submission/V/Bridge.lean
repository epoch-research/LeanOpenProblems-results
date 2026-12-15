import Submission.V.Points
noncomputable section
namespace Erdos104.Ve
open Erdos104 D A M W T Z H P L B G I J U Filter Topology
open scoped Classical
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι : Type} [Fintype ι] {h : Lab Y ι} {l : Line z} {p : Dots} {j : R} {t : R → Face}

open Polynomial in
lemma add_linear {f : ℝ → ℝ} (hf : Poly f) (a b c : ℝ) : Poly (fun x => a + b*x + c*f x) := by
  obtain ⟨P,hP,hf⟩ := hf
  obtain ⟨L,hL,hl⟩ := poly_line a b
  refine ⟨L + C c * P, (natDegree_add_le _ _).trans (max_le hL ((natDegree_C_mul_le _ _).trans hP)), ?_⟩
  intro x
  rw [eval_add,eval_mul,eval_C,← hl,← hf]

open Polynomial in
lemma poly_pull {f : ℝ → ℝ} (hf : Poly f) (a b : ℝ) : Poly (fun x => f (a+b*x)) := by
  obtain ⟨P,hP,hf⟩ := hf
  have hL : (C a + C b * X).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
  refine ⟨P.comp (C a + C b * X), natDegree_comp_le.trans (Nat.mul_le_mul hP hL), ?_⟩
  intro x
  simp [eval_comp,hf]

lemma affine_samples {T : Time} {A B x y : ℕ → ℝ} {u v : ℝ} (hx : Tendsto x T.U (𝓝 u)) (hy : Tendsto y T.U (𝓝 v))
    (hu : u ≠ v) (h1 : Bd T (fun i => A i + B i * x i)) (h2 : Bd T (fun i => A i + B i * y i)) :
    ∃ a b, Tendsto A T.U (𝓝 a) ∧ Tendsto B T.U (𝓝 b) := by
  have hxy := hx.sub hy
  have huv := sub_ne_zero.mpr hu
  obtain ⟨b,hb⟩ : ∃ b, Tendsto B T.U (𝓝 b) := by
    refine ⟨_, ((h1.tend.sub h2.tend).div hxy huv).congr' ?_⟩
    filter_upwards [hxy.eventually_ne huv] with i hi
    exact (div_eq_iff hi).mpr (by ring)
  exact ⟨_, b, (h1.tend.sub (hb.mul hx)).congr fun i => add_sub_cancel_right _ _, hb⟩

lemma develop {g : ℝ → ℝ} {ρ : ℕ → ℝ} {S : Tune} (hp : Correct z p) (hr : ∀ i, 0 < ρ i)
    (hl : Lift l p ρ g) (hg : Poly g) (hs : den a.s l.m ≠ 0 → ∀ x r : ℝ,
      g (x+r) - 2*g x + g (x-r) = centralDiff a.s S l.role l.m (l.point x) r) : Develop l p ρ S := by
  obtain ⟨B₀,M₀,hl⟩ := hl
  intro b c d σ k _ hd hσ hk w hw hb
  let A := fun i => (b i + d i * B₀ i) / σ i
  let B := fun i => (c i + d i * M₀ i) / σ i
  let E := fun (f : Touch l) i => d i * (ρ i / σ i) * ((yAt p f i - B₀ i - M₀ i*xAt p f i) / ρ i)
  have hE (f : Touch l) : Tendsto (E f) z.U (𝓝 (k * g f.X)) := by
    simpa only [one_mul] using (hd.mul hk).mul (hl f)
  have hcoeff (f : Touch l) (i : ℕ) : coeff b c d p f i / σ i = A i + B i * xAt p f i + E f i := by
    dsimp only [A,B,E,coeff,xAt,yAt]
    have hρi := hr i
    have hσi := hσ i
    field_simp
    ring
  have hx (f : Touch l) : Tendsto (xAt p f) z.U (𝓝 f.X) := (f.position hp).fst_nhds
  -- Subtract the converging graph error at each sample before fitting the affine part.
  have hbd (j : Node) : Bd z.time (fun i => A i + B i * xAt p (w j) i) := by
    have h := ((hb j).tend.sub (hE (w j))).norm.eventually_lt_const (lt_add_one _)
    simp_rw [hcoeff, add_sub_cancel_right] at h
    exact ⟨_,h.mono fun _ hi => hi.le⟩
  obtain ⟨a',b',ha,hb'⟩ := affine_samples (hx (w 0)) (hx (w 1)) (hw.ne (by decide)) (hbd 0) (hbd 1)
  obtain ⟨u,hu⟩ := code_of (add_linear hg a' b' k)
  refine ⟨u, ?_, ?_⟩
  · intro hden x r
    rw [← hu]
    change _ = k * centralDiff a.s S l.role l.m (l.point x) r
    rw [← hs hden]
    ring
  · intro f
    rw [← hu]
    exact ((ha.add (hb'.mul (hx f))).add (hE f)).congr fun i => (hcoeff f i).symm

end Erdos104.Ve
