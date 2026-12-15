import Submission.J.Base

noncomputable section
namespace Erdos104.J
open Erdos104 D A M L I Filter Topology
open scoped ContDiff
variable {ι : Type} [Fintype ι] {S : Set (TrioV ι)} {m : ι}
variable {r : ℝ} {f : FieldV ι}

private def samples (δ : ℝ) : Fin 6 → Pt :=
  ![(0,0), (δ,0), (-δ,0), (0,δ), (0,-δ), (δ,δ)]

private lemma samples_lt (hr : 0 < r) (i : Fin 6) : ‖samples (r/2) i‖ < r := by
  fin_cases i <;> simp [samples, Prod.norm_def, Real.norm_eq_abs,
    abs_of_pos hr, half_lt_self hr, hr]

private def recover (δ : ℝ) (b : Params ι) : Params ι :=
  ![b 0, (1/(2*δ)) • (b 1 - b 2), (1/(2*δ)) • (b 3 - b 4),
    (1/(2*δ^2)) • (b 1 + b 2 - (2:ℝ) • b 0),
    (1/δ^2) • (b 5 - b 1 - b 3 + b 0),
    (1/(2*δ^2)) • (b 3 + b 4 - (2:ℝ) • b 0)]

omit [Fintype ι] in
private lemma recover_poly {δ : ℝ} (hδ : 0 < δ) (A : Params ι) :
    recover δ (poly A ∘ samples δ) = A := by
  funext i j
  fin_cases i <;> simp [recover, samples, poly] <;> field_simp <;> ring

theorem poly_inj {ι : Type} [Fintype ι] {r : ℝ}
    (hr : 0 < r) {A : Params ι} (he : ∀ p, ‖p‖ < r → poly A p = 0) : A = 0 := by
  have hz : poly A ∘ samples (r/2) = 0 := funext fun i => he _ (samples_lt hr i)
  rw [← recover_poly (half_pos hr) A, hz]
  funext i
  fin_cases i <;> simp [recover]

theorem poly_closed (hr : 0 < r) {g : ℕ → FieldV ι} (hg : ∀ p, ‖p‖ < r →
    Tendsto (fun n => g n p) atTop (𝓝 (f p)))
    (he : ∀ n, ∃ A : Params ι, Free m S A ∧ ∀ p, ‖p‖ < r → g n p = poly A p) :
    ∃ A : Params ι, Free m S A ∧ ∀ p, ‖p‖ < r → f p = poly A p := by
  choose A hA hE using he
  let B := recover (r/2) (f ∘ samples (r/2))
  have hs : Tendsto (fun n => g n ∘ samples (r/2)) atTop (𝓝 (f ∘ samples (r/2))) :=
    tendsto_pi_nhds.mpr fun i => hg _ (samples_lt hr i)
  have hc : Continuous (recover (ι := ι) (r/2)) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [recover] <;> fun_prop
  have ha : Tendsto A atTop (𝓝 B) := by
    refine ((hc.tendsto _).comp hs).congr fun n => ?_
    have h : g n ∘ samples (r/2) = poly (A n) ∘ samples (r/2) :=
      funext fun i => hE n _ (samples_lt hr i)
    exact (congrArg (recover (r/2)) h).trans (recover_poly (half_pos hr) _)
  refine ⟨B, ?_, ?_⟩
  · intro x hx j
    have hd (i : Fin 6) : Continuous (fun a : Params ι => a i ⬝ᵥ x j) :=
      (continuous_apply i).dotProduct continuous_const
    have hl : Continuous (fun a : Params ι =>
        a 3 ⬝ᵥ x j + x j m * (a 4 ⬝ᵥ x j) + (x j m)^2 * (a 5 ⬝ᵥ x j)) :=
      ((hd 3).add (continuous_const.mul (hd 4))).add (continuous_const.mul (hd 5))
    exact tendsto_nhds_unique ((hl.tendsto _).comp ha)
      (tendsto_const_nhds.congr fun n => (hA n x hx j).symm)
  · intro p hp
    have hl : Continuous (fun a : Params ι => poly a p) := by unfold poly; fun_prop
    exact tendsto_nhds_unique ((hg p hp).congr fun n => hE n p hp) ((hl.tendsto _).comp ha)

theorem second_poly (f : FieldV ι) : ∃ A : Params ι,
    (∀ p, poly A p = f 0 + D₁ f 0 p + (1/2:ℝ) • DD f 0 p p) ∧
    ∀ (x : Vec ι) (M : ℝ), A 3 ⬝ᵥ x + M * (A 4 ⬝ᵥ x) + M^2 * (A 5 ⬝ᵥ x) =
      (1/2:ℝ) * (DD f 0 (dir M) (dir M) ⬝ᵥ x) := by
  let e : Pt := (1,0)
  let d : Pt := (0,1)
  have dec (p : Pt) : p.1 • e + p.2 • d = p := by ext <;> simp [e, d]
  let H := DD f 0
  refine ⟨![f 0, D₁ f 0 e, D₁ f 0 d, (1/2:ℝ) • H e e,
    (1/2:ℝ) • (H e d + H d e), (1/2:ℝ) • H d d], ?_, ?_⟩
  · intro p
    conv_rhs => rw [← dec p]
    funext i
    simp [poly, H, map_add, map_smul]
    ring
  · intro x M
    conv_rhs => rw [← dec (dir M)]
    simp [H, map_add, map_smul, add_dotProduct, smul_dotProduct]
    ring

end Erdos104.J
