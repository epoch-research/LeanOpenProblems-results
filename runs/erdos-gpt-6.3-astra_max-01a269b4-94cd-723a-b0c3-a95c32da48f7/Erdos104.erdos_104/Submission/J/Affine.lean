import Submission.J.Force
import Submission.J.Quad
noncomputable section
namespace Erdos104.J
open Erdos104 D A M L I Filter Topology
open scoped ContDiff
variable {ι : Type} [Fintype ι] {S : Set (TrioV ι)} {m o : ι}
variable {s k r c : ℝ} {f : FieldV ι} {t : Tune} {u v : Vec ι}

variable {A : Params ι}

lemma Free.add {B : Params ι} (ha : Free m S A) (hb : Free m S B) : Free m S (A+B) := by
  intro x hx j
  simp only [Pi.add_apply,add_dotProduct]; linarith only [ha x hx j,hb x hx j]

lemma Free.scale (ha : Free m S A) (k : ℝ) : Free m S (k • A) := by
  intro x hx j
  simp only [Pi.smul_apply,smul_dotProduct,smul_eq_mul];linear_combination k*ha x hx j

lemma free_zero (m : ι) (S : Set (TrioV ι)) : Free m S 0 := by
  intro x _ j; simp

lemma free_limit {A' : ℕ → Params ι} {l : Filter ℕ} [l.NeBot] (ha : ∀ᶠ n in l, Free m S (A' n))
    (ht : Tendsto A' l (𝓝 A)) : Free m S A := by
  intro x hx j
  have he : Continuous (fun B : Params ι => B 3 ⬝ᵥ x j + x j m * (B 4 ⬝ᵥ x j) +
      x j m ^ 2 * (B 5 ⬝ᵥ x j)) := by fun_prop
  exact tendsto_nhds_unique_of_eventuallyEq ((he.tendsto _).comp ht) tendsto_const_nhds
    (ha.mono fun n h => h x hx j)

lemma affine_poly (ha : Free m S A) {x : TrioV ι} (hx : x ∈ S) (j : R) (p : Pt) :
    affine m A (x j) (p.2-x j m*p.1) p = poly A p ⬝ᵥ x j := by
  simp only [affine,poly,add_dotProduct,smul_dotProduct,smul_eq_mul]
  linear_combination -(p.1^2)*ha x hx j

private lemma free_coeff (hp : Pencils m o S) (ha : Free m S A) {x : TrioV ι} (hx : x ∈ S)
    (hf : Forms m x u v) (j : R) :
    A 5 ⬝ᵥ x j = A 5 ⬝ᵥ u ∧ A 4 ⬝ᵥ x j + x j m * (A 5 ⬝ᵥ x j) = A 4 ⬝ᵥ u := by
  let P := fun y : Vec ι => A 3 ⬝ᵥ y + y m * (A 4 ⬝ᵥ y) + y m ^ 2 * (A 5 ⬝ᵥ y)
  have hc : AnalyticOnNhd ℝ P Set.univ := ((an_lin (A 3)).add ((an_proj m).mul (an_lin (A 4)))).add
    (((an_proj m).pow 2).mul (an_lin (A 5)))
  have hi (t : ℝ) := continue_line hp hc ha hx hf t
  have he (t : ℝ) :
      A 3 ⬝ᵥ u + t*(A 3 ⬝ᵥ v) + t*(A 4 ⬝ᵥ u + t*(A 4 ⬝ᵥ v)) +
      t^2*(A 5 ⬝ᵥ u + t*(A 5 ⬝ᵥ v)) = 0 := by
    have he := hi t
    unfold P at he
    rw [proj_slope hp hx hf t] at he
    simpa only [pencil, one_smul, dotProduct_add, dotProduct_smul,smul_eq_mul] using he
  have h1 : A 5 ⬝ᵥ v = 0 := by linarith only [he 0, he 1, he (-1), he 2]
  have h2 : A 4 ⬝ᵥ v + A 5 ⬝ᵥ u = 0 := by linarith only [he 0, he 1, he (-1)]
  have hv (i : Fin 6) : A i ⬝ᵥ x j = A i ⬝ᵥ u + x j m * (A i ⬝ᵥ v) :=
    (congrArg (A i ⬝ᵥ ·) (hf j)).trans (by simp [pencil,dotProduct_add,dotProduct_smul])
  rw [hv 5,hv 4,h1,mul_zero,add_zero]; exact ⟨rfl,by linear_combination x j m*h2⟩

lemma affine_rel (hp : Pencils m o S) (ha : Free m S A) {x : TrioV ι} (hx : x ∈ S) (q p : Pt) :
    L.rel (fun i => x i m) (fun i => affine m A (x i) (q.2-x i m*q.1) p) = 0 := by
  obtain ⟨u,v,hf⟩ := forms hp hx
  have he (j) := free_coeff hp ha hx hf j
  have hq (k : Fin 6) := I.col_dot (hp.col _ hx) (A k)
  unfold L.rel at hq
  simp only [L.rel,affine,(he _).2]
  simp only [(he _).1]
  linear_combination hq 0 + p.1 * hq 1 + p.2 * hq 2

lemma affine_plus (m : ι) (A B : Params ι) (k : ℝ) (x : Vec ι) (b : ℝ) (p : Pt) :
    affine m (A+k • B) x b p = affine m A x b p + k * affine m B x b p := by
  simp only [affine,Pi.add_apply,Pi.smul_apply,add_dotProduct,smul_dotProduct,smul_eq_mul];ring

lemma affine_cont (m : ι) : Continuous (fun q : Params ι × Vec ι × ℝ × Pt =>
    affine m q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  unfold affine;fun_prop

omit [Fintype ι] in
lemma poly_cont (A : Params ι) : Continuous (poly A) := by unfold poly;fun_prop
end Erdos104.J
