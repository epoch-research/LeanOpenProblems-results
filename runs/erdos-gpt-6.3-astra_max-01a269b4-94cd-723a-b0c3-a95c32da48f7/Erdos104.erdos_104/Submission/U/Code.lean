import Submission.U.Base

noncomputable section
namespace Erdos104.U
open Erdos104 L J Polynomial
open scoped Classical

private lemma node_inj : Function.Injective node := by
  intro i j h
  apply Fin.ext
  exact_mod_cast (show (i.val : ℝ) = j.val from h)

theorem ev_node (u : Code) (i : Node) : ev u (node i) = u i :=
  Lagrange.eval_interpolate_at_node u node_inj.injOn (Finset.mem_univ i)

theorem ev_cont : Continuous (Function.uncurry ev) := by
  unfold Function.uncurry ev
  simp only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C]
  exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_fst).mul
    ((Lagrange.basis Finset.univ node i).continuous.comp continuous_snd)

lemma ev_poly (u : Code) : Poly (ev u) := by
  refine ⟨Lagrange.interpolate Finset.univ node u, ?_, fun _ => rfl⟩
  simpa [Node] using natDegree_le_of_degree_le
    (Lagrange.degree_interpolate_le u (s := Finset.univ) node_inj.injOn)

private lemma degree_nodes {p : Polynomial ℝ} (hp : p.natDegree ≤ 15) :
    p.degree < ↑(Finset.univ : Finset Node).card := by
  refine (degree_le_of_natDegree_le hp).trans_lt ?_
  rw [Nat.cast_withBot, Nat.cast_withBot, WithBot.coe_lt_coe]
  simp [Node]

lemma code_of {f : ℝ → ℝ} (hf : Poly f) : ∃ u : Code, f = ev u := by
  obtain ⟨p,hp,hf⟩ := hf
  refine ⟨fun i => p.eval (node i), funext fun x => ?_⟩
  rw [hf, ev, ← Lagrange.eq_interpolate node_inj.injOn (degree_nodes hp)]

lemma code_ext {f g : ℝ → ℝ} (hf : Poly f) (hg : Poly g) {x : Node → ℝ} (hx : Function.Injective x)
    (he : ∀ i, f (x i) = g (x i)) : f = g := by
  obtain ⟨p,hp,hf⟩ := hf
  obtain ⟨q,hq,hg⟩ := hg
  have h := eq_of_degrees_lt_of_eval_index_eq _ hx.injOn (degree_nodes hp) (degree_nodes hq)
    (fun i _ => by rw [← hf, ← hg, he])
  funext t
  rw [hf, hg, h]

lemma code_interval {f g : ℝ → ℝ} (hf : Poly f) (hg : Poly g) {x r : ℝ} (hr : 0 < r)
    (he : ∀ i, |i-x| < r → f i = g i) : f = g := by
  have hd : 0 < r / 16 := by positivity
  refine code_ext hf hg (x := fun i => x + node i * (r / 16)) ?_ fun i => he _ ?_
  · exact fun i j h => node_inj (mul_right_cancel₀ hd.ne' (add_left_cancel h))
  · have hi : node i < 16 := by unfold node; exact_mod_cast i.isLt
    rw [add_sub_cancel_left, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hd.le)]
    exact (mul_lt_mul_of_pos_right hi hd).trans_eq (by ring)

lemma poly_line (a b : ℝ) : Poly (fun x => a+b*x) := by
  refine ⟨C a + C b * X, (natDegree_add_le _ _).trans ?_, fun x => by simp⟩
  exact max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))

variable {ι : Type} [Fintype ι]

lemma poly_affine (m : ι) (A : Params ι) (x : Vec ι) (b : ℝ) :
    Poly fun X => affine m A x b (X,x m*X+b) := by
  let f := fun X => affine m A x b (X,x m*X+b)
  have h : f = fun X => f 0 + (f 1 - f 0) * X := by
    funext X
    dsimp [f, affine]
    ring
  change Poly f
  rw [h]
  exact poly_line _ _

end Erdos104.U
