import Submission.Proof.Work.DualSCutPerturb10

/-! # Descending faces in a bounded real hyperplane arrangement -/
namespace Erdos1083.DualSimplex10.Upstream.Cut20
open Set Module SignType
open scoped Finset
noncomputable section

variable {ι : Type*} {d : ℕ}


def code (F : ι → Form d) (x : E d) : ι → SignType := fun i => sign (eval (F i) x)


def Subface (v w : ι → SignType) : Prop := ∀ i, v i = 0 ∨ v i = w i

theorem Subface.refl (w : ι → SignType) : Subface w w := fun _ => Or.inr rfl

theorem Subface.trans {u v w : ι → SignType} (huv : Subface u v) (hvw : Subface v w) : Subface u w :=
  fun i => (huv i).elim Or.inl (fun hei => hei.symm ▸ hvw i)


def faceRegion (F : ι → Form d) (w : ι → SignType) : Set (E d) := {x | Subface (code F x) w}


def act [Fintype ι] (F : ι → Form d) (x : E d) : Finset ι := Finset.univ.filter fun i => eval (F i) x = 0

@[simp] theorem mem_act [Fintype ι] {F : ι → Form d} {x : E d} {i : ι} : i ∈ act F x ↔ eval (F i) x = 0 := by simp [act]

theorem act_subset [Fintype ι] {F : ι → Form d} {x y : E d} (h : Subface (code F y) (code F x)) : act F x ⊆ act F y := by
  intro i hi
  have he : code F x i = 0 := by simp [code, mem_act.mp hi]
  have hz : code F y i = 0 := (h i).elim id (·.trans he)
  simpa [code] using hz

theorem sign_subface_iff {v w : ℝ} : (sign v = 0 ∨ sign v = sign w) ↔ ((w = 0 → v = 0) ∧ 0 ≤ w * v) := by
  rcases lt_trichotomy v 0 with hv|hv|hv <;> rcases lt_trichotomy w 0 with hw|hw|hw <;>
    simp [hv,hw,mul_nonneg_iff] <;> grind


theorem eval_ray (f : Form d) (x v : E d) (t : ℝ) : eval f (x + t • v) = eval f x + t * dotProduct f.1 v := by
  simp only [eval, dotProduct_add, dotProduct_smul, smul_eq_mul]; ring

private theorem nonneg_eval_mul_on_ray (a b t : ℝ) (ht : 0 ≤ t) (h : a*b < 0 → t ≤ -a/b) :
    0 ≤ a*(a+t*b) := by
  by_cases hneg : a*b < 0
  · have hb : b ≠ 0 := by intro hz; simp [hz] at hneg
    have hh : a*(a+t*b) = (a*b)*(t-(-a/b)) := by field_simp; ring
    rw [hh]; exact mul_nonneg_of_nonpos_of_nonpos hneg.le (sub_nonpos.mpr (h hneg))
  · nlinarith [mul_nonneg ht (le_of_not_gt hneg),sq_nonneg a]



theorem exists_face_step [Fintype ι] (F : ι → Form d) (x w : E d)
    (hbdd : Bornology.IsBounded (faceRegion F (code F x))) (hw : w ≠ 0)
    (hker : ∀ i ∈ act F x, dotProduct (F i).1 w = 0) :
    ∃ t : ℝ, 0 < t ∧ Subface (code F (x+t • w)) (code F x) ∧ act F x ⊂ act F (x+t • w) := by
  classical
  let a (j : ι) := eval (F j) x
  let b (j : ι) := dotProduct (F j).1 w
  let T := Finset.univ.filter fun j => a j * b j < 0
  have hT (i : ι) : i ∈ T ↔ a i * b i < 0 := by simp [T]
  have compat (t : ℝ) (ht : 0 ≤ t) (hmin : ∀ i ∈ T, t ≤ -a i / b i) :
      Subface (code F (x+t • w)) (code F x) := by
    intro j; change sign (eval (F j) (x+t • w)) = 0 ∨ sign (eval (F j) (x+t • w)) = sign (a j)
    rw [eval_ray]; apply sign_subface_iff.mpr
    refine ⟨fun hz => ?_, nonneg_eval_mul_on_ray _ _ t ht (fun h => hmin j ((hT _).2 h))⟩
    change eval (F j) x = 0 at hz
    rw [hz, hker j (mem_act.mpr hz)]; ring
  have hne : T.Nonempty := by
    by_contra hn
    obtain ⟨M,hM⟩ := (Metric.isBounded_iff_subset_closedBall x).mp hbdd
    let t := (|M| + 1)/‖w‖
    have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have ht : 0 < t := div_pos (by positivity) hnw
    have hh := Metric.mem_closedBall.mp (hM (compat t ht.le fun j hj => False.elim (hn ⟨j,hj⟩)))
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ht] at hh
    dsimp only [t] at hh; rw [div_mul_cancel₀ _ hnw.ne'] at hh
    linarith [le_abs_self M]
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image T (fun j => - a j / b j) hne
  let t := -a i / b i
  have hneg := (hT i).mp hi
  have ht : 0 < t := by
    dsimp [t]; rcases mul_neg_iff.mp hneg with h|h
    · exact div_pos_of_neg_of_neg (neg_lt_zero.mpr h.1) h.2
    · exact div_pos (neg_pos.mpr h.1) h.2
  have hb : b i ≠ 0 := by intro hz; simp [hz] at hneg
  have hc := compat t ht.le hmin
  refine ⟨t,ht,hc,Finset.ssubset_iff_subset_ne.mpr ⟨act_subset hc, ?_⟩⟩
  intro he
  have hiy : i ∈ act F (x+t • w) := mem_act.mpr (by
    rw [eval_ray]; change a i + (-a i / b i)*b i = 0; field_simp; ring)
  have hix : a i = 0 := mem_act.mp (he ▸ hiy)
  simp [hix] at hneg

end
end Erdos1083.DualSimplex10.Upstream.Cut20
