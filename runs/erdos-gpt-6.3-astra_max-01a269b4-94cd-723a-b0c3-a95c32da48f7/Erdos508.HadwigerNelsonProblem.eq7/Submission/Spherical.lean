import Submission.Radial

/-! # The spherical product formula for extreme radial states

The rotation group here is discrete. We use positivity of two translated
copies of a finite Gram matrix instead of interchanging iterated means.
-/

namespace Erdos508.Average
open Set Finset
noncomputable section

structure Spin extends Mean Circle where
  inv : ∀ u, toMean.Fixed u

namespace Spin
instance : CoeFun Spin (fun _ => (Circle → ℝ) → ℝ) := ⟨fun S => S.eval⟩

theorem exists_spin : Nonempty Spin := by
  obtain ⟨M,hM⟩ := invariant Circle
  exact ⟨M,hM⟩

def sq (S : Spin) : Spin := by
  refine ⟨S.toMean.along (fun u => u^2),?_⟩
  rintro r f hf
  obtain ⟨x,rfl⟩ := Circle.exp_surjective r
  have h : Circle.exp x = Circle.exp (x/2) ^ 2 := by
    rw [← Circle.exp_nsmul, two_smul, add_halves]
  rw [h]
  change S (fun u => f (_ ^ 2 * u ^ 2)) = S (fun u => f (u ^ 2))
  refine Eq.trans ?_ (S.inv (Circle.exp (x/2)) _ (hf.comp (fun u => u ^ 2)))
  apply S.cong
  intro u
  exact congrArg f (mul_pow _ _ 2).symm

end Spin

namespace Radial

abbrev Pure (c : ℂ → ℝ) := c ∈ extremePoints ℝ states

variable {c : ℂ → ℝ} {β : Type} [Fintype β]

lemma by_norm (h : Radial c) {x y : ℂ} (e : ‖x‖ = ‖y‖) : c x = c y := by
  by_cases hy : y = 0
  · simp [hy] at e; rw [e,hy]
  let u : Circle := ⟨x / y, by
    change x / y ∈ Metric.sphere (0:ℂ) 1
    rw [Metric.mem_sphere,dist_zero_right,norm_div,e, div_self (norm_ne_zero_iff.mpr hy)]⟩
  have w : (u : ℂ) * y = x := div_mul_cancel₀ _ hy
  exact (congrArg c w.symm).trans (h.rot u y)

lemma bnd (h : Radial c) {α : Type*} (x : α → ℂ) : Bnd (fun u => c (x u)) :=
  ⟨1, fun _ => h.abs_le _⟩

/-- The averaging identity on every rotation mean. -/
def Spherical (c : ℂ → ℝ) : Prop :=
  ∀ (S : Spin) (x y : ℂ), S (fun u => c (x + (u : ℂ) * y)) = c x * c y

def av (S : Spin) (c : ℂ → ℝ) (y x : ℂ) := S (fun u => c (x + (u : ℂ) * y))

lemma av_zero (h : Radial c) (S : Spin) (y : ℂ) : av S c y 0 = c y := by
  unfold av
  simp only [zero_add,h.rot]
  exact S.const _

lemma av_rot (h : Radial c) (S : Spin) (y x : ℂ) (r : Circle) :
    av S c y (r * x) = av S c y x := by
  unfold av
  have b := h.bnd (fun u : Circle => (r : ℂ) * x + (u : ℂ) * y)
  refine (S.inv r _ b).symm.trans ?_
  apply S.cong
  intro u
  rw [Circle.coe_mul,mul_assoc,← mul_add,h.rot]

lemma av_neg (h : Radial c) (S : Spin) (y x : ℂ) :
    S (fun u => c (x - (u : ℂ) * y)) = av S c y x := by
  have b := h.bnd (fun u : Circle => x + (u : ℂ) * y)
  refine Eq.trans ?_ (S.inv (-1) _ b)
  apply S.cong
  intro u
  simp [sub_eq_add_neg]

private lemma doubled (h : Radial c) (x : β → ℂ) (a : β → ℝ)
    (d : ℂ) (t : ℝ) (ht : t * t = 1) :
    0 ≤ ∑ i, ∑ j, a i * a j *
      (4 * c (x j - x i) + t * (c (x j - x i + d) + c (x j - x i - d))) := by
  have e := h.pd (Sum.elim x (fun i => x i + d)) (Sum.elim a (fun i => t * a i))
  have d1 (i j) : x j + d - x i = x j - x i + d := by abel
  have d2 (i j) : x j - (x i + d) = x j - x i - d := by abel
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, add_sub_add_right_eq_sub,
    d1,d2] at e
  apply le_of_le_of_eq (add_nonneg e (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (h.pd x a)))
  simp only [← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  linear_combination a i * a j * c (x j - x i) * ht

private lemma averaged (h : Radial c) (S : Spin) (y : ℂ)
    (t : ℝ) (ht : t * t = 1) (x : β → ℂ) (a : β → ℝ) :
    0 ≤ ∑ i, ∑ j, a i * a j * (2 * c (x j - x i) + t * av S c y (x j - x i)) := by
  let F (p : ℂ) (u : Circle) := 4 * c p + t * (c (p + u * y) + c (p - u * y))
  have b (p : ℂ) : Bnd (F p) := (Bnd.const _).add (Bnd.scale _ ((h.bnd _).add (h.bnd _)))
  have e (p : ℂ) : S (F p) = 2 * (2 * c p + t * av S c y p) := by
    have b1 := h.bnd (fun u : Circle => p + u * y)
    have b2 := h.bnd (fun u : Circle => p - u * y)
    unfold F
    change S.toMean _ = _
    rw [S.add (Bnd.const _) (Bnd.scale _ (b1.add b2)), S.const,
      S.scale _ (b1.add b2), S.add b1 b2]
    change 4 * c p + t * (av S c y p + S (fun u => c (p - u * y))) = _
    rw [h.av_neg]
    ring
  have b' (i j) : Bnd (fun u => a i * a j * F (x j - x i) u) := Bnd.scale _ (b _)
  let G (i : β) (u : Circle) := ∑ j, a i * a j * F (x j - x i) u
  have b'' (i) : Bnd (G i) := Bnd.sum univ fun j _ => b' _ _
  have w := S.nonneg (Bnd.sum univ (F := G) (fun i _ => b'' i))
    (fun u => h.doubled x a (u * y) t ht)
  rw [S.sum _ (fun i _ => b'' i)] at w
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ) < 2)
  apply le_of_le_of_eq w
  simp only [mul_sum]
  apply sum_congr rfl
  intro i _
  unfold G
  rw [S.sum _ (fun j _ => b' i j)]
  apply sum_congr rfl
  intro j _
  rw [S.scale _ (b _)]

  rw [e]
  ring

private def move (S : Spin) (c : ℂ → ℝ) (y : ℂ) (t : ℝ) (x : ℂ) :=
  (2 * c x + t * av S c y x) / (2 + t * c y)

private lemma move_mem (h : Radial c) (S : Spin) {y : ℂ} {t : ℝ}
    (ht : t * t = 1) (pos : 0 < 2 + t * c y) : move S c y t ∈ states := by
  constructor
  · simp only [move,h.one,h.av_zero,mul_one,div_self pos.ne']
  · intro u x
    simp only [move,h.rot,h.av_rot]
  intro β inst x a
  unfold move
  simp_rw [← mul_div_assoc,← Finset.sum_div]
  exact div_nonneg (h.averaged S y t ht x a) pos.le

theorem spherical (hc : Pure c) : Spherical c := by
  intro S x y
  have h : Radial c := hc.1
  have b := _root_.abs_le.mp (h.abs_le y)
  have hp : 0 < 2 + 1 * c y := by linarith
  have hm : 0 < 2 + -1 * c y := by linarith
  have d : c ∈ openSegment ℝ (move S c y 1) (move S c y (-1)) := by
    refine ⟨(2+1*c y)/4, (2+ -1*c y)/4, by positivity, by positivity, by ring,?_⟩
    ext z
    simp only [Pi.add_apply, Pi.smul_apply,smul_eq_mul,move]
    have e (a b : ℝ) (ha : 0 < a) : a / 4 * (b / a) = b / 4 := by field_simp
    rw [e _ _ hp,e _ _ hm]
    ring
  have e := hc.2 (h.move_mem S (by norm_num) hp) (h.move_mem S (by norm_num) hm) d
  have u := congrFun e x
  rw [move, div_eq_iff hp.ne'] at u
  change av S c y x = _
  linarith

end Radial
end
end Erdos508.Average
