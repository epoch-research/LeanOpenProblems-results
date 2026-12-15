import Submission.Invariant

/-! # Radial positive-definite correlations of arbitrary colorings

The two averages are iterated (translation first) and discrete. Only
finite sums are interchanged with them.
-/

namespace Erdos508.Average
open Finset
noncomputable section

abbrev Motion := Circle × ℂ

def act (g : Motion) (x : ℂ) : ℂ := g.2 + (g.1 : ℂ) * x

structure IsoMean where
  M : Mean Motion
  trans : ∀ (a : ℂ) (f : Motion → ℝ), Bnd f →
    M (fun g => f (g.1, act g a)) = M f
  rot : ∀ (u : Circle) (f : Motion → ℝ), Bnd f →
    M (fun g => f (u * g.1, g.2)) = M f

theorem isoMean_exists : Nonempty IsoMean := by
  obtain ⟨N,hN⟩ := invariant Circle
  obtain ⟨T,hT⟩ := add_invariant ℂ
  refine ⟨N.nested T Prod.mk, ?_, ?_⟩
  · intro a f hf
    apply N.cong
    intro u
    simpa [act,add_comm] using hT ((u : ℂ) * a) _ (hf.comp (Prod.mk u))
  · intro u f hf
    exact hN u _ (Mean.nested_bnd T Prod.mk hf)

/-- Normalized positive definiteness with rotation invariance. -/
structure Radial (c : ℂ → ℝ) : Prop where
  one : c 0 = 1
  rot : ∀ (u : Circle) (x : ℂ), c (u * x) = c x
  pd : ∀ {β : Type} [Fintype β] (x : β → ℂ) (a : β → ℝ),
    0 ≤ ∑ i, ∑ j, a i * a j * c (x j - x i)

variable {α β : Type} [DecidableEq α]

/-- An indicator of color agreement at two sites after a rigid motion. -/
def matchesAt (f : ℂ → α) (x y : ℂ) (g : Motion) : ℝ :=
  if f (act g x) = f (act g y) then 1 else 0

lemma match_bdd (f : ℂ → α) (x y : ℂ) : Bnd (matchesAt f x y) := by
  refine ⟨1,fun g => ?_⟩
  unfold matchesAt
  split_ifs <;> norm_num

namespace IsoMean
variable (A : IsoMean) (f : ℂ → α)

def corr (x : ℂ) := A.M (matchesAt f 0 x)

lemma corr_move (x y : ℂ) : A.corr f (y - x) = A.M (matchesAt f x y) := by
  unfold corr
  rw [← A.trans x _ (match_bdd _ _ _)]
  apply A.M.cong
  intro g
  simp only [matchesAt,act,mul_zero,add_zero,mul_sub,add_assoc,add_sub_cancel]
  rfl

lemma corr_one : A.corr f 0 = 1 := by
  unfold corr matchesAt
  simp [A.M.const]

lemma corr_rot (u : Circle) (x : ℂ) : A.corr f (u * x) = A.corr f x := by
  unfold corr
  rw [← A.rot u _ (match_bdd f 0 x)]
  apply A.M.cong
  intro g
  simp [matchesAt,act,mul_comm (u:ℂ) (g.1:ℂ),mul_assoc]

lemma corr_unit (h : ∀ x y, dist x y = 1 → f x ≠ f y) {x : ℂ} (hx : ‖x‖ = 1) :
    A.corr f x = 0 := by
  trans A.M (fun _ => 0)
  · apply A.M.cong
    intro g
    apply if_neg
    apply h
    simp [act,hx,Circle.norm_coe]
  · exact A.M.const 0

lemma energy [Fintype β] (x y : β → ℂ) (w : β → ℝ) :
    ∑ i, w i * A.corr f (y i - x i) =
    A.M (fun g => ∑ i, w i * matchesAt f (x i) (y i) g) := by
  rw [A.M.sum _ (F := fun i g => w i * matchesAt f (x i) (y i) g)
    (fun i _ => Bnd.scale _ (match_bdd ..))]
  exact sum_congr rfl fun i _ => by rw [A.corr_move, A.M.scale _ (match_bdd ..)]

lemma finite_pd [Fintype α] [Fintype β] (x : β → ℂ) (a : β → ℝ) (g : Motion) :
    0 ≤ ∑ i, ∑ j, a i * a j * matchesAt f (x i) (x j) g := by
  let v (i : β) (c : α) := if f (act g (x i)) = c then a i else 0
  have h (i j : β) : a i * a j * matchesAt f (x i) (x j) g = ∑ c, v i c * v j c := by
    rw [sum_eq_single (f (act g (x i)))]
    · unfold matchesAt v
      split_ifs <;> simp_all
    · intro c _ hc; simp [v,hc.symm]
    simp
  have row (i : β) : (∑ j, a i * a j * matchesAt f (x i) (x j) g) =
      ∑ c, v i c * ∑ j, v j c := by
    simp_rw [h]
    rw [sum_comm]
    simp_rw [mul_sum]
  simp_rw [row]
  rw [sum_comm]
  simp_rw [← sum_mul]
  -- Collect the two factors of each color separately.
  exact sum_nonneg fun _ _ => mul_self_nonneg _

theorem radial [Fintype α] : Radial (A.corr f) := by
  refine ⟨A.corr_one f,A.corr_rot f,?_⟩
  intro β inst x a
  rw [← Fintype.sum_prod_type' (f := fun i j => a i * a j * A.corr f (x j - x i)),
    A.energy f (fun p : β × β => x p.1) (fun p => x p.2) (fun p => a p.1 * a p.2)]
  apply A.M.nonneg
  · exact Bnd.sum univ fun i _ => Bnd.scale _ (match_bdd ..)
  intro g
  rw [Fintype.sum_prod_type]
  exact finite_pd f x a g

end IsoMean
end
end Erdos508.Average
