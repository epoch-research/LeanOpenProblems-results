import Submission.HN.HNTemp.RibbonContactCompat

/-! Common types for the normalized endpoint. `cross` has the same body as `HN15.Cross`. -/
namespace Erdos508.Contact
open Set Filter
open scoped Topology
noncomputable section

def q (k : Fin 6) := R ^ k.val
def rotO (s : ℕ → ℝ) (n : ℕ) (k : Fin 6) (t : ℝ) := q k * O (s n) t
def rotI (s : ℕ → ℝ) (n : ℕ) (k : Fin 6) (t : ℝ) := q k * I (s n) t
abbrev front (j k : Fin 6) := k=j-1 ∨ k=j ∨ k=j+1

def cross (p : ℂ) (lo hi : ℝ) (Z : ℝ → ℂ) :=
  ∃ a ∈ Ioo lo hi, ∃ b ∈ Ioo lo hi, dist p (Z a) < 1 ∧ 1 < dist p (Z b)

structure Scales (s cut : ℕ → ℝ) : Prop where
  tendsto_s : Tendsto s atTop (𝓝[>] 0)
  tendsto_cut : Tendsto cut atTop (𝓝 0)
  ray_cut : ∀ k : ℝ, 0 < k → ∀ᶠ n in atTop, -k*s n < cut n

-- Purely geometric fields of HN15.RibbonPacket, excluding its two approximating-path fields.
structure StrictPacket (D : Set ℂ) (L : ℝ) (s cut : ℕ → ℝ) where
  oo (k : Fin 6) : ∀ᶠ n in atTop, ∀ᶠ m in atTop,
    (∃ t ∈ Ioo (-L) (cut n), cross (rotO s n k t) (-L) (cut m) (rotO s m (k+1))) ∨
    ∃ t ∈ Ioo (-L) (cut m), cross (rotO s m (k+1) t) (-L) (cut n) (rotO s n k)
  oi (k : Fin 6) : ∀ᶠ n in atTop, ∃ t ∈ Ioo (-L) (cut n),
    cross (rotO s n k t) (-L) (cut n) (rotI s n (k+1))
  center (j : Fin 6) : ∃ p ∈ closure D, ∀ k : Fin 6, ∀ᶠ n in atTop,
    cross p (-L) (cut n) (if front j k then rotO s n k else rotI s n k)
  tips : Fin 3 → ℂ
  tips_mem (j) : tips j ∈ D
  tips_unit : Pairwise fun a b ↦ dist (tips a) (tips b) = 1
  tip_cross (j : Fin 3) : let k : Fin 6 := ⟨2*j.val, by omega⟩
    ∀ᶠ n in atTop, cross (tips j) (-L) (cut n) (rotO s n k) ∨ cross (tips j) (-L) (cut n) (rotI s n k)

theorem q_succ (j : Fin 6) : q (j+1) = q j * R := by
  unfold q
  rw [← pow_succ]
  fin_cases j <;> first | rfl | exact (show (1 : ℂ) = R^6 from R_pow_six.symm)

theorem q_normSq (k : Fin 6) : Complex.normSq (q k)=1 := normSq_R_pow _

theorem F_q (k : Fin 6) (z w : ℂ) : F (q k*z) (q k*w)=F z w := F_rotate _ _ _
end
end Erdos508.Contact
