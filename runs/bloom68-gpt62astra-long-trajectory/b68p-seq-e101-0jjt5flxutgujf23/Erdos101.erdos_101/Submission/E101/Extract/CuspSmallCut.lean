import Mathlib
import Submission.E101.Extract.CuspSmallBasic

/-! # Geometric ordered split at small arity

For a span longer than `N*w`, try `N+1` interior thresholds spaced strictly
more than `w` apart. A closed wire interval of length `w` blocks at most one.
This version of the interval-length argument uses no measure or completeness.
-/
namespace E101.CuspSmall

noncomputable section
open Finset E101.CuspInfo
open scoped Classical

variable {ρ K : Type*} {N : ℕ} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private structure Window (s : Finset ρ) (x : ρ → K) where
  lo : K
  hi : K
  bounds : ∀ r ∈ s, x r ∈ Set.Icc lo hi
  left : ∃ r ∈ s, x r = lo
  right : ∃ r ∈ s, x r = hi

private def window {s : Finset ρ} (hs : s.Nonempty) (x : ρ → K) : Window s x :=
  let z := s.image x
  ⟨z.min' (hs.image x), z.max' (hs.image x), fun _ hr =>
    ⟨min'_le _ _ (mem_image_of_mem x hr), le_max' _ _ (mem_image_of_mem x hr)⟩,
    mem_image.mp (z.min'_mem _), mem_image.mp (z.max'_mem _)⟩

private theorem free_threshold (c : Fin N → K) {lo hi w : K} (hw : 0 ≤ w)
    (h : (N : K)*w < hi-lo) : ∃ θ, lo < θ ∧ θ < hi ∧ ∀ l, w/2 < |θ-c l| := by
  let e := (hi-lo-N*w)/(N+2)
  have hd : (0:K) < N+2 := by positivity
  have he : 0 < e := div_pos (by linarith) hd
  have heq : e*(N+2) = hi-lo-N*w := div_mul_cancel₀ _ hd.ne'
  let z (i : Fin (N+1)) := lo + e + (i.val : K)*(w+e)
  have hstep : 0 ≤ w+e := by linarith
  have sep {i j : Fin (N+1)} (hij : i < j) : w < z j - z i := by
    have hij' : (i.val : K) + 1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt hij
    dsimp only [z]; nlinarith only [he, mul_le_mul_of_nonneg_right hij' hstep]
  have ex : ∃ i, ∀ l, w/2 < |z i-c l| := by
    by_contra! hn
    choose f hf using hn
    obtain ⟨i,j,hij,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
    have ha := abs_le.mp (hf i)
    have hb := abs_le.mp (hf j)
    rw [eq] at ha
    rcases lt_or_gt_of_ne hij with hij | hij
    · linarith [sep hij]
    · linarith [sep hij]
  obtain ⟨i,hi'⟩ := ex
  have hn : (i.val : K) ≤ N := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  refine ⟨z i, ?_, ?_, hi'⟩ <;> dsimp only [z]
  · linarith only [mul_nonneg (Nat.cast_nonneg (α := K) i.val) hstep, he]
  · nlinarith only [mul_le_mul_of_nonneg_right hn hstep, heq, he]

private theorem axis_cut {s : Finset ρ} {x y : ρ → K} (X : Window s x) (Y : Window s y)
    {A B : Bank ρ K N} {u v : K} (hA : A.Fits s x y u) (hB : B.Fits s y x v)
    (h : N * (v*(Y.hi-Y.lo)) < X.hi-X.lo) :
    ∃ θ : K, (∀ r ∈ s, x r ≠ θ) ∧ Ordered K s A.name B.name (fun r => decide (θ < x r)) := by
  let w := v*(Y.hi-Y.lo)
  let mid := (Y.hi+Y.lo)/2
  let c (l : Fin N) := B.eval l mid
  obtain ⟨r₀,hr₀,h₀⟩ := X.left
  obtain ⟨r₁,hr₁,h₁⟩ := X.right
  have hY := Y.bounds r₀ hr₀
  have hw : 0 ≤ w := mul_nonneg hB.nonneg (sub_nonneg.mpr (hY.1.trans hY.2))
  obtain ⟨θ,hlo,hhi,hθ⟩ := free_threshold c hw h
  have near (i) (r) (hr : r ∈ s) : |x r-c (B.name i r)| ≤ w/2 := by
    obtain ⟨hmin,hmax⟩ := Y.bounds r hr
    have hy : |y r - mid| ≤ (Y.hi-Y.lo)/2 := by
      dsimp only [mid]; rw [abs_le]; constructor <;> linarith
    rw [hB.incident r hr i]
    dsimp only [c, Bank.eval]
    rw [show B.offset _ + B.slope _ * y r - (B.offset _ + B.slope _ * mid) =
      B.slope (B.name i r) * (y r-mid) by ring, abs_mul]
    calc
      _ ≤ v*((Y.hi-Y.lo)/2) := mul_le_mul (hB.bound _) hy (abs_nonneg _) hB.nonneg
      _ = w/2 := by dsimp only [w]; ring
  have neθ (r) (hr : r ∈ s) : x r ≠ θ := by
    intro heq; have hn := near false r hr; rw [heq] at hn; exact (hθ _).not_ge hn
  refine ⟨θ, neθ, ?_, ?_, ?_⟩
  · intro b; cases b with
    | false => exact ⟨r₀, mem_fiber.mpr ⟨hr₀, by simp [h₀, hlo.not_gt]⟩⟩
    | true => exact ⟨r₁, mem_fiber.mpr ⟨hr₁, by simp [h₁, hhi]⟩⟩
  · refine ⟨fun l => decide (θ < c l), fun i r hr => ?_⟩
    have hn := abs_le.mp (near i r hr)
    have hd := hθ (B.name i r)
    by_cases hc : θ < c (B.name i r)
    · rw [abs_of_neg (sub_neg.mpr hc)] at hd
      simp [hc, show θ < x r by linarith]
    · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt hc))] at hd
      simp [hc, show ¬ θ < x r by linarith]
  · refine ⟨fun l => A.eval l θ, ?_, ?_⟩
    all_goals
      intro r hr
      obtain ⟨hs,ht⟩ := mem_fiber.mp hr
      have heq := (hA.incident r hs false).symm.trans (hA.incident r hs true)
      have hd := sub_pos.mpr (hA.sorted r hs)
      dsimp only [Bank.eval] at heq ⊢
    · have hside : ¬ θ < x r := of_decide_eq_false ht
      nlinarith only [heq, mul_pos hd (sub_pos.mpr ((le_of_not_gt hside).lt_of_ne (neθ r hs)))]
    · have hside : θ < x r := of_decide_eq_true ht
      nlinarith only [heq, mul_pos hd (sub_pos.mpr hside)]

/-- Every nonsingleton subtable admits a strictly separating coordinate cut;
its bit is a physical-label partition in the sending bank and all receiver
heights have the indicated strict order at the actual threshold. -/
theorem Board.ordered_split (D : Board ρ K N) (small : (N:K)^2 * D.u * D.v < 1)
    {s : Finset ρ} (hs : s ⊆ D.rows) (hm : 1 < s.card) :
    (∃ θ : K, (∀ r ∈ s, D.x r ≠ θ) ∧
      Ordered K s D.H.name D.V.name (fun r => decide (θ < D.x r))) ∨
    (∃ θ : K, (∀ r ∈ s, D.y r ≠ θ) ∧
      Ordered K s D.V.name D.H.name (fun r => decide (θ < D.y r))) := by
  have hn := card_pos.mp (Nat.zero_lt_of_lt hm)
  let X := window hn D.x
  let Y := window hn D.y
  by_cases hx : N * (D.v*(Y.hi-Y.lo)) < X.hi-X.lo
  · exact Or.inl (axis_cut X Y (D.horizontal.mono hs) (D.vertical.mono hs) hx)
  apply Or.inr; apply axis_cut Y X (D.vertical.mono hs) (D.horizontal.mono hs)
  by_contra! hy
  have hx' := le_of_not_gt hx
  obtain ⟨r,hr,t,ht,hne⟩ := one_lt_card.mp hm
  obtain ⟨xl,xh⟩ := X.bounds r hr
  obtain ⟨yl,yh⟩ := Y.bounds r hr
  have xpos : 0 < X.hi-X.lo := by
    by_contra! hz
    have ez : X.hi-X.lo = 0 := by linarith
    rw [ez] at hy; simp only [mul_zero] at hy
    obtain ⟨xl',xh'⟩ := X.bounds t ht
    obtain ⟨yl',yh'⟩ := Y.bounds t ht
    exact hne (D.points (hs hr) (hs ht) (Prod.ext (by dsimp [joint]; linarith) (by dsimp [joint]; linarith)))
  have h := mul_le_mul_of_nonneg_left hy (mul_nonneg (Nat.cast_nonneg N) D.vertical.nonneg)
  have h' := mul_lt_mul_of_pos_right small xpos
  nlinarith only [hx', h, h']

end
end E101.CuspSmall
