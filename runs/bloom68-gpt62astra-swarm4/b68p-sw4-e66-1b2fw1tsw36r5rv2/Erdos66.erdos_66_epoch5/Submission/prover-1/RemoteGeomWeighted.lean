import Submission.RemoteGeomGraph
import Submission.RemoteGeomScale

/-! Scheduler-facing squared mass/star estimates. `x,y` bound the selectors
after removing their respective boosts. Typically `x² S, y² N ≲ log(n+1)`
with `N=n+1`. There are no asymptotic hypotheses in these finite inequalities. -/
noncomputable section
namespace Erdos66.Geom.Remote
open Finset Layout Erdos66.Seam
open scoped unitInterval
variable {A : Layout} {s t n S : ℕ} {X : Finset Pair} {p R : ℕ → ℕ}

abbrev countLimit (A : Layout) (p R : ℕ → ℕ) (s t S : ℕ) :=
  min (rawBound A s t S (singleU p R) (pairV R)) (headBound A s S (singleU p R))
abbrev totalCharge (A : Layout) (s t : ℕ) := max (rawCharge A s t) (headCharge A s)

lemma Z_le_twice (h₁ : C A s ≤ 2*S) (h₂ : D A t ≤ 2*S) : Z A s t ≤ 2*S := by
  rcases le_total (A.hi s) (A.lo t) with h|h
  · simpa only [Z,Zidx,max_eq_right h] using h₂
  · simpa only [Z,Zidx,max_eq_left h] using h₁

lemma count_scale (h : Windows A s t) (hm : ∀ f, A.M f=(p f*R f)^2) (hr : ∀ f, 0<R f)
    (hs : C A s ≤ 2*S) : (countLimit A p R s t S*boost A p s*boost A p t)^2 ≤
      30*totalCharge A s t*S*max S (C A t) := by
  by_cases hd : D A t ≤ 2*S
  · apply le_trans _ ((raw_scale h hm (Z_le_twice hs hd)).trans ?_)
    · exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (min_le_left ..))) _
    · gcongr; exact le_max_left ..
  · apply le_trans _ ((head_scale h hm hr hs (by omega)).trans ?_)
    · exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (min_le_right ..))) _
    · apply Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide : 25 ≤ 30) (le_max_right ..))) (le_max_right ..)

/-- Bounds at both *actual* endpoints; no constant-probability or lower bound is required. -/
structure SelectorBound (A : Layout) (p : ℕ → ℕ) (s t : ℕ) (θ : Key → I) (X : Finset Pair) (x y : ℝ) : Prop where
  xpos : 0 ≤ x
  ypos : 0 ≤ y
  bound : ∀ z ∈ X, (θ (left A z) : ℝ) ≤ (boost A p s : ℝ)*x ∧ (θ (right A z) : ℝ) ≤ (boost A p t : ℝ)*y

open Classical in
abbrev edgeMass (A : Layout) (θ : Key → I) (X : Finset Pair) := mass θ (endsOf (left A) (right A)) X
open Classical in
abbrev starMass (A : Layout) (θ : Key → I) (n : ℕ) (X : Finset Pair) (v : Key) :=
  ∑ w ∈ nbrs (left A) (right A) X v \ free A n v, (θ w : ℝ)

variable {θ : Key → I} {x y N Lx Ly : ℝ}

/-- With both `Lx,Ly=O(log n)` this gives precisely the `sqrt(max(S,C_t)/N)`
gain for the mean, including bins straddling the tiny/large cut. -/
theorem weighted_mass (h : Windows A s t) (hne : s ≠ t) (hm : ∀ f, A.M f=(p f*R f)^2) (hr : ∀ f, 0<R f)
    (hb : LocalBounds A (singleU p R) (pairV R) four) (hd : X ⊆ dyad A s t n S) (hs : C A s ≤ 2*S)
    (H : SelectorBound A p s t θ X x y) (hN : 0 ≤ N) (hx : x^2*S ≤ Lx) (hy : y^2*N ≤ Ly) :
    (edgeMass A θ X)^2 * N ≤ 30*(totalCharge A s t:ℝ)*(max S (C A t):ℕ)*(Lx*Ly) := by
  let w := countLimit A p R s t S * boost A p s * boost A p t
  have hm₀ := mass_dyad θ hne h hb hd (mul_nonneg (Nat.cast_nonneg _) H.xpos) (mul_nonneg (Nat.cast_nonneg _) H.ypos) H.bound
  have hmass : edgeMass A θ X ≤ (w:ℝ)*(x*y) := hm₀.trans_eq (by dsimp [w,countLimit]; push_cast; ring)
  have hcs : (w:ℝ)^2 ≤ 30*(totalCharge A s t:ℝ)*S*(max S (C A t):ℕ) := by exact_mod_cast count_scale h hm hr hs
  calc _ ≤ ((w:ℝ)*(x*y))^2*N := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mass_nonneg ..) hmass 2) hN
       _ = (w:ℝ)^2 * (x^2*y^2*N) := by ring
       _ ≤ (30*(totalCharge A s t:ℝ)*S*(max S (C A t):ℕ)) * (x^2*y^2*N) := mul_le_mul_of_nonneg_right hcs (by positivity)
       _ = (30*(totalCharge A s t:ℝ)*(max S (C A t):ℕ))*((x^2*S)*(y^2*N)) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul hx hy (by positivity) ((by positivity : 0 ≤ x^2*(S:ℝ)).trans hx)) (by positivity)

/-- Fixed small-stage key: `star² ≤ oldCharge·C_t·Ly/(D_s N)`. -/
theorem weighted_old (h : Windows A s t) (hne : s ≠ t) (hm : ∀ f, A.M f=(p f*R f)^2) (hr : ∀ f, 0<R f)
    (hb : LocalBounds A (singleU p R) (pairV R) four) (hd : X ⊆ dyad A s t n S) (H : SelectorBound A p s t θ X x y)
    (hN : 0 ≤ N) (hy : y^2*N ≤ Ly) (v : Key) (hv : v.stage=s) :
    (starMass A θ n X v)^2 * D A s * N ≤ (oldCharge A s t R:ℝ)*C A t*Ly := by
  let w := oldBound A s t (singleU p R) four * boost A p t
  have ht := neighbor_dyad θ hne h hb hd (mul_nonneg (Nat.cast_nonneg _) H.xpos) (mul_nonneg (Nat.cast_nonneg _) H.ypos) H.bound v
  rw [if_pos hv] at ht
  have hs : starMass A θ n X v ≤ (w:ℝ)*y := ht.trans_eq (by dsimp [w]; push_cast; ring)
  have hcs : (w:ℝ)^2*D A s ≤ (oldCharge A s t R:ℝ)*C A t := by exact_mod_cast old_scale h hm hr
  have h₀ : 0 ≤ starMass A θ n X v := sum_nonneg (fun _ _ => (θ _).2.1)
  calc _ ≤ ((w:ℝ)*y)^2 * D A s * N := by gcongr
       _ = ((w:ℝ)^2*D A s)*(y^2*N) := by ring
       _ ≤ _ := mul_le_mul hcs hy (by positivity) (by positivity)

/-- Fixed larger-stage key: unlike the small-center estimate this gain is
independent of the upper period. If the whole dyad is tiny the LHS is zero. -/
theorem weighted_big (h : Windows A s t) (hne : s ≠ t) (hm : ∀ f, A.M f=(p f*R f)^2) (hr : ∀ f, 0<R f)
    (hb : LocalBounds A (singleU p R) (pairV R) four) (hd : X ⊆ dyad A s t n S) (hs : C A s ≤ 2*S)
    (H : SelectorBound A p s t θ X x y) (hx : x^2*S ≤ Lx) (v : Key) (hv : v.stage≠s) :
    (starMass A θ n X v)^2 * D A s ≤ 10*(bigCharge A s t R:ℝ)*Lx := by
  let w := bigBound A s t S (pairV R) * boost A p s
  have ht := neighbor_dyad θ hne h hb hd (mul_nonneg (Nat.cast_nonneg _) H.xpos) (mul_nonneg (Nat.cast_nonneg _) H.ypos) H.bound v
  rw [if_neg hv] at ht
  have h₀ : 0 ≤ starMass A θ n X v := sum_nonneg (fun _ _ => (θ _).2.1)
  split_ifs at ht with hD
  · have hstar : starMass A θ n X v ≤ (w:ℝ)*x := ht.trans_eq (by dsimp [w]; push_cast; ring)
    have hcs : (w:ℝ)^2*D A s ≤ 10*(bigCharge A s t R:ℝ)*S := by exact_mod_cast big_scale h hm hr (Z_le_twice hs hD.le)
    calc _ ≤ ((w:ℝ)*x)^2 * D A s := by gcongr
         _ = ((w:ℝ)^2*D A s)*x^2 := by ring
         _ ≤ (10*(bigCharge A s t R:ℝ)*S)*x^2 := mul_le_mul_of_nonneg_right hcs (sq_nonneg _)
         _ = 10*(bigCharge A s t R:ℝ)*(x^2*S) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left hx (by positivity)
  · rw [show starMass A θ n X v=0 from le_antisymm ht h₀]; have := (by positivity : 0 ≤ x^2*(S:ℝ)).trans hx; simp only [zero_pow (by decide : 2 ≠ 0),zero_mul]; positivity

end Erdos66.Geom.Remote
