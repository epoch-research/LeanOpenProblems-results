import Submission.CapStats
import Submission.NearBalls14
import Submission.WQuotTail

/-! # Turning an asymptotic codegree cap into finite neighborhood ball estimates

The size and threshold of a row list are fixed before sending the host order to infinity.
The tail tolerance can therefore depend on their choice. The density tolerance and the
lower bound on the target clan size are uniform in both the list and degree bounds.
-/

open Finset Fintype Filter SimpleGraph
open scoped Classical symmDiff

noncomputable section
namespace Erdos713.CapBallsFE

variable {V : Type*} [Fintype V]

abbrev rows (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) : Finset V := G.neighborFinset x

lemma overMass_le (N : V → Finset V) (h : ℕ) :
    RawBalls.overMass N h ≤ CapStats.tail N h + CapStats.flags N := by
  classical
  unfold RawBalls.overMass NearMoments.above CapStats.tail CapStats.flags
  rw [univ_product_univ, sum_filter, Fintype.sum_prod_type]
  calc
    _ ≤ ∑ x : V, ∑ y : V,
        ((if x ≠ y ∧ h < CapStats.codeg N x y then CapStats.codeg N x y else 0) +
          (if x = y then #(N x) else 0)) := by
      refine sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ ?_
      by_cases hxy : x = y
      · subst y
        simp [NearMoments.codeg, CapStats.codeg]
        split <;> omega
      · simp [hxy, CapStats.codeg, NearMoments.codeg]
    _ = _ := by simp [sum_add_distrib]

lemma co_graph (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    QuotTail.coIn G.Adj univ x y = CapStats.codeg (rows G) x y := by
  unfold QuotTail.coIn CapStats.codeg
  congr 1
  ext z
  simp [rows]

lemma tail_graph (G : SimpleGraph V) [DecidableRel G.Adj] (h : ℕ) :
    CapStats.tail (rows G) h = QuotTail.tailMass G.Adj h := by
  simp only [CapStats.tail, QuotTail.tailMass, QuotTail.wt, co_graph]

lemma flags_edges (G : SimpleGraph V) [DecidableRel G.Adj] :
    CapStats.flags (rows G) = 2 * #G.edgeFinset := by
  rw [← G.sum_degrees_eq_twice_card_edges]
  simp [CapStats.flags,rows]

def densityTol (ε : ℝ) := ε^8 / 100
lemma tol_pos {ε : ℝ} (he : 0 < ε) : 0 < densityTol ε := by unfold densityTol; positivity
lemma tol_le {ε : ℝ} (he : 0 ≤ ε) (he' : ε ≤ 1) : densityTol ε ≤ ε := by
  have h := pow_le_pow_of_le_one he he' (show 1 ≤ 8 by decide)
  simp only [pow_one] at h
  unfold densityTol
  linarith

/-- `Input` for the downstream clan-packing stage: unnormalized ℓ¹ control and
density-stable balls with a good center. -/
structure BallData {n : ℕ} (G : SimpleGraph (Fin n)) (D ε : ℝ) (t : ℕ) : Prop where
  l1 : ∑ v, |(G.degree v:ℝ)-D| ≤ ε^4 * n * D
  centers : ∃ A : Finset (Fin n), (1-4*ε^2)*(n:ℝ) ≤ (#A:ℝ) ∧
    ∀ a ∈ A, |(G.degree a:ℝ)/D-1| ≤ ε ∧
      (1-18*ε)*t ≤ (#(RawBalls.B (rows G) a (5*ε*D)):ℝ) ∧
      (#(RawBalls.B (rows G) a (15*ε*D)):ℝ) ≤ (1+20*ε)*t

/-- Uniformly in fixed degree and macro-list bounds, a sufficiently strong cap and
one crude residual estimate (`2n²`, diagonals included) suffice to extract the balls. -/
theorem eventual_balls {ε K : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1/1000)
    (t h L B : ℕ) (ht : 50 ≤ densityTol ε*t) (hh : t ≤ h) (hh' : h ≤ t+5) (hL : L ≤ 5) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) (T : Fin n → Finset (Fin n)),
      (∀ a b, b ∈ T a ↔ a ∈ T b) → (∀ a, #(T a) ≤ B) →
      (∀ a b, Real.sqrt (t*(n:ℝ))/2 ≤ (NearMoments.codeg (rows G) a b:ℝ) → b ∈ T a) →
      (∀ v, (G.degree v:ℝ) ≤ K * Real.sqrt n) →
      ((1-densityTol ε)*(n:ℝ)*Real.sqrt (t*(n:ℝ)) ≤ 2 * (#G.edgeFinset:ℝ)) →
      ((QuotTail.tailMass G.Adj h:ℝ) ≤ ρ*(n:ℝ)^2) →
      ((RawBalls.resTotal (rows G) T L:ℝ) ≤ 2*(n:ℝ)^2) →
      BallData G (Real.sqrt (t*(n:ℝ))) ε t := by
  let w := densityTol ε
  let c := ((B*2^B:ℕ):ℝ)^2
  let ρ := min w (ε^8/(32*(c+1)))
  have hc : 0 ≤ c := sq_nonneg _
  have hw : 0 < w := tol_pos hε
  have hr : 0 < ρ := lt_min hw (by positivity)
  have hrw : ρ ≤ w := min_le_left ..
  have hcr : c * (2*ρ) ≤ ε^8/16 := by
    have H : ρ*(32*(c+1)) ≤ ε^8 := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
    nlinarith only [H,hr.le]
  have ht0 : 0 < t := by by_contra k; norm_num [Nat.eq_zero_of_not_pos k] at ht
  have ht1 : (1:ℝ) ≤ t := by exact_mod_cast ht0
  have he1 : ε ≤ 1 := by linarith
  have he4 : ε^8 ≤ ε^4 := pow_le_pow_of_le_one hε.le he1 (by decide)
  have he8 : ε^8 ≤ 1 := pow_le_one₀ hε.le he1
  have hws : 40*w ≤ ε^4 := by dsimp [w,densityTol]; linarith [pow_nonneg hε.le 8]
  have hws' : 5*w ≤ (ε^4)^2 := by dsimp [w,densityTol]; nlinarith only [pow_nonneg hε.le 8]
  have hw1 : 3*w ≤ 1 := by dsimp [w,densityTol]; linarith
  have ht50 : 50 ≤ w*(t:ℝ) := ht
  have hh_le : (h:ℝ) - t ≤ 5 := by exact_mod_cast (by omega : (h:ℤ)-t≤5)
  have ht3 : (1:ℝ) ≤ (t:ℝ)^3 := one_le_pow₀ ht1
  refine ⟨ρ,hr,?_⟩
  have qinf : Tendsto (fun n : ℕ ↦ Real.sqrt n) atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [qinf.eventually_ge_atTop (K/ρ), eventually_gt_atTop 0] with n hnK hnp
  intro G T hsT hT hlist hmax he htail hres
  let N := (rows G)
  let D := Real.sqrt ((t:ℝ)*n)
  have hs : ∀ x y, x ∈ N y ↔ y ∈ N x := fun x y ↦ by simp [N,rows,G.adj_comm]
  have hD : 0 < D := Real.sqrt_pos.mpr (by positivity)
  have hDS : D^2 = (t:ℝ)*n := Real.sq_sqrt (by positivity)
  have hflags : (CapStats.flags N : ℝ) ≤ ρ*(n:ℝ)^2 := by
    have H : (CapStats.flags N : ℝ) ≤ (n:ℝ)*(K*Real.sqrt n) := by
      simp only [CapStats.flags, Nat.cast_sum, N, rows, card_neighborFinset_eq_degree]
      calc _ ≤ ∑ _ : Fin n, K*Real.sqrt n := sum_le_sum fun v _ ↦ hmax v
           _ = _ := by simp
    have J := (div_le_iff₀ hr).mp hnK
    have J' := mul_le_mul_of_nonneg_right J (Real.sqrt_nonneg (n:ℝ))
    have HS : Real.sqrt n * ρ * Real.sqrt n = ρ * (n:ℝ) := by
      rw [mul_comm _ ρ, mul_assoc, Real.mul_self_sqrt (by positivity)]
    rw [HS] at J'
    apply H.trans
    calc _ ≤ (n:ℝ)*(ρ*n) := mul_le_mul_of_nonneg_left J' (by positivity)
         _ = _ := by ring
  have habs : (CapStats.tail N h:ℝ) ≤ ρ*(n:ℝ)^2 := by simpa [N,tail_graph] using htail
  have hlow : (1-w)*(n:ℝ)*D ≤ (CapStats.flags N:ℝ) := by simpa [N,flags_edges,D,w] using he
  have H := CapStats.statistics N hs h t hh (d:=D) (ε:=w)
  simp only [Fintype.card_fin] at H
  have hu := (hrw.trans (le_mul_of_one_le_right hw.le ht1))
  have ⟨I,I',I''⟩ := H hDS hD (hh_le.trans (by linarith))
    (hflags.trans (mul_le_mul_of_nonneg_right hu (sq_nonneg _)))
    (habs.trans (mul_le_mul_of_nonneg_right hu (sq_nonneg _))) hlow
  have hnorm : (∑ v, |RawBalls.d N D v - 1|) ≤ ε^4*n := by
    apply le_of_sq_le_sq _ (by positivity)
    calc _ ≤ _ := I''
         _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right hws' (sq_nonneg _)
  refine ⟨?_,?_⟩
  · have Hid (v : Fin n) : |(G.degree v:ℝ)-D| = |RawBalls.d N D v-1| * D := by
      rw [← abs_of_nonneg hD.le, ← abs_mul, abs_of_pos hD, sub_mul, one_mul]
      congr 1
      simp [RawBalls.d,N,rows,hD.ne']
    change (∑ v : Fin n, |(G.degree v:ℝ)-D|) ≤ ε^4*n*D
    simp_rw [Hid]
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right hnorm hD.le
  have hd2 : (RawBalls.dsq N:ℝ) ≤ 2*(t:ℝ)*(n:ℝ)^2 := by
    simp only [RawBalls.dsq,Nat.cast_sum,Nat.cast_pow]
    exact I.trans (by gcongr; linarith)
  have pairId : RawBalls.pairDef N t = CapStats.deficit N t := by
    simp [RawBalls.pairDef,CapStats.deficit,Fintype.sum_prod_type,NearMoments.codeg,CapStats.codeg]
  have hdef : (RawBalls.pairDef N t:ℝ) ≤ (ε^4/4)*t*(n:ℝ)^2 := by
    rw [pairId]
    exact I'.trans (by gcongr; linarith)
  have ho : (RawBalls.overMass N h:ℝ) ≤ (2*ρ)*(n:ℝ)^2 := by
    have H : (RawBalls.overMass N h:ℝ) ≤ (CapStats.tail N h:ℝ)+(CapStats.flags N:ℝ) := by exact_mod_cast overMass_le N h
    linarith only [H,habs,hflags]
  have hbig : c*(RawBalls.overMass N h:ℝ) ≤ ε^8/16*(t:ℝ)^3*(n:ℝ)^2 := by
    calc _ ≤ c*(2*ρ*(n:ℝ)^2) := mul_le_mul_of_nonneg_left ho hc
         _ = (c*(2*ρ))*(n:ℝ)^2 := by ring
         _ ≤ (ε^8/16)*(n:ℝ)^2 := mul_le_mul_of_nonneg_right hcr (sq_nonneg _)
         _ ≤ _ := by gcongr; exact le_mul_of_one_le_right (by positivity) ht3
  have hWt := mul_le_mul_of_nonneg_right hws (by positivity : (0:ℝ) ≤ t)
  obtain ⟨A,hA,hB⟩ := RawBalls.finite_balls N T (D:=D) (ε:=ε) (t:=t) (k:=h) (L:=L) (K:=B)
    (fun x y ↦ hs y x) hsT hT hD (by simpa using hDS) ht0 hε hε' hlist
    (by rw [Nat.cast_sub hh]; nlinarith only [hh_le, hWt, ht50])
    (by
      have L' : (L:ℝ) ≤ 5 := by exact_mod_cast hL
      nlinarith only [L',hWt,ht50])
    (by simpa using hnorm) (by simpa using hd2) (by simpa using hdef)
    (by rw [Fintype.card_fin]; exact hres.trans (by gcongr; nlinarith only [hWt,ht50]))
    (by simpa only [Fintype.card_fin] using hbig)
  exact ⟨A, by simpa using hA, fun a ha ↦ by simpa only [RawBalls.d,N,rows,card_neighborFinset_eq_degree] using hB a ha⟩

end Erdos713.CapBallsFE

#print axioms Erdos713.CapBallsFE.eventual_balls
