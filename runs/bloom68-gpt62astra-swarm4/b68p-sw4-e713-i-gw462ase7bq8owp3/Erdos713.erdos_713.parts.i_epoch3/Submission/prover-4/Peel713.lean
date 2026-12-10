import Submission.Peel713Finite
import Submission.Peel713Rough

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # Active-book reduction at `n = 5q²`
The two independent external inputs are `UniformW F` and `UniformCoverage`.
`near_peak_rect` takes a rectangle cap; `near_peak` derives that cap from the
ordinary hereditary rough bound. The conclusion is about a spanning subgraph,
not an abstract book-free graph of comparable size. -/
namespace Erdos713.Peel
open Finset SimpleGraph
open scoped Classical
noncomputable section

abbrev order (q : ℕ) := 5*q^2

/-- Only fixed positive degree/spine parameters are passed to the W lemma.
The square-order degree scale `q` equals `sqrt(n)/sqrt(5)`. -/
def UniformW {W : Type*} (F : SimpleGraph W) : Prop := ∀ D : ℝ, 0 < D → ∀ a : ℝ, 0 < a →
  ∀ r : ℝ, 0 < r → ∃ N₀ : ℕ, ∀ q : ℕ, N₀ ≤ order q → ∀ H : SimpleGraph (Fin (order q)),
  F.Free H → (∀ x, (H.degree x : ℝ) ≤ D*q) → WAt H q a r

/-- Little-oh in *ambient* order, uniformly over all smaller remainders. -/
def UniformCoverage : Prop := ∀ r : ℝ, 0 < r → ∃ N₀ : ℕ, ∀ N ≥ N₀, CoverageAt N r

/-- Actual square-order hosts; `ε` and `N₀` are independent of the graph. -/
def NearPeak {W : Type*} (F : SimpleGraph W) : Prop := ∀ δ : ℝ, 0 < δ →
  ∃ ε : ℝ, 0 < ε ∧ ∃ N₀ : ℕ, ∀ q : ℕ, N₀ ≤ order q → ∀ G : SimpleGraph (Fin (order q)), F.Free G →
    (1-ε)*25*(q : ℝ)^3/2 ≤ G.edgeFinset.card →
    ∃ L : SimpleGraph (Fin (order q)), L ≤ G ∧ D9Free L ∧ (1-δ)*25*(q : ℝ)^3 ≤ 2*(L.edgeFinset.card : ℝ)

/-- Quantitative near-peak reduction from the rectangle version of the cap.
We take `z=min δ 1`, `ε=u=z²/400`, `a=u/56`, `D=2C²/u+1`; the W tolerance
is `u*a/D`. In particular **no** W bound uniform in changing parameters is
assumed. Both thresholds are chosen only after these parameters are fixed. -/
theorem near_peak_rect {W : Type*} (F : SimpleGraph W) {C : ℝ} (hC : 0 ≤ C)
    (hr : ∀ q : ℕ, ∀ G : SimpleGraph (Fin (order q)), F.Free G → ThinRectangle G C)
    (hW : UniformW F) (hc : UniformCoverage) : NearPeak F := by
  intro δ hδ
  let z := min δ 1
  let u := z^2/400
  let a := u/56
  let D := 2*C^2/u+1
  have hz : 0 < z := lt_min hδ (by norm_num)
  have hz' : z ≤ 1 := min_le_right ..
  have hδ' : z ≤ δ := min_le_left ..
  have hu : 0 < u := by dsimp only [u]; positivity
  have ha : 0 < a := by dsimp only [a]; positivity
  have hD : 0 < D := by dsimp only [D]; positivity
  have hCu : 2*C^2 ≤ D*u := by dsimp only [D]; rw [add_mul,div_mul_cancel₀ _ hu.ne',one_mul]; linarith
  obtain ⟨Nw,hw⟩ := hW D hD a ha (u*a/D) (by positivity)
  obtain ⟨Nc,hc⟩ := hc u hu
  obtain ⟨k,hk⟩ := exists_nat_gt (D/u+1)
  refine ⟨u,hu,max (max Nw Nc) (order k),?_⟩
  intro q hqN G hf hG
  have Nw' : Nw ≤ order q := (le_max_left ..).trans ((le_max_left ..).trans hqN)
  have Nc' : Nc ≤ order q := (le_max_right ..).trans ((le_max_left ..).trans hqN)
  have hkle : order k ≤ order q := (le_max_right ..).trans hqN
  have kq : k ≤ q := by
    by_contra! h; exact hkle.not_gt (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)) (by decide))
  have kq' : (k : ℝ) ≤ q := by exact_mod_cast kq
  have hq : 0 < (q : ℝ) := by linarith [div_pos hD hu]
  let n : ℝ := order q
  let p := 5*n*q
  have nsq : n = 5*(q : ℝ)^2 := by simp [n]
  have nn : (Fintype.card (Fin (order q)) : ℝ) = n := by simp [n]
  have hp : p = 25*(q : ℝ)^3 := by dsimp only [p]; rw [nsq]; ring
  obtain ⟨H,hHG,hd,ht⟩ := degree_trim G hC hD hq (hr q G hf)
  have hF : F.Free H := fun ⟨c⟩ => hf ⟨(Copy.ofLE H G hHG).comp c⟩
  rw [nn] at ht
  have tc : 2*(C*n)^2 ≤ D*q*(u*p) := calc
    _ = 2*C^2*n^2 := by ring
    _ ≤ (D*u)*n^2 := mul_le_mul_of_nonneg_right hCu (sq_nonneg n)
    _ = _ := by dsimp only [p]; rw [nsq]; ring
  have tl := le_of_mul_le_mul_left (ht.trans tc) (mul_pos hD hq)
  have hH : (1-2*u)*p ≤ twice H := by
    have high : (1-u)*p ≤ twice G := by rw [hp]; unfold twice; linarith only [hG]
    linarith only [high,tl]
  have hDq : D ≤ u*q := by
    have hr' : D/u ≤ q := by linarith
    linarith only [(div_le_iff₀ hu).mp hr']
  have smallDiag : D*q ≤ u*n := by rw [nsq]; nlinarith only [mul_le_mul_of_nonneg_right hDq hq.le,mul_nonneg hu.le (sq_nonneg (q : ℝ))]
  have hW' := hw q Nw' H hF hd
  have c' : CoverageAt (Fintype.card (Fin (order q))) u := by simpa only [Fintype.card_fin] using hc (order q) Nc'
  obtain ⟨Y,L,hL,hfL,_,hpeak⟩ := finite_reduction H hq (nn.trans nsq) hz hz' (rfl : u = z^2/400) ha hD
    (by dsimp only [a]; linarith) (nn ▸ smallDiag) hd hW' c' (by rwa [nn])
  rw [nn] at hpeak; change (1-z)*p ≤ twice L at hpeak
  have out : (1-δ)*p ≤ twice L := (mul_le_mul_of_nonneg_right (by linarith : 1-δ ≤ 1-z) (by rw [hp]; positivity)).trans hpeak
  refine ⟨L,hL.trans ((keep_le H Y).trans hHG),hfL,?_⟩; rw [hp] at out; linarith only [out,show twice L = 2*(L.edgeFinset.card : ℝ) from rfl]

/-- Main theorem from the ordinary finite rough cap, W and terminal coverage. -/
theorem near_peak {W : Type*} (F : SimpleGraph W) {C : ℝ} (hC : 0 ≤ C) (hcap : RoughCap F C)
    (hW : UniformW F) (hc : UniformCoverage) : NearPeak F :=
  near_peak_rect F (C := 8*C) (by positivity) (fun _ G hf => rectangle_of_cap F hC hcap G hf) hW hc

end
end Erdos713.Peel
