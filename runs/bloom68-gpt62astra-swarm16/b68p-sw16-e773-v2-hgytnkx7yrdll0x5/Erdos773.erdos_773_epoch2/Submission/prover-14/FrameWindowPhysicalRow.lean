import Submission.FrameWindowGeometry
import Submission.OddPrimeWindow

/-! # The physical long-window test for two original dyadic labels

The signed change of coordinates for targets 1 and 3 is `forward (−h,t)`.
This exchanges the two inclusive radii in the Fourier expansion. The only
word to be reflected is the stationary fourth one; the moving words in
primitive order are the original second, first and third words.
-/

noncomputable section
namespace Erdos773.FrameWindowPhysical
open Finset FrameWindow
open OddPrimeWindow (forward boxMean volume relativeScale)

abbrev Short := ℕ × ℕ
abbrev halfM (b : Short) : ℤ := ((b.1:ℤ)+b.2)/2
abbrev halfN (b : Short) : ℤ := ((b.1:ℤ)-b.2)/2

/-- The physical long radii: natural division floors the first endpoint. -/
def radius (M N : ℕ) (b : Short) : ℕ := 2*M*N/(b.1*b.2)
def height (M N : ℕ) : ℕ := ⌈(N:ℝ)/M⌉₊

@[simp] theorem height_mul {M : ℕ} (hM : 0 < M) (L : ℕ) : height M (M*L) = L := by
  simp [height, hM.ne']

/-- Original physical order; no symmetry or reality hypothesis on the words. -/
def four (p q : ℤ) (f g h e : ℤ → ℂ) (v : Pt) : ℂ :=
  f (lin1 p q v) * g (lin2 p q v) * h (lin3 p q v) * e (lin4 p q v)

def rowMean (M N : ℕ) (b : Short) (f g h e : ℤ → ℂ) : ℂ :=
  boxMean (radius M N b) (height M N) (four b.1 b.2 f g h e)

/-- In the ordinary chart the old slots are `(P'₁,−P'₂,P'₄,P'₃)`. -/
theorem forward_slots (m n : ℤ) (v : Pt) :
    lin1 (m+n) (m-n) v = lin1 m n (forward v) ∧
    lin2 (m+n) (m-n) v = -lin2 m n (forward v) ∧
    lin3 (m+n) (m-n) v = lin4 m n (forward v) ∧
    lin4 (m+n) (m-n) v = lin3 m n (forward v) := by
  dsimp [lin1, lin2, lin3, lin4, forward]; and_intros <;> ring

/-- In the signed chart the new slots are `(old₂,old₁,old₃,−old₄)`. -/
theorem signed_slots (m n : ℤ) (v : Pt) :
    let z := forward (-v.2,v.1)
    lin1 m n z = lin2 (m+n) (m-n) v ∧ lin2 m n z = lin1 (m+n) (m-n) v ∧
    lin3 m n z = lin3 (m+n) (m-n) v ∧ lin4 m n z = -lin4 (m+n) (m-n) v := by
  dsimp [lin1, lin2, lin3, lin4, forward]; and_intros <;> ring

/-- The coordinate permutation is on the independent long intervals only. -/
theorem rotate_mean (R S : ℕ) (G : Pt → ℂ) :
    boxMean R S (fun v ↦ G (-v.2,v.1)) = boxMean S R G := by
  unfold boxMean; rw [show volume R S = volume S R from mul_comm .., sum_comm]
  congr 1
  apply sum_nbij' (fun x : ℤ ↦ -x) (fun x : ℤ ↦ -x)
  · intro x hx; simp only [OddPrimeWindow.box, mem_Icc] at hx ⊢; omega
  · intro x hx; simp only [OddPrimeWindow.box, mem_Icc] at hx ⊢; omega
  · simp
  · simp
  · intros; rfl

theorem signed_mean (R S : ℕ) (m n : ℤ) (f g h e : ℤ → ℂ) :
    boxMean R S (four (m+n) (m-n) f g h e) = boxMean S R (fun v ↦
      e (-lin4 m n (forward v)) * three m n g f h (forward v)) := by
  rw [← rotate_mean R S]
  apply congrArg (boxMean R S); funext v
  obtain ⟨h₁,h₂,h₃,h₄⟩ := signed_slots m n v
  simp only [four, three, h₁, h₂, h₃, h₄, neg_neg]; ring

/-- The normalized Fourier cost has no width loss, even for the smallest
first inclusive interval in the dyadic rectangle. -/
theorem scale_le_one {M L : ℕ} (hM : 0 < M) {b : Short}
    (hb : b ∈ Icc M (2*M) ×ˢ Icc M (2*M)) :
    relativeScale (L:ℝ) L (radius M (M*L) b) ≤ 1 := by
  obtain ⟨⟨hp,hp'⟩,hq,hq'⟩ := (show (M ≤ b.1 ∧ b.1 ≤ 2*M) ∧ M ≤ b.2 ∧ b.2 ≤ 2*M by
    simpa only [mem_product, mem_Icc] using hb)
  let U := 2*M*(M*L)
  let d := b.1*b.2
  have hd : 0 < d := Nat.mul_pos (hM.trans_le hp) (hM.trans_le hq)
  have hl : L*d < (2*(U/d+1))*d := calc
    _ ≤ L*((2*M)*(2*M)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hp' hq')
    _ = 2*U := by dsimp [U]; ring
    _ < 2*(d*(U/d+1)) := Nat.mul_lt_mul_of_pos_left (Nat.lt_mul_div_succ U hd) (by decide)
    _ = _ := by ring
  have hh := Nat.lt_of_mul_lt_mul_right hl
  have hr : L ≤ 2*(U/d)+1 := by omega
  have vol : L^2 ≤ volume L (radius M (M*L) b) := by
    rw [sq]; exact Nat.mul_le_mul (by omega) hr
  unfold relativeScale
  exact (div_le_one (by unfold volume; positivity)).mpr (by exact_mod_cast vol)

open OddPrimeWindow (Grid gridSlope addChar scaledCoeff)

theorem short_sizes {M : ℕ} {b : Short} (hb : b ∈ Icc M (2*M) ×ˢ Icc M (2*M)) :
    (M:ℤ)^2 ≤ halfM b^2 + halfN b^2 ∧ |halfM b| ≤ 2*(M:ℤ) ∧ |halfN b| ≤ 2*(M:ℤ) := by
  apply half_sizes <;> apply mem_Icc.mpr
  · exact_mod_cast mem_Icc.mp (mem_product.mp hb).1
  · exact_mod_cast mem_Icc.mp (mem_product.mp hb).2

/-- Actual signed Fourier representation of the physical mean on the full lattice. -/
theorem row_repr {M N L : ℕ} (hM : 0<M) (hL : 0<L) (hN : N=M*L) {b : Short}
    (hb : b ∈ Icc M (2*M) ×ˢ Icc M (2*M)) (ho : (b.1:ℤ)%2 = (b.2:ℤ)%2)
    (f g h e : ℤ → ℂ) (hf : ∀ x ∉ FrameWindow.box N, f x=0) (hg : ∀ x ∉ FrameWindow.box N, g x=0) :
    rowMean M N b f g h e = ∑ j : Grid (4*L), scaledCoeff L L (radius M N b) (4*L) j *
      ((∑' v : Pt, addChar (gridSlope j) v * (e (-lin4 (halfM b) (halfN b) v) *
        three (halfM b) (halfN b) g f h v)) / (L:ℂ)^2) := by
  let G (v : Pt) := e (-lin4 (halfM b) (halfN b) v) * three (halfM b) (halfN b) g f h v
  have hs := three_off hM hN.le (short_sizes hb).1 g f h hg hf
  have hG : ∀ v ∉ OddPrimeWindow.square (2*L), G v = 0 := fun v hv ↦ by simp [G, hs v hv]
  have hrep := OddPrimeWindow.compact_mean_eq_twists (R := L) (S := radius M N b)
    (K := 4*L) (by omega) (L := (L:ℝ)) (by positivity) 0 G hG
  have hm : halfM b + halfN b = (b.1:ℤ) := by dsimp [halfM, halfN]; omega
  have hn : halfM b - halfN b = (b.2:ℤ) := by dsimp [halfM, halfN]; omega
  have hmean := signed_mean (radius M N b) L (halfM b) (halfN b) f g h e
  rw [hm, hn] at hmean
  rw [rowMean, show height M N = L by rw [hN, height_mul hM]]
  apply hmean.trans; simpa only [OddPrimeWindow.twist_zero_freq, one_mul, OddPrimeWindow.pullFreq_zero,
    zero_add, G, addChar, AddChar.coe_mk, Complex.ofReal_natCast] using hrep

/-- The common 1D period is `8L+1`, so `log(P+1) ≤ log(10N)`. -/
theorem coeff_budget {M N L : ℕ} (hM : 0<M) (hL : 0<L) (hN : N=M*L) {b : Short}
    (hb : b ∈ Icc M (2*M) ×ˢ Icc M (2*M)) :
    (∑ j : Grid (4*L), ‖scaledCoeff L L (radius M N b) (4*L) j‖) ≤
      100*(Real.log (10*(N:ℝ)))^2 := by
  have hLN : L ≤ N := hN ▸ Nat.le_mul_of_pos_left _ hM
  have hP : ChirpWindow.period (4*L)+1 ≤ (10*N)^1 := by simp only [ChirpWindow.period, pow_one]; omega
  apply (OddPrimeWindow.scaled_l1 ..).trans
  apply (mul_le_of_le_one_left (by unfold OddPrimeWindow.budget; positivity)
    (hN ▸ scale_le_one (L := L) hM hb)).trans
  simpa using OddPrimeWindow.budget_le_log_sq hP

/-- One row of the physical estimate, before removing the zero lag. Only the
first two words need compact support here. -/
theorem physical_row {M N L H : ℕ} (hM : 0<M) (hL : 0<L) (hH : 0<H) (hN : N=M*L) (hHM : H*M≤L)
    {b : Short} (hb : b ∈ Icc M (2*M) ×ˢ Icc M (2*M)) (ho : (b.1:ℤ)%2=(b.2:ℤ)%2)
    (f g h e : ℤ → ℂ) (hf : ∀ x ∉ FrameWindow.box N, f x=0) (hg : ∀ x ∉ FrameWindow.box N, g x=0)
    (he : ∀ x, ‖e x‖ ≤ 1) :
    ‖rowMean M N b f g h e‖^2 ≤ (810000*(Real.log (10*(N:ℝ)))^4) *
      ∑ a ∈ lags H, lagWeight H a * ‖count (1/(L:ℝ)^2) (halfM b) (halfN b) a g f h‖ := by
  obtain ⟨hmag,hm,hn⟩ := short_sizes hb
  have hr := bounded_row univ _ (fun j : Grid (4*L) ↦ addChar (gridSlope j))
    (coeff_budget hM hL hN hb) (fun j _ v ↦ OddPrimeWindow.norm_twist _ v) hM hL hH hN.le hHM
    hmag hm hn g f h (fun x ↦ e (-x)) hg hf (fun x ↦ he (-x)) _ (row_repr hM hL hN hb ho f g h e hf hg)
  convert hr using 2; ring

end Erdos773.FrameWindowPhysical
