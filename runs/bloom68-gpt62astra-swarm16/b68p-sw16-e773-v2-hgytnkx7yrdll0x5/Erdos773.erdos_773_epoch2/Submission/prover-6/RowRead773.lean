import Submission.RowReadSlices773
import Submission.RowReadLinear773
import Submission.SquarePin773

/-! # Seven physical coefficients from two-dimensional short-coordinate slices

The mixed carrier is read twice, not by a Bezout combination. The other top coefficients
use three close and two far hits on a dyadic slice. The word pair may be different and
neither the individual carriers nor any coefficient outside these seven is tested.
-/

namespace Erdos773.RowRead
open Finset

private theorem budget_le {K j : ℕ} (hK : 0<K) (hj : j≤8) {c : ℝ}
    (hc : c≤(1024:ℝ)^8) : c*(K:ℝ)^j ≤ cost K := by
  rw [cost,mul_pow]
  exact mul_le_mul hc (pow_le_pow_right₀ (Nat.one_le_cast.mpr hK) hj) (by positivity) (by norm_num)

/-- One dense dyadic slice recovers its pure quadratic coefficient at precision `e/M²`. -/
theorem square_on_slice {M K : ℕ} {F : Finset ℕ} {α β e : ℝ}
    (hK : 0<K) (hM : cost K ≤ (M:ℝ)) (he : 0≤e) (hw : cost K*(e*(M:ℝ)^2) ≤ 1)
    (hb : F ⊆ dyad M) (hc : (M:ℝ) ≤ 4*(K:ℝ)*F.card)
    (ha : ∀ n ∈ F, Close (α*(n:ℝ)^2-β) e) : Approx (cost K) α (cost K*e/(M:ℝ)^2) := by
  have hMp : 0<(M:ℝ) := (by unfold cost; positivity : 0<cost K).trans_le hM
  have hfour : 4*(4*K) ≤ M := by
    have hq := (budget_le (j:=1) (c:=16) hK (by decide) (by norm_num)).trans hM
    simp only [pow_one] at hq
    norm_cast at hq
    omega
  have hfit : 48*((4*K:ℕ):ℝ)*e*(M:ℝ)^2 ≤ 1 := by
    have hq := budget_le (j:=1) (c:=192) hK (by decide) (by norm_num)
    calc _ = (192*(K:ℝ)^1)*(e*(M:ℝ)^2) := by push_cast; ring
         _ ≤ _ := (mul_le_mul_of_nonneg_right hq (by positivity)).trans hw
  obtain ⟨d,hd,hdB,z,hz⟩ := SquarePin.square_pin (by omega : 0<4*K) hfour hb (by exact_mod_cast hc) he hfit ha
  refine ⟨d,hd,?_,z,(le_div_iff₀ (sq_pos_of_pos hMp)).mpr ?_⟩
  · calc (d:ℝ) ≤ 64*(4*(K:ℝ))^3 := by exact_mod_cast hdB
         _ = 4096*(K:ℝ)^3 := by ring
         _ ≤ _ := budget_le hK (by decide) (by norm_num)
  · apply hz.trans
    have hq := budget_le (j:=4) (c:=32768) hK (by decide) (by norm_num)
    apply mul_le_mul_of_nonneg_right _ he
    push_cast
    calc _ = 32768*(K:ℝ)^4 := by ring
         _ ≤ _ := hq

/-- The native finite bounds for a single denominator frozen on distinct dyadic pairs.
Arguments `m,n` are original prime labels, not values in a residue class. -/
def RowHits (E : Finset (ℕ×ℕ)) (q : ℕ) (e e1 cC dC omega cA dA cE dE : ℝ) : Prop :=
  ∀ p ∈ E, let m := (p.1:ℝ); let n := (p.2:ℝ)
    Close ((q:ℝ)*(cC*m^2-dC*n^2)) e ∧ Close ((q:ℝ)*(omega*m*n)) e ∧
      Close ((q:ℝ)*(cA*m-dA*n)) e1 ∧ Close ((q:ℝ)*(cE*n-dE*m)) e1

/-- The two pure quadratics, the mixed difference and the four linear terms, in that order.
No squaring of a modulus in the approximation radius, no extraction of individual `D`s. -/
theorem readout {M K q : ℕ} {E : Finset (ℕ×ℕ)} {e e1 cC dC omega cA dA cE dE : ℝ}
    (hK : 0<K) (hq : 0<q) (hM : cost K ≤ (M:ℝ)) (he : 0≤e) (h1 : 0≤e1)
    (hw : cost K*(e*(M:ℝ)^2+e1) ≤ 1) (hs : E ⊆ dyad M ×ˢ dyad M) (hc : (M:ℝ)^2 ≤ (K:ℝ)*E.card)
    (hh : RowHits E q e e1 cC dC omega cA dA cE dE) :
    let top := fun θ => Approx ((q:ℝ)*cost K) θ (cost K*e/(M:ℝ)^2)
    let lin := fun θ => Approx ((q:ℝ)*cost K) θ (cost K*e1/M)
    top cC ∧ top dC ∧ top omega ∧ lin cA ∧ lin dA ∧ lin cE ∧ lin dE := by
  have hVp : 0 < cost K := by unfold cost; positivity
  have hMp : 0<M := Nat.cast_pos.mp (hVp.trans_le hM)
  have hsq : 1≤(M:ℝ)^2 := one_le_pow₀ (Nat.one_le_cast.mpr hMp)
  have hB := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h1 : e*(M:ℝ)^2 ≤ _) hVp.le
  have htop := hB.trans hw
  have hj : cost K*e ≤ 1 := (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right he hsq) hVp.le).trans htop
  have hl : cost K*e1 ≤ 1 := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (mul_nonneg he (sq_nonneg (M:ℝ)))) hVp.le).trans hw
  obtain ⟨m,_,F,hF,hFc,hFE⟩ := oneLargeSlice hMp hK hs hc
  obtain ⟨n,_,G,hG,hGc,hGE'⟩ := oneLargeSlice hMp hK (swapPairs_subset hs) (by simpa only [card_swapPairs] using hc)
  have hGE (i : ℕ) (hi : i ∈ G) : (i,n) ∈ E := mem_swapPairs.mp (hGE' i hi)
  obtain ⟨A,hA,hAc,hcol⟩ := largeSlices hMp hK hs hc
  dsimp only
  refine ⟨Approx.of_mul hq (square_on_slice (β:=q*dC*(n:ℝ)^2) hK hM he htop hG hGc ?_),
    Approx.of_mul hq (square_on_slice (β:=q*cC*(m:ℝ)^2) hK hM he htop hF hFc ?_),
    Approx.of_mul hq (mixed_on_slices hK hM he hj hA hAc (fun i _ => filter_subset _ _) hcol ?_),
    Approx.of_mul hq (affine_on_slice (β:=q*dA*n) hK hM h1 hl hG hGc ?_),
    Approx.of_mul hq (affine_on_slice (β:=q*cA*m) hK hM h1 hl hF hFc ?_),
    Approx.of_mul hq (affine_on_slice (β:=q*dE*m) hK hM h1 hl hF hFc ?_),
    Approx.of_mul hq (affine_on_slice (β:=q*cE*n) hK hM h1 hl hG hGc ?_)⟩
  · intro i hi; convert (hh _ (hGE i hi)).1 using 1; ring
  · intro i hi; convert (hh _ (hFE i hi)).1.neg using 1; ring
  · intro i _ j hj; convert (hh _ (mem_col.mp hj).2).2.1 using 1; ring
  · intro i hi; convert (hh _ (hGE i hi)).2.2.1 using 1; ring
  · intro i hi; convert (hh _ (hFE i hi)).2.2.1.neg using 1; ring
  · intro i hi; convert (hh _ (hFE i hi)).2.2.2 using 1; ring
  · intro i hi; convert (hh _ (hGE i hi)).2.2.2.neg using 1; ring

end Erdos773.RowRead
