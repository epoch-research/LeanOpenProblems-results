import Submission.QuotScalar713
import Submission.QuotMask713
import Submission.QuotCover713
import Submission.QuotSupply713
import Submission.NearDesign713
import Submission.OffOrder713

/-! # A near-Moore quotient with split-Fano obstruction cannot have off-dyadic order. -/

namespace Erdos713.OffQuotient
open SimpleGraph Finset Stab QuotScalar Erdos713.Quotient FanGuest
open scoped Classical

theorem obstruction {V : Type*} [Fintype V] (G : SimpleGraph V) (B : Finset (Finset V))
    {R D : ℝ} {k j : ℕ} (hblocks : Stab.Blocks G B R D eps)
    (hk : 100 ≤ k) (hguest : (guest k).Free G) (hn : 0 < nr V) (hD : 0 < D) (hR : 0 < R)
    (hrel : D^2 = R*nr V) (hrho : R ≤ rho*D)
    (hrR : (fiberSize k : ℝ) ≤ R) (hRr : R ≤ 1.001*(fiberSize k : ℝ))
    (hbudget : 2*((FanLift.size k : ℝ)+100) ≤ ell*D/R)
    (horder : nr V = 2*(fiberSize k : ℝ)*((2:ℝ)^j)^2) (hQ : (10:ℝ)^22 ≤ (2:ℝ)^j) : False := by
  classical
  obtain ⟨hℓ, hℓ₁, he, he₁, ht, ht₁⟩ := supply_constants
  obtain ⟨F, hF, hcut, _, hLift⟩ := exists_pruned_blocks G B hblocks hk hℓ hℓ₁ he he₁ ht ht₁ hrR hRr hbudget
  have hfree : NonFano.P.Free F := fun e => hguest (FanLift.lift F G _ hk hLift e)
  have hM : 0 ≤ nr B := Nat.cast_nonneg _
  obtain ⟨hcard₁, hcard₂⟩ : nr B*(1-eps)*R ≤ nr V ∧ (1-eps)*nr V ≤ nr B*(1+eps)*R := by
    simpa only [nr, Fintype.card_coe] using blocks_card_bounds hblocks
  have hprune := (flags_under_sub_le G B (dense G B theta) F hblocks.size_hi hF).trans
    (mul_le_mul_of_nonneg_left hcut (sq_nonneg _))
  have hmask := flags_dense_loss G B (θ := theta) hblocks (by norm_num [theta]) (by norm_num [rho]) hrho
  have htotal := loss_le hn hD hR hM hcard₁ (lost := flags G - flags (under G F)) (by
    calc
      _ = (flags G - flags (under G (dense G B theta))) +
          (flags (under G (dense G B theta)) - flags (under G F)) := by ring
      _ ≤ _ := add_le_add hmask hprune)
  have hpos : 0 < (1-eps)*R := mul_pos (by norm_num [eps]) hR
  have hraw := smallPairs_le_of_under G B F hblocks.disjoint hpos hblocks.size_lo hblocks.deg_hi hpos
  have hpair := holes_le hn hD hR hM hrel hcard₂ htotal (hraw.trans (add_le_add hblocks.pair_hi le_rfl))
  have hdeg (b : B) : d F b ≤ (1+xi)*Real.sqrt (nr B) := by
    have hd : d F b ≤ d (dense G B theta) b := Nat.cast_le.mpr (degree_le_of_le (v := b) hF)
    exact degree_le hD hR hM hrel hcard₂ (hd.trans (d_dense_le G B hblocks.disjoint hpos
      hblocks.size_lo (by norm_num [theta]) hblocks.deg_hi b))
  have hw := card_window hR hM hcard₁ hcard₂ hrR hRr horder
  have hlarge : 10^44 ≤ Fintype.card ↥B := by
    have hl := large_of_window hQ hw.1
    change (10:ℝ)^44 ≤ (Fintype.card ↥B : ℝ) at hl
    exact_mod_cast hl
  obtain ⟨i, hi₁, hi₂⟩ := NearDesign.dyadic_explicit F hlarge hfree hdeg hpair
  refine OffOrder.not_dyadic_of_sq (j := j) (k := i) (m := Real.sqrt (nr B)) ?_ ?_ ⟨?_, ?_⟩
  · rw [Real.sq_sqrt hM, show (19/10:ℝ) = 1.9 by norm_num]; exact hw.1
  · rw [Real.sq_sqrt hM, show (21/10:ℝ) = 2.1 by norm_num]; exact hw.2
  · linarith only [hi₁, Real.sqrt_nonneg (nr B)]
  · linarith only [hi₂, Real.sqrt_nonneg (nr B)]

end Erdos713.OffQuotient
