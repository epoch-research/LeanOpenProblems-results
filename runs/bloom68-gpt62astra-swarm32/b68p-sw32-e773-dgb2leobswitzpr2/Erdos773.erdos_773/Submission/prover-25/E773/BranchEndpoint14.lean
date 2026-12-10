import Submission.E773.RawLaw14
import Submission.E773.StructuralLaw14
import Submission.E773.BranchesToPieces14
import Submission.E773.LineChirp

/-! # From common branches and pure product-piece structure to the two-free-slot inverse

Only the physical branch law and the combinatorial cloud law are input. The
underlying mesh, piece budgets, sign correction, cloud witnesses, line-to-chirp
and reflection back to the disjunctive hybrid estimate are all supplied here.
-/
namespace E773
noncomputable section
open Finset
set_option maxRecDepth 5000
set_option exponentiation.threshold 5000

private theorem unit_sided_energy {N : ℕ} (hN : 0 < N) {f : RF} (hs : supp (pos N) f)
    (hb : ∀ n, |f n| ≤ 1) : l2sq N f ≤ 1 := by
  have hsub : pos N ⊆ box N := fun _ hn => mem_Icc.mpr ⟨by have := (mem_Icc.mp hn).1; omega,(mem_Icc.mp hn).2⟩
  have hs' : ∑ n ∈ pos N, (f n)^2 = ∑ n ∈ box N, (f n)^2 :=
    sum_subset hsub (fun n _ hn => by simp [hs n hn])
  unfold l2sq mean
  rw [div_le_iff₀ (Nat.cast_pos.mpr hN : (0:ℝ)<N),one_mul,← hs']
  calc
    _ ≤ ∑ _n ∈ pos N, (1:ℝ) := sum_le_sum fun n _ => by
      simpa only [sq_abs, one_pow] using (pow_le_pow_left₀ (abs_nonneg _) (hb n) 2)
    _ = _ := by simp [pos, Int.card_Icc]

/-- The full hybrid criterion. Each side of its input is separately quantitative:
the physical law uses `K^a` rich labels; the structural law uses exponent `c`.
One valid overall exponent is `a * 2500 * (c+1) * 9`. -/
theorem firstSlotHybrid_of_raw_structural (raw : RawLaw) (structural : StructuralLaw) :
    FirstSlotHybrid := by
  obtain ⟨a,ha,raw⟩ := raw
  obtain ⟨c,sc⟩ := structural
  refine ⟨a * 2500 * (c+1) * 9, ?_⟩
  intro l K B hK he hl s f₁ f₂ f₃ f₄ h₁ h₂ h₃ h₄ h₂₁ h₂₂ hb₃ hb₄ hb
  by_contra! hlarge
  let J := K^a
  let I := J^2500
  let H := I^(c+1)
  have hshape : K^(a*2500*(c+1)*9) = H^9 := by dsimp only [H,I,J]; rw [pow_mul,pow_mul,pow_mul]
  have hKJ : K ≤ J := Nat.le_self_pow (by omega) _
  have hJ := hK.1.trans hKJ
  have hJI : J ≤ I := Nat.le_self_pow (by decide) _
  have hIH : I ≤ H := Nat.le_self_pow (by omega) _
  have hHl : H ≤ l := (Nat.le_self_pow (by decide : 9 ≠ 0) H).trans (hshape ▸ hl)
  have hJl : J ≤ l := hJI.trans (hIH.trans hHl)
  have hl₂ : 2 ≤ l := hJ.trans hJl
  have hN : 0 < bigN l := pow_pos (by omega : 0 < l) _
  obtain ⟨R,hR⟩ := raw l K B hK he hJl s f₁ f₂ f₃ f₄ h₁ h₂ h₃ h₄ h₂₁ h₂₂ hb₃ hb₄ hlarge
  have hb' {g : RF} (hs : supp (Reflect19.win (bigN l) s) g) (hg : ∀ n, |g n| ≤ 1) :
      l2sq (bigN l) (Reflect19.onPos s g) ≤ 1 :=
    unit_sided_energy hN (Reflect19.supp_onPos hs) (Reflect19.bounded_onPos s hg)
  obtain ⟨X,Y,Z,hsyn,_,_,hz⟩ := Selection14.physical_pieces B R
    (Reflect19.onPos s f₃) (Reflect19.onPos s f₄) f₁ hl₂ hJ hR.board hR.nonzero hR.mass
    (fun n hn => (hK.2.2 n hn).trans hKJ) hR.geom
    (RoundHits14.supp_box_of_pos (Reflect19.supp_onPos h₃))
    (RoundHits14.supp_box_of_pos (Reflect19.supp_onPos h₄)) (RoundHits14.supp_box_of_pos h₁)
    (hb' h₃ hb₃) (hb' h₄ hb₄) h₂₁ hR.lag hR.hits
  have hic : I^c ≤ H := Nat.pow_le_pow_right (by omega) (Nat.le_succ c)
  have h16 : 16*J ≤ I := calc
    _ ≤ J^4*J := Nat.mul_le_mul_right _ ((show 16 ≤ 2^4 by decide).trans (Nat.pow_le_pow_left hJ 4))
    _ = J^5 := (pow_succ ..).symm
    _ ≤ I := Nat.pow_le_pow_right (by omega) (by decide : 5≤2500)
  have hp : bigN l ≤ 16*J*bigN l := Nat.le_mul_of_pos_left _ (by positivity)
  obtain ⟨Q,hq,hqI,α,b,S,hSZ,hsize,hline⟩ := sc X Y Z (hJ.trans hJI) (hic.trans hHl) hp
    (Nat.mul_le_mul_right _ h16) hsyn
  have h2J : 2*J ≤ H := (show 2*J ≤ 16*J by omega).trans (h16.trans hIH)
  have hlt : ((I^c:ℕ):ℝ)/(16*J*bigN l:ℕ) ≤ (H:ℝ)/(16*J*bigN l:ℕ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hic) (Nat.cast_nonneg _)
  have hrich : 1/(H:ℝ) ≤ 1/((2*J:ℕ):ℝ) :=
    one_div_le_one_div_of_le (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr h2J)
  apply not_biasLE_of_line_cloud hN (hJ.trans (hJI.trans hIH)) hq (hqI.trans hic) hp
    (RoundHits14.supp_box_of_pos h₁) h₂₁ (hsize.trans (Nat.mul_le_mul_right _ hic))
    (α:=α) (β:=b) (fun z h => (hline z h).2.trans hlt)
    (fun z h => hrich.trans (hz z (hSZ h)))
  intro x y
  simpa only [hshape, Nat.cast_pow, one_div] using hb x y

/-- No additional analytic input is needed to test either free slot. -/
theorem hybridLaw_of_raw_structural (raw : RawLaw) (structural : StructuralLaw) : HybridLaw :=
  hybridLaw_of_firstSlotHybrid (firstSlotHybrid_of_raw_structural raw structural)

end
end E773
