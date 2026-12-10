import Submission.BranchCounts
import Submission.BranchFan
import Submission.BranchHeavy
import Submission.BranchReservoir
import Submission.BranchDichotomy
import Submission.BranchLink
import Submission.BranchReg

/-! # Transfer for a branch-anchored subdivision

If the bipartite pattern has exponent `1 + x`, a path of length `h+1` for each
edge together with the two branch anchors is forced above exponent
`1 + 1/(h+2-x)`. -/

namespace Erdos571.Branch
open SimpleGraph

private theorem anchored_mono {P Q E V W : Type} {J : SimpleGraph W} {G : SimpleGraph V}
    {l : E → P} {r : E → Q} {h : ℕ} (hc : J ⊑ G) (hb : Anchored J l r h) : Anchored G l r h := by
  obtain ⟨c⟩ := hc
  obtain ⟨f, H1, H2, H3⟩ := hb
  exact ⟨f.trans c.toEmbedding, fun p => c.toHom.map_rel (H1 p),
    fun q => c.toHom.map_rel (H2 q), fun e i => c.toHom.map_rel (H3 e i)⟩

private theorem link_scale {h C L A D m u v e : ℕ} {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1)
    (hA : 1 ≤ A) (hlarge : 4*C*L ≤ A) (hD : 0 < D)
    (hscale : (A:ℝ)*(m:ℝ)^(1/((h:ℝ)+2-x)) < D)
    (hu : u ≤ D) (hv : v ≤ D) (hsize : D^(h+3) ≤ L*m*e) :
    (C:ℝ)*((u:ℝ)+v)^(1+x) < e := by
  let q : ℝ := (h:ℝ)+2-x
  have hq : 1 < q := by dsimp [q]; have := Nat.cast_nonneg (α := ℝ) h; linarith
  have hq' : 0 < q := zero_lt_one.trans hq
  have hA' : (1:ℝ) ≤ A := by exact_mod_cast hA
  have hD' : 0 < (D:ℝ) := by exact_mod_cast hD
  have hpow := Real.rpow_lt_rpow (by positivity : (0:ℝ) ≤ A*(m:ℝ)^(1/q)) hscale hq'
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
    one_div_mul_cancel hq'.ne', Real.rpow_one] at hpow
  have hforce : (4*(C:ℝ)*L)*m < (D:ℝ)^q := calc
    _ ≤ (A:ℝ)*m := mul_le_mul_of_nonneg_right (by exact_mod_cast hlarge) (by positivity)
    _ ≤ (A:ℝ)^q*m := mul_le_mul_of_nonneg_right (by
      simpa using Real.rpow_le_rpow_of_exponent_le hA' hq.le) (by positivity)
    _ < _ := hpow
  have hsum : (u:ℝ)+v ≤ 2*D := by exact_mod_cast (show u+v ≤ 2*D by omega)
  have hs : ((u:ℝ)+v)^(1+x) ≤ 4*(D:ℝ)^(1+x) := calc
    _ ≤ (2*(D:ℝ))^(1+x) := Real.rpow_le_rpow (by positivity) hsum (by linarith)
    _ = (2:ℝ)^(1+x)*(D:ℝ)^(1+x) := Real.mul_rpow (by norm_num) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by
      calc (2:ℝ)^(1+x) ≤ (2:ℝ)^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
           _ = 4 := by norm_num) (by positivity)
  by_contra! hn
  have htop : (D:ℝ)^q*(D:ℝ)^(1+x) = (D:ℝ)^(h+3) := by
    rw [← Real.rpow_add hD', ← Real.rpow_natCast (D:ℝ) (h+3)]
    congr 1; dsimp [q]; push_cast; ring
  apply (not_lt_of_ge (by exact_mod_cast hsize : (D:ℝ)^(h+3) ≤ (L:ℝ)*m*e))
  calc
    (L:ℝ)*m*e ≤ (L:ℝ)*m*(C*(4*(D:ℝ)^(1+x))) := mul_le_mul_of_nonneg_left
      (hn.trans (mul_le_mul_of_nonneg_left hs (by positivity))) (by positivity)
    _ = (4*(C:ℝ)*L*m)*(D:ℝ)^(1+x) := by ring
    _ < (D:ℝ)^q*(D:ℝ)^(1+x) := mul_lt_mul_of_pos_right hforce (Real.rpow_pos_of_pos hD' _)
    _ = _ := htop

/-- The general transfer theorem used by the rational induction. -/
theorem transferLaw : TransferLaw := by
  classical
  intro P Q E _ _ _ l r hinj x h hx hx' hu
  obtain ⟨U, hU⟩ := hu
  let y : ℝ := 1/((h:ℝ)+2-x)
  have hden : 1 < (h:ℝ)+2-x := by have := Nat.cast_nonneg (α := ℝ) h; linarith
  have hy : 0 < y := one_div_pos.mpr (by linarith)
  have hy' : y < 1 := (div_lt_one (by linarith : 0 < (h:ℝ)+2-x)).mpr hden
  obtain ⟨K,hK,hreg⟩ := regLaw y hy hy'
  obtain ⟨B,N,hcases⟩ := dichotomy counts (reservoirLaw counts) l r h K hK
    (heavyFor (fanLaw counts) l r h)
  obtain ⟨L, hlink⟩ := linkLaw h B
  let A := N + 4*U*L + 1
  obtain ⟨C, hC⟩ := hreg A
  refine ⟨C, fun G hbig => ?_⟩
  obtain ⟨W, _, J, D, hemb, hnear, hscale, hAD, hn⟩ := hC G hbig
  apply anchored_mono hemb
  have hN : N < D := (by dsimp [A]; omega : N ≤ A).trans_lt hAD
  rcases hcases J D hN hn hnear with hl | ha
  · obtain ⟨X, Y, _, _, S, hX, hY, hs, hLift⟩ := hlink J D (by omega) hnear.1 hl
    apply hLift l r hinj
    apply hU X Y S
    exact link_scale hx hx' (by dsimp [A]; omega : 1 ≤ A) (by dsimp [A]; omega)
      (by omega) hscale hX hY hs
  · exact ha

end Erdos571.Branch
