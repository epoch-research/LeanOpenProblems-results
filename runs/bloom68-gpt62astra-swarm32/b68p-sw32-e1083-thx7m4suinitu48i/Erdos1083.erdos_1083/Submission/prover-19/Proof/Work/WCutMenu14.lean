import Submission.Proof.Work.WCutPacket14

/-! # Uniform positive witness cuts over all attainable support dimensions

The limits of `Cuts` must be fixed before seeing which coordinate subset of a support
achieves its dimension. The finite supremum here also allows differing integral trace
thresholds at the different dimensions. -/

namespace Erdos1083.WitnessCut14.Forest

open Finset PolarForest32 PolarClaims5 HamCut.Partition

noncomputable section

variable {a b z jx jy Dx Dy : ℕ} {F : Family a b} {i : F.ι} {E : Finset (F.Pair i)}
  {p : F.Pair i → Point z} {ε η : ℝ} {B B' : Bounds}

/-- The strict leaf itself is unchanged by increasing the allowed return-price ratio. -/
def growLeaf {m n : ℕ} (l : StrictLeaf F m i) (hm : m ≤ n) : StrictLeaf F n i :=
  { l with comparable := l.comparable.trans (Nat.mul_le_mul_right l.r hm) }

/-- The certificate does not charge for a bound on a field when the actual field is
smaller. No factor arising from increasing the comparability bound enters `pack`. -/
def Packet.grow (c : Packet F E p ε η B) (hr : B.ratio ≤ B'.ratio)
    (hf : B.fan ≤ B'.fan) (hd : B.degree ≤ B'.degree) : Packet F E p ε η B' :=
  { c with
    deg := c.deg.trans hd
    strict := fun k ↦ growLeaf (c.strict k) hr
    bound := c.bound.trans hf }

theorem Available.grow (h : Available a b z jx jy Dx Dy ε η B) (hr : B.ratio ≤ B'.ratio)
    (hf : B.fan ≤ B'.fan) (hd : B.degree ≤ B'.degree) (h0 : B.Rmin ≤ B'.Rmin) :
    Available a b z jx jy Dx Dy ε η B' := by
  intro F i hi E p he hx hy
  obtain ⟨c⟩ := h F i (h0.trans hi) E p he hx hy
  exact ⟨c.grow hr hf hd⟩

/-- A single set of numerical limits, even though different positive dimensions may
need arbitrarily different dyadic cut strengths. Raw format and expense graphs are
allowed to enter the two degree inputs before the supremum. -/
theorem through (m : ℕ) (jx jy Dx Dy : ℕ → ℕ) (ha : 0 < a) (hb : 0 < b)
    (hx : ∀ z, 0 < z → z ≤ m → jx z*(a+b-1) ≤ z*(a+b-1-a))
    (hy : ∀ z, 0 < z → z ≤ m → jy z*(a+b-1) ≤ z*(a+b-1-b))
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) : ∃ B : Bounds, ∀ z, 0 < z → z ≤ m →
      Available a b z (jx z) (jy z) (Dx z) (Dy z) ε η B := by
  classical
  have all (j : Fin m) : ∃ bnd : Bounds, Available a b (j.val+1) (jx (j.val+1)) (jy (j.val+1))
      (Dx (j.val+1)) (Dy (j.val+1)) ε η bnd :=
    available (Dx (j.val+1)) (Dy (j.val+1)) ha hb (Nat.succ_pos j.val) (hx _ (Nat.succ_pos _) j.isLt)
      (hy _ (Nat.succ_pos _) j.isLt) hε hη
  choose B H using all
  let J := (univ : Finset (Fin m))
  refine ⟨⟨J.sup (fun z ↦ (B z).ratio), J.sup (fun z ↦ (B z).fan),
    J.sup (fun z ↦ (B z).degree), J.sup (fun z ↦ (B z).Rmin)⟩,fun z hz hm ↦ ?_⟩
  cases z with
  | zero => omega
  | succ z =>
    let j : Fin m := ⟨z,hm⟩
    have hj : j ∈ J := mem_univ j
    exact (H j).grow (le_sup (f := fun z ↦ (B z).ratio) hj) (le_sup (f := fun z ↦ (B z).fan) hj)
      (le_sup (f := fun z ↦ (B z).degree) hj) (le_sup (f := fun z ↦ (B z).Rmin) hj)

/-- Low-trace threshold for a color with endpoint budget `u`, allowing equality
in the incidence dimension test; strict inequality forces the endpoint fallback. -/
def lowOrder (H u z : ℕ) := z * (H-u) / H

theorem ratio_ok (H u z : ℕ) : lowOrder H u z * H ≤ z * (H-u) := Nat.div_mul_le_self ..

theorem trace_iff {j H u z : ℕ} (hh : 0 < H) : j ≤ lowOrder H u z ↔ j*H ≤ z*(H-u) :=
  Nat.le_div_iff_mul_le hh

private theorem slope {H z u : ℕ} (hH : 0 < H) (hz : z ≤ H) (hu : u ≤ H) :
    z+u ≤ H+z*u/H := by
  by_cases hc : z+u ≤ H
  · exact hc.trans (Nat.le_add_right _ _)
  have hs : (z+u-H)*H ≤ z*u := by
    zify
    push_cast [Nat.cast_sub (le_of_not_ge hc)]
    have Hz : (z:ℤ) ≤ H := by exact_mod_cast hz
    have Hu : (u:ℤ) ≤ H := by exact_mod_cast hu
    nlinarith only [mul_nonneg (sub_nonneg.mpr Hz) (sub_nonneg.mpr Hu)]
  have := (Nat.le_div_iff_mul_le hH).mpr hs
  omega

/-- On a matrix witness stratum `z≤a+b−1`, the ordinary rank-exchange output
`z+b−tX` (resp. `z+(a−1)−tY`) for the two *high* endpoint sets is indeed
at most `a+b−1` (resp. `a+b−2`). The degree of any witness polynomial is irrelevant. -/
theorem high_loci_bounds {z tx ty : ℕ} (ha : 0 < a) (hb : 0 < b) (hz : z ≤ a+b-1)
    (hx : lowOrder (a+b-1) a z < tx) (hy : lowOrder (a+b-1) b z < ty) :
    z+b-tx ≤ a+b-1 ∧ z+(a-1)-ty ≤ a+b-2 := by
  have H : 0 < a+b-1 := by omega
  have hx' := slope H hz (show b-1 ≤ a+b-1 by omega)
  have hy' := slope H hz (show a-1 ≤ a+b-1 by omega)
  simp only [lowOrder, show a+b-1-a = b-1 by omega] at hx
  simp only [lowOrder, show a+b-1-b = a-1 by omega] at hy
  omega

/-- The more aggressive two-sided skew matrix threshold from the bare split chart.
Below `ceil(z/2)` we can price even the largest integral trace at positive `z`. -/
theorem bare_ratio {d z : ℕ} (hd : 0 < d) (hz : 0 < z) (hmax : z ≤ 2*d-1) :
    ((z+1)/2-1)*(d+d-1) ≤ z*(d+d-1-d) := by
  let j := (z+1)/2-1
  have h₁ : (2*j+1) ≤ z := by dsimp [j]; omega
  have h₂ : j ≤ d-1 := by dsimp [j]; omega
  have H := Nat.mul_le_mul_right (d-1) h₁
  rw [show d+d-1-d=d-1 by omega]
  change j*(d+d-1) ≤ _
  have hh : d+d-1 = 2*(d-1)+1 := by omega
  rw [hh]
  nlinarith only [H,h₂]

end
end Erdos1083.WitnessCut14.Forest
