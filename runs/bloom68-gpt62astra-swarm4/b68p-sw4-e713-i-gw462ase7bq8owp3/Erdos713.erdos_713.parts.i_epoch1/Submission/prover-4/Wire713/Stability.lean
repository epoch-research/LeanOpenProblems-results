import Submission.Wire713.WedgeQuality
import Submission.Wire713.QuotientDegree

/-! # Stability from a cleaned host to a near-extremal quotient

The user of `stable_quotient` chooses the final tolerance `τ` first. The input
wedge error is `δ^10`, with `δ ≤ τ^2/1000`. The order needs to be large enough
that `s ≤ τ*d/10` (the cost of the diagonal cells is then harmless).
The resulting graph is the actual dense-cell quotient, not an abstract graph
with a numerically similar edge count. All order estimates are division-free.
-/

open Finset Erdos713.ClusterRounding
open scoped Classical

namespace Wire713
noncomputable section

variable {V : Type*} [Fintype V]

/-- Finite certificate for a quotient of an ordinary graph. The graph on `centers`
is `Erdos713.ClusterRounding.quotient G C τ`; its adjacent cells have density at
least `1-τ`, in the original graph `G`. -/
structure StableBags (G : SimpleGraph V) (d s τ : ℝ) where
  centers : Finset V
  C : centers → Finset V
  disjoint : Pairwise fun i j ↦ Disjoint (C i) (C j)
  lower : ∀ i, (1 - τ) * s ≤ ((C i).card : ℝ)
  upper : ∀ i, ((C i).card : ℝ) ≤ (1 + τ) * s
  order_lower : (1 - τ) * (Fintype.card V : ℝ) ≤ (centers.card : ℝ) * s
  order_upper : (centers.card : ℝ) * s ≤ (1 + τ) * (Fintype.card V : ℝ)
  edges : (1 - 8 * τ) * (centers.card : ℝ) ^ (3 / 2 : ℝ) ≤
    2 * ((quotient G C τ).edgeFinset.card : ℝ)
  degree : ∀ i, ((quotient G C τ).degree i : ℝ) * s ≤ 3 * d

namespace StableBags

variable {G : SimpleGraph V} {d s τ : ℝ} (B : StableBags G d s τ)

/-- The quotient graph, on exactly the finite type `B.centers`. -/
abbrev graph : SimpleGraph B.centers := quotient G B.C τ

theorem dense {i j : B.centers} (hij : B.graph.Adj i j) :
    1 - τ ≤ density G (B.C i) (B.C j) := hij.2

end StableBags

namespace Stability

private theorem delta_small {δ τ : ℝ} (hτ : 0 < τ) (hτmax : τ ≤ 1 / 100)
    (hδsmall : δ ≤ τ ^ 2 / 1000) : δ ≤ τ / 1000 := by
  nlinarith only [hδsmall, mul_nonneg hτ.le (show 0 ≤ 1-τ by linarith only [hτmax])]

variable {G : SimpleGraph V} {d s δ τ : ℝ} {good : Finset V} {h L U : ℕ}

private theorem size_slack (B : BallEstimates G d s δ good h L U) (hs : 0 ≤ s)
    (hτ : 0 < τ) (hτmax : τ ≤ 1 / 100) (hδsmall : δ ≤ τ ^ 2 / 1000) :
    (1 - τ / 20) * s ≤ (L : ℝ) ∧ (U : ℝ) ≤ (1 + τ / 20) * s := by
  have ha := delta_small hτ hτmax hδsmall
  exact ⟨(mul_le_mul_of_nonneg_right (by linarith only [ha, hτ]) hs).trans B.lower_ge,
    B.upper_le.trans (mul_le_mul_of_nonneg_right (by linarith only [ha, hτ]) hs)⟩

private theorem cluster_order (B : BallEstimates G d s δ good h L U) (P : Clusters G good h L U)
    (hs : 0 < s) (hτ : 0 < τ) (hτmax : τ ≤ 1 / 100) (hδsmall : δ ≤ τ ^ 2 / 1000) :
    (1 - τ) * (Fintype.card V : ℝ) ≤ (P.centers.card : ℝ) * s ∧
    (P.centers.card : ℝ) * s ≤ (1 + τ) * (Fintype.card V : ℝ) := by
  have ha := delta_small hτ hτmax hδsmall
  obtain ⟨hL, hU⟩ := size_slack B hs.le hτ hτmax hδsmall
  have hmL : (P.centers.card : ℝ) * L ≤ Fintype.card V := by exact_mod_cast P.counts.1
  have hmU : (good.card : ℝ) ≤ (P.centers.card : ℝ) * U := by exact_mod_cast P.counts.2
  have hml := mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg P.centers.card (α := ℝ))
  have hmu := mul_le_mul_of_nonneg_left hU (Nat.cast_nonneg P.centers.card (α := ℝ))
  constructor
  · apply le_of_mul_le_mul_right (a := 1 + τ / 20) _ (by linarith)
    calc
      (1 - τ) * (Fintype.card V : ℝ) * (1 + τ / 20) =
          ((1 - τ) * (1 + τ / 20)) * Fintype.card V := by ring
      _ ≤ (1 - δ) * (Fintype.card V : ℝ) :=
        mul_le_mul_of_nonneg_right (by nlinarith only [ha, hτ, sq_nonneg τ]) (Nat.cast_nonneg _)
      _ ≤ _ := B.good_card.trans (hmU.trans (hmu.trans_eq (by ring)))
  · apply le_of_mul_le_mul_right (a := 1 - τ / 20) _ (by linarith)
    calc
      (P.centers.card : ℝ) * s * (1 - τ / 20) = _ := by ring_nf
      _ ≤ (Fintype.card V : ℝ) := hml.trans hmL
      _ ≤ ((1 + τ) * (1 - τ / 20)) * (Fintype.card V : ℝ) := by
        have hc : (1 : ℝ) ≤ (1 + τ) * (1 - τ / 20) := by
          nlinarith only [hτ, mul_nonneg hτ.le (show 0 ≤ 1-τ by linarith only [hτmax])]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (Fintype.card V))
      _ = _ := by ring

private theorem loss_le (B : BallEstimates G d s δ good h L U) (hd : 0 < d) (hs : 0 < s)
    (hτ : 0 < τ) (hτmax : τ ≤ 1 / 100) (hδsmall : δ ≤ τ ^ 2 / 1000)
    (hdiag : s ≤ τ * d / 10) : ballLoss G good h U τ ≤ τ * (Fintype.card V : ℝ) * d := by
  have hn : 0 ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  have ha := delta_small hτ hτmax hδsmall
  have hU := (size_slack B hs.le hτ hτmax hδsmall).2.trans
    (mul_le_mul_of_nonneg_right (show 1 + τ/20 ≤ 2 by linarith only [hτmax]) hs.le)
  have ho : δ * (Fintype.card V : ℝ) * d ≤ τ / 1000 * Fintype.card V * d :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha hn) hd.le
  have hu : (U : ℝ) * (Fintype.card V : ℝ) / 2 ≤ τ * Fintype.card V * d / 10 := by
    linarith only [mul_le_mul_of_nonneg_right hU hn, mul_le_mul_of_nonneg_right hdiag hn]
  have hrad : (h : ℝ) ≤ 6 * (τ ^ 2 / 1000) * d := B.radius_le.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδsmall (by norm_num)) hd.le)
  have hr : (4 * (h : ℝ)) * Fintype.card V / (2 * τ) ≤ τ * Fintype.card V * d / 10 := by
    apply (div_le_iff₀ (by positivity : 0 < 2*τ)).2
    nlinarith only [mul_le_mul_of_nonneg_right hrad hn, mul_nonneg (mul_nonneg (sq_nonneg τ) hd.le) hn]
  unfold ballLoss
  linarith only [B.outside_degree.trans ho, hu, hr, mul_nonneg (mul_nonneg hτ.le hn) hd.le]

/-- Convert `m*s ≤ (1+τ)*n` and `d²=s*n` to the `m^(3/2)` normalization. -/
theorem order_rpow {m n d s τ : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) (hs : 0 ≤ s) (hd : 0 ≤ d)
    (hτ : 0 ≤ τ) (hτmax : τ ≤ 1) (horder : m*s ≤ (1+τ)*n) (hscale : d^2 = s*n) :
    m ^ (3/2 : ℝ) * s^2 ≤ (1 + 3*τ) * n * d := by
  have hsq : (Real.sqrt m * s)^2 ≤ ((1+τ)*d)^2 := calc
    (Real.sqrt m * s)^2 = (m*s)*s := by rw [mul_pow, Real.sq_sqrt hm]; ring
    _ ≤ (1+τ)*n*s := mul_le_mul_of_nonneg_right horder hs
    _ = (1+τ)*d^2 := by rw [hscale]; ring
    _ ≤ (1+τ)^2*d^2 := mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg τ,hτ]) (sq_nonneg _)
    _ = _ := by ring
  have hroot : Real.sqrt m*s ≤ (1+τ)*d := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
  calc
    m ^ (3/2 : ℝ) * s^2 = (m*s)*(Real.sqrt m*s) := by
      rw [show (3/2 : ℝ) = 1 + 1/2 by norm_num, Real.rpow_add' hm (by norm_num), Real.rpow_one,
        ← Real.sqrt_eq_rpow]; ring
    _ ≤ ((1+τ)*n)*((1+τ)*d) := mul_le_mul horder hroot (by positivity) (by positivity)
    _ = ((1+τ)^2)*(n*d) := by ring
    _ ≤ _ := by
      have hb : (1+τ)^2 ≤ 1+3*τ := by nlinarith only [mul_nonneg hτ (sub_nonneg.mpr hτmax)]
      exact (mul_le_mul_of_nonneg_right hb (mul_nonneg hn hd)).trans_eq (by ring)

private theorem edge_lower (B : BallEstimates G d s δ good h L U) (P : Clusters G good h L U)
    (hd : 0 < d) (hs : 0 < s) (hscale : d^2 = s*(Fintype.card V : ℝ))
    (hτ : 0 < τ) (hτmax : τ ≤ 1 / 100) (hδ : 0 < δ) (hδsmall : δ ≤ τ ^ 2 / 1000)
    (hdiag : s ≤ τ * d / 10)
    (hedge : (1-δ^10)*(Fintype.card V : ℝ)*d ≤ 2*(G.edgeFinset.card : ℝ))
    (hq : ((G.edgeFinset.card : ℝ) - ballLoss G good h U τ) / (U : ℝ) ^ 2 ≤
      (quotient G P.C τ).edgeFinset.card) :
    (1-8*τ)*(P.centers.card : ℝ)^(3/2 : ℝ) ≤ 2*((quotient G P.C τ).edgeFinset.card : ℝ) := by
  let E : ℝ := 2*((quotient G P.C τ).edgeFinset.card : ℝ)
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hn : 0 ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  have ha := delta_small hτ hτmax hδsmall
  have hδ1 : δ ≤ 1 := by linarith only [ha,hτmax]
  have hδ10 : δ^10 ≤ τ := (by simpa only [pow_one] using pow_le_pow_of_le_one hδ.le hδ1 (by decide : 1 ≤ 10) : δ^10 ≤ δ).trans (by linarith only [ha,hτ])
  have he₁ : (1-3*τ)*(Fintype.card V : ℝ)*d ≤ E * (U : ℝ)^2 := by
    have hr := (div_le_iff₀ (pow_pos (Nat.cast_pos.mpr B.upper_pos) 2)).mp hq
    have he₀ : (1-τ)*(Fintype.card V : ℝ)*d ≤ 2*(G.edgeFinset.card : ℝ) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (sub_le_sub_left hδ10 _) hn) hd.le).trans hedge
    dsimp only [E]; linarith only [he₀, loss_le B hd hs hτ hτmax hδsmall hdiag, hr]
  have hu : (U : ℝ)^2 ≤ (1+τ)*s^2 := calc
    _ ≤ ((1+τ/20)*s)^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (size_slack B hs.le hτ hτmax hδsmall).2 _
    _ = (1+τ/20)^2*s^2 := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith only [hτ, mul_nonneg hτ.le (show 0 ≤ 1-τ by linarith only [hτmax])]) (sq_nonneg _)
  have he₂ : (1-4*τ)*(Fintype.card V : ℝ)*d ≤ E*s^2 := by
    apply le_of_mul_le_mul_right (a := 1 + τ) _ (by linarith)
    calc
      _ = ((1-4*τ)*(1+τ))*((Fintype.card V : ℝ)*d) := by ring
      _ ≤ (1-3*τ)*((Fintype.card V : ℝ)*d) :=
        mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg τ]) (mul_nonneg hn hd.le)
      _ = (1-3*τ)*(Fintype.card V : ℝ)*d := by ring
      _ ≤ _ := he₁.trans ((mul_le_mul_of_nonneg_left hu hE).trans_eq (by ring))
  have hm := (cluster_order B P hs hτ hτmax hδsmall).2
  have hnorm := order_rpow (Nat.cast_nonneg _) hn hs.le hd.le hτ.le (by linarith only [hτmax]) hm hscale
  change _ ≤ E
  apply le_of_mul_le_mul_right (a := s^2) _ (by positivity)
  calc
    _ = (1-8*τ)*((P.centers.card : ℝ)^(3/2 : ℝ)*s^2) := by ring
    _ ≤ (1-8*τ)*((1+3*τ)*(Fintype.card V : ℝ)*d) :=
      mul_le_mul_of_nonneg_left hnorm (by linarith only [hτmax])
    _ = ((1-8*τ)*(1+3*τ))*((Fintype.card V : ℝ)*d) := by ring
    _ ≤ (1-4*τ)*((Fintype.card V : ℝ)*d) :=
      mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg τ,hτ]) (mul_nonneg hn hd.le)
    _ ≤ _ := by linarith only [he₂]

end Stability

/-- Quantitative clean-host rigidity with no asymptotic or unspecified error terms. -/
theorem stable_quotient (G : SimpleGraph V) (M : ℕ) {d s τ δ : ℝ}
    (hn : 0 < (Fintype.card V : ℝ)) (hd : 0 < d) (hs : 0 < s)
    (hscale : d^2 = s*(Fintype.card V : ℝ))
    (hτ : 0 < τ) (hτmax : τ ≤ 1/100) (hδ : 0 < δ) (hδsmall : δ ≤ τ^2/1000)
    (hdlarge : 1 ≤ δ*d) (hslarge : 1 ≤ δ*s) (hM : (M : ℝ) < d/4) (hdiag : s ≤ τ*d/10)
    (hedge : (1-δ^10)*(Fintype.card V : ℝ)*d ≤ 2*(G.edgeFinset.card : ℝ))
    (hpartners : ∀ y x, G.Adj y x → ((partners G M y x).card : ℝ) ≤ (1+δ^10)*s)
    (hfail : (failedWedges G M : ℝ) ≤ δ^10*(Fintype.card V : ℝ)*d^2) :
    Nonempty (StableBags G d s τ) := by
  have hδmax : δ ≤ 1/100 := by linarith only [Stability.delta_small hτ hτmax hδsmall, hτmax]
  obtain ⟨hv,hm⟩ := wedge_quality G M hn hd hs hscale hδ hδmax hedge hpartners hfail
  obtain ⟨good,h,L,U,B⟩ := ball_extraction G M hd hs hδ hδmax hdlarge hslarge hM hpartners hv hm
  obtain ⟨P,_,hq⟩ := B.round τ hτ
  have hcount := Stability.cluster_order B P hs hτ hτmax hδsmall
  obtain ⟨hL,hU⟩ := Stability.size_slack B hs.le hτ hτmax hδsmall
  exact ⟨⟨P.centers, P.C, P.disjoint, fun i ↦
    (mul_le_mul_of_nonneg_right (by linarith only [hτ]) hs.le).trans (hL.trans (Nat.cast_le.mpr (P.lower i))),
    fun i ↦ (Nat.cast_le.mpr (P.upper i)).trans (hU.trans (mul_le_mul_of_nonneg_right (by linarith only [hτ]) hs.le)),
    hcount.1, hcount.2, Stability.edge_lower B P hd hs hscale hτ hτmax hδ hδsmall hdiag hedge hq,
    B.quotient_degree_mul_le P hd hs hδ hδmax (by linarith only [hτmax])⟩⟩

end
end Wire713
