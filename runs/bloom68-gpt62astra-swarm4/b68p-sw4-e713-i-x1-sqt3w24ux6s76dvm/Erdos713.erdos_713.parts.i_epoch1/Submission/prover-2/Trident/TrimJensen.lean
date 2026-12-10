import Submission.Trident.TrimSequence

/-!
# The ordinary Jensen cap before and after trimming

For positive order `n`, twice the edge count divided by `n^(3/2)` is at most
`1/√n + √(k + E_k/n²)`. The diagonal error does not affect the leading constant.
Consequently negligible edge loss and negligible excess on the edited graph give
`limsup (2e/n^{3/2}) ≤ √k` on the **original** graph sequence.
-/

namespace Trident.Trim
open SimpleGraph Filter
open scoped Topology

variable {V : Type*} [Fintype V]

/-- Finite normalized Jensen inequality: the coefficient under the radical is `k`,
with no loss from diagonal terms, trimming, or a bipartite cut. -/
theorem edgeRatio_le_jensen (G : SimpleGraph V) (k : ℕ) (hn : 0 < Fintype.card V) :
    edgeRatio G ≤ (Real.sqrt (Fintype.card V))⁻¹ + Real.sqrt (k + excessRatio k G) := by
  classical
  let n := Fintype.card V
  let q := 2*(G.edgeFinset.card:ℝ)
  let s := Real.sqrt n
  let t := Real.sqrt ((k:ℝ) + excessRatio k G)
  let b := t*((n:ℝ)*s)
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hs : 0 < s := Real.sqrt_pos.mpr hn'
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hs2 : s^2 = (n:ℝ) := Real.sq_sqrt hn'.le
  have ht2 : t^2 = (k:ℝ) + excessRatio k G := Real.sq_sqrt
    (add_nonneg (Nat.cast_nonneg _) (excessRatio_nonneg ..))
  have hr : q^2 ≤ (n:ℝ)*((k:ℝ)*n^2 + excess k G + q) := by
    dsimp only [q,n]
    exact_mod_cast (twice_edges_sq_le G).trans (Nat.mul_le_mul_left _ (degreeMoment_le_excess G k))
  have hb2 : b^2 = (n:ℝ)*((k:ℝ)*n^2 + excess k G) := by
    dsimp only [b]
    rw [mul_pow,mul_pow,hs2,ht2]
    change ((k:ℝ) + (excess k G:ℝ)/(n:ℝ)^2)*(_*_) = _
    field_simp [hn'.ne']
  have hq : q ≤ (n:ℝ)+b := by
    by_contra! hh
    have hqpos : 0 < q := by linarith
    have hqb : b ≤ q := by linarith
    nlinarith only [hr,hb2,mul_pos (sub_pos.mpr hh) hqpos,mul_nonneg (sub_nonneg.mpr hqb) hb]
  rw [edgeRatio,edgeScale_eq]
  change q/((n:ℝ)*s) ≤ s⁻¹+t
  rw [div_le_iff₀ (mul_pos hn' hs)]
  apply hq.trans_eq
  dsimp only [b]
  field_simp [hs.ne']

/-- Translating edits to the doubled-edge normalization costs exactly twice the loss ratio. -/
theorem edgeRatio_add_loss (G G' : SimpleGraph V) (h : G' ≤ G) :
    edgeRatio G = edgeRatio G' + 2*lossRatio G G' := by
  classical
  rw [edgeRatio,edgeRatio,lossRatio,Nat.cast_sub (Finset.card_le_card (edgeFinset_mono h))]
  ring

section Sequence

variable {N : ℕ → ℕ} (G G' : ∀ i, SimpleGraph (Fin (N i))) {k : ℕ}

/-- Usable eventual form, avoiding any boundedness side conditions of `limsup`. -/
theorem eventually_edgeRatio_lt_of_edits (hN : Tendsto N atTop atTop) (hsub : ∀ i, G' i ≤ G i)
    (hloss : Tendsto (fun i => lossRatio (G i) (G' i)) atTop (𝓝 0))
    (he : Tendsto (fun i => excessRatio k (G' i)) atTop (𝓝 0))
    {c : ℝ} (hc : Real.sqrt k < c) : ∀ᶠ i in atTop, edgeRatio (G i) < c := by
  have h1 : Tendsto (fun i => (Real.sqrt (N i))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hN))
  have h2 : Tendsto (fun i => Real.sqrt ((k:ℝ) + excessRatio k (G' i))) atTop (𝓝 (Real.sqrt k)) := by
    simpa only [add_zero] using ((tendsto_const_nhds (x := (k:ℝ))).add he).sqrt
  have h3 : Tendsto (fun i => (Real.sqrt (N i))⁻¹ + Real.sqrt ((k:ℝ) + excessRatio k (G' i)) +
      2*lossRatio (G i) (G' i)) atTop (𝓝 (Real.sqrt k)) := by
    simpa only [zero_add,mul_zero,add_zero] using (h1.add h2).add (hloss.const_mul 2)
  filter_upwards [hN.eventually_ge_atTop 1,h3.eventually_lt_const hc] with i hn hi
  rw [edgeRatio_add_loss _ _ (hsub i)]
  apply lt_of_le_of_lt _ hi
  apply add_le_add_left
  simpa only [Fintype.card_fin] using edgeRatio_le_jensen (G' i) k (by rw [Fintype.card_fin]; omega)

/-- The normalized limsup of the **original** edge count; no forbidden-graph or degree
hypotheses beyond obtaining a negligible edit with negligible excess. -/
theorem limsup_edgeRatio_of_edits (hN : Tendsto N atTop atTop) (hsub : ∀ i, G' i ≤ G i)
    (hloss : Tendsto (fun i => lossRatio (G i) (G' i)) atTop (𝓝 0))
    (he : Tendsto (fun i => excessRatio k (G' i)) atTop (𝓝 0)) :
    limsup (fun i => edgeRatio (G i)) atTop ≤ Real.sqrt k := by
  have hu {c : ℝ} (hc : Real.sqrt k < c) := eventually_edgeRatio_lt_of_edits G G' hN hsub hloss he hc
  exact (limsup_le_iff (isCoboundedUnder_le_of_eventually_le atTop (.of_forall fun i => edgeRatio_nonneg (G i)))
    (isBoundedUnder_of_eventually_le ((hu (lt_add_one _)).mono fun _ h => h.le))).mpr (fun _ h => hu h)

/-- Unrestricted capped-fan upper, for arbitrary sequences of vertex counts. -/
theorem fan_limsup_edgeRatio {r b p : ℕ} (T : Fan r b p) (hc : T.Capped k)
    (hN : Tendsto N atTop atTop) (hg : ∀ i, T.graph.Free (G i)) :
    limsup (fun i => edgeRatio (G i)) atTop ≤ Real.sqrt k := by
  obtain ⟨K,_,hl,he⟩ := fan_trim_sequence T hc N G hN hg
  exact limsup_edgeRatio_of_edits G (fun i => degreeTrim (G i) (K i)) hN (fun _ => degreeTrim_le ..) hl he

end Sequence

end Trident.Trim
