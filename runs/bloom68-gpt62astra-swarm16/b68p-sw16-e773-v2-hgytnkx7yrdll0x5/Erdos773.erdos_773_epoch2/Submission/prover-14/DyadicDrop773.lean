import Submission.FreezeRows773
import Submission.RowReadRet773
import Submission.QuadRowInverse773
import Submission.SplitGram
import Submission.FlatScale773

/-! # Uniform saving for the true four-atom test

A bad pair sequence whose bias is only subpower-small would give a positive fraction
(up to a subpower loss) of rich actual short labels in each dyadic pool. Freeze the
row-denominator on these same pairs. Recover all seven low coefficients by slicing
the actual short-coordinate set, including the mixed difference with its sign.
-/
noncomputable section
namespace Erdos773.TrueFour
open Filter Finset SplitPhase
open scoped BigOperators

private theorem freeze (P : Finset ℕ) {M : ℕ} {D U : ℝ} (c d : Coeff)
    (hP : P.Nonempty) (hdy : P⊆Icc M (2*M)) (hD : 1≤D) (hU : 2^22≤U) (hB : 2*D ≤ U) (hM : U^100≤(M:ℝ))
    (hit : 1/D ≤ ‖SplitPSD.poolPair P (2*M*M^1000) (M^999) c.atom d.atom‖) :
    let Q := ⌈U^7⌉₊; let K := ⌈2*D*(Q:ℝ)*((M:ℝ)/P.card)^2⌉₊
    ∃ q : ℕ, 0<q ∧ q ≤ Q ∧ ∃ E ⊆ P×ˢP, (M:ℝ)^2≤(K:ℝ)*E.card ∧
      RowRead.RowHits E q (U^17/((M^999:ℕ):ℝ)^2) (U^21/((M^999:ℕ):ℝ)) c.C d.C (c.D-d.D) c.A d.A c.E d.E := by
  let R (v : ℕ × ℕ) := QuadRow.row (2*M*M^1000/(v.1*v.2)) (M^999) v.1 v.2 c d
  have ht : 1/D ≤ ‖𝔼 m∈P,𝔼 n∈P,R (m,n)‖ := hit
  let W (q : ℕ) (v : ℕ × ℕ) := RowRead.RowHits {v} q (U^17/((M^999:ℕ):ℝ)^2) (U^21/((M^999:ℕ):ℝ)) c.C d.C (c.D-d.D) c.A d.A c.E d.E
  have hU' : 0<U := lt_of_lt_of_le (by norm_num) hU
  have hd := zero_lt_one.trans_le hD
  obtain ⟨q,hq,E,hE,hcard,hz⟩ := PowerGap.pool_freeze P M ⌈U^7⌉₊ hP (Nat.ceil_pos.mpr (pow_pos hU' _)) hd R
    (fun v _ ↦ QuadRow.norm_row_le_one _ _ _ _ c d) ht W (by
      intro x hx hr
      have ⟨hm,hm'⟩ := mem_Icc.mp (hdy (mem_product.mp hx).1)
      have ⟨hn,hn'⟩ := mem_Icc.mp (hdy (mem_product.mp hx).2)
      obtain ⟨q,hq,hqQ,hT,_,hX,hY,hZ⟩ := QuadRow.row_inverse hU (by positivity : 0<1/(2*D))
        (by rw [div_le_one (by positivity)]; linarith) (by simpa using hB) hM hm hm' hn hn' hr
      refine ⟨q,mem_Icc.mpr ⟨hq,by exact_mod_cast hqQ.trans (Nat.le_ceil _)⟩,?_⟩
      intro p hp; rw [mem_singleton.mp hp]
      exact ⟨hT,hX,hY,hZ⟩)
  refine ⟨q,(mem_Icc.mp hq).1,(mem_Icc.mp hq).2,E,hE,hcard,?_⟩
  intro v hv; exact hz v hv v (mem_singleton_self v)

set_option exponentiation.threshold 1200 in
/-- In any near-full sequence of dyadic pools: a single fixed saving exponent for all
forbidden atom pairs. No primality assumption in the row analysis itself. -/
theorem dropped {M : ℕ→ℕ} {P : ℕ → Finset ℕ} (hM : Tendsto M atTop atTop)
    (hJ : Slow (fun k ↦ M k^1000) (fun k ↦ (M k:ℝ)/(P k).card))
    (hP : ∀ k, (P k).Nonempty) (hdy : ∀ k, P k ⊆ Icc (M k) (2*M k))
    {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    ∃ σ : ℝ, 0<σ ∧ ∀ᶠ k in atTop, let N := M k^1000; ∀ c d : Coeff,
      ¬(SplitSelect.Ret N a c ∧ SplitSelect.Ret N a d ∧ Weyl.Major N 2 b (c.D-d.D)) →
      ‖SplitPSD.poolPair (P k) (2*M k*N) (M k^999) c.atom d.atom‖ < (N:ℝ)^(-σ) := by
  let N := fun k ↦ M k^1000
  let bad (k) (x : Coeff × Coeff) := ¬ (SplitSelect.Ret (N k) a x.1 ∧
    SplitSelect.Ret (N k) a x.2 ∧ Weyl.Major (N k) 2 b (x.1.D-x.2.D))
  let F (k) (x : Coeff × Coeff) := ‖SplitPSD.poolPair (P k) (2*M k*N k) (M k^999) x.1.atom x.2.atom‖
  have hN : Tendsto N atTop atTop := hM.atTop_pow (by decide : 0<1000)
  suffices ∃ σ : ℝ, 0<σ ∧ ∀ᶠ k in atTop, ∀ x, bad k x → F k x < (N k:ℝ)^(-σ) by
    obtain ⟨σ,hσ,h⟩ := this
    exact ⟨σ,hσ,h.mono fun _ hk c d ↦ hk (c,d)⟩
  apply PowerGap.of_slow hN
  intro s hs D hD cd hbad hd hh
  let U := fun k ↦ (2^22:ℝ)*(2*D k)
  let Q := fun k ↦ ⌈U k^7⌉₊
  let K := fun k ↦ ⌈2*D k*(Q k:ℝ)*((M (s k):ℝ)/(P (s k)).card)^2⌉₊
  have hNs := hN.comp hs.tendsto_atTop
  have ht := hM.comp hs.tendsto_atTop
  have hJ' : Slow (N ∘ s) (fun k ↦ (M (s k):ℝ)/(P (s k)).card) :=
    ⟨hs.tendsto_atTop.eventually hJ.one_le, fun e he ↦ hs.tendsto_atTop.eventually (hJ.bound he)⟩
  have h2D := (Slow.const hNs (by norm_num : (1:ℝ) ≤ 2)).mul hD
  have hU : Slow (N ∘ s) U := (Slow.const hNs (by norm_num : (1:ℝ) ≤ 2^22)).mul h2D
  have hQ : Slow (N ∘ s) (fun k ↦ (Q k:ℝ)) := PowerGap.ceilSlow hNs (hU.pow 7)
  have hK : Slow (N ∘ s) (fun k ↦ (K k:ℝ)) := PowerGap.ceilSlow hNs ((h2D.mul hQ).mul (hJ'.pow 2))
  have hG := eventually_ret_of_rows (M := M ∘ s) ht hK hQ (hU.pow 17) (hU.pow 21) ha hb
  have hit : ∀ᶠ i in atTop, ¬ bad (s i) (cd i) := by
    filter_upwards [hG,(hU.pow 100).bound (by norm_num : (0:ℝ)<1/1000)] with k hk hbnd
    have hd' := hd k
    have hU' : (2:ℝ)^22 ≤ U k := by dsimp [U]; nlinarith
    have hBk : 2*D k ≤ U k := by dsimp [U]; nlinarith
    have hMk : U k^100 ≤ (M (s k):ℝ) := by
      apply hbnd.trans_eq
      change ((M (s k)^1000:ℕ):ℝ)^(1/1000:ℝ)=(M (s k):ℝ)
      rw [Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg _)]; norm_num
    obtain ⟨q,hq,hq',E,hE,hcd,hrows⟩ := freeze (P (s k)) (cd k).1 (cd k).2 (hP _) (hdy _)
      hd' hU' hBk hMk (hh k)
    intro nh; apply nh
    exact hk hq (by exact_mod_cast hq') (hE.trans (product_subset_product (hdy _) (hdy _))) hcd hrows
  obtain ⟨i,hi⟩ := hit.exists; exact hi (hbad i)

/-- FlatScale uses one and the same prime-pool sequence in the inverse and positivity
branches. This is the literal `SplitComparison.finish_default` premise at `a=b=1/100000`. -/
theorem actual {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    ∃ σ : ℝ, 0<σ ∧ ∀ᶠ k in atTop, ∀ c d : Coeff,
      ¬(SplitSelect.Ret (FlatScale.N k) a c ∧ SplitSelect.Ret (FlatScale.N k) a d ∧
        Weyl.Major (FlatScale.N k) 2 b (c.D-d.D)) →
      ‖SplitPSD.poolPair (FlatScale.P k) (FlatScale.S k) (FlatScale.V k) c.atom d.atom‖ ≤
          (FlatScale.N k:ℝ)^(-σ) := by
  obtain ⟨σ,hσ,h⟩ := dropped (M := FlatScale.M) (P := FlatScale.P) FlatScale.tendsto_M FlatScale.slow_pool_ratio
    FlatScale.P_nonempty (fun k _ hx ↦ mem_Icc.mpr (FlatScale.P_bounds k _ hx)) ha hb
  exact ⟨σ,hσ,h.mono fun _ hk c d ht ↦ (hk c d ht).le⟩

end Erdos773.TrueFour
