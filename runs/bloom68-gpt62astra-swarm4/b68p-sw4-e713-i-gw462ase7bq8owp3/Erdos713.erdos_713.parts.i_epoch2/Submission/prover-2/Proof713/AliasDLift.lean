import Submission.Proof713.AliasDLiftEstimates

/-! # The critical-quotient D-lift

A growing sequence of quotients `J` with `Seq.density → 1` and ordered excess
`Seq.exc J 1 = o(m²)` has a canonical spanning core. Only edges incident with
`o(m)` atypical vertices are lost, an `o(m sqrt m)` loss in total. Every actual
D copy in the core eventually lifts, preserving its base labels, to an Alias.H
copy in the full *ambient* double. Thus an H-free host containing this double
forces D-freeness of the core. No bound on `maxDegree` is an input.

Use `prune_of_host` (or `prune` for a free double), or `exists_pruned` if
pointwise freeness at the possibly small initial orders is required. The host
size never enters the lift, so any ambient condition `m ∼ n/2` is preserved. -/

open Finset Function Filter SimpleGraph
open scoped Classical Topology
noncomputable section
namespace Erdos713.AliasDLift
open Alias Erdos713.Seq

variable {R : ℕ → Type*} [∀ k, Fintype (R k)] (J : (k : ℕ) → SimpleGraph (R k))
  (hm : Tendsto (fun k => Fintype.card (R k)) atTop atTop)
  (hd : Tendsto (fun k => density (J k)) atTop (𝓝 1))
  (he : Rare (n := fun k => Fintype.card (R k)) (fun k => exc (J k) 1) 2)

include hm hd he

/-- The normalized sum of squared degree deviations and the proportion of exceptional
ordered pairs both fit in a single `o(1)` error. -/
theorem error_zero : Tendsto (fun k => error (J k)) atTop (𝓝 0) := by
  have hN : Tendsto (fun k => mR (R k)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  have hS : Tendsto (fun k => √(mR (R k))) atTop atTop := Real.tendsto_sqrt_atTop.comp hN
  have hh := (((hd.div_atTop hS).const_add (2 : ℝ)).add (he.const_mul 2)).sub (hd.const_mul 2)
  apply squeeze_zero' (.of_forall (fun k => error_nonneg (J k)))
    ((hN.eventually_gt_atTop 0).mono (fun k hk => error_upper (J k) hk))
  simpa only [add_zero,mul_zero,mul_one,sub_self] using hh

/-- Only `o(m²)` ordered pairs fail to have exactly one join (diagonals may be included). -/
theorem bad_pairs_rare : Rare (n := fun k => Fintype.card (R k)) (fun k => badCount (J k)) 2 := by
  apply squeeze_zero' (.of_forall fun _ => by positivity) _ (error_zero J hm hd he)
  apply Eventually.of_forall; intro k; unfold error
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (variance_nonneg _)) (sq_nonneg _)

theorem atyp_rare : Rare (n := fun k => Fintype.card (R k)) (fun k => (atyp (J k)).card) 1 := by
  have hN : Tendsto (fun k => mR (R k)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  simp only [Rare,pow_one]
  apply squeeze_zero' (.of_forall fun _ => by positivity)
    ((hN.eventually_gt_atTop 0).mono fun k hk => atyp_fraction (J k) hk)
  simpa only [mul_zero] using (error_zero J hm hd he).const_mul 10

/-- Room for seven disjoint extensions follows from the two quotient statistics. -/
theorem eventually_room : ∀ᶠ k in atTop, Room (J k) := by
  have hN : Tendsto (fun k => mR (R k)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  have hS : Tendsto (fun k => √(mR (R k))) atTop atTop := Real.tendsto_sqrt_atTop.comp hN
  have hB : Tendsto (fun k => 1 / √(mR (R k)) + √(error (J k))) atTop (𝓝 0) := by
    simpa using (hS.const_div_atTop 1).add (error_zero J hm hd he).sqrt
  have hA : Tendsto (fun k => ((atyp (J k)).card : ℝ)/mR (R k)) atTop (𝓝 0) := by
    simpa only [Rare,pow_one] using atyp_rare J hm hd he
  filter_upwards [hm.eventually_ge_atTop 1000, hN.eventually_gt_atTop 0,
    hB.eventually_lt_const (by norm_num : (0 : ℝ) < 1/100),
    hA.eventually_lt_const (by norm_num : (0 : ℝ) < 1/10)] with k hm0 hm' hB' hA'
  apply room_of_bound (D := Fintype.card (R k) / 100)
  · intro x
    have h := (div_lt_iff₀ hm').mp ((degree_fraction (J k) hm' x).trans_lt hB')
    have hc : ((nbr (J k) x).card : ℝ)*100 ≤ mR (R k) := by linarith only [h]
    exact Nat.le_div_iff_mul_le (by decide) |>.mpr (by exact_mod_cast hc)
  · have h := (div_lt_iff₀ hm').mp hA'
    have hc : ((atyp (J k)).card : ℝ)*10 ≤ mR (R k) := by linarith only [h]
    exact Nat.le_div_iff_mul_le (by decide) |>.mpr (by exact_mod_cast hc)
  · omega

/-- Isolating any `o(m)`-sized marked set preserves density in this near-equality regime,
including when some marked vertices have much larger than average degree. -/
theorem isolate_density (T : (k : ℕ) → Finset (R k))
    (hT : Rare (n := fun k => Fintype.card (R k)) (fun k => (T k).card) 1) :
    Tendsto (fun k => density (isolate (J k) (T k))) atTop (𝓝 1) := by
  have hN : Tendsto (fun k => mR (R k)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  simp only [Rare,pow_one] at hT
  have hl : Tendsto (fun k => density (J k) - (4*((T k).card : ℝ) / mR (R k) + 2*error (J k))) atTop (𝓝 1) := by
    simpa only [mul_div_assoc,mul_zero,add_zero,sub_zero] using
      hd.sub ((hT.const_mul 4).add ((error_zero J hm hd he).const_mul 2))
  apply hl.squeeze' hd
  · filter_upwards [hN.eventually_gt_atTop 0] with k hk
    rw [mul_div_assoc]; linarith only [isolate_density_loss (J k) (T k) hk]
  · apply Eventually.of_forall; intro k
    have leG : isolate (J k) (T k) ≤ J k := fun _ _ h => h.1
    unfold density; apply div_le_div_of_nonneg_right _ (by positivity)
    gcongr

theorem core_density : Tendsto (fun k => density (core (J k))) atTop (𝓝 1) :=
  isolate_density J hm hd he _ (atyp_rare J hm hd he)

/-- Explicit edge-deletion normalization (not merely an upper bound on the count). -/
theorem core_loss_zero : Tendsto (fun k =>
    (((J k).edgeFinset.card - (core (J k)).edgeFinset.card : ℕ) : ℝ) /
      (mR (R k) * √(mR (R k)))) atTop (𝓝 0) := by
  have h := (hd.sub (core_density J hm hd he)).div_const 2
  apply Tendsto.congr' _ (by simpa only [sub_self,zero_div] using h)
  apply Eventually.of_forall; intro k; dsimp only
  rw [Nat.cast_sub (card_le_card (edgeFinset_mono (core_le (J k))))]
  simp only [density,←sub_div,←mul_sub]; ring

/-- This gives a lift of every copy for all sufficiently large orders; `lift_a`,
`lift_x`, and `lift_row` identify its values, even if the host is not bipartite. -/
theorem eventually_core_free (hf : ∀ᶠ k in atTop, H.Free (double (J k))) :
    ∀ᶠ k in atTop, Binary.D.Free (core (J k)) := by
  filter_upwards [eventually_room J hm hd he,hf] with k hr hk; exact core_free hr hk

/-- Output package on exactly the same varying vertex types as the ambient quotient. -/
structure Pruned {U : ℕ → Type*} [∀ k, Fintype (U k)] (G : (k : ℕ) → SimpleGraph (U k)) : Prop where
  le : ∀ k, core (G k) ≤ G k
  small : Rare (n := fun k => Fintype.card (U k)) (fun k => (atyp (G k)).card) 1
  dense : Tendsto (fun k => density (core (G k))) atTop (𝓝 1)
  exc_le : ∀ k, exc (core (G k)) 1 ≤ exc (G k) 1
  rare : Rare (n := fun k => Fintype.card (U k)) (fun k => exc (core (G k)) 1) 2
  free : ∀ᶠ k in atTop, Binary.D.Free (core (G k))

theorem prune (hf : ∀ᶠ k in atTop, H.Free (double (J k))) : Pruned J := by
  refine ⟨fun k => core_le _, atyp_rare J hm hd he, core_density J hm hd he, fun k => core_exc_le _ 1,
    ?_, eventually_core_free J hm hd he hf⟩
  exact squeeze_zero' (.of_forall fun k => by positivity) (.of_forall fun k =>
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (core_exc_le _ 1)) (sq_nonneg _)) he

/-- Main interface from an ordinary Alias-free host, with a copy of the full double. -/
theorem prune_of_host {V : ℕ → Type*} {A : (k : ℕ) → SimpleGraph (V k)}
    (hf : ∀ᶠ k in atTop, H.Free (A k)) (hsub : ∀ᶠ k in atTop, double (J k) ⊑ A k) : Pruned J := by
  apply prune J hm hd he; filter_upwards [hf,hsub] with k hf' hs; exact double_free_of_host hf' hs

/-- Pointwise version: at the finitely many indices where the core is not free,
isolate every vertex. This does not change the limiting size of the exception set. -/
theorem exists_pruned (hf : ∀ᶠ k in atTop, H.Free (double (J k))) :
    ∃ T : (k : ℕ) → Finset (R k),
      Rare (n := fun k => Fintype.card (R k)) (fun k => (T k).card) 1 ∧
      Tendsto (fun k => density (isolate (J k) (T k))) atTop (𝓝 1) ∧
      ∀ k, isolate (J k) (T k) ≤ J k ∧ exc (isolate (J k) (T k)) 1 ≤ exc (J k) 1 ∧
        Binary.D.Free (isolate (J k) (T k)) := by
  let P := prune J hm hd he hf
  let T (k : ℕ) : Finset (R k) := if Binary.D.Free (core (J k)) then atyp (J k) else univ
  have hT : Rare (n := fun k => Fintype.card (R k)) (fun k => (T k).card) 1 :=
    P.small.congr' (P.free.mono fun k h => by simp only [T,if_pos h])
  refine ⟨T,hT,isolate_density J hm hd he T hT,?_⟩; intro k
  have hle : isolate (J k) (T k) ≤ J k := fun _ _ h => h.1
  refine ⟨hle,exc_mono hle 1,?_⟩
  by_cases h : Binary.D.Free (core (J k))
  · rw [show T k = atyp (J k) from if_pos h]; exact h
  · rintro ⟨e⟩
    have f := e.toHom.map_adj (show Binary.D.Adj (.inl 0) (.inr 0) from (by decide : 0 ∈ Binary.table 0))
    exact f.2.1 (by simp only [T,if_neg h,mem_univ])

end Erdos713.AliasDLift
