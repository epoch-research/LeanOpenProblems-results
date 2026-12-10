import Submission.ShadowRepeatBound

/-! # Repeated traces at a finite scale

Choose the sample size first, then the removal tolerance, then the scale
parameters. The whole argument uses finite sets of actual block labels;
there is no compactness step and no assumption that every seven-tuple is
admissible. -/
namespace Shadow713.Trace
open Finset Function LinearRemoval Repeat
open scoped Classical
noncomputable section
universe u v

/-- At a sufficiently large near scale, almost all on-block ordered triples
have almost the full pair multiplicity. Both cutoffs are uniform in the two
finite types and the trace. -/
theorem repeated_of_scale (η : ℝ) (hη : 0 < η) :
    ∃ δ > (0 : ℝ), ∃ K : ℕ, ∀ k : ℝ, (K : ℝ) ≤ k →
      ∀ (P : Type u) (B : Type v) [Fintype P] [Fintype B] (T : Trace P B),
        T.AtScale k δ → T.Repeated k η := by
  obtain ⟨R,hR⟩ := seed_threshold.{u,v}
  obtain ⟨m₀,hm₀⟩ := exists_nat_gt (128/η)
  let m := R + m₀ + 1
  let d := 3*(m : ℝ)
  have hm : 0 < m := by dsimp [m]; omega
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hd : 0 < d := by dsimp [d]; positivity
  have hrows : 32/(m : ℝ) ≤ η/4 := by
    have hb := (div_lt_iff₀ hη).mp (hm₀.trans_le (Nat.cast_le.mpr (show m₀ ≤ m by dsimp [m]; omega)))
    apply (div_le_iff₀ hm').mpr; linarith only [hb]
  let ε := η/(864*d^3*(H : ℝ))
  have hden : 0 < 864*d^3*(H : ℝ) := by positivity
  have hε : 0 < ε := div_pos hη hden
  have htriple : 216*d^3*(H : ℝ)*ε ≤ η/4 := by
    have hb : ε*(864*d^3*(H : ℝ)) = η := div_mul_cancel₀ _ hden.ne'
    calc
      _ = (ε*(864*d^3*(H : ℝ)))/4 := by ring
      _ ≤ _ := by rw [hb]
  obtain ⟨c,hc,N,hrem⟩ := small_hits.{u,v} ε hε
  let δ := min (1/2 : ℝ) (min (η/23) (min (η/(16*d^2)) (c/256)))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hs : δ ≤ 1/2 ∧ δ ≤ η/23 ∧ δ ≤ η/(16*d^2) ∧ δ ≤ c/256 := by
    simp only [← le_min_iff]; exact le_rfl
  obtain ⟨hhalf,h23,hpair,hcsmall⟩ := hs
  have hbad : 4*d^2*δ ≤ η/4 := by
    have hb := (le_div_iff₀ (by positivity : 0 < 16*d^2)).mp hpair
    linarith only [hb]
  obtain ⟨K₀,hK₀⟩ := exists_nat_gt (32*d^2/η)
  refine ⟨δ,hδ,N+K₀+2,?_⟩
  intro k hK P B _ _ T h
  have lower (a : ℕ) (ha : a ≤ N+K₀+2) : (a : ℝ) ≤ k := (Nat.cast_le.mpr ha).trans hK
  have hk₂ : 2 ≤ k := by simpa using lower 2 (by omega)
  have hk : 0 < k := by linarith only [hk₂]
  have hcol : 8*d^2 ≤ (η/4)*k := by
    have hb := (div_lt_iff₀ hη).mp (hK₀.trans_le (lower K₀ (by omega)))
    linarith only [hb]
  have hP : k^2/2 ≤ (Fintype.card P : ℝ) := calc
    k^2/2 = (1/2)*k^2 := by ring
    _ ≤ (1-δ)*k^2 := mul_le_mul_of_nonneg_right (by linarith only [hhalf]) (sq_nonneg k)
    _ ≤ _ := h.points_lo
  have hN : N ≤ Fintype.card P := by
    apply Nat.cast_le (α := ℝ) |>.mp
    refine (lower N (by omega)).trans (le_trans ?_ hP)
    nlinarith only [mul_le_mul_of_nonneg_right hk₂ hk.le]
  have hfew : ((blueCopies sideRows T.blue).card : ℝ) < c*(Fintype.card P : ℝ)^7 :=
    h.blue_count.trans_lt (calc
      δ*k^14 < (c/128)*k^14 := mul_lt_mul_of_pos_right (by linarith only [hcsmall,hc]) (pow_pos hk _)
      _ = c*(k^2/2)^7 := by ring
      _ ≤ _ := by gcongr)
  obtain ⟨D,hh,hD⟩ := hrem P B T hN hfew
  apply (total_bound T hk.le hδ.le (by linarith only [hhalf]) hε.le (by linarith only [h23]) h hh hD.le m hm
    (fun X hx ↦ hR P B T X (le_trans (show R ≤ m by dsimp [m]; omega) hx))).trans
  change 32/(m : ℝ)*k^6 + (8*d^2)*k^5 + (4*d^2*δ)*k^6 + (216*d^3*(H : ℝ)*ε)*k^6 ≤ _
  calc
    _ ≤ (η/4)*k^6 + ((η/4)*k)*k^5 + (η/4)*k^6 + (η/4)*k^6 := by gcongr
    _ = _ := by ring

end
end Shadow713.Trace
