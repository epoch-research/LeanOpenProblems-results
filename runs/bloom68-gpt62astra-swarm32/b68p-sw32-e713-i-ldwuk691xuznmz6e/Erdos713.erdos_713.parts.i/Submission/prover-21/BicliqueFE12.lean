import Submission.BicliqueMask12

/-! Finite-to-eventual normalization of the shared-anchor conflict cap for reservoir seeds. -/

namespace Erdos713.Biclique12
noncomputable section
open Filter
open scoped Classical

/-- For fixed shape, the root/port and port/port alias costs are little-oh of n; the same-row
mask cost has leading normalized size `p*t^2*K*C*η`. Choose η after the support density. -/
theorem eventual_seedCost (p t : ℕ) {K C ε : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C) (he : 0 < ε) :
    ∃ ηMax > (0 : ℝ), ∀ η, 0 ≤ η → η ≤ ηMax → ∀ᶠ n : ℕ in atTop, ∀ D μ : ℕ,
      (D : ℝ) ≤ K * √(n:ℝ) → (μ:ℝ) ≤ C*(η*√(n:ℝ)+1) →
      (seedCost p t D μ : ℝ) < ε*n := by
  let A := ((p:ℝ)+t)^2 + (p+t)*(p*t)
  let Z := (p:ℝ)*t^2*K*C
  let B := ((p:ℝ)*t)^2*K + Z
  have ha : 0 ≤ A := by dsimp [A]; positivity
  have hz : 0 ≤ Z := by dsimp [Z]; positivity
  have hb : 0 ≤ B := by dsimp [B]; positivity
  have hzp : 0 < Z+1 := by linarith
  refine ⟨ε/(4*(Z+1)), by positivity, fun η hη hη' => ?_⟩
  have hzη : Z*η ≤ ε/4 := by
    calc Z*η ≤ (Z+1)*η := by gcongr; linarith
      _ ≤ (Z+1)*(ε/(4*(Z+1))) := mul_le_mul_of_nonneg_left hη' hzp.le
      _ = ε/4 := by field_simp
  have hg : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hg.eventually_gt_atTop (max 1 (2*(A+B)/ε))] with n hn
  intro D μ hD hμ
  let q := √(n:ℝ)
  have hq : 1 < q := (le_max_left _ _).trans_lt hn
  have hqp : 0 < q := by linarith
  have hqs : q^2=(n:ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  have hab : 2*(A+B)<q*ε := (div_lt_iff₀ he).1 ((le_max_right _ _).trans_lt hn)
  have habq := mul_lt_mul_of_pos_right hab hqp
  have hηq := mul_le_mul_of_nonneg_right hzη (sq_nonneg q)
  have ha' := mul_le_mul_of_nonneg_left hq.le ha
  calc
    (seedCost p t D μ : ℝ) = A + ((p:ℝ)*t)^2 * D + (p:ℝ)*t^2*(D*μ) := by
      simp only [seedCost,A,Nat.cast_add,Nat.cast_mul,Nat.cast_pow]; ring
    _ ≤ A + ((p:ℝ)*t)^2 * (K*q) + (p:ℝ)*t^2*((K*q)*(C*(η*q+1))) := by
      gcongr
    _ = A + B*q + Z*η*q^2 := by dsimp [B,Z]; ring
    _ < ε * n := by rw [← hqs]; nlinarith only [ha', habq, hηq, mul_pos he (sq_pos_of_pos hqp)]

/-- Residual assembly API. No condition on mask load outside the selected U rows.
The parameter c is a fixed natural constant such as 5 times the number of dummy slots. -/
theorem eventual_seed {P T : Type*} [Fintype P] [Fintype T] [Nonempty T] (inc : P → T → Prop)
    (c : ℕ) {K δ : ℝ} (hK : 0 ≤ K) (hδ : 0 < δ) :
    ∃ ηMax > (0:ℝ), ∀ η, 0 ≤ η → η ≤ ηMax → ∀ᶠ n : ℕ in atTop,
      ∀ (G : SimpleGraph (Fin n)) (U : Fin n → Finset (Fin n)) (M : Fin n → Fin n → Finset (Fin n)),
      (∀ a, U a ⊆ G.neighborFinset a) → (∀ a, (G.degree a:ℝ) ≤ K*√(n:ℝ)) →
      (∀ a x, x∈U a → (ReservoirLift.conflicts U M a x).card ≤ c*⌈η*√(n:ℝ)⌉₊) →
      δ*(n:ℝ)^2 ≤ edges (fun a b => (U a ∩ U b).Nonempty) →
      ∃ s : ReservoirLift.Seed inc G U M, ∀ p, (U (s.anchor p)).Nonempty := by
  obtain ⟨ηMax,hηMax,hs⟩ := eventual_seedCost (Fintype.card P) (Fintype.card T) hK (Nat.cast_nonneg c)
    (pow_pos hδ (Fintype.card P * Fintype.card T))
  refine ⟨ηMax,hηMax,fun η hη hη' => ?_⟩
  filter_upwards [hs η hη hη', eventually_gt_atTop (0:ℕ)] with n hs hn
  intro G U M hu hd hconf hR
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hsm := hs ⌊K*√(n:ℝ)⌋₊ (c*⌈η*√(n:ℝ)⌉₊) (Nat.floor_le (by positivity))
    (by rw [Nat.cast_mul]; gcongr; exact (Nat.ceil_lt_add_one (by positivity)).le)
  apply of_dense_support inc G U M hu (fun a => Nat.le_floor (hd a)) hconf hδ.le
  · simpa using hR
  · simpa using hsm
end
end Erdos713.Biclique12
#print axioms Erdos713.Biclique12.eventual_seed
