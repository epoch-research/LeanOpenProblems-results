import Submission.NonFano.StarSepScale

/-! # Separation with probability tending to one

The finite epsilon bound chooses the tail tolerance before the cutoff. The
filter formulation allows arbitrary varying vertex types, eventual rather
than pointwise caps, and off-diagonal uniform integrability. `NoWire` is one
sufficient condition for this last hypothesis, not a sampling assumption.
-/
namespace NonFano.StarTest
open Finset Filter Asymptotics
universe u

private theorem exists_large_div_sqrt (A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, 1 ≤ n ∧ A / Real.sqrt n < ε := by
  have hs : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hs.eventually_ge_atTop (A/ε+1))
  refine ⟨max 1 N, fun n hn => ?_⟩
  have hn' : 1 ≤ n := (le_max_left ..).trans hn
  have ht : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn')
  have hl : A/ε < Real.sqrt n := (lt_add_one _).trans_le (hN n ((le_max_right ..).trans hn))
  exact ⟨hn', (div_lt_iff₀ ht).2 (by simpa [mul_comm] using (div_lt_iff₀ hε).1 hl)⟩

/-- Uniform finite epsilon interface for arbitrary codegree tails. For each
fixed arity and cap one first chooses `δ > 0`, then, given *any* strict
cutoff `B`, chooses the required order `N`. -/
theorem prob_not_separated_small_of_tail (r b : ℕ) (K z ε : ℝ) (hz : 0 < z) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ B : ℕ, ∃ N : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj], N ≤ Fintype.card V →
      (G.maxDegree : ℝ) ≤ K * Real.sqrt (Fintype.card V) → z*(Fintype.card V : ℝ)^2 ≤ Z G →
      (richMass G (B+1) : ℝ) ≤ δ*(Fintype.card V : ℝ)^2 →
      prob G (fun a : Sample r b V => ¬Separated G a) < ε := by
  let T : ℝ := Fintype.card (SepTest r b)
  let M := sepScale K z
  have hT : 0 ≤ T := Nat.cast_nonneg _
  have hM : 0 < M := zero_lt_one.trans_le (one_le_sepScale K z)
  let δ := ε / (2*(1+T*M^4))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have he : T*M^4*δ ≤ ε/2 := calc
    _ ≤ (1+T*M^4)*δ := by gcongr; linarith
    _ = _ := by dsimp [δ]; field_simp
  refine ⟨δ,hδ,fun B => ?_⟩
  obtain ⟨N,hN⟩ := exists_large_div_sqrt (T*(((B : ℝ)+1)*M^6)) (half_pos hε)
  refine ⟨N,fun {V} _ _ G _ hn hD hZ hW => ?_⟩
  obtain ⟨hn1,ho⟩ := hN _ hn
  calc
    _ ≤ _ := prob_not_separated_le_scaled G r b B hz hδ.le hn1 hD hZ hW
    _ = T*(((B : ℝ)+1)*M^6)/Real.sqrt (Fintype.card V) + T*M^4*δ := by dsimp [T,M]; ring
    _ < ε/2 + ε/2 := add_lt_add_of_lt_of_le ho he
    _ = _ := add_halves ε

/-- Specialization to the uniform integrability established in `Mass`. -/
theorem prob_not_separated_small_of_noWire (r b t T₀ : ℕ) (K z ε : ℝ) (hz : 0 < z) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N ≤ Fintype.card V → NoWire t T₀ G → (G.maxDegree : ℝ) ≤ K * Real.sqrt (Fintype.card V) →
      z*(Fintype.card V : ℝ)^2 ≤ Z G → prob G (fun a : Sample r b V => ¬Separated G a) < ε := by
  obtain ⟨δ,hδ,H⟩ := prob_not_separated_small_of_tail.{u} r b K z ε hz hε
  obtain ⟨B,N₁,h₁⟩ := codegree_uniform_integrability.{u} t T₀ K δ hδ
  obtain ⟨N₂,h₂⟩ := H B
  refine ⟨max N₁ N₂, fun {V} _ _ G _ hn hw hD hZ => ?_⟩
  exact h₂ G ((le_max_right ..).trans hn) hD hZ (h₁ G ((le_max_left ..).trans hn) hw hD)

section Families
variable {I : Type*} {V : I → Type u} [(i : I) → Fintype (V i)] [(i : I) → DecidableEq (V i)]
variable (l : Filter I) (G : (i : I) → SimpleGraph (V i)) [(i : I) → DecidableRel (G i).Adj]

/-- Uniform integrability along a filter of the unscaled *off-diagonal*
codegrees with respect to counting measure divided by `n²`. -/
def CodegreeTailUI : Prop := ∀ δ : ℝ, 0 < δ → ∃ B : ℕ, ∀ᶠ i in l,
    (richMass (G i) (B+1) : ℝ) ≤ δ*(Fintype.card (V i) : ℝ)^2

theorem codegreeTailUI_of_noWire {t T₀ : ℕ} {K : ℝ}
    (hn : Tendsto (fun i => Fintype.card (V i)) l atTop)
    (hD : ∀ᶠ i in l, ((G i).maxDegree : ℝ) ≤ K * Real.sqrt (Fintype.card (V i)))
    (hw : ∀ᶠ i in l, NoWire t T₀ (G i)) : CodegreeTailUI l G := by
  intro δ hδ; obtain ⟨B,N,H⟩ := codegree_uniform_integrability.{u} t T₀ K δ hδ
  refine ⟨B, ?_⟩; filter_upwards [hn.eventually_ge_atTop N,hw,hD] with i hi hwi hdi using H (G i) hi hwi hdi

/-- Full second moment, diagonal included, is little-o of `n^(5/2)`.
This part does not require any positive lower bound on `Z`. -/
theorem isLittleO_sqCodegMass {K : ℝ} (hn : Tendsto (fun i => Fintype.card (V i)) l atTop)
    (hD : ∀ᶠ i in l, ((G i).maxDegree : ℝ) ≤ K * Real.sqrt (Fintype.card (V i)))
    (hUI : CodegreeTailUI l G) :
    (fun i => sqCodegMass (G i)) =o[l] (fun i => (Fintype.card (V i) : ℝ)^(5/2 : ℝ)) := by
  apply IsLittleO.of_bound; intro ε hε
  let M := max 1 K
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left ..)
  let δ := ε/(2*M)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨B,hB⟩ := hUI δ hδ
  obtain ⟨N,hN⟩ := exists_large_div_sqrt (((B : ℝ)+1)*M^2) (half_pos hε)
  filter_upwards [hn.eventually_ge_atTop N,hD,hB] with i hi hd hw
  obtain ⟨hn1,ho⟩ := hN _ hi
  let t := Real.sqrt (Fintype.card (V i))
  have hn0 : 0 < (Fintype.card (V i) : ℝ) := by exact_mod_cast hn1
  have ht : 0 < t := Real.sqrt_pos.mpr hn0
  have he : (Fintype.card (V i) : ℝ) = t^2 := (Real.sq_sqrt hn0.le).symm
  have hd' := hd.trans (mul_le_mul_of_nonneg_right (show K ≤ M from le_max_right ..) ht.le)
  have hw' : (richMass (G i) (B+1) : ℝ) ≤ δ*t^4 := by rw [he] at hw; convert hw using 1; ring
  have hmain := sqCodegMass_le_scaled (G i) B he ht.le hM.le hd' hw'
  have hdecay := (div_lt_iff₀ ht).1 ho
  have htail : M*δ = ε/2 := by dsimp [δ]; field_simp
  simp only [Real.norm_eq_abs, abs_of_nonneg (sqCodegMass_nonneg _),
    abs_of_nonneg (Real.rpow_nonneg hn0.le _)]
  calc
    _ ≤ _ := hmain
    _ ≤ (ε/2*t)*t^4 + (ε/2)*t^5 := by rw [htail]; gcongr
    _ = _ := by
      rw [show (5/2 : ℝ) = 2+1/2 by norm_num, Real.rpow_add hn0, Real.rpow_two, ← Real.sqrt_eq_rpow]
      change _ = ε * ((Fintype.card (V i) : ℝ)^2 * t); rw [he]; ring

/-- The probability of *failure* of separation tends to zero. This takes
only tail UI, the order tending to infinity, and the two eventual caps. -/
theorem tendsto_prob_not_separated (r b : ℕ) {K z : ℝ} (hz : 0 < z)
    (hn : Tendsto (fun i => Fintype.card (V i)) l atTop)
    (hD : ∀ᶠ i in l, ((G i).maxDegree : ℝ) ≤ K * Real.sqrt (Fintype.card (V i)))
    (hZ : ∀ᶠ i in l, z*(Fintype.card (V i) : ℝ)^2 ≤ Z (G i))
    (hUI : CodegreeTailUI l G) :
    Tendsto (fun i => prob (G i) (fun a : Sample r b (V i) => ¬Separated (G i) a)) l (nhds 0) := by
  apply Metric.tendsto_nhds.mpr; intro ε hε
  obtain ⟨δ,hδ,H⟩ := prob_not_separated_small_of_tail.{u} r b K z ε hz hε
  obtain ⟨B,hB⟩ := hUI δ hδ; obtain ⟨N,hN⟩ := H B
  filter_upwards [hn.eventually_ge_atTop N,hD,hZ,hB] with i hi hd hZ' hw
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (prob_nonneg ..)] using hN (G i) hi hd hZ' hw

/-- No extra independence or marginal assumptions in the NoWire version. -/
theorem tendsto_prob_not_separated_of_noWire (r b : ℕ) {t T₀ : ℕ} {K z : ℝ} (hz : 0 < z)
    (hn : Tendsto (fun i => Fintype.card (V i)) l atTop)
    (hD : ∀ᶠ i in l, ((G i).maxDegree : ℝ) ≤ K * Real.sqrt (Fintype.card (V i)))
    (hZ : ∀ᶠ i in l, z*(Fintype.card (V i) : ℝ)^2 ≤ Z (G i))
    (hw : ∀ᶠ i in l, NoWire t T₀ (G i)) :
    Tendsto (fun i => prob (G i) (fun a : Sample r b (V i) => ¬Separated (G i) a)) l (nhds 0) :=
  tendsto_prob_not_separated l G r b hz hn hD hZ (codegreeTailUI_of_noWire l G hn hD hw)

end Families
end NonFano.StarTest
