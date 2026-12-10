import Submission.WorldPeriod
import Submission.NearBands

/-! # Deterministic near mass on actual ordered representations

On `x + y = n`, the full and marked residue tables recover the untrimmed
contribution and its tally majorant. The heavy test uses the **observed**
palettes; its sum charges each represented pair once, including on the diagonal.
-/

namespace Erdos66.WorldNearMass
open Finset Density NearBands WorldPeriod
noncomputable section
set_option linter.style.openClassical false
open scoped Classical
variable (G : World)

/-- The untrimmed product of the two per-palette masses, before clipping. -/
def qmass (x y : ℕ) : ℝ :=
  if G.passes (G.ctx x) x ∧ G.passes (G.ctx y) y then
    ((G.scale (G.ctx x).era : ℝ) * weight ((G.ctx x).top * G.U (G.ctx x).era)) *
    ((G.scale (G.ctx y).era : ℝ) * weight ((G.ctx y).top * G.U (G.ctx y).era))
  else 0

/-- Charge the point once for every marked shared field. -/
def qtallyMass (n x y : ℕ) : ℝ :=
  qmass G x y * tally G (G.ctx x).era (G.ctx y).era n x y

/-- Actual untrimmed mass retained by the heavy observed-multiplicity test. -/
def heavyMass (n x y : ℕ) : ℝ :=
  if 1 < G.frameWeight n (G.ctx x) (G.ctx y) (G.observed (G.ctx x) x) (G.observed (G.ctx y) y)
  then qmass G x y else 0

lemma qmass_nonneg (x y : ℕ) : 0 ≤ qmass G x y := by
  unfold qmass
  split
  · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (weight_nonneg _))
      (mul_nonneg (Nat.cast_nonneg _) (weight_nonneg _))
  · exact le_rfl

lemma qtallyMass_nonneg (n x y : ℕ) : 0 ≤ qtallyMass G n x y :=
  mul_nonneg (qmass_nonneg ..) (Nat.cast_nonneg _)

/-- Only eras of participating near operands need a port bound. -/
def NearPorts (n t : ℕ) : Prop := ∀ x ∈ NearBands.set G.layout n t, PortsBelow G (G.ctx x).era

private lemma other_mem {S : Window.Layout} {n t x : ℕ} (hx : x ∈ NearBands.set S n t) :
    n-x ∈ NearBands.set S n t := by
  obtain ⟨hxn, hx, hy⟩ := mem_set.mp hx
  exact mem_set.mpr ⟨Nat.sub_le .., hy, by rwa [Nat.sub_sub_self hxn]⟩

lemma full_fit {n t : ℕ} (hb : NearPorts G n t) :
    Fit G.layout n t (fun x ↦ qmass G x (n-x)) (fun i j ↦ full G i j n) := by
  intro x hx
  change qmass G x (n-x) = full G _ _ n (x % q G _ _) * _
  rw [full_actual G (Nat.add_sub_of_le (mem_set.mp hx).1) rfl rfl (hb _ hx) (hb _ (other_mem hx))]
  unfold qmass
  split_ifs <;> ring

lemma rare_fit {n t : ℕ} (hb : NearPorts G n t) :
    Fit G.layout n t (fun x ↦ qtallyMass G n x (n-x)) (fun i j ↦ rare G i j n) := by
  intro x hx
  change qtallyMass G n x (n-x) = rare G _ _ n (x % q G _ _) * _
  rw [rare_actual G (Nat.add_sub_of_le (mem_set.mp hx).1) rfl rfl (hb _ hx) (hb _ (other_mem hx))]
  unfold qtallyMass qmass
  split_ifs <;> ring

lemma heavy_le_qtallyMass {x y n : ℕ} (hx : 0 < x) (hy : 0 < y) (hs : x+y=n)
    (bx : PortsBelow G (G.ctx x).era) (by' : PortsBelow G (G.ctx y).era) :
    heavyMass G n x y ≤ qtallyMass G n x y := by
  unfold heavyMass
  split
  · rename_i hm
    by_cases hp : G.passes (G.ctx x) x ∧ G.passes (G.ctx y) y
    · have h := one_le_tally G hx hy hs hp.1 hp.2 bx by' hm
      exact le_mul_of_one_le_right (qmass_nonneg ..) (by exact_mod_cast h)
    · simp [qtallyMass, qmass, hp]
  · exact qtallyMass_nonneg ..

theorem near_heavy_le_marked {n t : ℕ} (hb : NearPorts G n t) :
    (∑ x ∈ NearBands.set G.layout n t, heavyMass G n x (n-x)) ≤
      ∑ x ∈ NearBands.set G.layout n t, qtallyMass G n x (n-x) := by
  apply sum_le_sum
  intro x hx
  obtain ⟨hxn, hl, hr⟩ := mem_set.mp hx
  exact heavy_le_qtallyMass G hl.1 hr.1 (Nat.add_sub_of_le hxn) (hb _ hx) (hb _ (other_mem hx))

variable {n M A Q k : ℕ} {z d η : ℝ}
variable (par : Params G.layout n M A Q k z) (hb : NearPorts G n (A+Q))
include par hb

/-- Relative error for the full fake near mass, with a table estimate only for
pairs of eras actually attained by the near set. -/
theorem near_untrimmed (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (hp : ∀ i j, activePair G.layout n M (A+Q) i j →
      |(∑ u ∈ range (q G i j), full G i j n u) - (q G i j : ℝ)| ≤ d * q G i j) :
    |(∑ x ∈ NearBands.set G.layout n (A+Q), qmass G x (n-x)) / Real.log n - 1| ≤
      |conv n / Real.log n - 1| + 8 / Real.sqrt k + d + 16*z +
        ((G.radix.era G.layout.big M + 1 : ℕ) : ℝ)^2 * (18*z) :=
  near_mean par hd hd1 (full_fit G hb) (fun _ _ _ _ _ ↦ full_nonneg ..) hp

variable (hη : 0 < η) (hp : ∀ i j, activePair G.layout n M (A+Q) i j →
  (∑ u ∈ range (q G i j), rare G i j n u) ≤ η * q G i j)
include hη hp

/-- Total mass with shared-field marks counted with multiplicity. -/
theorem near_marked :
    (∑ x ∈ NearBands.set G.layout n (A+Q), qtallyMass G n x (n-x)) ≤
      η * (2 + 16*z + ((G.radix.era G.layout.big M + 1 : ℕ) : ℝ)^2 * (18*z)) * Real.log n :=
  rare_mean par hη (rare_fit G hb) (fun _ _ _ _ _ ↦ rare_nonneg ..) hp

/-- The heavy **representation mass** itself obeys the marked bound. -/
theorem near_heavy :
    (∑ x ∈ NearBands.set G.layout n (A+Q), heavyMass G n x (n-x)) ≤
      η * (2 + 16*z + ((G.radix.era G.layout.big M + 1 : ℕ) : ℝ)^2 * (18*z)) * Real.log n :=
  (near_heavy_le_marked G hb).trans (near_marked G par hb hη hp)

end
end Erdos66.WorldNearMass
