import Submission.OrdinalBarrier23
import Submission.OrdinalPrime23
import Submission.AdelicTransfer20

/-! # Heavy subspaces and adelic gaps for ordinal webs

Count a label with its full incidence multiplicity in the observation disk. This gives
both the heavy-family density and the weighted finite sample for adelic transfer. Thus the
one-radius seed and the positive source denominator in `Web.geometric_cofinite_gap` do not
have to be assumed separately.
-/

namespace Erdos101.FrequencyPrime23
open Finset
open scoped Classical

/-- Double count the incidences with labels in `M`. The support on the label side is the
entire union of the rows, not the thresholded catalog of frequent labels. -/
theorem sum_freq_eq_incs {L E : Type*} (A : E → Finset L) (Q : Finset E) (M : Set L) :
    (∑ l ∈ (Q.biUnion A).filter (· ∈ M), freq A Q l) = incs A Q M := by
  simp only [freq, incs, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun e he => ?_
  rw [← card_filter, ← card_filter]
  apply congrArg Finset.card
  ext l
  simp only [mem_filter]
  exact ⟨fun ⟨⟨_, hM⟩, hl⟩ => ⟨hl, hM⟩,
    fun ⟨hl, hM⟩ => ⟨⟨mem_biUnion.mpr ⟨e, he, hl⟩, hM⟩, hl⟩⟩

/-- Exact normalized mass identity, simultaneously applicable to any mask and any cutoff. -/
theorem mass_eq_incs {L E : Type*} (A : E → Finset L) (Q : ℕ → Finset E) (area : ℕ → ℝ)
    (n : ℕ) (M : Set L) :
    HeavyFamily20.mass (fun j => (Q j).biUnion A) (fun j l => (freq A (Q j) l : ℝ) / area j) n M =
      (incs A (Q n) M : ℝ) / area n := by
  unfold HeavyFamily20.mass
  rw [← sum_filter, ← sum_div, ← Nat.cast_sum, sum_freq_eq_incs]

end Erdos101.FrequencyPrime23

namespace Erdos101.AdelicSeed20
open IsDedekindDomain

/-- Membership includes the source restriction. In particular, a row with labels both in
and out of this mask is tested for mixedness in the *original* web. -/
def residueMask {L K V D : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype D]
    (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K] [IsFractionRing R K]
    (q : L → V) {S : Submodule K V} (e : S ≃ₗ[K] (D → K)) (v : HeightOneSpectrum R)
    (h : {w : D → K // w ≠ 0}) : Set L :=
  {l | q l ∈ S ∧ SeedReduction20.Hit (v.valuation K) h.val (chart q e l)}

end Erdos101.AdelicSeed20

namespace Erdos101.Seed.Ordinal.Web
open Filter FrequencyPrime23 IsDedekindDomain
open scoped Classical
noncomputable section

variable {L E K V D : Type*} [Field K] [AddCommGroup V] [Module K V]
variable (W : Web L E) (P : W.Params) (q : L → V)

/-- The actual area-normalized incidence count supported on a linear subspace. -/
def subspaceDensity (S : Submodule K V) (n : ℕ) : ℝ :=
  (incs W.rows (W.inside ((1 + P.η)^n)) (q ⁻¹' (S : Set V)) : ℝ) / ((1 + P.η)^n)^2

/-- Uniform smallness of genuine mixed events, not an assumption about sparsity of
incidences in any of the subspaces. Events and area are measured in the same disk. -/
def SubspaceMixedRare : Prop :=
  ∀ δ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ U : Submodule K V,
    ((mixed W.rows (W.inside ((1 + P.η)^n)) (q ⁻¹' (U : Set V))).card : ℝ) ≤ δ * ((1 + P.η)^n)^2

/-- All labels seen at the geometric observation radius, each included just once. -/
def sampleLabels (n : ℕ) : Finset L := (W.inside ((1 + P.η)^n)).biUnion W.rows

/-- Each observed label is weighted by its frequency divided by the same disk's area scale. -/
def sampleWeight (n : ℕ) (l : L) : ℝ :=
  (freq W.rows (W.inside ((1 + P.η)^n)) l : ℝ) / ((1 + P.η)^n)^2

theorem sample_mass (n : ℕ) (M : Set L) :
    HeavyFamily20.mass (W.sampleLabels P) (W.sampleWeight P) n M =
      (incs W.rows (W.inside ((1 + P.η)^n)) M : ℝ) / ((1 + P.η)^n)^2 :=
  mass_eq_incs W.rows (fun j => W.inside ((1 + P.η)^j)) (fun j => ((1 + P.η)^j)^2) n M

/-- Function equality, so stability and the entire set of minimal heavy subspaces transfer. -/
theorem sample_source_eq :
    AdelicSeed20.source (K := K) (W.sampleLabels P) (W.sampleWeight P) q = W.subspaceDensity P q := by
  funext U n
  exact W.sample_mass P n (q ⁻¹' (U : Set V))

theorem subspace_stable (T : W.Tails P.ε) (hp : PairLinear (fun l e => l ∈ W.rows e))
    (hmix : W.SubspaceMixedRare (K := K) P q) :
    HeavyFamily20.Stable (W.subspaceDensity (K := K) P q) (P.σ^2 / 2048) :=
  fun _ ht => (W.incidence_barrier P T hp (fun U : Submodule K V => q ⁻¹' (U : Set V)) hmix).stable ht

/-- Positive total incidence density ensures existence of a heavy core in finite dimension. -/
theorem subspace_cores_nonempty [FiniteDimensional K V]
    (htotal : HeavyFamily20.Heavy (fun n : ℕ =>
      (incs W.rows (W.inside ((1 + P.η)^n)) Set.univ : ℝ) / ((1 + P.η)^n)^2)) :
    (HeavyFamily20.cores (W.subspaceDensity (K := K) P q)).Nonempty := by
  apply HeavyFamily20.cores_nonempty
  refine ⟨⊤, ?_⟩
  unfold subspaceDensity
  simpa only [Submodule.top_coe, Set.preimage_univ] using htotal

/-- Even in an infinite-dimensional ambient space, the actual heavy cores form a finite family. -/
theorem subspace_cores_finite (T : W.Tails P.ε) (hp : PairLinear (fun l e => l ∈ W.rows e))
    (hmix : W.SubspaceMixedRare (K := K) P q) :
    (HeavyFamily20.cores (W.subspaceDensity (K := K) P q)).Finite := by
  apply HeavyFamily20.cores_finite _ q (W.sampleLabels P) ?_
    (by positivity [P.σpos] : 0 < P.σ^2 / 2048) (W.subspace_stable P q T hp hmix)
  intro n U S hlocal
  exact (W.sample_mass P n _).symm.trans
    ((HeavyFamily20.mass_congr _ (W.sampleWeight P) hlocal).trans (W.sample_mass P n _))

variable [Fintype D] (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K] [IsFractionRing R K]

/-- A fixed minimal heavy source and chart have an integer-radius incidence gap for all
but finitely many places. The radius in the cofinite seed is chosen *before* the place and
works for all its nonzero covectors. The only arithmetic mixedness hypothesis concerns
actual residue masks on all labels of the original web, in arbitrary large real disks. -/
theorem adelic_cofinite_gap (T : W.Tails P.ε) (hp : PairLinear (fun l e => l ∈ W.rows e))
    (hmix : W.SubspaceMixedRare (K := K) P q) {S : Submodule K V}
    (hS : S ∈ HeavyFamily20.cores (W.subspaceDensity P q)) (e : S ≃ₗ[K] (D → K))
    (hrare : ∀ θ > (0 : ℝ), ∃ X : ℝ, ∀ᶠ v : HeightOneSpectrum R in cofinite, ∀ r ≥ X,
      ∀ h : {w : D → K // w ≠ 0},
        ((mixed W.rows (W.inside r) (AdelicSeed20.residueMask R q e v h)).card : ℝ) ≤ θ*r^2) :
    ∀ᶠ v : HeightOneSpectrum R in cofinite,
      Gap (fun n => (n : ℝ)^2) (fun n => incs W.rows (W.inside n) (q ⁻¹' (S : Set V)))
        (fun n h => incs W.rows (W.inside n) (AdelicSeed20.residueMask R q e v h)) := by
  let b := P.σ^2 / 2048
  have hb : 0 < b := by dsimp [b]; positivity [P.σpos]
  have ha (n : ℕ) : 0 < ((1 + P.η)^n)^2 := by positivity [P.ηpos]
  have hs := W.subspace_stable P q T hp hmix
  have hw (n l) : 0 ≤ W.sampleWeight P n l := div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hs' := hs
  have hS' := hS
  rw [← W.sample_source_eq P q] at hs' hS'
  refine W.geometric_cofinite_gap P T hp _ (ι := fun _ => {w : D → K // w ≠ 0})
    (AdelicSeed20.residueMask R q e) hb ?_ hrare ?_
  · filter_upwards [HeavyFamily20.cores_wgp hs b hb] with n hn
    exact (le_div_iff₀ (ha n)).mp (hn S hS).1
  · intro ε hε
    apply Filter.Eventually.frequently
    filter_upwards [AdelicSeed20.cofinite_seed R (W.sampleLabels P) (W.sampleWeight P) q hw hs'
      (D := D) hε] with n hn
    filter_upwards [hn S hS' e] with v hv h
    have hlt := hv h.val h.property
    change HeavyFamily20.mass _ _ n (AdelicSeed20.residueMask R q e v h) < ε at hlt
    rw [W.sample_mass] at hlt
    exact ((div_lt_iff₀ (ha n)).mp hlt).le

end
end Erdos101.Seed.Ordinal.Web
