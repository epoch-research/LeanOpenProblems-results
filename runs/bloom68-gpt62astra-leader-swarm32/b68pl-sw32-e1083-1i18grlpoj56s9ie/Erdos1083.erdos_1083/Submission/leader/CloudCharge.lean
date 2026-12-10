import Submission.CloudInputs
import Submission.LocalCharge
import Submission.KummerTerminal
import Submission.ShiftedSamples

/-! # Stationary charges on real or complexified physical samples

The induction supplies two Hilbert-rank lower bounds (points and full rays) in intrinsic
coordinates, and two hereditary bounds for sets of mutually congruent labels. Those inputs
use only the ground-field data. The algebraic input is classification of a prime from its
visible equation and its actual descent to a ground-field ideal. No clipping estimate on
an individual prime, or presentation of a recovered-coordinate restriction, is an input.
-/
namespace Erdos1083.CloudCharge
open MvPolynomial KummerTerminal TerminalSampling ShiftedSamples WeightedDescent ProjectedCharge
noncomputable section

variable {k K : Type} [Field k] [Field K] [Algebra k K] {d : ℕ} {τ ι : Type*}
local notation "F" => Fin d
local notation "S" => MvPolynomial (Fin d ⊕ Fin d) K
local notation "μ" => algebraMap k K

/-- The canonical Kummer and cylinder objects; no degree or dimension witnesses
are required from a user of the physical charge. -/
abbrev power (K : Type) [Field K] (d D : ℕ) :=
  KummerPieces.lift (K := K) (weight (Fin d) (Fin d) D)
abbrev geometry (K : Type) [Field K] [Infinite K] (d : ℕ) {D : ℕ} (hD : 0 < D) : Geometry (power K d D) :=
  KummerGeometry _ (weight_pos _ _ hD) (fun P _ => Affine.exists_hasDegree_of_prime P)
abbrev cylinder (K : Type) [Field K] [Infinite K] (d : ℕ) {D : ℕ} (hD : 0 < D) :
    Cylinder (power K d D) (geometry K d hD) (rename (Sum.inl : Fin d → Fin d ⊕ Fin d)) :=
  kummerCylinderD D hD (fun P _ => Affine.exists_hasDegree_of_prime P)
    (fun P _ => Affine.exists_hasDegree_of_prime P)

/-- The classified prime owns this actual physical point. -/
abbrev At (M : F → F → K) (c : F → k) (P : Ideal S) (a b : F → k) : Prop :=
  P ≤ RingHom.ker (aeval (R := K) (chartPoint M c (μ ∘ a) (μ ∘ b)))

/-- Uniform prime classification, with no dependence on which finite set is marked.
The deficient branch must identify one null carrier for the entire leaf. -/
def Classifies (M : F → F → K) (c : F → k) (D : ℕ) : Prop :=
  ∀ (P : Ideal S) [P.IsPrime],
    (∃ f : MvPolynomial F K, f ≠ 0 ∧ rename (Sum.inl : F → F ⊕ F) f ∈ P) →
    ∀ J : Ideal (MvPolynomial (F ⊕ F) k), (J.map (MvPolynomial.map μ)).map (shear M c) = P →
      Nonempty (LightChart P (weight F F D) (Affine.dim K P)) ∨
        (Affine.dim K P = d ∧ Nonempty (LightTrace P (weight F F D) (d-1)) ∧
          ∀ a b a' b' : F → k, At M c P a b → At M c P a' b' → EqDist a b a' b')

/-- Affine recovery of all coordinates, target first, source second. -/
def recover (M : F → F → K) (c : F → k) (i : F ⊕ F) : S := shear M c (X i)

theorem recover_affine (M : F → F → K) (c : F → k) (i : F ⊕ F) :
    (recover M c i).totalDegree ≤ 1 := by
  have hh (j : F) : (X (.inr j) + C (μ (c j)) : S).totalDegree ≤ 1 :=
    (totalDegree_add ..).trans (by simp)
  cases i with
  | inr i => simpa only [recover, shear_hidden] using hh i
  | inl i =>
    rw [recover, shear_visible]
    apply (totalDegree_add ..).trans (max_le (by simp) (totalDegree_finsetSum_le ?_))
    intro j _
    exact (totalDegree_mul ..).trans (by simpa using hh j)

theorem aeval_recover (M : F → F → K) (c : F → k) :
    aeval (recover M c) = shear M c := by
  apply MvPolynomial.algHom_ext
  intro i
  simp [recover]

/-- The full recovered coordinate ring evaluates at the unshifted physical coordinate tuple,
not just at its projection to the visible chart. -/
theorem at_recover (M : F → F → K) (c : F → k) (a b : F → K) :
    (aeval (R := K) (chartPoint M c a b)).comp (aeval (recover M c)) = aeval (Sum.elim b a) := by
  rw [aeval_recover]
  apply DFunLike.ext
  intro p
  change aeval (chartPoint M c a b) (shear M c p) = _
  rw [← eval_minus]
  change aeval (TranslationFrame.sample M a b) (minus c (plus c (TranslationFrame.shear M p))) = _
  rw [minus_plus, TranslationFrame.eval_shear]

private theorem recovered_ker (M : F → F → K) (c : F → k) (P : Ideal S) (v : F ⊕ F → K)
    (h : P ≤ RingHom.ker (aeval (R := K) (chartPoint M c (v ∘ Sum.inr) (v ∘ Sum.inl)))) :
    RingHom.ker (physical P (recover M c)) ≤ RingHom.ker (aeval (R := K) v) := by
  have h' := ker_physical_le P (recover M c) _ h
  rw [at_recover] at h'
  rw [show Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) = v by funext i; cases i <;> rfl] at h'
  exact h'

variable (ds : ι → Derivation k K K) (M : Fin d → Fin d → K) (c : Fin d → k)

theorem owned_point (P : Ideal S) (a b : τ → F → k) (z : τ)
    (h : P ≤ (pointSamples ds M c a b).ideal z) : At M c P (a z) (b z) :=
  fun f hf => (mem_point_iff ds M c a b z f).mp (h hf)

theorem point_ker (P : Ideal S) (a b : τ → F → k) (z : τ)
    (h : P ≤ (pointSamples ds M c a b).ideal z) :
    RingHom.ker (physical P (recover M c)) ≤ RingHom.ker (aeval (R := K) (μ ∘ Sum.elim (b z) (a z))) :=
  recovered_ker M c P _ (owned_point ds M c P a b z h)

variable [Infinite K]

theorem ray_ker (P : Ideal S) (u : τ → F ⊕ F → k) (z : τ)
    (h : P ≤ (raySamples ds M c u).ideal z) (t : K) :
    RingHom.ker (physical P (recover M c)) ≤ RingHom.ker (aeval (R := K) (t • (μ ∘ u z))) := by
  apply recovered_ker
  intro f hf
  change aeval (chartPoint M c _ _) f = 0
  simpa only [Function.comp_def, Pi.smul_apply, smul_eq_mul, mul_comm] using
    (mem_ray_iff ds M c u z f).mp (h hf) t

theorem owned_ray (P : Ideal S) (u : τ → F ⊕ F → k) (z : τ)
    (h : P ≤ (raySamples ds M c u).ideal z) (t : k) :
    At M c P (t • (u z ∘ Sum.inr)) (t • (u z ∘ Sum.inl)) := by
  intro f hf
  change aeval (chartPoint M c _ _) f = 0
  simpa only [Function.comp_def, Pi.smul_apply, smul_eq_mul, map_mul, mul_comm] using
    (mem_ray_iff ds M c u z f).mp (h hf) (μ t)

variable [IsAlgClosed K] [CharZero K] {D s C mult : ℕ}
variable (hk : ∀ v : K, (∀ i, ds i v = 0) → v ∈ Set.range (algebraMap k K)) (hD : 0 < D) (hs : s ≤ C*D)
local notation "κ" => power K d D
local notation "γ" => geometry K d hD
local notation "cy" => cylinder K d hD
local notation "B" => coeff d d C mult

include hs in
/-- Auxiliary nonempty-bag reduction common to the two models. The unramified condition
on the prime is deduced from one owned mark, not demanded of all stationary primes. -/
private theorem on_nonempty (samples : Samples S τ) (E : Finset τ) (m : ℕ)
    (hoff : ∀ z ∈ E, ∀ i : F, (X (.inr i) : S) ∉ samples.ideal z)
    (terminal : ∀ (P : Ideal S) [P.IsPrime],
      (∃ f : MvPolynomial F K, f ≠ 0 ∧ rename (Sum.inl : F → F ⊕ F) f ∈ P) → samples.horizontal P →
      ∀ U ⊆ E, (∀ z ∈ U, P ≤ samples.ideal z) →
        U.card*m ≤ mult * Hilb (physical P (recover M c)) s ∧
          (Nonempty (LightChart P (weight F F D) (Affine.dim K P)) ∨
            Nonempty (LightTrace P (weight F F D) (Affine.dim K P - 1)) ∧
            U.card*m ≤ mult * D ^ (Affine.dim K P - 1))) :
    ChargedOn κ γ cy samples E D m B := by
  intro P hp hw hh U hU ho
  rcases U.eq_empty_or_nonempty with rfl|⟨z,hz⟩
  · simp
  let _ := hp
  have hIw := (offBranch_iff P D).mpr fun _ i hi => hoff z (hU hz) i (ho z hz hi)
  obtain ⟨hreg, hcase⟩ := terminal P hw hh U hU ho
  change D^Fintype.card (Fin d)*m*U.card ≤ coeff d d C mult * D^Affine.dim K P * liftDegree D P
  simpa only [Fintype.card_fin] using charge_ht P hD hIw (recover M c) (recover_affine M c) hs hreg hcase

include hk hs in
/-- Projected terminal charge for actual shifted physical point samples. -/
theorem chargedPointOn (hcl : Classifies M c D) (E : Finset τ) (a b : τ → F → k)
    (hoff : ∀ z ∈ E, ∀ i : F, (X (.inr i) : S) ∉ (pointSamples ds M c a b).ideal z)
    (hreg : PointReg (K := K) E a b s mult) (hclip : PointClip E a b D mult) :
    ChargedOn κ γ cy (pointSamples ds M c a b) E D 1 B := by
  apply on_nonempty M c hD hs _ E 1 hoff
  intro P hp hw hh U hU ho
  obtain ⟨J,hJ⟩ := invariant_chart_descends ds hk M c P hh
  have hr := hreg U hU _ (physical P (recover M c)) fun z hz => point_ker ds M c P a b z (ho z hz)
  refine ⟨by rw [Nat.mul_one]; exact hr, ?_⟩
  rcases hcl P hw J hJ with hl|⟨hd,ht,hn⟩
  · exact Or.inl hl
  · right
    rw [hd, Nat.mul_one]
    exact ⟨ht, hclip U hU fun z hz z' hz' => hn _ _ _ _ (owned_point ds M c P a b z (ho z hz))
      (owned_point ds M c P a b z' (ho z' hz'))⟩

include hk hs in
/-- Projected terminal charge for actual whole-ray samples, with the full toll. -/
theorem chargedRayOn (hcl : Classifies M c D) (E : Finset τ) (u : τ → F ⊕ F → k)
    (hoff : ∀ z ∈ E, ∀ i : F, (X (.inr i) : S) ∉ (raySamples ds M c u).ideal z)
    (hreg : RayReg (K := K) E u s D mult) (hclip : RayClip E u D mult) :
    ChargedOn κ γ cy (raySamples ds M c u) E D D B := by
  apply on_nonempty M c hD hs _ E D hoff
  intro P hp hw hh U hU ho
  obtain ⟨J,hJ⟩ := invariant_chart_descends ds hk M c P hh
  exact ⟨hreg U hU _ _ fun z hz => ray_ker ds M c P u z (ho z hz), by
    rcases hcl P hw J hJ with hl|⟨hd,ht,hn⟩
    · exact Or.inl hl
    · right
      rw [hd]
      exact ⟨ht,hclip U hU fun z hz z' hz' t t' => hn _ _ _ _ (owned_ray ds M c P u z (ho z hz) t)
        (owned_ray ds M c P u z' (ho z' hz') t')⟩⟩

omit [IsAlgClosed K] [CharZero K] in
/-- On an already-restricted finite type, the localized predicate is the full charge. -/
theorem charged_of_univ [Fintype τ] (samples : Samples S τ) {D m b : ℕ} (hD : 0 < D)
    (h : ChargedOn (power K d D) (geometry K d hD) (cylinder K d hD) samples Finset.univ D m b) :
    Charged (power K d D) (geometry K d hD) (cylinder K d hD) samples D m b :=
  fun P hp hv hh U => h P hp hv hh U (Finset.subset_univ U)

end
end Erdos1083.CloudCharge
