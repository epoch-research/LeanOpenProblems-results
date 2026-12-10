import Submission.ProjectedCharge
import Submission.TranslationFrame

/-! # Horizontal samples and their visible kernels in the moving translation chart

The `Samples` in this file is the genuine structure from `WeightedDescent`. Its
horizontal predicate is stability under **all** the given frame derivations.
The projected product is over the actual finite bag, not a larger set of labels.
-/
namespace Erdos1083.P21FrameSamples

open MvPolynomial TranslationFrame FrameDerivation WeightedDescent

noncomputable section

variable {k K H V ι τ : Type*} [Field k] [Field K] [Algebra k K] [Fintype H]

/-- Stability for the translation chart `t=b-Ma, y=a`. -/
def Horizontal (ders : ι → Derivation k K K) (M : V → H → K) (P : Ideal (Pol H V K)) : Prop :=
  ∀ i p, p ∈ P → lift (ders i) (velocity (ders i) M) p ∈ P

/-- Evaluate a full chart at each marked sample and restrict to the visible variables.
This construction allows a different, not necessarily field-valued, algebra at each label. -/
def visibleProduct {A : Type*} [CommRing A] [Algebra K A] {T : τ → Type*}
    [∀ z, CommRing (T z)] [∀ z, Algebra K (T z)] (ev : ∀ z, A →ₐ[K] T z)
    (j : MvPolynomial V K →ₐ[K] A) (E : Finset τ) : MvPolynomial V K →ₐ[K] ((z : E) → T z) :=
  AlgHom.pi fun z => (ev z.1).comp j

/-- Vanishing in the visible product implies vanishing at each marked full sample,
for *every* polynomial, with no finiteness or degree condition on the variables. -/
theorem visibleProduct_hker {A : Type*} [CommRing A] [Algebra K A] {T : τ → Type*}
    [∀ z, CommRing (T z)] [∀ z, Algebra K (T z)] (ev : ∀ z, A →ₐ[K] T z)
    (j : MvPolynomial V K →ₐ[K] A) (E : Finset τ) :
    ∀ z ∈ E, RingHom.ker (visibleProduct ev j E) ≤ (RingHom.ker (ev z)).comap j := by
  intro z hz p hp
  exact congr_fun (show visibleProduct ev j E p = 0 from hp) ⟨z, hz⟩

section FieldSamples
variable {F : τ → Type*} [∀ z, Field (F z)] [∀ z, Algebra K (F z)]
    [∀ z, Algebra k (F z)] [∀ z, IsScalarTower k K (F z)]

/-- Kernel samples of actual moving-coordinate evaluations. The chain rule proves `fixed`;
neither primality nor stability of the kernels is an input. -/
def fieldSamples (ders : ι → Derivation k K K) (M : V → H → K)
    (extD : ∀ z, ι → Derivation k (F z) (F z))
    (hD : ∀ z i c, extD z i (algebraMap K (F z) c) = algebraMap K (F z) (ders i c))
    (a : ∀ z, H → F z) (b : ∀ z, V → F z)
    (ha : ∀ z i j, extD z i (a z j) = 0) (hb : ∀ z i j, extD z i (b z j) = 0) :
    Samples (Pol H V K) τ where
  ideal z := RingHom.ker (aeval (R := K) (sample M (a z) (b z)))
  prime _ := RingHom.ker_isPrime _
  horizontal := Horizontal ders M
  fixed z i p hp := by
    change aeval (sample M (a z) (b z)) (lift (ders i) (velocity (ders i) M) p) = 0
    rw [chain_rule_at_sample (ders i) (extD z i) (hD z i) M (a z) (b z) (ha z i) (hb z i),
      (show aeval (R := K) (sample M (a z) (b z)) p = 0 from hp), map_zero]

end FieldSamples

/-- Physical points over the constant field. Their trace in a possibly nonconstant frame
is horizontal for *any* chosen family of `k`-derivations on `K`. -/
def pointSamples (ders : ι → Derivation k K K) (M : V → H → K) (a : τ → H → k) (b : τ → V → k) :
    Samples (Pol H V K) τ :=
  fieldSamples (F := fun _ : τ => K) ders M (fun _ => ders) (fun _ _ _ => by simp)
    (fun z => algebraMap k K ∘ a z) (fun z => algebraMap k K ∘ b z)
    (fun z i j => (ders i).map_algebraMap (a z j)) (fun z i j => (ders i).map_algebraMap (b z j))

/-- Visible coordinates of the intrinsic point in the moving frame. -/
def visiblePoint (M : V → H → K) (a : H → k) (b : V → k) : V → K :=
  sample M (algebraMap k K ∘ a) (algebraMap k K ∘ b) ∘ Sum.inl

/-- Exact `ProjectedCharge.rank.hker` input for the actual f158 `BaseSupport.cloud`
restricted to this finite set of physical labels. -/
theorem point_hker (ders : ι → Derivation k K K) (M : V → H → K) (a : τ → H → k) (b : τ → V → k)
    (E : Finset τ) : ∀ z ∈ E,
    RingHom.ker (BaseSupport.cloud (fun z : E => visiblePoint M (a z) (b z))) ≤
      ((pointSamples ders M a b).ideal z).comap (rename (Sum.inl : V → V ⊕ H)) := by
  intro z hz p hp
  change aeval (sample M (algebraMap k K ∘ a z) (algebraMap k K ∘ b z)) (rename Sum.inl p) = 0
  rw [aeval_rename]
  exact congr_fun (show BaseSupport.cloud (fun z : E => visiblePoint M (a z) (b z)) p = 0 from hp) ⟨z, hz⟩

end
end Erdos1083.P21FrameSamples
