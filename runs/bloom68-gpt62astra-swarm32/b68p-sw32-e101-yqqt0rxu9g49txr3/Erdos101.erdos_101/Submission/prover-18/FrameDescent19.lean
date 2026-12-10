import FormalConjecturesUtil

/-!
# Descent of projectivities between arithmetic charts on a connected rich-line configuration
-/

namespace E101FrameDescent
open Set Submodule Function LinearMap
noncomputable section

section Connected
variable {k : Type*} [Field k] {M : Type*} [AddCommGroup M] [Module k M] {I : Type*}

def Joined (x : I → M) (i j : I) : Prop :=
  LinearIndependent k ![x i,x j] ∧ ∃ (h : I) (a b : k), a ≠ (0 : k) ∧ b ≠ 0 ∧ x h = a • x i + b • x j

lemma eq_on_joined {x : I → M} {i j : I} (hh : Joined (k := k) x i j)
    (A : M →ₗ[k] M) (u : I → k) (h : ∀ j, A (x j) = u j • x j) : u i = u j := by
  obtain ⟨hind,e,a,b,ha,hb,he⟩ := hh
  have hs := h e
  rw [he,map_add,map_smul,map_smul,h i,h j,smul_add,smul_smul,smul_smul,smul_smul,smul_smul] at hs
  have hz : (a * u i - u e * a) • x i + (b*u j - u e*b) • x j = 0 := by
    calc
      _ = ((a*u i) • x i + (b*u j) • x j) - ((u e*a) • x i + (u e*b) • x j) := by
        simp only [sub_smul]; abel
      _ = 0 := sub_eq_zero.mpr hs
  obtain ⟨he₁,he₂⟩ := LinearIndependent.pair_iff.mp hind _ _ hz
  have t₁ : a * u i = a * u e := (sub_eq_zero.mp he₁).trans (mul_comm ..)
  have t₂ : b * u j = b * u e := (sub_eq_zero.mp he₂).trans (mul_comm ..)
  exact (mul_left_cancel₀ ha t₁).trans (mul_left_cancel₀ hb t₂).symm

theorem only_scalars (x : I → M) (s : I) (hs : Submodule.span k (range x) = ⊤)
    (hc : ∀ i, Relation.ReflTransGen (Joined (k := k) x) s i)
    (A : M →ₗ[k] M) (u : I → k) (h : ∀ j, A (x j) = u j • x j) :
    A = u s • LinearMap.id ∧ ∀ j, u j = u s := by
  have e (i : I) : u i = u s := by
    induction hc i with
    | refl => rfl
    | tail _ hj ih => exact (eq_on_joined hj A u h).symm.trans ih
  refine ⟨LinearMap.ext_on hs ?_, e⟩
  rintro _ ⟨j,rfl⟩
  simpa [e j] using h j

lemma fixed_scalar_of_two_maps {N : Type*} [AddCommGroup N] [Module k N]
    (x : I → M) (y : I → N) (s : I) (hs : Submodule.span k (range x) = ⊤)
    (hc : ∀ i, Relation.ReflTransGen (Joined (k := k) x) s i)
    (A : M ≃ₗ[k] N) (B : M →ₗ[k] N) (u v : I → k) (hu : ∀ i, u i ≠ 0)
    (hA : ∀ j, A (x j) = u j • y j) (hB : ∀ j, B (x j) = v j • y j) :
    B = (v s/u s) • A.toLinearMap ∧ ∀ i, v i = (v s/u s) * u i := by
  let C := A.symm.toLinearMap ∘ₗ B
  have eqn (j : I) : C (x j) = (v j/u j) • x j := by
    apply A.injective
    change A (A.symm (B (x j))) = _
    rw [A.apply_symm_apply,map_smul,hB,hA,smul_smul,div_mul_cancel₀ _ (hu j)]
  obtain ⟨e,es⟩ := only_scalars x s hs hc C (fun j ↦ v j/u j) eqn
  constructor
  · ext z
    change B z = (v s/u s) • (A z)
    have he := congrArg (fun f : M →ₗ[k] M ↦ A (f z)) e
    simpa [C] using he
  · intro i
    exact (div_eq_iff (hu i)).mp (es i)

end Connected

section Descent
variable {K L : Type*} [Field K] [Field L] [Algebra K L] {r I : Type*}

def up (K L : Type*) [Field K] [Field L] [Algebra K L] {r : Type*} :
    (r → K) →ₗ[K] (r → L) :=
  LinearMap.pi fun j ↦ (Algebra.linearMap K L).comp (LinearMap.proj j)

@[simp] lemma up_apply (v : r → K) (j : r) : up K L v j = algebraMap K L (v j) := rfl

lemma up_inj : Injective (up K L (r := r)) := fun _ _ h ↦
  funext fun j ↦ (algebraMap K L).injective (congrFun h j)

def upMap [Fintype r] (B : (r → K) →ₗ[K] (r → K)) : (r → L) →ₗ[L] (r → L) :=
  (Pi.basisFun L r).constr L fun j ↦ up K L (B (Pi.basisFun K r j))

lemma upMap_up [Fintype r] (B : (r → K) →ₗ[K] (r → K)) (v : r → K) :
    upMap (L := L) B (up K L v) = up K L (B v) := by
  classical
  have hp (j : r) : up K L (Pi.basisFun K r j) = Pi.basisFun L r j := by
    ext i
    simp [Pi.basisFun_apply,Pi.single_apply,apply_ite]
  let lhs := ((upMap (L := L) B).restrictScalars K).comp (up K L)
  let rhs := (up K L).comp B
  have h : lhs = rhs := by
    apply (Pi.basisFun K r).ext
    intro j
    change upMap B (up K L (Pi.basisFun K r j)) = up K L (B (Pi.basisFun K r j))
    rw [hp]
    apply Module.Basis.constr_basis
  exact congrArg (fun g : (r → K) →ₗ[K] (r → L) ↦ g v) h

def down (f : L →ₗ[K] K) : (r → L) →ₗ[K] (r → K) :=
  LinearMap.pi fun j ↦ f.comp (LinearMap.proj j)

lemma down_smul_up (φ : L →ₗ[K] K) (a : L) (w : r → K) :
    down φ (a • up K L w) = φ a • w := by
  ext i
  change φ (a * algebraMap K L (w i)) = φ a * w i
  rw [mul_comm a, ← Algebra.smul_def, φ.map_smul, smul_eq_mul, mul_comm]


def Matches (x y : I → (r → K)) (s : I) (B : (r → K) ≃ₗ[K] (r → K)) : Prop :=
  B (x s) = y s ∧ ∀ i, ∃ v : K, v ≠ 0 ∧ B (x i) = v • y i

lemma upMap_inj [Fintype r] : Injective (upMap (L := L) (r := r) (K := K)) := by
  intro A B e
  ext v j
  have h := congrArg (fun C : (r → L) →ₗ[L] (r → L) ↦ C (up K L v)) e
  simp only [upMap_up] at h
  exact congrFun (up_inj h) j


section Measurable
open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace K] [MeasurableSingletonClass K]
variable [Countable K] [Fintype r] [Countable I]
variable (x y : Ω → I → r → K) (hx : ∀ i, Measurable (fun z ↦ x z i))
  (hy : ∀ i, Measurable (fun z ↦ y z i))

include hx hy

theorem measurableSet_matches (s : I) (B : (r → K) ≃ₗ[K] (r → K)) :
    MeasurableSet {z | Matches (x z) (y z) s B} := by
  have ht (i : I) (T : Set ((r → K) × (r → K))) :
      MeasurableSet {z | (x z i,y z i) ∈ T} :=
    (hx i).prodMk (hy i) <| T.to_countable.measurableSet
  rw [show {z | Matches (x z) (y z) s B} =
    {z | (x z s,y z s) ∈ {a : (r → K) × (r → K) | B a.1 = a.2}} ∩
     ⋂ i, {z | (x z i,y z i) ∈ {a : (r → K) × (r → K) | ∃ v : K, v ≠ 0 ∧ B a.1 = v • a.2}} by
      ext; simp [Matches]]
  exact (ht ..).inter (MeasurableSet.iInter fun i ↦ ht i _)

theorem measurable_choose_transitions (s : I) [MeasurableSpace ((r → K) ≃ₗ[K] (r → K))]
    (h : ∀ z, ∃! B, Matches (x z) (y z) s B) :
    ∃ T : Ω → ((r → K) ≃ₗ[K] (r → K)), Measurable T ∧ ∀ z, Matches (x z) (y z) s (T z) := by
  classical
  have : Countable ((r → K) ≃ₗ[K] (r → K)) := Function.Injective.countable
    (f := fun (T : (r → K) ≃ₗ[K] (r → K)) (i : r) ↦ T (Pi.basisFun K r i)) <| by
      intro A B e
      exact LinearEquiv.toLinearMap_injective ((Pi.basisFun K r).ext fun i ↦ congrFun e i)
  choose T hT huniq using h
  refine ⟨T, measurable_to_countable' fun b ↦ ?_, hT⟩
  convert measurableSet_matches x y hx hy s b using 1
  ext z
  change T z = b ↔ Matches (x z) (y z) s b
  constructor
  · rintro rfl; exact hT z
  · intro hb; exact (huniq z b hb).symm

end Measurable
end Descent
end
end E101FrameDescent
