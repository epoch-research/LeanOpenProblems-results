import Submission.MixedTaylor104
import Submission.SplitMotion104
import Submission.TwinClass104

/-!
# The square class of a clean packet in tensor coordinates

Use the two tensor inclusions to place the row and column endpoints in `K`;
only the lens witnesses and their common center need to live in `L`. The
square classes are compared in `K`, not in `L`. The intended `K` is any
fraction field of the tensor product, but this adapter only needs a field
receiving an algebra map from the tensor product.
-/

namespace Erdos104.PacketClass

open scoped TensorProduct
noncomputable section

universe u
variable (k F G K L : Type u) [Field k] [Field F] [Field G] [Field K] [Field L]
  [Algebra k F] [Algebra k G] [Algebra (F ⊗[k] G) K] [Algebra K L]

local notation "R" => F ⊗[k] G

/-- Scalar inclusions of the row and column factors into the coefficient field. -/
def leftK : F →+* K :=
  (algebraMap R K).comp (Algebra.TensorProduct.includeLeft : F →ₐ[k] R).toRingHom

/-- The right scalar inclusion. In particular, this is not a choice of an `Algebra G K`. -/
def rightK : G →+* K :=
  (algebraMap R K).comp (Algebra.TensorProduct.includeRight : G →ₐ[k] R).toRingHom

theorem leftK_algebraMap (a : k) :
    leftK k F G K (algebraMap k F a) = algebraMap R K (algebraMap k R a) :=
  congrArg (algebraMap R K) ((Algebra.TensorProduct.includeLeft : F →ₐ[k] R).commutes a)

theorem rightK_algebraMap (a : k) :
    rightK k F G K (algebraMap k G a) = algebraMap R K (algebraMap k R a) :=
  congrArg (algebraMap R K) ((Algebra.TensorProduct.includeRight : G →ₐ[k] R).commutes a)

/-- The row scalar map all the way to the witness field. -/
def leftL : F →+* L := (algebraMap K L).comp (leftK k F G K)

/-- The column scalar map all the way to the witness field. -/
def rightL : G →+* L := (algebraMap K L).comp (rightK k F G K)

/-- Row endpoint in the coefficient field. -/
def pK : F × F → K × K := Twin.pmap (leftK k F G K)

/-- Column endpoint in the coefficient field. -/
def rK : G × G → K × K := Twin.pmap (rightK k F G K)

/-- Row endpoint in the witness field. -/
def pL : F × F → L × L := Twin.pmap (leftL k F G K L)

/-- Column endpoint in the witness field. -/
def rL : G × G → L × L := Twin.pmap (rightL k F G K L)

/-- Equality of the two endpoints can be tested in either field. -/
theorem pL_eq_rL_iff (x : F × F) (y : G × G) :
    pL k F G K L x = rL k F G K L y ↔ pK k F G K x = rK k F G K y :=
  ⟨fun h => Twin.pmap_inj (algebraMap K L) h, congrArg (Twin.pmap (algebraMap K L))⟩

variable {k F G K L}

theorem map_tensorSeparation (x : F × F) (y : G × G) :
    algebraMap R K (MixedTaylor.tensorSeparation x y) =
      SplitMotion.sqLen (pK k F G K x) (rK k F G K y) := by
  simp only [MixedTaylor.tensorSeparation, map_mul, map_sub]
  rfl

/-- The mixed discriminant maps to the discriminant used by the twin theorem. -/
theorem map_tensorDisc (x : F × F) (y : G × G) :
    algebraMap R K (MixedTaylor.tensorDisc x y) =
      TwinClass.discr (pK k F G K x) (rK k F G K y) := by
  rw [MixedTaylor.tensorDisc, map_mul, map_sub, map_ofNat, map_tensorSeparation]
  rfl

/-- Nonsquareness in the coefficient field already rules out coincident endpoints. -/
theorem pL_ne_rL_of_not_isSquare (x : F × F) (y : G × G)
    (hn : ¬IsSquare (algebraMap R K (MixedTaylor.tensorDisc x y))) :
    pL k F G K L x ≠ rL k F G K L y := by
  intro he
  apply hn
  rw [map_tensorDisc, (pL_eq_rL_iff k F G K L x y).mp he]
  simp [TwinClass.discr, TwinClass.D]

variable [CharZero k]

/-- On a packet of at least seven proper slots, any two nonsquare mixed
lens discriminants represent the same square class. No conditions are
imposed outside `T`, nor is nonsquareness required at the other slots. -/
theorem same_squareclass_on {I : Type*} (T : Finset I) (hT : 7 ≤ T.card)
    (x : I → F × F) (y : I → G × G) (q : I → L × L) (c : L × L)
    (hq : Set.InjOn q (↑T : Set I))
    (hpr : ∀ i ∈ T, pL k F G K L (x i) ≠ rL k F G K L (y i))
    (hpc : ∀ i ∈ T, pL k F G K L (x i) ≠ c)
    (hrc : ∀ i ∈ T, rL k F G K L (y i) ≠ c)
    (hp : ∀ i ∈ T, SplitMotion.sqLen (pL k F G K L (x i)) (q i) = 1)
    (hr : ∀ i ∈ T, SplitMotion.sqLen (rL k F G K L (y i)) (q i) = 1)
    (hc : ∀ i ∈ T, SplitMotion.sqLen (q i) c = 1)
    (i : I) (hi : i ∈ T) (j : I) (hj : j ∈ T)
    (hni : ¬IsSquare (algebraMap R K (MixedTaylor.tensorDisc (x i) (y i))))
    (hnj : ¬IsSquare (algebraMap R K (MixedTaylor.tensorDisc (x j) (y j)))) :
    IsSquare (algebraMap R K (MixedTaylor.tensorDisc (x i) (y i)) /
      algebraMap R K (MixedTaylor.tensorDisc (x j) (y j))) := by
  let : CharZero K := charZero_of_injective_ringHom
    (((leftK k F G K).comp (algebraMap k F)).injective)
  simp only [map_tensorDisc] at hni hnj ⊢
  exact TwinClass.same_squareclass T hT (pK k F G K ∘ x) (rK k F G K ∘ y) q c hq
    (fun a ha e => hpr a ha ((pL_eq_rL_iff k F G K L (x a) (y a)).mpr e)) hpc hrc
    (fun a ha => Twin.inc_symm.mp (hp a ha)) (fun a ha => Twin.inc_symm.mp (hr a ha)) hc
    i hi j hj hni hnj

/-- Clean nine-slot version with slot `0` as numerator, in the form used by
`RealMotion.motion_of_scalar_match`. -/
theorem same_squareclass_fin9 (x : Fin 9 → F × F) (y : Fin 9 → G × G)
    (q : Fin 9 → L × L) (c : L × L) (hq : Function.Injective q)
    (hpr : ∀ i, pL k F G K L (x i) ≠ rL k F G K L (y i))
    (hpc : ∀ i, pL k F G K L (x i) ≠ c) (hrc : ∀ i, rL k F G K L (y i) ≠ c)
    (hp : ∀ i, SplitMotion.sqLen (pL k F G K L (x i)) (q i) = 1)
    (hr : ∀ i, SplitMotion.sqLen (rL k F G K L (y i)) (q i) = 1)
    (hc : ∀ i, SplitMotion.sqLen (q i) c = 1)
    (hn : ∀ i, ¬IsSquare (algebraMap R K (MixedTaylor.tensorDisc (x i) (y i)))) :
    ∀ i, IsSquare (algebraMap R K (MixedTaylor.tensorDisc (x 0) (y 0)) /
      algebraMap R K (MixedTaylor.tensorDisc (x i) (y i))) := fun i =>
  same_squareclass_on (T := Finset.univ) (by decide) x y q c hq.injOn
    (fun j _ => hpr j) (fun j _ => hpc j) (fun j _ => hrc j)
    (fun j _ => hp j) (fun j _ => hr j) (fun j _ => hc j)
    0 (Finset.mem_univ _) i (Finset.mem_univ _) (hn 0) (hn i)

end
end Erdos104.PacketClass
