import Submission.Proof.SliceLineIsolation
import Submission.Proof.SliceLinePlace

/-! # The seed-generated function field of the lifted line

`LineSlice` retains the actual map on the original coordinate field. Its
construction needs no smoothness, linear equations, place or isolated root as
input. Minimal primality is used only when certifying the output equations.
-/
namespace Audit104.SliceLine
noncomputable section
open IntermediateField MvPolynomial SeedSeparator
open Audit104.Height Audit104.LocalDeriv Audit104.LayerWall
open scoped LaurentSeries PowerSeries

variable {k E K : Type*} [Field k] [Field E] [Field K] [Algebra k E] [Algebra k K] {b : ℕ}

/-- A line lift on the given generic field. The parameters are indices in the
original seed list. Its germ reduces to `j` on the original coordinate field. -/
structure LineSlice (s : Fin b → E) (j : E →ₐ[k] K) (D : Derivation k E E) where
  d : ℕ
  param : Fin d ↪ Fin b
  basis : IsTranscendenceBasis k (seeds k s ∘ param)
  germ : SeedField k s →ₐ[k] K⟦X⟧
  line : ∀ i, germ (seeds k s (param i)) = linearSeries (j (s (param i))) (j (D (s (param i))))
  fit : ∀ a : SeedField k s, germ a - linearSeries (j (a : E)) (j (D (a : E))) ∈ jetIdeal K

/-- Force a particular separating seed basis, for example to retain a chosen
coordinate as a parameter. The parameter indices of this slice are `p` by definition. -/
def LineSlice.ofBasis [CharZero k] (s : Fin b → E) (j : E →ₐ[k] K) (D : Derivation k E E)
    {d : ℕ} (p : Fin d ↪ Fin b) (hp : IsTranscendenceBasis k (seeds k s ∘ p)) : LineSlice s j D :=
  have := Algebra.charZero_of_charZero k (SeedField k s)
  let h := exists_line_lift _ hp (SeedField k s).val j D
  ⟨d,p,hp,h.choose,h.choose_spec.1,h.choose_spec.2⟩

/-- Choose a seed-coordinate transcendence basis and lift over its polynomial ring. -/
theorem exists_slice [CharZero k] (s : Fin b → E) (j : E →ₐ[k] K) (D : Derivation k E E) :
    Nonempty (LineSlice s j D) := by
  obtain ⟨_,p,hp⟩ := exists_seed_parameters (k := k) s
  exact ⟨.ofBasis s j D p hp⟩

namespace LineSlice
variable {s : Fin b → E} {j : E →ₐ[k] K} {D : Derivation k E E} (S : LineSlice s j D)

/-- Constant-polynomial coefficients and the imposed affine lines in `K(T)`. -/
abbrev coeffMap (k K : Type*) [Field k] [Field K] [Algebra k K] : k →+* RatFunc K :=
  (algebraMap K (RatFunc K)).comp (algebraMap k K)

def lineValue (i : Fin S.d) : RatFunc K := algebraMap K (RatFunc K) (j (s (S.param i))) +
  algebraMap K (RatFunc K) (j (D (s (S.param i)))) * RatFunc.X

def ambientMap : SeedField k s →+* K⸨X⸩ := (HahnSeries.ofPowerSeries ℤ K).comp S.germ.toRingHom

/-- An actual intermediate field inside Laurent series over the chosen constants. -/
abbrev field := SeedField (RatFunc K) (S.ambientMap ∘ seeds k s)

def seed : Fin b → S.field := seeds (RatFunc K) (S.ambientMap ∘ seeds k s)

theorem generate : adjoin (RatFunc K) (Set.range S.seed) = ⊤ := seeds_generate _

private theorem ambient_const (a : k) : S.ambientMap (algebraMap k _ a) =
    algebraMap (RatFunc K) K⸨X⸩ (coeffMap k K a) := by
  change HahnSeries.ofPowerSeries ℤ K (S.germ (algebraMap k _ a)) = _
  rw [S.germ.commutes, PowerSeries.algebraMap_apply, ← expansion_const]; rfl

private theorem ambient_line (i : Fin S.d) : S.ambientMap (seeds k s (S.param i)) =
    algebraMap (RatFunc K) K⸨X⸩ (S.lineValue i) := by
  change HahnSeries.ofPowerSeries ℤ K (S.germ _) = _
  rw [S.line]; simp only [linearSeries,lineValue,map_add,map_mul,expansion_const,
    PowerSeries.coe_X,RatFunc.coe_X]

/-- The one map on all seed-rational expressions. In particular all input
denominators that were nonzero remain nonzero. -/
def transport : SeedField k s →+* S.field := S.ambientMap.codRestrict S.field fun a ↦ by
  have ha : a ∈ adjoin k (Set.range (seeds k s)) := by rw [seeds_generate]; trivial
  induction ha using adjoin_induction with
  | mem x hx => obtain ⟨i,rfl⟩ := hx; exact (S.seed i).2
  | algebraMap x => rw [S.ambient_const]; exact S.field.algebraMap_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  | inv x _ hx => rw [map_inv₀]; exact inv_mem hx

@[simp] theorem transport_seed (i : Fin b) : S.transport (seeds k s i) = S.seed i := rfl

theorem transport_const (a : k) : S.transport (algebraMap k _ a) =
    algebraMap (RatFunc K) S.field (coeffMap k K a) := Subtype.ext (S.ambient_const a)

theorem seed_line (i : Fin S.d) : S.seed (S.param i) =
    algebraMap (RatFunc K) S.field (S.lineValue i) := Subtype.ext (S.ambient_line i)

/-- No extra finite-degree hypothesis. -/
instance functionField : FunctionField K S.field := by
  apply IntermediateField.finiteDimensional_adjoin
  rintro _ ⟨i,rfl⟩
  exact (algebraic_image (seeds k s) S.param S.basis (coeffMap k K) _ S.ambientMap
    (RingHom.ext S.ambient_const) S.lineValue S.ambient_line rfl i).isIntegral

/-- The prescribed point lies over the finite reading `T=0`, unramified. -/
abbrev place : Place K S.field := seriesPlace S.field

theorem ord_one : S.place.ord (clock K S.field) = 1 := ord_clock S.field

/-- Read both slots for *every* element of the original seed field using one
place, one clock and one embedding of the original data. The coherent scale is `1`. -/
theorem reads [IsAlgClosed K] [CharZero K] (a : SeedField k s) :
    Reads S.place (S.transport a) (j (a : E)) ∧
    Reads S.place (clockDeriv K S.field (S.transport a)) (j (D (a : E))) :=
  reads_of_series S.field (g := S.germ a) rfl _ _ (S.fit a)

/-- The original equations and no auxiliary nonlinear rows. -/
abbrev system {ι : Type*} (f : ι → Poly b k) := equations (coeffMap k K) f S.param S.lineValue

theorem degree_system {ι : Type*} {n : ℕ} (f : ι → Poly b k) (hf : ∀ l, (f l).totalDegree ≤ n) (r) :
    (S.system f r).totalDegree ≤ max n 1 := degree_equations _ _ _ _ hf r

private theorem rel_seeds : relations k (seeds k s) = relations k s := by
  have hm := comp_aeval (seeds k s) (SeedField k s).val
  have h : (SeedField k s).val.toRingHom.comp (aeval (seeds k s)).toRingHom = (aeval s).toRingHom :=
    congrArg AlgHom.toRingHom hm
  rw [relations, relations, ← h, RingHom.ker_comp_of_injective _ (SeedField k s).val.injective]

/-- Isolation in every receiving field for every sheet, in the exact format of
`SeedSeparator`. This is where the generic-component hypothesis enters. -/
theorem isolated {ι Ω : Type*} [Field Ω] [Algebra (RatFunc K) Ω] (f : ι → Poly b k)
    (hP : (Ideal.span (Set.range f)).IsMinimalPrime (relations k s)) (e : S.field →ₐ[RatFunc K] Ω) :
    IsIsolatedRoot (fun r ↦ map (algebraMap (RatFunc K) Ω) (S.system f r)) (fun i ↦ e (S.seed i)) := by
  rw [← rel_seeds] at hP
  apply isolated_image (seeds k s) S.param S.basis _ _ (e.toRingHom.comp S.transport) _ S.lineValue _ f hP
  · ext a; simp [S.transport_const]
  · intro i; simp [S.seed_line]

end LineSlice
end
end Audit104.SliceLine
