import Submission.GenericLens104
import Submission.PinBranch104

/-!
# A common split unit circle over any finitely generated field extension

Combine the standalone algebraic classifier `GenericLens104` with the reduced-fiber and
rational-descent theorems of `PinFiber104` / `PinField104` / `PinBranch104` (prover 26).
`unitCircle_finitelyGenerated_flagged` is the fully unconditional flagged statement, with
`Algebra.EssFiniteType K L` meaning *field*-finite generation (not algebra finite type).
-/

namespace Erdos104.GenericLens

open Filter Function Polynomial

variable {K L ι : Type*} [Field K] [Field L] [Algebra K L]
variable [IsAlgClosed K] [CharZero K] [Algebra.EssFiniteType K L]

/-- The simple-fiber field package supplies both abstract inputs. If `w` might be algebraic
we first exclude the constant case by parity, before using two-sided rational descent. -/
theorem goodPivot_finitelyGenerated [Infinite ι] {z w : L} (hz : Transcendental K z)
    (u v : ι → K) (hu : Injective u) (hv : Injective v) (hs : ∀ i, IsSquare (disc z w (u i) (v i))) :
    HasGoodPivot (K := K) z w := by
  let Good := fun x : K ↦ ∀ p : K[X], p.eval x = 0 → p.derivative.eval x ≠ 0 → ¬ IsSquare (aeval z p)
  have hg : ∀ᶠ x in cofinite, Good x := PinField.eventually_no_simple_square z hz
  have hw := transcendental_other_coordinate (Good := Good) (fun _ h ↦ h) hg u v hu hv hs
  obtain ⟨hwz, hzw⟩ := PinField.mutual_mem_adjoin z w hz hw u v hu hv hs
  exact goodPivot_of_mutual_mem hz hwz hzw hg

/-- Uniform statement for an infinite index of actual flags; either coordinate may be the
transcendental one. No separate height, unramifiedness, or parity hypotheses. -/
theorem unitCircle_finitelyGenerated [Infinite ι] {z w : L}
    (htr : Transcendental K z ∨ Transcendental K w) (u v : ι → K) (hu : Injective u) (hv : Injective v)
    (hs : ∀ i, IsSquare (disc z w (u i) (v i))) :
    ∃ a b : K, (z - algebraMap K L a)*(w - algebraMap K L b) = 1 ∧
      ∀ᶠ i in cofinite, (u i-a)*(v i-b) = 1 := by
  apply unitCircle_of_either _ u v hu hv hs
  rcases htr with hz | hw
  · exact Or.inl (goodPivot_finitelyGenerated hz u v hu hv hs)
  · exact Or.inr (goodPivot_finitelyGenerated hw v u hv hu
      (fun i ↦ (disc_swap z w (u i) (v i)).symm ▸ hs i))

/-- Main theorem: there is **one** constant split unit circle for the generic point and all
but finitely many flagged pins. Injectivity of each coordinate is only needed on the flags. -/
theorem unitCircle_finitelyGenerated_flagged {z w : L} (htr : Transcendental K z ∨ Transcendental K w)
    {S : Set ι} (hS : S.Infinite) (u v : ι → K) (hu : S.InjOn u) (hv : S.InjOn v)
    (hs : ∀ i ∈ S, IsSquare (disc z w (u i) (v i))) :
    ∃ a b : K, (z - algebraMap K L a)*(w - algebraMap K L b) = 1 ∧
      {i | i ∈ S ∧ (u i-a)*(v i-b) ≠ 1}.Finite := by
  let inst : Infinite S := hS.to_subtype
  obtain ⟨a, b, hzw, hp⟩ := unitCircle_finitelyGenerated htr (S.domRestrict u) (S.domRestrict v)
    hu.injective hv.injective (fun i ↦ hs i i.property)
  exact ⟨a, b, hzw, finite_flag_exceptions hp⟩

/-- Uniqueness is among *all* constant centers giving a split unit circle through `(z,w)`;
it does not rely on flag incidence for the competing center. -/
theorem unitCircle_finitelyGenerated_unique {z w : L} (htr : Transcendental K z ∨ Transcendental K w)
    {S : Set ι} (hS : S.Infinite) (u v : ι → K) (hu : S.InjOn u) (hv : S.InjOn v)
    (hs : ∀ i ∈ S, IsSquare (disc z w (u i) (v i))) :
    ∃ a b : K, (z - algebraMap K L a)*(w - algebraMap K L b) = 1 ∧
      {i | i ∈ S ∧ (u i-a)*(v i-b) ≠ 1}.Finite ∧
      ∀ c d : K, (z - algebraMap K L c)*(w - algebraMap K L d) = 1 → c = a ∧ d = b := by
  obtain ⟨a, b, hzw, hp⟩ := unitCircle_finitelyGenerated_flagged htr hS u v hu hv hs
  refine ⟨a, b, hzw, hp, ?_⟩
  intro c d hc
  rcases htr with hz | hw
  · exact center_eq_of_transcendental hz hc hzw
  · exact (center_eq_of_transcendental hw ((mul_comm ..).trans hc) ((mul_comm ..).trans hzw)).symm

end Erdos104.GenericLens
