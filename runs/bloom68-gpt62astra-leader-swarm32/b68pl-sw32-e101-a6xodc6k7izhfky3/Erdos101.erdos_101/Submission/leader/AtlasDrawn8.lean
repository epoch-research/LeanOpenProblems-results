import Submission.AtlasGeometry8
import Submission.PlanePatch12

/-! # From genuine finite primary drawings to the web inputs

A one-sample consumer of both the active atlas and the finite cap drawings. There is
no fifth-point, codegree, or arithmetic incidence hypothesis to check again in this chart.
-/
namespace Erdos101.ActiveChart8.Atlas
open PrimaryType8 Stencil8 PrimaryGeo12 Set Submodule
open scoped Classical
noncomputable section

variable {Ω ι Γ : Type*} [MeasurableSpace Ω] {A : FieldFamily Ω ι} {C : Coordinates A Γ}
private local instance primaryOrder (A : FieldFamily Ω ι) (x : Ω) : LinearOrder (F (A := A) x) :=
  (A.S x).order
private local instance primaryStrict (A : FieldFamily Ω ι) (x : Ω) : IsStrictOrderedRing (F (A := A) x) :=
  (A.S x).strictOrdered
variable [Countable ι] [Countable Γ] [AddCommGroup Γ] [∀ x, NumberField (E C x)]
  {M : OrderModel30.Model} [MeasurableSpace Γ] [MeasurableSingletonClass Γ] {d : ℕ} (H : Atlas C M d)

/-- With a genuine `FinitelyDrawn` primary pattern, these are the data for `Web` on
exactly the supplied true IDs: slot readout, nonzero, apart, separation, codegree,
all ordered pair-span incidences, and `CapOn` for *every* finite catalog. In particular
one can use IDs from a retained web, not a new family of unrelated point names. -/
theorem drawn_rows (w : dimFiber C M d) (D : FinitelyDrawn (primaryXY C w.val.val))
    {L : Type*} (name : TrueSlot C w.val.val → L) (covers : Function.Surjective name)
    (same : ∀ a b, name a = name b ↔ primaryXY C w.val.val a = primaryXY C w.val.val b) :
    ∃ Q : L ↪ (Fin d → M.1), (∀ u, Q (name u) = H.q u.raw w) ∧ (∀ a, Q a ≠ 0) ∧
      (∀ a b (s : M.1), Q a = s • Q b → a = b) ∧
      (∀ z, Function.Injective (fun i => name (z,i))) ∧
      (∀ i j : Fin 4, i ≠ j → Function.Injective (fun z => (name (z,i),name (z,j)))) ∧
      (∀ z i j, i ≠ j → ∀ k, Q (name (z,k)) ∈ span M.1 {Q (name (z,i)),Q (name (z,j))}) ∧
      ∀ T : Finset L, ∀ a ∈ T, ∀ b ∈ T, (T.filter fun l => Q l ∈ span M.1 {Q a,Q b}).card ≤ 4 := by
  obtain ⟨Q,read,hn,apart,cap⟩ := H.rows w name covers same
  let p := primaryXY C w.val.val
  have sep (z : {z // w.val.val ∈ C.marked z}) : Function.Injective (fun i => (p (z,i)).1) :=
    StrictMono.injective (fun _ _ hij => D.ordered z z hij)
  refine ⟨Q,read,hn,apart,fun z i j h => sep z (congrArg Prod.fst ((same _ _).mp h)),?_,?_,cap D.nonfive⟩
  · intro i j hij e f h
    exact D.pair hij ((same _ _).mp (congrArg Prod.fst h)) ((same _ _).mp (congrArg Prod.snd h))
  · intro z i j hij k
    rw [read,read,read]
    apply H.quartet_line w z.2 (sep z) _ hij k
    intro l m b
    have on (n : Fin 4) : ∃ r : F (A := A) w.val.val, p (z,n) = r • (p (z,1) - p (z,0)) + p (z,0) := by
      obtain ⟨r,hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp ((D.trace z z n).mpr rfl)
      exact ⟨r,by simpa only [AffineMap.lineMap_apply_module'] using hr.symm⟩
    obtain ⟨r,hr⟩ := on l; obtain ⟨s,hs⟩ := on m; obtain ⟨t,ht⟩ := on b
    change ((p (z,l)).2 - (p (z,b)).2) * ((p (z,m)).1 - (p (z,b)).1) =
      ((p (z,l)).1 - (p (z,b)).1) * ((p (z,m)).2 - (p (z,b)).2)
    rw [hr,hs,ht]
    simp only [Prod.snd_add,Prod.smul_snd,Prod.snd_sub,Prod.fst_add,Prod.smul_fst,Prod.fst_sub,smul_eq_mul]
    ring

end
end Erdos101.ActiveChart8.Atlas
