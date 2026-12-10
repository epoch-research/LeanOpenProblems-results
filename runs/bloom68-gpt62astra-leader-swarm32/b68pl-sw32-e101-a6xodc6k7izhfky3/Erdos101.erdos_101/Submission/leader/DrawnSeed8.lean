import Submission.ActiveSeed8
import Submission.PlanePatch12
/-! Short adapter for the primary telescope in the actual selected finite-drawing model.
No additional collinearity or distinct-abscissa tests are needed from any caller. -/
namespace Erdos101.ActiveChart8
open Stencil8 PrimaryType8 PrimaryGeo12 Set
open scoped Classical
noncomputable section
variable {Ω ι Γ L Z : Type*} [MeasurableSpace Ω] [Countable ι] [Countable Γ] [AddCommGroup Γ]
  {A : FieldFamily Ω ι} (C : Coordinates A Γ)
private local instance ordA (x : Ω) : LinearOrder (F (A:=A) x) := (A.S x).order
private local instance strictA (x : Ω) : IsStrictOrderedRing (F (A:=A) x) := (A.S x).strictOrdered

/-- Pairs in the `PlanePatch12.FinitelyDrawn` convention (definitionally `primaryXY`). -/
abbrev rawXY (w : Ω) (a : {z // w ∈ C.marked z} × Fin 4) : F (A:=A) w × F (A:=A) w :=
  (C.point (a.1.val,a.2) w 0,C.point (a.1.val,a.2) w 1)

/-- Exactly the pre-component telescope and its row-identification on marked sites;
read separation, determinant and ternary incidence from the true finite drawings.
This does not require a pointwise number-field assumption. -/
theorem seed_of_drawn {I : L → Z → Prop} (T : Seed.Telescope I) (pair : Seed.PairLinear I) (w : Ω)
    (D : FinitelyDrawn (rawXY C w))
    (pos : Z → Γ) (name : Z → Fin 4 → L) (occ : ∀l e, I l e ↔ ∃i,name e i=l)
    (kept : L → Prop) (sat : ∀l e,I l e → (kept l ↔ w ∈ C.marked (pos e)))
    (cover : ∀z,w ∈ C.marked z → ∃e,pos e=z)
    (same : ∀e i f j (he : w ∈ C.marked (pos e)) (hf : w ∈ C.marked (pos f)), name e i=name f j →
      rawXY C w (⟨pos e,he⟩,i) = rawXY C w (⟨pos f,hf⟩,j)) : HasSeed C w := by
  apply seed_from_telescope C T pair w pos name occ kept sat cover
  · intro e i f j he hf h; funext k; have hb := same e i f j he hf h
    fin_cases k; exacts [congrArg Prod.fst hb,congrArg Prod.snd hb]
  · intro e he; exact StrictMono.injective (fun i j hij => D.ordered ⟨pos e,he⟩ ⟨pos e,he⟩ hij)
  · intro e he i j k
    let z : {z // w ∈ C.marked z} := ⟨pos e,he⟩
    let p := rawXY C w
    have on (t : Fin 4) : ∃ r : F (A:=A) w,p (z,t)=r • (p (z,1)-p (z,0))+p (z,0) := by
      obtain ⟨r,hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp ((D.trace z z t).mpr rfl)
      exact ⟨r,by simpa only [AffineMap.lineMap_apply_module'] using hr.symm⟩
    obtain ⟨r,hr⟩ := on i; obtain ⟨s,hs⟩ := on j; obtain ⟨t,ht⟩ := on k
    change ((p (z,i)).2 - (p (z,k)).2) * ((p (z,j)).1 - (p (z,k)).1) =
      ((p (z,i)).1 - (p (z,k)).1) * ((p (z,j)).2 - (p (z,k)).2)
    rw [hr,hs,ht]
    simp only [Prod.snd_add,Prod.smul_snd,Prod.snd_sub,Prod.fst_add,Prod.smul_fst,Prod.fst_sub,smul_eq_mul]
    ring
end
end Erdos101.ActiveChart8
