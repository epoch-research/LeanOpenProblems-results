import Submission.Proof.RectangleIncidenceFactor
import Submission.Proof.RectangleIncidenceForms

/-! # Deficient generic rectangles force a pure separated differential

The implication is base-preserving. The only closure needed for specialization
is the ambient algebraic closure; the coefficient field need not be closed. -/
namespace Audit104.RectangleIncidence
noncomputable section
open Set IntermediateField KaehlerDifferential
variable {k L : Type*} [Field k] [Field L] [Algebra k L] [CharZero L]

theorem Corner.transcendental {x y z : L} (h : Corner k x y z) (hi : AlgebraicIndependent k ![x,y]) :
    Transcendental k z := by
  obtain ⟨d,hd⟩ := unit_direction hi 0
  have hx : d x = 1 := hd 0
  have hy : d y = 0 := hd 1
  intro hz
  have vz : d z = 0 := stationary d (s := {y}) (by simpa using hy) (mem_acl.mpr (hz.tower_top (L := k⟮y⟯)))
  exact one_ne_zero (hx.symm.trans (stationary d (s := {y,z}) (by simpa using And.intro hy vz) h.left))

/-- Main algebraic contrapositive. There is no same-sheet assumption; the
corner singled out on the right is not chosen after seeing a degeneracy. -/
theorem separated_of_deficient [IsAlgClosed L] {x y : Fin 2 → L} {z : Fin 2 → Fin 2 → L}
    (hi : AlgebraicIndependent k (inputs x y)) (hs : ∀ i j, Corner k (x i) (y j) (z i j))
    (hd : ¬AlgebraicIndependent k (outputs z)) : Separated k (x 0) (y 0) (z 0 0) := by
  have : CharZero k := (algebraMap k L).charZero
  obtain ⟨a,b,h,eq⟩ := deficient_slopes hi hs hd
  let r i j := a i j / b i j
  have hm (i j) : r i j ∈ acl k {x i,y j} := (acl k _).div_mem (h i j).1 (h i j).2.1
  have hn (i j) : r i j ≠ 0 := div_ne_zero (h i j).2.2.1 (h i j).2.2.2.1
  obtain ⟨u,v,hu,hv,nu,nv,hr⟩ := rectangle_factor hi hm (hn 0 0) (hn 1 1) eq
  exact separated_of_ratio ((hs 0 0).transcendental (independent_corner hi ..)) (h 0 0).2.2.2.1
    nu nv hu hv hr (h 0 0).2.2.2.2

/-- Move the separated relation down to any intermediate field containing
all three scalars and their pure closures. Extension of derivations prevents
a spurious differential relation from vanishing only in the larger ambient. -/
theorem separated_restrict (F : IntermediateField k L) {x y z : F}
    (hx : acl k {(x : L)} ≤ F) (hy : acl k {(y : L)} ≤ F) (hz : acl k {(z : L)} ≤ F)
    (hs : Separated k (x : L) (y : L) (z : L)) : Separated k x y z := by
  obtain ⟨a,b,c,ha,hb,hc,na,nb,nc,h⟩ := hs
  let A : F := ⟨a,hx ha⟩
  let B : F := ⟨b,hy hb⟩
  let C : F := ⟨c,hz hc⟩
  have mem (p w : F) (hm : (w : L) ∈ acl k {(p : L)}) : w ∈ acl k {p} :=
    (map_mem_acl_iff F.val {p} w).mp (by simpa using hm)
  refine ⟨A,B,C,mem x A ha,mem y B hb,mem z C hc,fun e ↦ na (congrArg Subtype.val e),
    fun e ↦ nb (congrArg Subtype.val e),fun e ↦ nc (congrArg Subtype.val e),sub_eq_zero.mp ?_⟩
  apply (Module.forall_dual_apply_eq_zero_iff F _).mp; intro f
  let d := f.compDer (D k F)
  obtain ⟨e,he⟩ := JetDeform.extend_field (L := L) d
  have hh := congrArg e.liftKaehlerDifferential h
  simp only [map_add,map_smul,Derivation.liftKaehlerDifferential_comp_D,smul_eq_mul] at hh
  rw [map_sub,sub_eq_zero,map_add,map_smul,map_smul,map_smul]
  change A*d x+B*d y=C*d z; apply F.val.injective
  change a * (d x : L) + b * (d y : L) = c * (d z : L)
  change ∀ p : F, e (p : L) = (d p : L) at he
  rw [← he x, ← he y, ← he z]; exact hh

/-- `z` as an element of the relative algebraic closure of its input pair. -/
abbrev inPair {x y z : L} (h : Corner k x y z) : acl k {x,y} := ⟨z,h.out⟩

/-- The no-web test in the usual two-clock algebraic closure is enough. No
condition in an ambient four-clock field is imposed on the geometry. -/
def LocalSeparated (k : Type*) [Field k] [Algebra k L] (x y z : L) : Prop :=
  ∃ h : Corner k x y z, Separated k (⟨x,subset_acl _ (by simp)⟩ : acl k {x,y})
    (⟨y,subset_acl _ (by simp)⟩ : acl k {x,y}) (inPair h)

/-- §3: a geometric obstruction at just the indicated genuine corner implies
transcendence degree four in the ordered output list. -/
theorem rank_four [IsAlgClosed L] {x y : Fin 2 → L} {z : Fin 2 → Fin 2 → L}
    (hi : AlgebraicIndependent k (inputs x y)) (hs : ∀ i j, Corner k (x i) (y j) (z i j))
    (hn : ¬ LocalSeparated k (x 0) (y 0) (z 0 0)) : AlgebraicIndependent k (outputs z) := by
  by_contra hd
  apply hn; refine ⟨hs 0 0, separated_restrict _ ?_ ?_ ?_ (separated_of_deficient hi hs hd)⟩
  · exact acl_le (singleton_subset_iff.mpr (subset_acl _ (by simp)))
  · exact acl_le (singleton_subset_iff.mpr (subset_acl _ (by simp)))
  · exact acl_le (singleton_subset_iff.mpr (hs 0 0).out)

end
end Audit104.RectangleIncidence
