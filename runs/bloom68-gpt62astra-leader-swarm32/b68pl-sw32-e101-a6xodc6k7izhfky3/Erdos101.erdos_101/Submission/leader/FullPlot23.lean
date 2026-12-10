import Submission.RetainedPlot14
import Submission.AtlasGood15
import Submission.SaturatedWeb23

/-! A full retained plot is selected by a physically row-saturated set of its sites.
This constructs the stationary chart's web realization on exactly that support. All
clocks come from the original plot, with their original integer times and radii. -/
namespace Erdos101
open Function Retained14
noncomputable section
universe u v
variable {P K : Type*} {L : Type u} {E : Type v} {old H : Grid → Prop} {pt : Slot old → P}

namespace Retained14
/-- Change a selected occurrence to its occurrence at the same rank in the old plot. -/
abbrev liftSlot (inc : ∀ z,H z → old z) (s : Slot H) : Slot old := (⟨s.1.val,inc _ s.1.prop⟩,s.2)

namespace Plot
variable (Y : Plot old pt L E)

lemma ev_injective : Injective Y.ev := by
  intro a b h
  have he := (Y.loc a).symm.trans ((congrArg Y.W.pos h).trans (Y.loc b))
  exact Subtype.ext (Prod.ext (Int.cast_inj.mp (congrArg Complex.re he))
     (Int.cast_inj.mp (congrArg Complex.im he)))

lemma all_rows (sep : ∀z, Injective (fun i => Y.name (z,i))) (l : L) (z : Subtype old) :
    l ∈ Y.W.rows (Y.ev z) ↔ ∃i,Y.name (z,i) = l := by
  let f (i:Fin 4) : Y.W.rows (Y.ev z) := ⟨_, Y.mem z i⟩
  have hf : Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun i j h => sep z (congrArg Subtype.val h), by simp [Y.W.card_rows]⟩
  constructor
  · intro hl
    obtain ⟨i,hi⟩ := hf.2 ⟨l,hl⟩
    exact ⟨i,congrArg Subtype.val hi⟩
  · rintro ⟨i,rfl⟩
    exact Y.mem z i
end Plot
end Retained14

variable {d : ℕ} [Field K] (q : Grid × Fin 4 → Fin d → K)
namespace AtlasGood15.Realization

/-- `onto` is asserted only of the **full original** plot. Row saturation is tested
on pairs of original physical occurrences; same-row ray agreement is needed only on
selected sites. In particular one need not choose original row labels equivariantly. -/
def of_full_plot (Y : Plot old pt L E) (onto : Surjective Y.ev)
    (pair : Seed.PairLinear (fun l e => l ∈ Y.W.rows e))
    (listed : ∀ l z, l ∈ Y.W.rows (Y.ev z) ↔ ∃i,Y.name (z,i)=l)
    (inc : ∀ z,H z → old z)
    (sat : ∀ a b : Slot old,H a.1.val → pt a = pt b → H b.1.val)
    (agree : ∀ a b : Slot H,pt (liftSlot inc a) = pt (liftSlot inc b) →
      ∃c : K, c≠0 ∧ q (a.1.val,a.2) = c • q (b.1.val,b.2)) : Realization.{u,v} H q := by
  let t : Subtype old ≃ E := Equiv.ofBijective Y.ev ⟨Y.ev_injective,onto⟩
  have inv (e : E) : Y.ev (t.symm e) = e := t.apply_symm_apply e
  let site : E ↪ Grid := t.symm.toEmbedding.trans (.subtype old)
  let name (p : E × Fin 4) := Y.name (t.symm p.1,p.2)
  have full (l : L) (e : E) : l∈Y.W.rows e ↔ ∃i,name (e,i)=l := by
    simpa only [inv] using listed l (t.symm e)
  let Q : Set E := {e | H (site e)}
  have closed : SaturatedWeb23.Closed Y.W Q := by
    intro e f l he hle hlf
    obtain ⟨i,hi⟩ := (full l e).mp hle
    obtain ⟨j,hj⟩ := (full l f).mp hlf
    exact sat (t.symm e,i) (t.symm f,j) he ((Y.same _ _).mp (hi.trans hj.symm))
  let site' : Q ↪ Grid := (Embedding.subtype Q).trans site
  refine
    { Label := SaturatedWeb23.Support Y.W Q
      Event := Q
      web := SaturatedWeb23.web Y.W Q closed
      site := site'
      row := SaturatedWeb23.enum Y.W Q closed name full
      params := SaturatedWeb23.params Y.W Q closed Y.param
      tails := SaturatedWeb23.tails Y.W Q closed Y.tails
      linear := SaturatedWeb23.simple Y.W Q closed pair
      pos := ?_
      hot := ?_
      projective := ?_ }
  · intro e
    change Y.W.pos e.val = lattice (t.symm e.val).val
    simpa only [inv] using Y.loc (t.symm e.val)
  · ext z
    constructor
    · rintro ⟨e,rfl⟩; exact e.prop
    · intro hz
      let x : Subtype old := ⟨z,inc _ hz⟩
      have hx : site (t x) = z := congrArg Subtype.val (t.symm_apply_apply x)
      exact ⟨⟨t x,(by change H (site (t x)); rwa [hx])⟩,hx⟩
  · intro e f i j hij
    let a : Slot H := (⟨site' e,e.prop⟩,i)
    let b : Slot H := (⟨site' f,f.prop⟩,j)
    exact agree a b ((Y.same _ _).mp (congrArg Subtype.val hij))

/-- The chart's named read map is often known exactly (not just projectively) on
selected slots. Equality via any physical code suffices. -/
def of_read (Y : Plot old pt L E) (onto : Surjective Y.ev) (pair : Seed.PairLinear (fun l e => l∈Y.W.rows e))
    (listed : ∀ l z, l∈Y.W.rows (Y.ev z) ↔ ∃ i,Y.name (z,i)=l)
    (inc : ∀z,H z → old z) (sat : ∀ a b : Slot old,H a.1.val → pt a=pt b → H b.1.val)
    {A : Type*} (id : Slot H → A) (vec : A → Fin d → K)
    (read : ∀a, vec (id a) = q (a.1.val,a.2))
    (same : ∀a b,pt (liftSlot inc a) = pt (liftSlot inc b) → id a=id b) : Realization.{u,v} H q :=
  of_full_plot q Y onto pair listed inc sat (fun a b h => ⟨1,one_ne_zero,by rw [one_smul,←read,←read,same a b h]⟩)

/-- In the intrinsic chart let the finite-drawing theorem read the labels of the
restricted plot. It need not reconstruct its own stable labels or the field-independent
web, and its coordinate comparison `cmp` is used on selected sites only. -/
def of_restricted_read (Y : Plot old pt L E) (onto : Surjective Y.ev)
    (pair : Seed.PairLinear (fun l e => l∈Y.W.rows e))
    (listed : ∀ l z,l∈Y.W.rows (Y.ev z) ↔ ∃i,Y.name (z,i)=l)
    (inc : ∀z,H z → old z) (sat : ∀ a b : Slot old,H a.1.val → pt a=pt b → H b.1.val)
    {P' : Type*} (pt' : Slot H → P')
    (cmp : ∀ a b,pt (liftSlot inc a) = pt (liftSlot inc b) ↔ pt' a=pt' b)
    (vec : (Y.restrict inc pt' cmp).Label → Fin d → K)
    (read : ∀a,vec ((Y.restrict inc pt' cmp).id a) = q (a.1.val,a.2)) : Realization.{u,v} H q :=
  of_read q Y onto pair listed inc sat _ vec read
    (fun a b h => ((Y.restrict inc pt' cmp).names a b).mpr ((cmp a b).mp h))

#print axioms of_restricted_read
#print axioms of_full_plot
#print axioms of_read
end AtlasGood15.Realization
end
end Erdos101
