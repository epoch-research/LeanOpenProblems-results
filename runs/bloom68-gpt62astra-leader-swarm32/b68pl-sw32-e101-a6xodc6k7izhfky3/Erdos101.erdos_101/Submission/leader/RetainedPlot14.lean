import Submission.FreqPatch21

/-! A retained selected component inherits row names in the *original* frequency web. We
keep the original event location rather than identifying disjoint labels from other
components. No arbitrary choice of a default selected label is required. -/
namespace Erdos101.Retained14
open Filter Function Set Erdos101.Seed.Ordinal
noncomputable section
abbrev Grid := ℤ × ℤ
abbrev Slot (hot : Grid→Prop) := Subtype hot × Fin 4
abbrev lattice (z : Grid) : ℂ := ⟨z.1,z.2⟩

/-- Geometry of the stationary source before choosing any arithmetic coordinates.
`ev` places the selected events in the possibly larger original retained annular web.
Its row names need not be surjective onto that larger label type. -/
structure Plot {P : Type*} (hot : Grid → Prop) (pt : Slot hot → P) (L E : Type*) where
  W : Seed.Ordinal.Web L E
  param : W.Params
  tails : W.Tails param.ε
  size : ∀ᶠ R:ℝ in atTop, ((W.inside R).card:ℝ) ≤ 36*R^2
  ev : Subtype hot → E
  loc : ∀ z,W.pos (ev z)=lattice z.val
  name : Slot hot → L
  mem : ∀ (z:Subtype hot) (i:Fin 4),name (z,i) ∈ W.rows (ev z)
  same : ∀ a b,name a=name b ↔ pt a=pt b

namespace Plot
variable {P P' L E:Type*} {hot:Grid→Prop} {pt:Slot hot→P} (Z : Plot hot pt L E)

abbrev Label := Set.range Z.name
abbrev id (u:Slot hot) : Z.Label := ⟨Z.name u,⟨u,rfl⟩⟩
lemma onto : Surjective Z.id := by rintro ⟨l,u,rfl⟩; exact ⟨u,rfl⟩
lemma names (u v:Slot hot) : Z.id u = Z.id v ↔ pt u=pt v := Subtype.ext_iff.trans (Z.same u v)

def adopt (l:L) : Option Z.Label := by
  classical
  exact if h:l∈Set.range Z.name then some ⟨l,h⟩ else none
@[simp] lemma adopt_name (u:Slot hot) : Z.adopt (Z.name u)=some (Z.id u) := by simp [adopt,id]
lemma listed (z:Subtype hot) (i:Fin 4) : ∃ l∈Z.W.rows (Z.ev z), Z.adopt l=some (Z.id (z,i)) :=
  ⟨_,Z.mem z i,Z.adopt_name _⟩

/-- Change the physical point coding by any equivalent equality predicate, e.g. the
injective embedding of the active coordinate field into the larger unmasked field. -/
def change {pt':Slot hot→P'} (eqs:∀a b,pt a=pt b ↔ pt' a=pt' b) : Plot hot pt' L E :=
  { Z with same := fun a b => (Z.same a b).trans (eqs a b) }

/-- Only the physical array and the rank-site mask travel in stationarity. If the chosen
coordinate code gives a literally different (but pointwise equivalent) hot predicate,
transport without casts on row/evaluation arrays. -/
def restrict {hot':Grid→Prop} (hin:∀g,hot' g→hot g) (pt':Slot hot'→P')
    (H : ∀ a b:Slot hot', pt (⟨a.1.val,hin _ a.1.property⟩,a.2)=pt (⟨b.1.val,hin _ b.1.property⟩,b.2) ↔ pt' a=pt' b) :
    Plot hot' pt' L E where
  W := Z.W
  param := Z.param
  tails := Z.tails
  size := Z.size
  ev z := Z.ev ⟨z.val,hin _ z.prop⟩
  loc _z := Z.loc _
  name u := Z.name (⟨u.1.val,hin _ u.1.prop⟩,u.2)
  mem _z i := Z.mem _ i
  same a b := (Z.same _ _).trans (H a b)
end Plot
end
end Erdos101.Retained14
#print axioms Erdos101.Retained14.Plot.listed
