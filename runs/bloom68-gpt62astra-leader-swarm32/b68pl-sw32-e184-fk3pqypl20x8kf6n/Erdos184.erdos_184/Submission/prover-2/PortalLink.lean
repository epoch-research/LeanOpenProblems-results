import Submission.PortalPair

/-! # The single-hub compressed graph and its terminal fibers

The oriented darts starting at the hub of the compressed graph correspond one for one
to the unpaired real incidences. An injection into these darts, as obtained by examining
the ends of demands in a simple cycle decomposition, is therefore quantitatively bounded
by the original incidence degrees.
-/

namespace Erdos184.PortalPair

open SimpleGraph Finset
variable {X C : Type*} {cross : Finset (X × C)}

abbrev Single (cross : Finset (X × C)) := Pairing (fun _ : C => ()) cross

def hub (X : Type*) : X ⊕ Unit := Sum.inr ()

namespace Single

variable (B : Single cross) (base : SimpleGraph X)

abbrev Star := {d : (B.compressed base).Dart // d.fst = hub X}

/-- Which real residual spoke does the given dart with its tail at the compressed hub use? -/
noncomputable def toSpoke : Star B base → B.spoke
  | ⟨⟨(.inl _,_),_⟩,hd⟩ => (by cases hd)
  | ⟨⟨(.inr p,.inl x),h⟩,_⟩ => ⟨(x,B.terminal h), B.terminal_mem h⟩
  | ⟨⟨(.inr _,.inr _),h⟩,_⟩ => h.elim

/-- Real endpoint in the core of a hub dart. -/
noncomputable abbrev tip (d : Star B base) : C := (toSpoke B base d).1.2

lemma attach_at_star (d : Star B base) : B.attach base d.1 = .inr (tip B base d) := by
  rcases d with ⟨⟨⟨x,y⟩,h⟩,hd⟩
  rcases x with x|u
  · exact (by cases hd)
  rcases y with y|v
  · rfl
  · exact h.elim

/-- Darts outgoing from the portal and real residual spokes in fact correspond bijectively. -/
noncomputable def starEquiv : Star B base ≃ B.spoke where
  toFun := toSpoke B base
  invFun e := ⟨⟨(.inr (),.inl e.1.1), B.mem_ports.mpr ⟨_,e.2,rfl⟩⟩, rfl⟩
  left_inv := by
    rintro ⟨⟨⟨x,y⟩,h⟩,hd⟩
    rcases x with x|u
    · exact (by cases hd)
    rcases y with y|v
    · cases u; rfl
    · exact h.elim
  right_inv := by
    rintro ⟨⟨x,c⟩,hc⟩
    apply Subtype.ext
    exact Prod.ext rfl (B.terminal_eq (B.mem_ports.mpr ⟨_,hc,rfl⟩) hc rfl)

/-- Nonhub vertices of the compressed graph have singleton fibers of actual attachments. -/
lemma attach_nonhub {d e : (B.compressed base).Dart} (hne : d.fst ≠ hub X)
    (hs : d.fst = e.fst) : B.attach base d = B.attach base e := by
  rcases d with ⟨⟨x,y⟩,hx⟩
  rcases e with ⟨⟨a,b⟩,ha⟩
  change x ≠ hub X at hne
  change x = a at hs
  subst a
  rcases x with x|u
  · rfl
  · exact (hne rfl).elim

/-- With just one port, there is at most one surviving spoke per exterior vertex. -/
lemma spoke_card_le [Fintype X] : B.spoke.card ≤ Fintype.card X := by
  classical
  apply (show B.spoke.card = Fintype.card ↥B.spoke from (Fintype.card_coe _).symm).trans_le
  apply Fintype.card_le_of_injective (fun e : B.spoke => e.1.1)
  rintro ⟨⟨x,c⟩,hc⟩ ⟨⟨y,d⟩,hd⟩ hh
  change x = y at hh
  subst y
  exact Subtype.ext (Prod.ext rfl (B.one x c d hc hd rfl))

variable {I : Type*} [Fintype I]

/-- Any incidence-injective request family directed out of the hub costs no more than the spokes. -/
lemma dart_ends_card (ends : I → Star B base) (hinj : Function.Injective ends) :
    Fintype.card I ≤ B.spoke.card := by
  classical
  simpa using Fintype.card_le_of_injective _ ((starEquiv B base).injective.comp hinj)

open scoped Classical in
/-- The number of demand ends arriving at a given actual core terminal is at most its original
cross degree. This bound applies to `I := Q × Bool` including the two equal tips of a nil route. -/
lemma dart_ends_load (ends : I → Star B base) (hinj : Function.Injective ends) (c : C) :
    (univ.filter (fun i => tip B base (ends i) = c)).card ≤ (cross.filter (fun e => e.2 = c)).card := by
  classical
  apply Finset.card_le_card_of_injOn (fun i => ((starEquiv B base) (ends i)).1)
  · intro i hi
    exact Finset.mem_filter.mpr ⟨B.spoke_subset ((starEquiv B base) (ends i)).2, (Finset.mem_filter.mp hi).2⟩
  · intro i _ j _ hh
    exact hinj ((starEquiv B base).injective (Subtype.ext hh))

end Single
end Erdos184.PortalPair

namespace Erdos184.PortalPair.Pairing
open SimpleGraph
variable {X C P V : Type*} {home : C → P} {cross : Finset (X × C)}
    (B : Pairing home cross) (base : SimpleGraph X)

/-- Exact set of undirected realized links after embedding the tagged real vertices in an
ambient vertex type. No injectivity of `f` is needed for the set identity. -/
lemma realized_link_set (f : X ⊕ C → V) :
    Set.range (fun d : (B.compressed base).Dart => s(f (B.attach base d), f (B.attach base d.symm))) =
      (Sym2.map (fun x : X => f (.inl x)) '' base.edgeSet) ∪
      ((fun e : X × C => s(f (.inl e.1), f (.inr e.2))) '' (↑B.spoke : Set (X × C))) := by
  ext e
  constructor
  · rintro ⟨d,rfl⟩
    have ha := B.attach_adj base d
    cases h1 : B.attach base d with
    | inl x =>
      cases h2 : B.attach base d.symm with
      | inl y =>
        rw [h1,h2] at ha
        exact Or.inl ⟨s(x,y),ha, by simp only [h1,h2,Sym2.map_mk]⟩
      | inr c =>
        rw [h1,h2] at ha
        exact Or.inr ⟨(x,c),ha, by simp only [h1,h2]⟩
    | inr c =>
      cases h2 : B.attach base d.symm with
      | inl y =>
        rw [h1,h2] at ha
        exact Or.inr ⟨(y,c), ha, by simpa only [h1,h2] using Sym2.eq_swap (a := f (.inl y)) (b := f (.inr c))⟩
      | inr c' => rw [h1,h2] at ha; exact ha.elim
  · rintro (⟨w,hw,rfl⟩ | ⟨⟨x,c⟩,hc,rfl⟩)
    · induction w using Sym2.ind with | _ x y =>
      obtain ⟨d,h₁,h₂⟩ := B.exists_attach base (a := .inl x) (b := .inl y) hw
      exact ⟨d, by simp only [h₁,h₂,Sym2.map_mk]⟩
    · obtain ⟨d,h₁,h₂⟩ := B.exists_attach base (a := .inl x) (b := .inr c) hc
      exact ⟨d, by simp only [h₁,h₂]⟩

end Erdos184.PortalPair.Pairing
