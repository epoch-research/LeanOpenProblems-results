import Mathlib

/-!
# Root-labelled templates and their ordinary, unlabelled clean-power graphs

Roots need not be on the same side. Only their *names* are shared; an
occurrence of an interior vertex is indexed by its copy number as well.
-/

namespace Erdos571Clean

open SimpleGraph

abbrev Vertex (r a : ℕ) := Fin r ⊕ Fin a
abbrev PowerVertex (r a t : ℕ) := Fin r ⊕ Fin t × Fin a

/-- Input data: an enumeration of the two kinds of vertices and of the
edges (oriented false-to-true), with no parallel or root-root edges. -/
structure Template (r a b : ℕ) where
  side : Vertex r a → Bool
  left : Fin b → Vertex r a
  right : Fin b → Vertex r a
  side_left : ∀ e, side (left e) = false
  side_right : ∀ e, side (right e) = true
  simple : Function.Injective fun e => (left e, right e)
  interior : ∀ e, (∃ v, left e = .inr v) ∨ (∃ v, right e = .inr v)

/-- Forget the orientation, but no additional edges are imposed or forbidden. -/
def pairGraph {V E : Type*} (l r : E → V) (hne : ∀ e, l e ≠ r e) : SimpleGraph V where
  Adj x y := ∃ e, (x = l e ∧ y = r e) ∨ (y = l e ∧ x = r e)
  symm := ⟨fun _ _ ⟨e,h⟩ => ⟨e,h.symm⟩⟩
  loopless := ⟨fun _ ⟨e,h⟩ => h.elim (fun h' => hne e (h'.1.symm.trans h'.2))
    (fun h' => hne e (h'.1.symm.trans h'.2))⟩

namespace Template
variable {r a b s t : ℕ}

@[simp] def slice (i : Fin t) : Vertex r a → PowerVertex r a t :=
  Sum.elim Sum.inl fun v => .inr (i,v)

@[simp] def forget : PowerVertex r a t → Vertex r a := Sum.map id Prod.snd

@[simp] theorem forget_slice (i : Fin t) (v : Vertex r a) : forget (slice i v) = v := by
  cases v <;> rfl

theorem slice_injective (i : Fin t) : Function.Injective (slice (r := r) (a := a) i) :=
  fun _ _ h => by simpa only [forget_slice] using congrArg forget h

variable (T : Template r a b)

private theorem ends_ne (e) : T.left e ≠ T.right e := by
  intro h; have := congrArg T.side h; simp only [T.side_left, T.side_right] at this; contradiction

def graph := pairGraph T.left T.right T.ends_ne

def leftAt (p : Fin t × Fin b) : PowerVertex r a t := slice p.1 (T.left p.2)
def rightAt (p : Fin t × Fin b) : PowerVertex r a t := slice p.1 (T.right p.2)

/-- The clean `t`th power as a `SimpleGraph`, with *no labels* in its notion
of containment. -/
def power (t : ℕ) : SimpleGraph (PowerVertex r a t) := pairGraph T.leftAt T.rightAt
  (fun p h => T.ends_ne p.2 (slice_injective _ h))

theorem power_adj_ends (p : Fin t × Fin b) : (T.power t).Adj (T.leftAt p) (T.rightAt p) :=
  ⟨p,Or.inl ⟨rfl,rfl⟩⟩

/-- This is precisely where independence of the roots is needed. -/
theorem power_ends_injective : Function.Injective
    (fun p : Fin t × Fin b => (T.leftAt p,T.rightAt p)) := by
  rintro ⟨i,e⟩ ⟨j,f⟩ h
  have h₁ : slice i (T.left e) = slice j (T.left f) := congrArg Prod.fst h
  have h₂ : slice i (T.right e) = slice j (T.right f) := congrArg Prod.snd h
  have hef : e = f := T.simple (Prod.ext (by simpa only [forget_slice] using congrArg forget h₁)
    (by simpa only [forget_slice] using congrArg forget h₂))
  subst f
  rcases T.interior e with ⟨v,hv⟩ | ⟨v,hv⟩
  · rw [hv] at h₁; simpa [slice] using congrArg (fun p : Fin t × Fin a => (p.1,e))
      (Sum.inr.inj h₁)
  · rw [hv] at h₂; simpa [slice] using congrArg (fun p : Fin t × Fin a => (p.1,e))
      (Sum.inr.inj h₂)

def sliceCopy (i : Fin t) : T.graph.Copy (T.power t) where
  toHom := ⟨slice i, by
    rintro _ _ ⟨e,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact T.power_adj_ends (i,e)
    · exact (T.power_adj_ends (i,e)).symm⟩
  injective' := slice_injective i

/-- An ordered selection fixes all roots. -/
def select (f : Fin s ↪ Fin t) : PowerVertex r a s → PowerVertex r a t :=
  Sum.map id (Prod.map f id)

@[simp] theorem select_slice (f : Fin s ↪ Fin t) (i : Fin s) (v : Vertex r a) :
    select f (slice i v) = slice (f i) v := by cases v <;> rfl

@[simp] theorem forget_select (f : Fin s ↪ Fin t) (v : PowerVertex r a s) :
    forget (select f v) = forget v := by cases v <;> rfl

def selectCopy (f : Fin s ↪ Fin t) : (T.power s).Copy (T.power t) where
  toHom := ⟨select f, by
    rintro _ _ ⟨⟨i,e⟩,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · simpa only [leftAt, rightAt, select_slice] using T.power_adj_ends (f i,e)
    · simpa only [leftAt, rightAt, select_slice] using (T.power_adj_ends (f i,e)).symm⟩
  injective' := Function.Injective.sumMap Function.injective_id (f.injective.prodMap Function.injective_id)

theorem power_preconnected (hc : T.graph.Preconnected) (hr : 0 < r) (ht : 0 < t) :
    (T.power t).Preconnected := by
  let root : Fin r := ⟨0,hr⟩
  have reach (v : PowerVertex r a t) : (T.power t).Reachable (.inl root) v := by
    cases v with
    | inl w => exact (hc (.inl root) (.inl w)).map (T.sliceCopy (⟨0,ht⟩ : Fin t)).toHom
    | inr p => exact (hc (.inl root) (.inr p.2)).map (T.sliceCopy p.1).toHom
  exact fun u v => (reach u).symm.trans (reach v)

theorem power_no_isolates (hc : T.graph.Preconnected) (hr : 0 < r) (ha : 0 < a) (ht : 0 < t) :
    ∀ v, ∃ w, (T.power t).Adj v w := by
  let _ : Nontrivial (PowerVertex r a t) := ⟨.inl ⟨0,hr⟩,.inr (⟨0,ht⟩,⟨0,ha⟩),Sum.inl_ne_inr⟩
  exact (T.power_preconnected hc hr ht).exists_adj_of_nontrivial

theorem side_adj {u v} (h : (T.power t).Adj u v) : T.side (forget u) ≠ T.side (forget v) := by
  rcases h with ⟨p,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ <;>
    simp only [leftAt,rightAt,forget_slice,T.side_left,T.side_right] <;> decide

theorem power_bipartite (t : ℕ) : (T.power t).IsBipartite := by
  let col : (T.power t).Coloring Bool := SimpleGraph.Coloring.mk (fun v => T.side (forget v))
    (fun h => T.side_adj h)
  simpa using col.colorable

/-- Two proper Boolean colourings of a connected graph agree up to one
common flip. No colouring or root labels are required of a host copy. -/
theorem colors_rigid {V : Type*} {G : SimpleGraph V} (hc : G.Preconnected) (v₀ : V)
    (c d : V → Bool) (hp : ∀ {v w}, G.Adj v w → c v ≠ c w)
    (hq : ∀ {v w}, G.Adj v w → d v ≠ d w) :
    ∃ rev : Bool, ∀ v, d v = (if rev then !(c v) else c v) := by
  let rev := decide (d v₀ ≠ c v₀)
  refine ⟨rev,fun v => ?_⟩
  have reach := (G.reachable_iff_reflTransGen _ _).mp (hc v₀ v)
  induction reach with
  | refl =>
    have base : ∀ x y : Bool, y = (if decide (y ≠ x) then !x else x) := by decide
    exact base _ _
  | @tail u w _ adj ih =>
    have step : ∀ (f x y z w : Bool), x ≠ y → z ≠ w →
        z = (if f then !x else x) → w = (if f then !y else y) := by decide
    exact step rev _ _ _ _ (hp adj) (hq adj) ih

end Template
end Erdos571Clean
