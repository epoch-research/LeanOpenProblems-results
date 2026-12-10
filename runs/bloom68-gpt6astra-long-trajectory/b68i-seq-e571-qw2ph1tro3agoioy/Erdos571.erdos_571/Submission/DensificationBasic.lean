import Submission.CoronaWitnessAllocation

/-!
# Literal dominating-pair and shared-root densification operations

`dominate F side` adds a vertex of each colour, their joining edge, and all
new-to-old opposite-colour edges. `shared F side` instead adds two SHARED
independent roots adjacent only to opposite-colour old nonroots. These are
not private-leaf augmentation. Powers of `shared` are literal subgraphs of
the corresponding dominating-pair augmentation of the old powers.
-/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Erdos571.Densification
open SimpleGraph Finset RootedGraph TreeCut AlgebraicLower.Union

variable {V R U P : Type*}

/-- One dominating vertex in each bipartition class, and their joining edge. -/
def dominate (F : SimpleGraph V) (side : V → Bool) : SimpleGraph (Bool ⊕ V) where
  Adj
    | .inl b, .inl c => b ≠ c
    | .inl b, .inr v => b ≠ side v
    | .inr v, .inl b => b ≠ side v
    | .inr v, .inr w => F.Adj v w
  symm.symm := by
    rintro (b | v) (c | w) h
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm
  loopless.irrefl := by rintro (b | v) h; exact h rfl; exact F.irrefl h

def dominateColor (side : V → Bool) : Bool ⊕ V → Bool := Sum.elim id side

theorem dominate_proper {F : SimpleGraph V} {side : V → Bool}
    (hside : ProperColor F side) : ProperColor (dominate F side) (dominateColor side) := by
  rintro (b | v) (c | w) h
  · exact h
  · exact h
  · exact Ne.symm (show c ≠ side v from h)
  · exact hside h

lemma proper_isBipartite {F : SimpleGraph V} {side : V → Bool}
    (hside : ProperColor F side) : F.IsBipartite := by
  let c : F.Coloring Bool := ⟨side,fun {_ _} h => hside h⟩
  simpa using c.colorable

/-- Two new independent roots, shared by all petals after taking a power.
No new root is joined to an old root. -/
def shared (F : SimpleGraph (R ⊕ U)) (side : R ⊕ U → Bool) :
    SimpleGraph ((R ⊕ Bool) ⊕ U) where
  Adj
    | .inl _, .inl _ => False
    | .inl (.inl r), .inr u => F.Adj (.inl r) (.inr u)
    | .inl (.inr b), .inr u => b ≠ side (.inr u)
    | .inr u, .inl (.inl r) => F.Adj (.inr u) (.inl r)
    | .inr u, .inl (.inr b) => b ≠ side (.inr u)
    | .inr u, .inr v => F.Adj (.inr u) (.inr v)
  symm.symm := by
    rintro ((r | b) | u) ((s | c) | v) h <;> first | exact h | exact h.symm
  loopless.irrefl := by rintro ((r | b) | u) h; exact h; exact h; exact F.irrefl h

@[simp] theorem shared_rootsIndependent (F : SimpleGraph (R ⊕ U)) (side : R ⊕ U → Bool) :
    RootsIndependent (shared F side) := fun _ _ => not_false

/-- The original vertices are retained without any identifications. -/
def oldVertex : R ⊕ U → (R ⊕ Bool) ⊕ U
  | .inl r => .inl (.inl r)
  | .inr u => .inr u

lemma oldVertex_injective : Function.Injective (oldVertex (R := R) (U := U)) := by
  rintro (r | u) (s | v) h <;> simp_all [oldVertex]

def oldCopy (F : SimpleGraph (R ⊕ U)) (side : R ⊕ U → Bool) (hr : RootsIndependent F) :
    Copy F (shared F side) where
  toHom := {
    toFun := oldVertex
    map_rel' := by
      rintro (r | u) (s | v) h
      · exact (hr r s h).elim
      all_goals exact h }
  injective' := oldVertex_injective

def sharedColor (side : R ⊕ U → Bool) : (R ⊕ Bool) ⊕ U → Bool
  | .inl (.inl r) => side (.inl r)
  | .inl (.inr b) => b
  | .inr u => side (.inr u)

theorem shared_proper {F : SimpleGraph (R ⊕ U)} {side : R ⊕ U → Bool}
    (hside : ProperColor F side) : ProperColor (shared F side) (sharedColor side) := by
  rintro ((r | b) | u) ((s | c) | v) h
  all_goals simp only [shared,sharedColor] at h ⊢
  all_goals first | exact h.elim | exact hside h | exact h | exact Ne.symm h

/-- Both new roots are nonisolated precisely when each nonroot colour is represented. -/
def BothNonrootColors (side : R ⊕ U → Bool) : Prop :=
  ∀ b : Bool, ∃ u : U, b ≠ side (.inr u)

theorem shared_no_isolated (F : SimpleGraph (R ⊕ U)) (side : R ⊕ U → Bool)
    (hr : RootsIndependent F) (hno : ∀ v, ∃ w, F.Adj v w)
    (hcolors : BothNonrootColors side) : ∀ v, ∃ w, (shared F side).Adj v w := by
  rintro ((r | b) | u)
  · obtain ⟨w,hw⟩ := hno (.inl r)
    exact ⟨oldVertex w,(oldCopy F side hr).toHom.map_rel hw⟩
  · obtain ⟨u,hu⟩ := hcolors b
    exact ⟨.inr u,hu⟩
  · obtain ⟨w,hw⟩ := hno (.inr u)
    exact ⟨oldVertex w,(oldCopy F side hr).toHom.map_rel hw⟩

theorem shared_connected (F : SimpleGraph (R ⊕ U)) (side : R ⊕ U → Bool)
    (hr : RootsIndependent F) (hF : F.Connected) (hcolors : BothNonrootColors side) :
    (shared F side).Connected := by
  let : Nonempty ((R ⊕ Bool) ⊕ U) := ⟨.inl (.inr false)⟩
  have hv (v : (R ⊕ Bool) ⊕ U) :
      ∃ w : R ⊕ U, (shared F side).Reachable v (oldVertex w) := by
    rcases v with (r | b) | u
    · exact ⟨.inl r,Reachable.rfl⟩
    · obtain ⟨u,hu⟩ := hcolors b
      exact ⟨.inr u,(show (shared F side).Adj (.inl (.inr b)) (.inr u) from hu).reachable⟩
    · exact ⟨.inr u,Reachable.rfl⟩
  refine ⟨?_⟩
  intro v w
  obtain ⟨x,hx⟩ := hv v
  obtain ⟨y,hy⟩ := hv w
  exact hx.trans (((hF x y).map (oldCopy F side hr).toHom).trans hy.symm)

/-- The lifted colour of a power uses the original colour of each nonroot. -/
def powerColor (side : R ⊕ U → Bool) : R ⊕ (P × U) → Bool := side ∘ foldVertex

theorem powerColor_proper {F : SimpleGraph (R ⊕ U)} {side : R ⊕ U → Bool}
    (hside : ProperColor F side) : ProperColor (power F P) (powerColor side) :=
  fun _ _ h => hside ((foldHom F P).map_rel h)

/-- Reordering the SAME shared roots, old roots, and nonroot petals. -/
def powerDominateVertex : (R ⊕ Bool) ⊕ (P × U) → Bool ⊕ (R ⊕ (P × U))
  | .inl (.inl r) => .inr (.inl r)
  | .inl (.inr b) => .inl b
  | .inr z => .inr (.inr z)

lemma powerDominateVertex_injective :
    Function.Injective (powerDominateVertex (R := R) (U := U) (P := P)) := by
  rintro ((r | b) | x) ((s | c) | y) h <;> simp_all [powerDominateVertex]

/-- Literal containment: the two fresh roots remain shared across all petals.
The augmentation has extra root-root and new-to-old-root edges, which the
copy simply does not use. No private-leaf operation is involved. -/
def powerDominateCopy (F : SimpleGraph (R ⊕ U)) (side : R ⊕ U → Bool) (P : Type*) :
    Copy (power (shared F side) P) (dominate (power F P) (powerColor side)) where
  toHom := {
    toFun := powerDominateVertex
    map_rel' := by
      rintro ((r | b) | ⟨p,u⟩) ((s | c) | ⟨q,v⟩) h
      all_goals first | exact h.elim | exact h }
  injective' := powerDominateVertex_injective

theorem shared_power_isContained (F : SimpleGraph (R ⊕ U)) (side : R ⊕ U → Bool) (P : Type*) :
    (power (shared F side) P).IsContained (dominate (power F P) (powerColor side)) :=
  ⟨powerDominateCopy F side P⟩

end Erdos571.Densification
