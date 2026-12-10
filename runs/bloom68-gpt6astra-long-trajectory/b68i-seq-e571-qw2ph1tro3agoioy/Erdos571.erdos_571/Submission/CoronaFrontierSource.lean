import Submission.CoronaFrontierBasic

/-!
# Admissible sets and literal folded sources

The pattern is always the ordinary incident corona.  The source is a literal
induced subtree of the original target, deleting exactly the private leaves
selected by a partial matching.  Internal B output witnesses are not identified
with pattern nonroots.  All output and inclusion maps below are actual functions.
-/

noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Erdos571.CoronaFrontier
open SimpleGraph Finset StationaryTree

variable {A B : Type*} [Fintype A] [Fintype B]
namespace Core
variable (C : Core A B)

/-- Connected proper moving sets, closed at A, with at most one outside A
neighbour at each B.  No source fact is included in this definition. -/
structure Admissible (N : Finset (A ⊕ B)) : Prop where
  proper : N ≠ Finset.univ
  connected : (C.graph.induce (N : Set (A ⊕ B))).Connected
  closedA : ∀ a, Sum.inl a ∈ N → ∀ b, C.graph.Adj (.inl a) (.inr b) → Sum.inr b ∈ N
  atB : ∀ b, Sum.inr b ∈ N → ∀ a a', Sum.inl a ∉ N → Sum.inl a' ∉ N →
    C.graph.Adj (.inl a) (.inr b) → C.graph.Adj (.inl a') (.inr b) → a = a'

/-- A boundary A vertex, with an actual core neighbour in the moving set. -/
def IsPort (N : Finset (A ⊕ B)) (a : A) : Prop :=
  Sum.inl a ∉ N ∧ ∃ b : B, Sum.inr b ∈ N ∧ C.graph.Adj (.inl a) (.inr b)

abbrev Port (N : Finset (A ⊕ B)) := {a : A // C.IsPort N a}
abbrev InsideA (_C : Core A B) (N : Finset (A ⊕ B)) := {a : A // Sum.inl a ∈ N}

instance portFintype (N : Finset (A ⊕ B)) : Fintype (C.Port N) := inferInstanceAs (Fintype {a // C.IsPort N a})
instance insideAFintype (N : Finset (A ⊕ B)) : Fintype (C.InsideA N) := inferInstanceAs (Fintype {a // Sum.inl a ∈ N})

lemma Admissible.nonempty {N : Finset (A ⊕ B)} (hN : C.Admissible N) : N.Nonempty := by
  obtain ⟨x⟩ := hN.connected.nonempty
  exact ⟨x.val, x.property⟩

/-- The entire core boundary is A-coloured. -/
theorem Admissible.boundary {N : Finset (A ⊕ B)} (hN : C.Admissible N)
    {v u : A ⊕ B} (hu : u ∈ N) (hv : v ∉ N) (h : C.graph.Adj v u) :
    ∃ a : C.Port N, v = Sum.inl a.val := by
  cases v with
  | inl a =>
    cases u with
    | inl a' => exact (C.noAA a a' h).elim
    | inr b => exact ⟨⟨a, hv, b, hu, h⟩, rfl⟩
  | inr b =>
    cases u with
    | inl a => exact (hv (hN.closedA a hu b h.symm)).elim
    | inr b' => exact (C.noBB b b' h).elim

/-- Every proper admissible set has a port, including in branching cores. -/
theorem Admissible.port_nonempty {N : Finset (A ⊕ B)} (hN : C.Admissible N) :
    Nonempty (C.Port N) := by
  have hp : (N : Set (A ⊕ B)) ≠ Set.univ := by
    intro h
    apply hN.proper
    exact Finset.coe_injective (h.trans Finset.coe_univ.symm)
  obtain ⟨x, hx, y, hy, hxy⟩ := exists_boundary_edge C.tree.connected hN.nonempty hp
  obtain ⟨a, _⟩ := Admissible.boundary C hN hx hy hxy.symm
  exact ⟨a⟩

/-- The anchor is a genuine B vertex of N. -/
def anchor {N : Finset (A ⊕ B)} (p : C.Port N) : B := Classical.choose p.property.2

lemma anchor_mem {N : Finset (A ⊕ B)} (p : C.Port N) : Sum.inr (C.anchor p) ∈ N :=
  (Classical.choose_spec p.property.2).1

lemma anchor_adj {N : Finset (A ⊕ B)} (p : C.Port N) :
    C.graph.Adj (.inl p.val) (.inr (C.anchor p)) := (Classical.choose_spec p.property.2).2

theorem Admissible.port_neighbor_unique {N : Finset (A ⊕ B)} (hN : C.Admissible N)
    (p : C.Port N) {u : A ⊕ B} (hu : u ∈ N) (hpu : C.graph.Adj (.inl p.val) u) :
    u = Sum.inr (C.anchor p) :=
  outside_neighbor_unique C.tree.isAcyclic hN.connected p.property.1 hu
    (C.anchor_mem p) hpu (C.anchor_adj p)

theorem Admissible.anchor_injective {N : Finset (A ⊕ B)} (hN : C.Admissible N) :
    Function.Injective (C.anchor (N := N)) := by
  intro p q he
  apply Subtype.ext
  apply hN.atB (C.anchor p) (C.anchor_mem p) p.val q.val p.property.1 q.property.1
    (C.anchor_adj p)
  simpa only [he] using C.anchor_adj q

/-- All admissible proper inputs contain B.  The singleton-A core has no such input. -/
theorem Admissible.exists_B {N : Finset (A ⊕ B)} (hN : C.Admissible N) :
    ∃ b : B, Sum.inr b ∈ N := by
  obtain ⟨p⟩ := hN.port_nonempty
  exact ⟨C.anchor p, C.anchor_mem p⟩

/-- Partial injective matching of A to adjacent B inside N, avoiding every
boundary anchor.  `none` means that the original private leaf is retained. -/
structure Fold (N : Finset (A ⊕ B)) where
  assignment : A → Option B
  valid : ∀ a b, assignment a = some b →
    Sum.inl a ∈ N ∧ Sum.inr b ∈ N ∧ C.graph.Adj (.inl a) (.inr b)
  injective : ∀ a a' b, assignment a = some b → assignment a' = some b → a = a'
  avoids : ∀ a b, assignment a = some b → ∀ p : C.Port N,
    ¬ C.graph.Adj (.inl p.val) (.inr b)

namespace Fold
variable {C} {N : Finset (A ⊕ B)}

theorem ext {f g : C.Fold N} (h : f.assignment = g.assignment) : f = g := by
  cases f; cases g; cases h; rfl

instance : Finite (C.Fold N) := Finite.of_injective (fun f : C.Fold N => f.assignment)
  (fun _ _ h => Fold.ext h)

/-- The ordinary source is one label, not a replacement for other labels. -/
def ordinary : C.Fold N where
  assignment := fun _ => none
  valid := by simp
  injective := by simp
  avoids := by simp

lemma none_of_outside (f : C.Fold N) {a : A} (ha : Sum.inl a ∉ N) : f.assignment a = none := by
  cases h : f.assignment a with
  | none => rfl
  | some b => exact (ha (f.valid a b h).1).elim

end Fold

/-- Ordinary roots: boundary A ports and the original private roots of A in N. -/
abbrev Root (N : Finset (A ⊕ B)) := C.Port N ⊕ C.InsideA N

/-- Literal position of an ordinary pattern vertex in the full target. -/
def patternVertex (N : Finset (A ⊕ B)) : C.Root N ⊕ N → C.TargetVertex
  | .inl (.inl p) => .inr (.inl p.val)
  | .inl (.inr a) => .inl a.val
  | .inr u => .inr u.val

theorem patternVertex_injective (N : Finset (A ⊕ B)) :
    Function.Injective (C.patternVertex N) := by
  rintro ((p | a) | u) ((q | a') | v) he
  · exact congrArg (Sum.inl ∘ Sum.inl) (Subtype.ext (Sum.inl_injective (Sum.inr_injective he)))
  · cases he
  · exact (p.property.1 (by simpa only [← Sum.inr_injective he] using v.property)).elim
  · cases he
  · exact congrArg (Sum.inl ∘ Sum.inr) (Subtype.ext (Sum.inl_injective he))
  · cases he
  · exact (q.property.1 (by simpa only [Sum.inr_injective he] using u.property)).elim
  · cases he
  · exact congrArg Sum.inr (Subtype.ext (Sum.inr_injective he))

/-- The pattern remains the ordinary residual, irrespective of the fold. -/
def pattern (N : Finset (A ⊕ B)) : SimpleGraph (C.Root N ⊕ N) :=
  C.target.comap (C.patternVertex N)

def patternCopy (N : Finset (A ⊕ B)) : Copy (C.pattern N) C.target :=
  ⟨⟨C.patternVertex N, fun {_ _} h => h⟩, C.patternVertex_injective N⟩

theorem pattern_rootsIndependent (N : Finset (A ⊕ B)) :
    RootedGraph.RootsIndependent (C.pattern N) := by
  rintro (p | a) (q | a') h
  · exact C.noAA p.val q.val h
  · change Sum.inl p.val = Sum.inl a'.val at h
    exact p.property.1 (h.symm ▸ a'.property)
  · change Sum.inl q.val = Sum.inl a.val at h
    exact q.property.1 (h.symm ▸ a.property)
  · exact h

/-- The core plus its A boundary. -/
def Carrier (N : Finset (A ⊕ B)) (u : A ⊕ B) : Prop :=
  u ∈ N ∨ ∃ p : C.Port N, u = Sum.inl p.val

/-- Delete exactly the folded private leaves; no vertices are renamed. -/
def SourceSet (N : Finset (A ⊕ B)) (f : C.Fold N) : C.TargetVertex → Prop
  | .inl a => Sum.inl a ∈ N ∧ f.assignment a = none
  | .inr u => C.Carrier N u

abbrev SourceVertex (N : Finset (A ⊕ B)) (f : C.Fold N) := {v // C.SourceSet N f v}

instance sourceFintype (N : Finset (A ⊕ B)) (f : C.Fold N) : Fintype (C.SourceVertex N f) :=
  inferInstanceAs (Fintype {v // C.SourceSet N f v})

/-- The actual source graph is an induced subgraph of the original target. -/
def source (N : Finset (A ⊕ B)) (f : C.Fold N) : SimpleGraph (C.SourceVertex N f) :=
  C.target.induce (C.SourceSet N f)

def sourceCopy (N : Finset (A ⊕ B)) (f : C.Fold N) : Copy (C.source N f) C.target :=
  ⟨⟨Subtype.val, fun {_ _} h => h⟩, Subtype.coe_injective⟩

def sourceCore (N : Finset (A ⊕ B)) (f : C.Fold N) (u : N) : C.SourceVertex N f :=
  ⟨.inr u.val, Or.inl u.property⟩

def sourcePort (N : Finset (A ⊕ B)) (f : C.Fold N) (p : C.Port N) : C.SourceVertex N f :=
  ⟨.inr (.inl p.val), Or.inr ⟨p, rfl⟩⟩

def sourceAnchor (N : Finset (A ⊕ B)) (f : C.Fold N) (p : C.Port N) : C.SourceVertex N f :=
  C.sourceCore N f ⟨.inr (C.anchor p), C.anchor_mem p⟩

/-- The physical output map before packaging its membership proof. -/
def outputVertex (N : Finset (A ⊕ B)) (f : C.Fold N) : C.Root N → C.TargetVertex
  | .inl p => .inr (.inl p.val)
  | .inr a => match f.assignment a.val with
    | none => .inl a.val
    | some b => .inr (.inr b)

lemma outputVertex_mem (N : Finset (A ⊕ B)) (f : C.Fold N) (r : C.Root N) :
    C.SourceSet N f (C.outputVertex N f r) := by
  cases r with
  | inl p => exact Or.inr ⟨p, rfl⟩
  | inr a =>
    cases h : f.assignment a.val with
    | none => simpa [outputVertex, h, SourceSet] using And.intro a.property h
    | some b =>
      simpa only [outputVertex, h] using
        (show C.SourceSet N f (.inr (.inr b)) from Or.inl (f.valid a.val b h).2.1)

/-- Actual root-output positions.  A folded output is an INTERNAL source B. -/
def output (N : Finset (A ⊕ B)) (f : C.Fold N) (r : C.Root N) : C.SourceVertex N f :=
  ⟨C.outputVertex N f r, C.outputVertex_mem N f r⟩

@[simp] theorem output_port (N : Finset (A ⊕ B)) (f : C.Fold N) (p : C.Port N) :
    C.output N f (.inl p) = C.sourcePort N f p := rfl

theorem output_private_none (N : Finset (A ⊕ B)) (f : C.Fold N) (a : C.InsideA N)
    (ha : f.assignment a.val = none) : (C.output N f (.inr a)).val = .inl a.val := by
  simp [output, outputVertex, ha]

theorem output_private_some (N : Finset (A ⊕ B)) (f : C.Fold N) (a : C.InsideA N)
    {b : B} (ha : f.assignment a.val = some b) :
    (C.output N f (.inr a)).val = .inr (.inr b) := by
  simp [output, outputVertex, ha]

/-- Outputs are physically distinct, including across the two root blocks. -/
theorem output_injective (N : Finset (A ⊕ B)) (f : C.Fold N) :
    Function.Injective (C.output N f) := by
  intro r s he
  have hv := congrArg Subtype.val he
  cases r with
  | inl p =>
    cases s with
    | inl q => exact congrArg Sum.inl (Subtype.ext (Sum.inl_injective (Sum.inr_injective hv)))
    | inr a => cases h : f.assignment a.val <;> simp [output, outputVertex, h] at hv
  | inr a =>
    cases s with
    | inl q => cases h : f.assignment a.val <;> simp [output, outputVertex, h] at hv
    | inr a' =>
      cases h : f.assignment a.val with
      | none =>
        cases h' : f.assignment a'.val <;> simp [output, outputVertex, h, h'] at hv
        exact congrArg Sum.inr (Subtype.ext hv)
      | some b =>
        cases h' : f.assignment a'.val with
        | none => simp [output, outputVertex, h, h'] at hv
        | some b' =>
          have hbb : b = b' := by simpa [output, outputVertex, h, h'] using hv
          exact congrArg Sum.inr (Subtype.ext (f.injective a.val a'.val b h (hbb ▸ h')))

/-- Nominal root colours survive folding; no orientation is reset. -/
theorem output_color (N : Finset (A ⊕ B)) (f : C.Fold N) (r : C.Root N) :
    C.color (C.output N f r).val = C.color (C.patternVertex N (.inl r)) := by
  cases r with
  | inl p => rfl
  | inr a => cases h : f.assignment a.val <;> simp [output, outputVertex, patternVertex, color, h]

/-- Every source vertex reaches the connected moving core. -/
theorem source_connected {N : Finset (A ⊕ B)} (hN : (C.graph.induce (N : Set (A ⊕ B))).Connected)
    (f : C.Fold N) : (C.source N f).Connected := by
  let e : C.graph.induce (N : Set (A ⊕ B)) →g C.source N f :=
    ⟨C.sourceCore N f, fun {_ _} h => h⟩
  let : Nonempty (C.SourceVertex N f) := hN.nonempty.map (C.sourceCore N f)
  have hr (x : C.SourceVertex N f) : ∃ u : N, (C.source N f).Reachable x (e u) := by
    rcases x with ⟨a | u, hx⟩
    · exact ⟨⟨.inl a, hx.1⟩, (show (C.source N f).Adj ⟨.inl a, hx⟩ (e ⟨.inl a, hx.1⟩)
        from rfl).reachable⟩
    · rcases hx with hn | ⟨p, rfl⟩
      · exact ⟨⟨u, hn⟩, Reachable.refl _⟩
      · exact ⟨⟨.inr (C.anchor p), C.anchor_mem p⟩,
          (show (C.source N f).Adj (C.sourcePort N f p) (C.sourceAnchor N f p)
            from C.anchor_adj p).reachable⟩
  refine ⟨?_⟩
  intro x y
  obtain ⟨u, hu⟩ := hr x
  obtain ⟨v, hv⟩ := hr y
  exact hu.trans (((hN u v).map e).trans hv.symm)

theorem source_tree {N : Finset (A ⊕ B)} (hN : C.Admissible N) (f : C.Fold N) :
    (C.source N f).IsTree :=
  ⟨C.source_connected hN.connected f, C.target_tree.isAcyclic.induce _⟩

/-- Every boundary port is a source LEAF, even in a folded source. -/
theorem source_port_leaf {N : Finset (A ⊕ B)} (hN : C.Admissible N) (f : C.Fold N)
    (p : C.Port N) : Leaf (C.source N f) (C.sourcePort N f p) (C.sourceAnchor N f p) := by
  intro x
  constructor
  · intro hx
    apply Subtype.ext
    rcases x with ⟨a | u, hxS⟩
    · change Sum.inl p.val = Sum.inl a at hx
      exact (p.property.1 (by simpa only [hx] using hxS.1)).elim
    · rcases hxS with hn | ⟨q, rfl⟩
      · exact congrArg Sum.inr (Admissible.port_neighbor_unique C hN p hn hx)
      · exact (C.noAA p.val q.val hx).elim
  · rintro rfl
    exact C.anchor_adj p

/-- The anchor avoids the ENTIRE output image, not merely private leaves. -/
theorem source_anchor_not_output {N : Finset (A ⊕ B)} (f : C.Fold N)
    (p : C.Port N) (r : C.Root N) : C.output N f r ≠ C.sourceAnchor N f p := by
  intro he
  have hv := congrArg Subtype.val he
  cases r with
  | inl q => cases hv
  | inr a =>
    cases h : f.assignment a.val with
    | none => simp [output, outputVertex, sourceAnchor, sourceCore, h] at hv
    | some b =>
      have hb : b = C.anchor p := by simpa [output, outputVertex, sourceAnchor, sourceCore, h] using hv
      exact f.avoids a.val b h p (hb ▸ C.anchor_adj p)

/-- Literal source inclusion from a proved inclusion of physical vertices. -/
def sourceInclusion {N M : Finset (A ⊕ B)} (f : C.Fold N) (g : C.Fold M)
    (h : ∀ v, C.SourceSet N f v → C.SourceSet M g v) : Copy (C.source N f) (C.source M g) where
  toHom := ⟨fun v => ⟨v.val, h v.val v.property⟩, fun {_ _} he => he⟩
  injective' := fun _ _ he => Subtype.ext (congrArg (fun v : C.SourceVertex M g => v.val) he)

/-- Catalogue finiteness is structural, not a materialized enumeration. -/
abbrev Label := Σ N : {N : Finset (A ⊕ B) // C.Admissible N}, C.Fold N.val

instance : Finite C.Label := inferInstanceAs (Finite (Sigma _))

end Core
end Erdos571.CoronaFrontier
