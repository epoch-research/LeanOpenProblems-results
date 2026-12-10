import Submission.BlockDensity

/-! The literal three-path replacement of the 22 flags of the split Fano graph,
viewed as a subgraph of the slot-indexed shadow (which has two extra paths). -/
namespace E713.Block
open Finset SimpleGraph Function Capture
open scoped Classical
noncomputable section

abbrev SubV := GroupId ⊕ (↥flags × Bool)

def step3 : SubV → SubV → Prop
  | .inl (.inr l), .inr (e,false) => l = e.val.2
  | .inr (e,false), .inr (e',true) => e = e'
  | .inr (e,true), .inl (.inl p) => e.val.1 = p
  | _,_ => False

def F3 : SimpleGraph SubV := SimpleGraph.fromRel step3

private def slot (e : ↥flags) := (slot_routing _ _ e.property).choose
private lemma stage_slot (e : ↥flags) : stage e.val.2 (slot e) = e.val.1 := (slot_routing _ _ e.property).choose_spec.1

private def node : SubV → Core
  | .inl (.inr l) => .line l | .inl (.inl p) => .point p | .inr (e,t) => .via e.val.2 (slot e) t

private lemma node_inj : Injective node := by
  have recover (e f : ↥flags) (hl : e.val.2 = f.val.2) (hi : slot e = slot f) : e = f := by
    apply Subtype.ext; apply Prod.ext _ hl; rw [←stage_slot e,hl,hi,stage_slot]
  rintro ((p|l)|⟨e,t⟩) ((q|k)|⟨f,u⟩) eq <;> simp_all only [node,Core.point.injEq,Core.line.injEq,Core.via.injEq,
    reduceCtorEq,Sum.inr.injEq,Prod.mk.injEq]
  exact ⟨recover _ _ eq.1 eq.2.1,True.intro⟩

private lemma step_link (a b : SubV) (h : step3 a b) : coreLink (node a) (node b) = true := by
  rcases a with (p|l)|⟨e,_|_⟩ <;> rcases b with (q|k)|⟨f,_|_⟩ <;>
    simp_all [step3,coreLink,node,coreArc,stage_slot]

def netGraph {V : Type*} (E : Net V) : SimpleGraph V := SimpleGraph.fromRel fun x y => (x,y) ∈ E

/-- All flag-interiors are distinct vertices, not just witnesses to the existence
of walks in the support. -/
def subdivisionCopy {V : Type*} {J E : Net V} {col : V → Bool} (sub : J ⊆ E)
    (m : Model J col coreSide coreLink) : F3.Copy (netGraph E) := by
  let g := m.lab ∘ node
  have gi : Injective g := m.lab.injective.comp node_inj
  have send {a b : SubV} (h : step3 a b) : Edge E (g a) (g b) :=
    (m.link _ _ (step_link _ _ h)).imp (fun h => sub h) (fun h => sub h)
  exact { toHom := ⟨g,fun h => ⟨fun e => h.ne (gi e),h.2.elim send (fun h => (send h).symm)⟩⟩, injective' := gi }

/-- Any positive-density oriented bipartite support in the fixed trim contains
the split Fano graph with every flag replaced by a private path of length three. -/
theorem denseSubdivision (hu : TailBound) (D δ : ℝ) (hD : 0 < D) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (E : Net V) (col : V → Bool),
    (∀ ⦃x y⦄, (x,y) ∈ E → G.Adj x y) → (∀ ⦃x y⦄, (x,y) ∈ E → col x = true ∧ col y = false) →
    H.Free G → DegTrim D G → N₀ ≤ Fintype.card V → δ * size32 (Fintype.card V) ≤ (E.card:ℝ) →
    ∃ f : F3.Copy (netGraph E), (∀ l : Ln, col (f (.inl (.inr l))) = true) ∧
        ∀ p : Pt, col (f (.inl (.inl p))) = false := by
  obtain ⟨N₀,test⟩ := denseNetShadow hu D δ hD hδ 0
  refine ⟨N₀,fun G E col sub sides free trim size dense => ?_⟩
  obtain ⟨J,hJ,_,⟨m⟩⟩ := test G E col sub sides free trim size dense
  exact ⟨subdivisionCopy hJ m,fun l => m.shore (.line l),fun p => m.shore (.point p)⟩

end
end E713.Block
