import Submission.SplitApexGraphBalance
import Submission.TreeCutOrientation

/-!
# Exact powers and the all-old-vertices ordinary envelope

For nonempty petal sets, `powerSplitIso` identifies the power of the child
with the split subdivision of the old power, arming only its old nonroots.
`powerEnvelopeCopy` embeds this into `envelope (powerColor σ) n`, which arms
ALL vertices of the WHOLE old power, including each shared root ONCE.
There is no quotient of distinct apices and no petalwise duplication of roots.
-/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
namespace Erdos571.SplitApex
open SimpleGraph RootedGraph

variable {R U P : Type*} {F : SimpleGraph (R ⊕ U)}

/-- The old bipartition on an ordinary rooted power. -/
def powerColor (σ : F.Coloring Bool) (P : Type*) : (power F P).Coloring Bool :=
  σ.comap (foldHom F P)

/-- Root independence makes each ordinary old-power edge belong to ONE petal. -/
def powerOEdgeEquiv (σ : F.Coloring Bool) (hr : RootsIndependent F) (P : Type*) :
    P × OEdge F σ ≃ OEdge (power F P) (powerColor σ P) :=
  ((Equiv.prodCongr (Equiv.refl P) (OEdge.equiv σ)).trans (edgeEquiv F hr P).symm).trans
    (OEdge.equiv (powerColor σ P)).symm

/-- Explicit naturality of the chosen old-edge orientation. -/
theorem powerOEdgeEquiv_apply (σ : F.Coloring Bool) (hr : RootsIndependent F)
    (p : P) (e : OEdge F σ) :
    powerOEdgeEquiv σ hr P (p,e) =
      ⟨(petalVertex p (OEdge.left σ e),petalVertex p (OEdge.right σ e)),
        (petalEmbedding F hr p).toHom.map_rel (OEdge.adjacent σ e),by
          simp [powerColor],by
          simp [powerColor]⟩ := by
  apply (OEdge.equiv (powerColor σ P)).injective
  simp only [powerOEdgeEquiv,Equiv.trans_apply,Equiv.apply_symm_apply,
    Equiv.prodCongr_apply]
  rfl

@[simp] theorem powerOEdge_left (σ : F.Coloring Bool) (hr : RootsIndependent F)
    (p : P) (e : OEdge F σ) :
    OEdge.left (powerColor σ P) (powerOEdgeEquiv σ hr P (p,e)) =
      petalVertex p (OEdge.left σ e) := by rw [powerOEdgeEquiv_apply]; rfl

@[simp] theorem powerOEdge_right (σ : F.Coloring Bool) (hr : RootsIndependent F)
    (p : P) (e : OEdge F σ) :
    OEdge.right (powerColor σ P) (powerOEdgeEquiv σ hr P (p,e)) =
      petalVertex p (OEdge.right σ e) := by rw [powerOEdgeEquiv_apply]; rfl

/-- The SAME physical apex labels are active in any nonempty power. -/
def powerRootEquiv (σ : F.Coloring Bool) (P : Type*) [Nonempty P] :
    NewRoot σ ≃ NewRoot (powerColor σ P) where
  toFun b := ⟨b.val,by
    obtain ⟨u,hu⟩ := b.property
    exact ⟨(Classical.choice ‹Nonempty P›,u),hu⟩⟩
  invFun b := ⟨b.val,by
    obtain ⟨⟨p,u⟩,hu⟩ := b.property
    exact ⟨u,hu⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

@[simp] theorem powerRootEquiv_val (σ : F.Coloring Bool) (P : Type*) [Nonempty P]
    (b : NewRoot σ) : (powerRootEquiv σ P b).val = b.val := rfl

/-- Reassociate nonroot labels; all old roots and apex identities stay shared. -/
def powerVertexEquiv (σ : F.Coloring Bool) (hr : RootsIndependent F) (n : ℕ)
    (P : Type*) [Nonempty P] :
    (Roots σ ⊕ (P × Nonroots σ n)) ≃
      (Roots (powerColor σ P) ⊕ Nonroots (powerColor σ P) n) where
  toFun
    | .inl (.inl r) => .inl (.inl r)
    | .inl (.inr b) => .inl (.inr (powerRootEquiv σ P b))
    | .inr (p,.inl u) => .inr (.inl (p,u))
    | .inr (p,.inr (e,i)) => .inr (.inr (powerOEdgeEquiv σ hr P (p,e),i))
  invFun
    | .inl (.inl r) => .inl (.inl r)
    | .inl (.inr b) => .inl (.inr ((powerRootEquiv σ P).symm b))
    | .inr (.inl (p,u)) => .inr (p,.inl u)
    | .inr (.inr (e,i)) =>
      let pe := (powerOEdgeEquiv σ hr P).symm e
      .inr (pe.1,.inr (pe.2,i))
  left_inv := by
    rintro ((r | b) | ⟨p,u | ⟨e,i⟩⟩)
    · rfl
    · simp
    · rfl
    · simp
  right_inv := by
    rintro ((r | b) | (⟨p,u⟩ | ⟨e,i⟩))
    · rfl
    · simp
    · rfl
    · simp

theorem powerVertex_old (σ : F.Coloring Bool) (hr : RootsIndependent F) (n : ℕ)
    [Nonempty P] (p : P) (v : R ⊕ U) :
    powerVertexEquiv σ hr n P (petalVertex p ((reorder σ n).symm (.inr (.inl v)))) =
      (reorder (powerColor σ P) n).symm (.inr (.inl (petalVertex p v))) := by
  cases v <;> rfl

/-- Each `(petal, edge, position)` middle has exactly the expected name. -/
theorem powerVertex_point (σ : F.Coloring Bool) (hr : RootsIndependent F) (n : ℕ)
    [Nonempty P] (p : P) (e : OEdge F σ) (i : Fin (n+2)) :
    powerVertexEquiv σ hr n P (petalVertex p ((reorder σ n).symm (.inr (point σ n e i)))) =
      (reorder (powerColor σ P) n).symm
        (.inr (point (powerColor σ P) n (powerOEdgeEquiv σ hr P (p,e)) i)) := by
  unfold point
  split_ifs
  · rw [powerVertex_old,powerOEdge_left]
  · rw [powerVertex_old,powerOEdge_right]
  · rfl

/-- The analogous reindexing of actual edge steps and arms. -/
def powerIndexEquiv (σ : F.Coloring Bool) (hr : RootsIndependent F) (n : ℕ) (P : Type*) :
    (P × ((OEdge F σ × Fin (n+1)) ⊕ U)) ≃
      ((OEdge (power F P) (powerColor σ P) × Fin (n+1)) ⊕ (P × U)) where
  toFun
    | (p,.inl (e,i)) => .inl (powerOEdgeEquiv σ hr P (p,e),i)
    | (p,.inr u) => .inr (p,u)
  invFun
    | .inl (e,i) =>
      let pe := (powerOEdgeEquiv σ hr P).symm e
      (pe.1,.inl (pe.2,i))
    | .inr (p,u) => (p,.inr u)
  left_inv := by rintro ⟨p,⟨e,i⟩ | u⟩ <;> simp
  right_inv := by rintro (⟨e,i⟩ | ⟨p,u⟩) <;> simp

def powerEdgeEnumeration (σ : F.Coloring Bool) (hr : RootsIndependent F) (n : ℕ) (P : Type*) :
    (P × ((OEdge F σ × Fin (n+1)) ⊕ U)) ≃ (power (split σ n) P).edgeSet :=
  (Equiv.prodCongr (Equiv.refl P) (splitEdgeEquiv σ n)).trans
    (edgeEquiv (split σ n) (split_rootsIndependent σ n hr) P).symm

/-- Equality of actual unordered edges under the literal vertex map. -/
theorem power_edge_naturality (σ : F.Coloring Bool) (hr : RootsIndependent F) (n : ℕ)
    [Nonempty P] (z : P × ((OEdge F σ × Fin (n+1)) ⊕ U)) :
    ((powerEdgeEnumeration σ hr n P z).val).map (powerVertexEquiv σ hr n P) =
      (splitEdgeEquiv (powerColor σ P) n (powerIndexEquiv σ hr n P z)).val := by
  rcases z with ⟨p,⟨e,i⟩ | u⟩
  · change s(powerVertexEquiv σ hr n P
        (petalVertex p ((reorder σ n).symm (.inr (point σ n e i.castSucc)))),
      powerVertexEquiv σ hr n P
        (petalVertex p ((reorder σ n).symm (.inr (point σ n e i.succ))))) = _
    rw [powerVertex_point,powerVertex_point]
    rfl
  · rfl

/-- Generic verification helper: a vertex equivalence with a compatible
bijection of actual unordered edges is an exact graph isomorphism. -/
def isoOfEdgeEnumeration {X Y I J : Type*} {G : SimpleGraph X} {H : SimpleGraph Y}
    (f : X ≃ Y) (g : I ≃ G.edgeSet) (h : J ≃ H.edgeSet) (k : I ≃ J)
    (hnat : ∀ i, ((g i).val).map f = (h (k i)).val) : G ≃g H where
  toEquiv := f
  map_rel_iff' := by
    intro x y
    constructor
    · intro ha
      obtain ⟨j,hj⟩ := h.surjective ⟨s(f x,f y),ha⟩
      have hh : ((g (k.symm j)).val).map f = s(f x,f y) := by
        rw [hnat,k.apply_symm_apply,hj]
      have he : (g (k.symm j)).val = s(x,y) := Sym2.map.injective f.injective hh
      change s(x,y) ∈ G.edgeSet
      rw [← he]
      exact (g (k.symm j)).property
    · intro ha
      obtain ⟨i,hi⟩ := g.surjective ⟨s(x,y),ha⟩
      have hh : (h (k i)).val = s(f x,f y) := by rw [← hnat,hi]; rfl
      change s(f x,f y) ∈ H.edgeSet
      rw [← hh]
      exact (h (k i)).property

/-- **Exact power/subdivision/arms identity.** The right side arms ONLY old
nonroot occurrences. All old and newly added roots are shared. -/
def powerSplitIso (σ : F.Coloring Bool) (hr : RootsIndependent F) (n : ℕ)
    (P : Type*) [Nonempty P] : power (split σ n) P ≃g split (powerColor σ P) n :=
  isoOfEdgeEnumeration (powerVertexEquiv σ hr n P) (powerEdgeEnumeration σ hr n P)
    (splitEdgeEquiv (powerColor σ P) n) (powerIndexEquiv σ hr n P)
    (power_edge_naturality σ hr n)

@[simp] theorem powerSplitIso_oldRoot (σ : F.Coloring Bool) (hr : RootsIndependent F) (n : ℕ)
    (P : Type*) [Nonempty P] (r : R) :
    powerSplitIso σ hr n P (.inl (.inl r)) = .inl (.inl r) := rfl

@[simp] theorem powerSplitIso_apex (σ : F.Coloring Bool) (hr : RootsIndependent F) (n : ℕ)
    (P : Type*) [Nonempty P] (b : NewRoot σ) :
    powerSplitIso σ hr n P (.inl (.inr b)) = .inl (.inr (powerRootEquiv σ P b)) := rfl

section Envelope
variable {V M : Type*} {B : SimpleGraph V}

/-- Keep each used label distinct and include it among all used vertex colors. -/
def envelopeVertex (σ : B.Coloring Bool) (move : M ↪ V) (n : ℕ) :
    ArmedVertex σ move n → ArmedVertex σ (Function.Embedding.refl V) n
  | .inl b => .inl ⟨b.val,by obtain ⟨m,hm⟩ := b.property; exact ⟨move m,hm⟩⟩
  | .inr v => .inr v

theorem envelopeVertex_injective (σ : B.Coloring Bool) (move : M ↪ V) (n : ℕ) :
    Function.Injective (envelopeVertex σ move n) := by
  rintro (b | v) (c | w) h
  · exact congrArg Sum.inl (Subtype.ext (congrArg (fun x => x.val) (Sum.inl_injective h)))
  · cases h
  · cases h
  · exact congrArg Sum.inr (Sum.inr_injective h)

/-- Containment, not a root quotient. Extra arms are only at old vertices. -/
def armedEnvelopeCopy (σ : B.Coloring Bool) (move : M ↪ V) (n : ℕ) :
    Copy (armed σ move n) (envelope σ n) where
  toHom := {
    toFun := envelopeVertex σ move n
    map_rel' := by
      intro x y h
      obtain ⟨i,hi⟩ := (armed_adj_iff σ move n x y).mp h
      have hh := congrArg (Sym2.map (envelopeVertex σ move n)) hi
      apply (armed_adj_iff σ (Function.Embedding.refl V) n _ _).mpr
      cases i with
      | inl z => exact ⟨.inl z,hh⟩
      | inr m => exact ⟨.inr (move m),hh⟩ }
  injective' := envelopeVertex_injective σ move n

end Envelope

/-- **The upper-bound envelope**: first take the WHOLE old power, then
subdivide all of its edges and arm every one of its old vertices. -/
def powerEnvelopeCopy (σ : F.Coloring Bool) (hr : RootsIndependent F) (n : ℕ)
    (P : Type*) [Nonempty P] :
    Copy (power (split σ n) P) (envelope (powerColor σ P) n) :=
  (armedEnvelopeCopy (powerColor σ P) moving n).comp
    ((splitIso (powerColor σ P) n).toCopy.comp (powerSplitIso σ hr n P).toCopy)

theorem power_isContained_envelope (σ : F.Coloring Bool) (hr : RootsIndependent F) (n : ℕ)
    (P : Type*) [Nonempty P] :
    (power (split σ n) P).IsContained (envelope (powerColor σ P) n) :=
  ⟨powerEnvelopeCopy σ hr n P⟩

@[simp] theorem powerEnvelopeCopy_oldRoot (σ : F.Coloring Bool) (hr : RootsIndependent F) (n : ℕ)
    (P : Type*) [Nonempty P] (r : R) :
    powerEnvelopeCopy σ hr n P (.inl (.inl r)) = .inr (.inl (.inl r)) := rfl

/-- Quantitative check that envelope arms at shared old roots occur ONCE,
not once per petal. This identity even allows an empty petal set. -/
theorem power_envelope_edge_count [Fintype R] [Fintype U] [Fintype P]
    (σ : F.Coloring Bool) (hr : RootsIndependent F) (n : ℕ) :
    (envelope (powerColor σ P) n).edgeFinset.card =
      (power (split σ n) P).edgeFinset.card + Fintype.card R := by
  simp only [edgeFinset_card,← Nat.card_eq_fintype_card]
  rw [← Nat.card_congr (armedEdgeEquiv (powerColor σ P)
    (Function.Embedding.refl (R ⊕ (P × U))) n),
    nat_card_edgeSet_power (split σ n) (split_rootsIndependent σ n hr) P,
    ← Nat.card_congr (splitEdgeEquiv σ n)]
  simp only [Nat.card_sum,Nat.card_prod,Nat.card_fin]
  rw [Nat.card_congr (OEdge.equiv (powerColor σ P)),nat_card_edgeSet_power F hr P,
    Nat.card_congr (OEdge.equiv σ)]
  ring

/-- Nonempty powers of a connected independent-root graph remain connected.
Only the nonempty shared root set is used to join different petals. -/
theorem power_connected [Nonempty R] [Nonempty P] (hr : RootsIndependent F)
    (hF : F.Connected) : (power F P).Connected := by
  let r : R := Classical.choice inferInstance
  let p : P := Classical.choice inferInstance
  apply (connected_iff_exists_forall_reachable _).mpr
  refine ⟨.inl r,?_⟩
  rintro (s | ⟨q,u⟩)
  · exact (hF (.inl r) (.inl s)).map (petalCopy F hr p).toHom
  · exact (hF (.inl r) (.inr u)).map (petalCopy F hr q).toHom

/-- Connectedness, NOT acyclicity, suffices for a global bipartition reversal.
This is a wrapper around the existing path-propagation API. -/
theorem color_reversal {V W : Type*} [Fintype V] (G : SimpleGraph V)
    {B : SimpleGraph W} (hB : B.Connected) (τ : G.Coloring Bool) (σ : B.Coloring Bool)
    (f : B →g G) :
    (∀ v, τ (f v) = σ v) ∨ (∀ v, τ (f v) = !(σ v)) := by
  let r := Classical.choice hB.nonempty
  have hm (v : W) : τ (f r) = σ r ↔ τ (f v) = σ v :=
    TreeCut.color_match_reachable G τ σ (fun {_ _} h => τ.valid h)
      (fun {_ _} h => σ.valid h) (fun {_ _} h => f.map_rel h) (hB r v)
  by_cases h : τ (f r) = σ r
  · exact Or.inl (fun v => (hm v).mp h)
  · refine Or.inr (fun v => ?_)
    rcases Bool.eq_or_eq_not (τ (f v)) (σ v) with he | he
    · exact (h ((hm v).mpr he)).elim
    · exact he

end Erdos571.SplitApex
