import Submission.CoronaFrontierMarginal
import Submission.ForestRestorationSelection

/-!
# Physical one-input restoration

A shared frame contains EVERY final root and every selected core, including
other petals' consumed ports. Inputs are selected by whole-host physical
avoidance. The exact threshold is `(a0+L)*t-a0+g` when one old root is consumed
and g new roots are introduced. No source B witness is kept as an input nonroot.
The second part of the frontier development instantiates the edge certificate
with the actual corona patterns.
-/

noncomputable section
open scoped Classical
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Erdos571.CoronaFrontier
open SimpleGraph Finset RootedPacking

namespace OneInput
variable {R D I N V : Type*}

/-- The parent frame consists of all final roots and the new moving core. -/
def frameVertex : R ⊕ D → R ⊕ (D ⊕ N)
  | .inl r => .inl r
  | .inr d => .inr (.inl d)

/-- An old input root is either retained as a root or consumed as a core port. -/
def inputVertex (attach : I → R ⊕ D) : I ⊕ N → R ⊕ (D ⊕ N)
  | .inl i => frameVertex (attach i)
  | .inr n => .inr (.inr n)

/-- The elementary graph-reconstruction obligation. -/
def EdgesCovered (T : SimpleGraph (R ⊕ (D ⊕ N))) (F : SimpleGraph (I ⊕ N))
    (attach : I → R ⊕ D) : Prop :=
  ∀ x y, T.Adj x y →
    (∃ a b, frameVertex a = x ∧ frameVertex b = y) ∨
    ∃ a b, inputVertex attach a = x ∧ inputVertex attach b = y ∧ F.Adj a b

def assembleMap {F : SimpleGraph (I ⊕ N)} {G : SimpleGraph V}
    (s : R ⊕ D → V) (c : Copy F G) : R ⊕ (D ⊕ N) → V
  | .inl r => s (.inl r)
  | .inr (.inl d) => s (.inr d)
  | .inr (.inr n) => c (.inr n)

@[simp] lemma assembleMap_frame {F : SimpleGraph (I ⊕ N)} {G : SimpleGraph V}
    (s : R ⊕ D → V) (c : Copy F G) (a : R ⊕ D) :
    assembleMap s c (frameVertex a) = s a := by cases a <;> rfl

lemma assembleMap_input {F : SimpleGraph (I ⊕ N)} {G : SimpleGraph V}
    (s : R ⊕ D → V) (c : Copy F G) (attach : I → R ⊕ D)
    (hc : HasRoots c (s ∘ attach)) (a : I ⊕ N) :
    assembleMap s c (inputVertex attach a) = c a := by
  cases a with
  | inl i => exact (assembleMap_frame s c (attach i)).trans (hc i).symm
  | inr n => rfl

lemma assembleMap_injective {F : SimpleGraph (I ⊕ N)} {G : SimpleGraph V}
    (s : R ⊕ D → V) (hs : Function.Injective s) (c : Copy F G)
    (havoid : Disjoint (nonrootImage c) (Set.range s)) : Function.Injective (assembleMap s c) := by
  have hn (n : N) (a : R ⊕ D) : c (.inr n) ≠ s a := fun he =>
    Set.disjoint_left.mp havoid ⟨n,rfl⟩ ⟨a,he.symm⟩
  rintro (r | d | n) (r' | d' | n') he
  · exact congrArg Sum.inl (Sum.inl_injective (hs he))
  · cases hs he
  · exact (hn n' (.inl r) he.symm).elim
  · cases hs he
  · exact congrArg (Sum.inr ∘ Sum.inl) (Sum.inr_injective (hs he))
  · exact (hn n' (.inr d) he.symm).elim
  · exact (hn n (.inl r') he).elim
  · exact (hn n (.inr d') he).elim
  · exact congrArg (Sum.inr ∘ Sum.inr) (Sum.inr_injective (c.injective he))

def assembleCopy {T : SimpleGraph (R ⊕ (D ⊕ N))} {F : SimpleGraph (I ⊕ N)} {G : SimpleGraph V}
    (attach : I → R ⊕ D) (hedges : EdgesCovered T F attach)
    (s : R ⊕ D → V) (hs : Function.Injective s)
    (hframe : ∀ a b, T.Adj (frameVertex a) (frameVertex b) → G.Adj (s a) (s b))
    (c : Copy F G) (hc : HasRoots c (s ∘ attach))
    (havoid : Disjoint (nonrootImage c) (Set.range s)) : Copy T G where
  toHom := {
    toFun := assembleMap s c
    map_rel' := by
      intro x y hxy
      rcases hedges x y hxy with ⟨a,b,rfl,rfl⟩ | ⟨a,b,rfl,rfl,hab⟩
      · simpa only [assembleMap_frame] using hframe a b hxy
      · rw [assembleMap_input s c attach hc a, assembleMap_input s c attach hc b]
        exact c.toHom.map_rel hab }
  injective' := assembleMap_injective s hs c havoid

/-- Restrict the common power frame to a single petal. -/
def petalFrame {t : ℕ} (s : R ⊕ (Fin t × D) → V) (j : Fin t) : R ⊕ D → V :=
  Sum.elim (fun r => s (.inl r)) (fun d => s (.inr (j,d)))

lemma petalFrame_injective {t : ℕ} {s : R ⊕ (Fin t × D) → V}
    (hs : Function.Injective s) (j : Fin t) : Function.Injective (petalFrame s j) := by
  rintro (r | d) (r' | d') he
  · exact congrArg Sum.inl (Sum.inl_injective (hs he))
  · cases hs he
  · cases hs he
  · exact congrArg Sum.inr (congrArg Prod.snd (Sum.inr_injective (hs he)))

variable [Fintype R] [Fintype D] [Fintype I] [Fintype N]

/-- The sharp one-input budget and actual graph assembly, with completely
physical (cross-role) separation of the restored petals. -/
theorem restore {T : SimpleGraph (R ⊕ (D ⊕ N))} {F : SimpleGraph (I ⊕ N)} {G : SimpleGraph V}
    (attach : I → R ⊕ D) (ha : Function.Injective attach) (hedges : EdgesCovered T F attach)
    (t g : ℕ) (hg : Fintype.card R + 1 = Fintype.card I + g)
    (s : R ⊕ (Fin t × D) → V) (hs : Function.Injective s)
    (hframe : ∀ j a b, T.Adj (frameVertex a) (frameVertex b) →
      G.Adj (petalFrame s j a) (petalFrame s j b))
    (hamp : ∀ j, Ample F G (petalFrame s j ∘ attach)
      ((Fintype.card D + Fintype.card N)*t - Fintype.card N + g)) :
    Ample T G (fun r => s (.inl r)) t := by
  let : DecidableEq (Fin t) := Classical.decEq _
  let S := Finset.univ.image s
  have hS : S.card = Fintype.card R + t * Fintype.card D := by
    rw [card_image_of_injective _ hs, card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have hmem (j : Fin t) (a : R ⊕ D) : petalFrame s j a ∈ S := by
    cases a with
    | inl r => exact mem_image.mpr ⟨.inl r,mem_univ _,rfl⟩
    | inr d => exact mem_image.mpr ⟨.inr (j,d),mem_univ _,rfl⟩
  obtain ⟨c,hc,hd,havoid⟩ := ForestRestoration.select_inputs (fun _ : Fin t => F) G
    (fun j => petalFrame s j ∘ attach) (fun _ => (Fintype.card D + Fintype.card N)*t - Fintype.card N + g)
    S (fun j => (petalFrame_injective hs j).comp ha) (fun j i => hmem j (attach i)) hamp (by
      intro j
      have hri : Fintype.card I ≤ S.card := by
        have hi := (petalFrame_injective hs j).comp ha
        have hb : univ.image (petalFrame s j ∘ attach) ⊆ S := by
          intro v hv
          obtain ⟨i,_,rfl⟩ := mem_image.mp hv
          exact hmem j (attach i)
        have hh := card_le_card hb
        simpa only [card_image_of_injective _ hi, card_univ] using hh
      have he := Finset.sum_erase_add univ (fun _ : Fin t => Fintype.card N) (mem_univ j)
      have he' : (∑ k ∈ univ.erase j, Fintype.card N) + Fintype.card N = t * Fintype.card N := by
        simpa using he
      have halg : (Fintype.card D + Fintype.card N)*t = t*Fintype.card D+t*Fintype.card N := by ring
      rw [halg]
      have hdiff : S.card - Fintype.card I + 1 = t * Fintype.card D + g := by omega
      have hQ : t * Fintype.card D + t * Fintype.card N - Fintype.card N =
          t * Fintype.card D + (∑ k ∈ (univ : Finset (Fin t)).erase j, Fintype.card N) := by omega
      rw [hQ]
      have hlt : S.card - Fintype.card I < t * Fintype.card D + g := hdiff ▸ Nat.lt_succ_self _
      simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
        Nat.add_lt_add_right hlt (∑ k ∈ (univ : Finset (Fin t)).erase j, Fintype.card N))
  have havoid' (j : Fin t) : Disjoint (nonrootImage (c j)) (Set.range (petalFrame s j)) := by
    apply (havoid j).mono_right
    rintro v ⟨a,rfl⟩
    exact hmem j a
  let petals (j : Fin t) : Copy T G :=
    assembleCopy attach hedges (petalFrame s j) (petalFrame_injective hs j) (hframe j)
      (c j) (hc j) (havoid' j)
  refine ⟨petals, fun _ _ => rfl, ?_⟩
  have hsep (j : Fin t) (n : N) (a : R ⊕ (Fin t × D)) : c j (.inr n) ≠ s a := by
    intro he
    apply Set.disjoint_left.mp (havoid j) ⟨n,rfl⟩
    exact mem_image.mpr ⟨a,mem_univ _,he.symm⟩
  apply (internallyDisjoint_iff _).mpr
  intro j k hjk x y he
  rcases x with d | n <;> rcases y with d' | n'
  · exact hjk (congrArg Prod.fst (Sum.inr_injective (hs he)))
  · exact hsep k n' (.inr (j,d)) he.symm
  · exact hsep j n (.inr (k,d')) he
  · exact Set.disjoint_left.mp (hd hjk) ⟨n,rfl⟩ ⟨n',he.symm⟩

end OneInput
end Erdos571.CoronaFrontier
