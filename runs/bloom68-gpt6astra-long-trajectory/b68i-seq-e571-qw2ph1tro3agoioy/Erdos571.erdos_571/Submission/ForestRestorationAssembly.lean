import Submission.ForestRestorationSelection

/-!
# Assemble several restored inputs into the actual rooted target power

The target nonroots are explicitly partitioned into moving core roles `D` and
input interior roles `Σ i, Ni i`. Input roots attach to fixed final roots or
moving ports. The edge-cover certificate records actual target edges; it does
not assert a copy, a probability bound, or an extremal estimate.

All final roots are included in the injective frame, hence folded anchors are
avoided by every restored interior just like all other final roots.
-/

noncomputable section
open scoped Classical

namespace Erdos571.ForestRestoration
open Finset SimpleGraph RootedPacking RootedGraph

variable {R D I V : Type*} {Ri Ni : I → Type*}

/-- Include the final roots and moving roles in the target. -/
def coreVertex (x : R ⊕ D) : R ⊕ (D ⊕ Sigma Ni) :=
  Sum.elim Sum.inl (fun d => Sum.inr (Sum.inl d)) x

/-- Include an input, with its consumed and retained roots at the recorded ports. -/
def inputVertex (attach : ∀ i, Ri i → R ⊕ D) (i : I) (x : Ri i ⊕ Ni i) : R ⊕ (D ⊕ Sigma Ni) :=
  Sum.elim (fun r => coreVertex (attach i r)) (fun a => Sum.inr (Sum.inr ⟨i,a⟩)) x

/-- Every target edge belongs to the core frame or to an actual input pattern. -/
def EdgesCovered (T : SimpleGraph (R ⊕ (D ⊕ Sigma Ni)))
    (Fi : ∀ i, SimpleGraph (Ri i ⊕ Ni i)) (attach : ∀ i, Ri i → R ⊕ D) : Prop :=
  ∀ x y, T.Adj x y →
    (∃ a b : R ⊕ D, coreVertex a = x ∧ coreVertex b = y) ∨
    ∃ i, ∃ a b : Ri i ⊕ Ni i, inputVertex attach i a = x ∧
      inputVertex attach i b = y ∧ (Fi i).Adj a b

/-- Assemble the vertex function, without any source-witness identifications. -/
def assembleMap {Fi : ∀ i, SimpleGraph (Ri i ⊕ Ni i)} {G : SimpleGraph V}
    (s : R ⊕ D → V) (c : ∀ i, Copy (Fi i) G) : R ⊕ (D ⊕ Sigma Ni) → V :=
  Sum.elim s (fun z : Sigma Ni => c z.1 (.inr z.2)) ∘ (Equiv.sumAssoc R D (Sigma Ni)).symm

@[simp] theorem assembleMap_core {Fi : ∀ i, SimpleGraph (Ri i ⊕ Ni i)} {G : SimpleGraph V}
    (s : R ⊕ D → V) (c : ∀ i, Copy (Fi i) G) (x : R ⊕ D) :
    assembleMap s c (coreVertex x) = s x := by cases x <;> rfl

theorem assembleMap_input {Fi : ∀ i, SimpleGraph (Ri i ⊕ Ni i)} {G : SimpleGraph V}
    (s : R ⊕ D → V) (c : ∀ i, Copy (Fi i) G) (attach : ∀ i, Ri i → R ⊕ D)
    (hc : ∀ i, HasRoots (c i) (s ∘ attach i)) (i : I) (x : Ri i ⊕ Ni i) :
    assembleMap s c (inputVertex attach i x) = c i x := by
  cases x with
  | inl r => exact (assembleMap_core s c (attach i r)).trans (hc i r).symm
  | inr a => rfl

/-- Physical disjointness across ALL input roles makes the assembled vertex map
injective. Nonroots avoid the full frame, including its final-root positions. -/
theorem assembleMap_injective {Fi : ∀ i, SimpleGraph (Ri i ⊕ Ni i)} {G : SimpleGraph V}
    (s : R ⊕ D → V) (hs : Function.Injective s) (c : ∀ i, Copy (Fi i) G)
    (hd : Pairwise (fun i j => Disjoint (nonrootImage (c i)) (nonrootImage (c j))))
    (havoid : ∀ i, Disjoint (nonrootImage (c i)) (Set.range s)) :
    Function.Injective (assembleMap s c) := by
  have hi : Function.Injective (fun z : Sigma Ni => c z.1 (.inr z.2)) := by
    rintro ⟨i,a⟩ ⟨j,b⟩ he
    by_cases hij : i = j
    · subst j
      exact congrArg (Sigma.mk i) (Sum.inr_injective ((c i).injective he))
    · exact (Set.disjoint_left.mp (hd hij) ⟨a,rfl⟩ ⟨b,he.symm⟩).elim
  have hcross (x : R ⊕ D) (z : Sigma Ni) : s x ≠ c z.1 (.inr z.2) := by
    intro he
    exact Set.disjoint_left.mp (havoid z.1) ⟨z.2,rfl⟩ ⟨x,he⟩
  exact (Sum.elim_injective.mpr ⟨hs, hi, hcross⟩).comp (Equiv.sumAssoc R D (Sigma Ni)).symm.injective

/-- Actual target copy, using a local adjacency certificate for the core and
the already selected injective input copies for every other edge. -/
def assembleCopy {T : SimpleGraph (R ⊕ (D ⊕ Sigma Ni))}
    {Fi : ∀ i, SimpleGraph (Ri i ⊕ Ni i)} {G : SimpleGraph V}
    (attach : ∀ i, Ri i → R ⊕ D) (hedges : EdgesCovered T Fi attach)
    (s : R ⊕ D → V) (hs : Function.Injective s)
    (hcore : ∀ a b, T.Adj (coreVertex a) (coreVertex b) → G.Adj (s a) (s b))
    (c : ∀ i, Copy (Fi i) G) (hc : ∀ i, HasRoots (c i) (s ∘ attach i))
    (hd : Pairwise (fun i j => Disjoint (nonrootImage (c i)) (nonrootImage (c j))))
    (havoid : ∀ i, Disjoint (nonrootImage (c i)) (Set.range s)) : Copy T G where
  toHom := {
    toFun := assembleMap s c
    map_rel' := by
      intro x y hxy
      rcases hedges x y hxy with ⟨a,b,rfl,rfl⟩ | ⟨i,a,b,rfl,rfl,hab⟩
      · simpa only [assembleMap_core] using hcore a b hxy
      · rw [assembleMap_input s c attach hc i a, assembleMap_input s c attach hc i b]
        exact (c i).toHom.map_rel hab }
  injective' := assembleMap_injective s hs c hd havoid

/-- Restrict the common power frame to one petal. -/
def frameMap {t : ℕ} (s : R ⊕ (Fin t × D) → V) (j : Fin t) : R ⊕ D → V :=
  Sum.elim (fun r => s (.inl r)) (fun d => s (.inr (j,d)))

theorem frameMap_injective {t : ℕ} {s : R ⊕ (Fin t × D) → V} (hs : Function.Injective s)
    (j : Fin t) : Function.Injective (frameMap s j) := by
  rintro (r | a) (r' | b) he
  · exact congrArg Sum.inl (Sum.inl_injective (hs he))
  · cases hs he
  · cases hs he
  · exact congrArg Sum.inr (congrArg Prod.snd (Sum.inr_injective (hs he)))

variable [Fintype R] [Fintype D] [Fintype I]
  [∀ i, Fintype (Ri i)] [∀ i, Fintype (Ni i)]

/-- Simultaneously restore ALL petals of ALL inputs. The threshold is exactly
`a(T)t-a_i+R(T)-r_i+1`, with `a(T)=|D|+Σ a_i`. The host need not be finite. -/
theorem restore_power {T : SimpleGraph (R ⊕ (D ⊕ Sigma Ni))}
    {Fi : ∀ i, SimpleGraph (Ri i ⊕ Ni i)} {G : SimpleGraph V}
    (attach : ∀ i, Ri i → R ⊕ D) (ha : ∀ i, Function.Injective (attach i))
    (hedges : EdgesCovered T Fi attach) {t : ℕ}
    (s : R ⊕ (Fin t × D) → V) (hs : Function.Injective s)
    (hcore : ∀ j a b, T.Adj (coreVertex a) (coreVertex b) →
      G.Adj (frameMap s j a) (frameMap s j b))
    (hamp : ∀ j : Fin t × I, Ample (Fi j.2) G (frameMap s j.1 ∘ attach j.2)
      (inputBudget (Fintype.card D + ∑ i, Fintype.card (Ni i)) t
        (Fintype.card (Ni j.2)) (Fintype.card R) (Fintype.card (Ri j.2)))) :
    HasRootedPower T G (fun r => s (.inl r)) t := by
  let S := univ.image s
  have hS : S.card ≤ t * Fintype.card D + Fintype.card R := by
    rw [card_image_of_injective _ hs, card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  have hframe (j : Fin t) (x : R ⊕ D) : frameMap s j x ∈ S := by
    cases x with
    | inl r => exact mem_image.mpr ⟨.inl r, mem_univ _, rfl⟩
    | inr a => exact mem_image.mpr ⟨.inr (j,a), mem_univ _, rfl⟩
  obtain ⟨c, hc, hd, havoid⟩ := select_multi_input G Fi t (Fintype.card D) (Fintype.card R) S
    (fun j => frameMap s j.1 ∘ attach j.2)
    (fun j => (frameMap_injective hs j.1).comp (ha j.2))
    (fun j r => hframe j.1 (attach j.2 r)) hS hamp
  have havoid' (j : Fin t) (i : I) :
      Disjoint (nonrootImage (c (j,i))) (Set.range (frameMap s j)) := by
    apply (havoid (j,i)).mono_right
    rintro v ⟨x,rfl⟩
    exact hframe j x
  let petals (j : Fin t) : Copy T G :=
    assembleCopy attach hedges (frameMap s j) (frameMap_injective hs j) (hcore j)
      (fun i => c (j,i)) (fun i => hc (j,i))
      (fun i k hik => hd (fun he => hik (congrArg Prod.snd he))) (havoid' j)
  have hroots : ∀ j, HasRoots (petals j) (fun r => s (.inl r)) := by intro j r; rfl
  have hsep (j : Fin t) (i : I) (a : Ni i) (x : R ⊕ (Fin t × D)) :
      c (j,i) (.inr a) ≠ s x := by
    intro he
    apply Set.disjoint_left.mp (havoid (j,i)) ⟨a,rfl⟩
    change c (j,i) (.inr a) ∈ S
    rw [he]
    exact mem_image.mpr ⟨x,mem_univ _,rfl⟩
  have hdisj : InternallyDisjoint petals := by
    apply (internallyDisjoint_iff _).mpr
    intro j k hjk a b he
    rcases a with a | ⟨i,a⟩ <;> rcases b with b | ⟨l,b⟩
    · exact hjk (congrArg Prod.fst (Sum.inr_injective (hs he)))
    · exact hsep k l b (.inr (j,a)) he.symm
    · exact hsep j i a (.inr (k,b)) he
    · change c (j,i) (.inr a) = c (k,l) (.inr b) at he
      have hdi : Disjoint (nonrootImage (c (j,i))) (nonrootImage (c (k,l))) :=
        hd (fun h => hjk (congrArg Prod.fst h))
      exact Set.disjoint_left.mp hdi ⟨a,rfl⟩ ⟨b,he.symm⟩
  exact (show Ample T G (fun r => s (.inl r)) t from ⟨petals, hroots, hdisj⟩).hasRootedPower
    (hs.comp Sum.inl_injective)

/-- A selected family of moving forests cannot physically pack `t` cores in a
`T^t`-free host when all the recorded inputs have the restoration budget. -/
theorem no_core_packing {C : Type*} {T : SimpleGraph (R ⊕ (D ⊕ Sigma Ni))}
    {Fi : ∀ i, SimpleGraph (Ri i ⊕ Ni i)} {G : SimpleGraph V}
    (attach : ∀ i, Ri i → R ⊕ D) (ha : ∀ i, Function.Injective (attach i))
    (hedges : EdgesCovered T Fi attach) {t : ℕ} (hfree : (power T (Fin t)).Free G)
    (roots : R → V) (hroots : Function.Injective roots) (x : C → D → V)
    (hx : ∀ c, Function.Injective (Sum.elim roots (x c)))
    (hcore : ∀ c a b, T.Adj (coreVertex a) (coreVertex b) →
      G.Adj (Sum.elim roots (x c) a) (Sum.elim roots (x c) b))
    (hamp : ∀ c i, Ample (Fi i) G (Sum.elim roots (x c) ∘ attach i)
      (inputBudget (Fintype.card D + ∑ i, Fintype.card (Ni i)) t
        (Fintype.card (Ni i)) (Fintype.card R) (Fintype.card (Ri i)))) :
    ¬HasPacking (fun c => Set.range (x c)) t := by
  rintro ⟨cs, hcs⟩
  let s : R ⊕ (Fin t × D) → V := Sum.elim roots (fun z => x (cs z.1) z.2)
  have hs : Function.Injective s := by
    rintro (r | ⟨j,a⟩) (r' | ⟨k,b⟩) he
    · exact congrArg Sum.inl (hroots he)
    · have hz : (Sum.inl r : R ⊕ D) = .inr b := hx (cs k) he
      cases hz
    · have hz : (Sum.inr a : R ⊕ D) = .inl r' := hx (cs j) he
      cases hz
    · by_cases hjk : j = k
      · subst k
        have hab : a = b := Sum.inr_injective (hx (cs j) he)
        subst b
        rfl
      · exact (Set.disjoint_left.mp (hcs hjk) ⟨a,rfl⟩ ⟨b,he.symm⟩).elim
  have hfm (j : Fin t) : frameMap s j = Sum.elim roots (x (cs j)) := by
    funext a
    cases a <;> rfl
  obtain ⟨f, _⟩ := restore_power attach ha hedges s hs
    (fun j a b hab => by simpa only [hfm] using hcore (cs j) a b hab)
    (fun j => by simpa only [hfm] using hamp (cs j.1) j.2)
  exact hfree ⟨f⟩

end Erdos571.ForestRestoration
