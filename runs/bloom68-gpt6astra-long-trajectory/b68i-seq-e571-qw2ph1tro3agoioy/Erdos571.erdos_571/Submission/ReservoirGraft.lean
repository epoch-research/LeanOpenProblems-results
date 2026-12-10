import Submission.ReservoirSelection

/-!
# A physical anchored graft as an actual graph

The child's port root is identified with one old nonroot `y`. Old roots remain
roots, the other child roots become new shared roots, and child nonroots are
new nonroots. `graft` is the union of the two injectively mapped edge sets.
Nothing is induced, and the old anchor is never a restored child interior.
-/

noncomputable section
open scoped Classical

namespace Erdos571.Reservoir

open SimpleGraph RootedGraph RootedPacking

variable {R N M A V P : Type*}

/-- Include the entire old pattern; no old root is discarded. -/
def oldVertex : R ⊕ N → (R ⊕ M) ⊕ (N ⊕ A)
  | .inl r => .inl (.inl r)
  | .inr n => .inr (.inl n)

theorem oldVertex_injective : Function.Injective (oldVertex (R := R) (N := N) (M := M) (A := A)) := by
  rintro (r | n) (s | k) h <;> simp_all [oldVertex]

def oldEmbedding : (R ⊕ N) ↪ ((R ⊕ M) ⊕ (N ⊕ A)) :=
  ⟨oldVertex, oldVertex_injective⟩

/-- Attach the child port to `y`, keeping precisely its other roots and nonroots. -/
def childVertex (y : N) : Option M ⊕ A → (R ⊕ M) ⊕ (N ⊕ A)
  | .inl none => .inr (.inl y)
  | .inl (some m) => .inl (.inr m)
  | .inr a => .inr (.inr a)

theorem childVertex_injective (y : N) :
    Function.Injective (childVertex (R := R) (M := M) (A := A) y) := by
  rintro (_ | a) (_ | b) h
  · rename_i m k
    cases m <;> cases k <;> simp_all [childVertex]
  · rename_i m
    cases m <;> simp_all [childVertex]
  · rename_i m
    cases m <;> simp_all [childVertex]
  · simpa [childVertex] using h

def childEmbedding (y : N) : (Option M ⊕ A) ↪ ((R ⊕ M) ⊕ (N ⊕ A)) :=
  ⟨childVertex y, childVertex_injective y⟩

/-- The actual union of old edges and child edges at the prescribed port. -/
def graft (F : SimpleGraph (R ⊕ N)) (H : SimpleGraph (Option M ⊕ A)) (y : N) :
    SimpleGraph ((R ⊕ M) ⊕ (N ⊕ A)) :=
  F.map (oldEmbedding (M := M) (A := A)) ⊔ H.map (childEmbedding (R := R) y)

/-- Every old edge is an edge of the actual graft. -/
theorem graft_old_adj {F : SimpleGraph (R ⊕ N)} {H : SimpleGraph (Option M ⊕ A)}
    (y : N) {a b : R ⊕ N} (hab : F.Adj a b) :
    (graft F H y).Adj (oldVertex a) (oldVertex b) := by
  apply Or.inl
  exact (SimpleGraph.map_adj oldEmbedding F _ _).mpr ⟨a, b, hab, rfl, rfl⟩

/-- Every child edge is an edge of the actual graft, including its port edge. -/
theorem graft_child_adj {F : SimpleGraph (R ⊕ N)} {H : SimpleGraph (Option M ⊕ A)}
    (y : N) {a b : Option M ⊕ A} (hab : H.Adj a b) :
    (graft F H y).Adj (childVertex y a) (childVertex y b) := by
  apply Or.inr
  exact (SimpleGraph.map_adj (childEmbedding y) H _ _).mpr ⟨a, b, hab, rfl, rfl⟩

/-- Independent old and child roots remain independent after grafting. -/
theorem graft_rootsIndependent {F : SimpleGraph (R ⊕ N)}
    {H : SimpleGraph (Option M ⊕ A)} (hF : RootsIndependent F)
    (hH : RootsIndependent H) (y : N) : RootsIndependent (graft F H y) := by
  intro r s h
  rcases h with h | h
  · obtain ⟨a, b, hab, ha, hb⟩ := (SimpleGraph.map_adj oldEmbedding F _ _).mp h
    rcases a with a | a <;> rcases b with b | b
    · exact hF a b hab
    · simp [oldEmbedding, oldVertex] at hb
    · simp [oldEmbedding, oldVertex] at ha
    · simp [oldEmbedding, oldVertex] at ha
  · obtain ⟨a, b, hab, ha, hb⟩ := (SimpleGraph.map_adj (childEmbedding y) H _ _).mp h
    rcases a with a | a <;> rcases b with b | b
    · exact hH a b hab
    · simp [childEmbedding, childVertex] at hb
    · simp [childEmbedding, childVertex] at ha
    · simp [childEmbedding, childVertex] at ha

/-- The common root map of the enlarged power. -/
def graftRoots (old : R ⊕ N → V) (block : M → V) : R ⊕ M → V :=
  Sum.elim (fun r => old (.inl r)) block

/-- The four physical roles in one enlarged petal. -/
def graftMap (old : R ⊕ N → V) (block : M → V) (fresh : A → V) :
    (R ⊕ M) ⊕ (N ⊕ A) → V :=
  Sum.elim (graftRoots old block) (Sum.elim (fun n => old (.inr n)) fresh)

@[simp] theorem graftMap_old (old : R ⊕ N → V) (block : M → V) (fresh : A → V)
    (v : R ⊕ N) : graftMap old block fresh (oldVertex v) = old v := by
  cases v <;> rfl

/-- Separation of the three physical pieces implies full injectivity, including
root/nonroot and unequal-role comparisons. -/
theorem graftMap_injective (old : R ⊕ N → V) (block : M → V) (fresh : A → V)
    (hold : Function.Injective old) (hblock : Function.Injective block)
    (hfresh : Function.Injective fresh)
    (hOB : ∀ v m, old v ≠ block m) (hOF : ∀ v a, old v ≠ fresh a)
    (hBF : ∀ m a, block m ≠ fresh a) :
    Function.Injective (graftMap old block fresh) := by
  apply Sum.elim_injective.mpr
  refine ⟨?_, ?_, ?_⟩
  · exact Sum.elim_injective.mpr ⟨hold.comp Sum.inl_injective, hblock,
      fun r m => hOB (.inl r) m⟩
  · exact Sum.elim_injective.mpr ⟨hold.comp Sum.inr_injective, hfresh,
      fun n a => hOF (.inr n) a⟩
  · rintro (r | m) (n | a)
    · intro he
      have h := hold he
      cases h
    · exact hOF (.inl r) a
    · exact (hOB (.inr n) m).symm
    · exact hBF m a

/-- Glue one actual old copy and one actual child copy. Every old target vertex,
not just old roots, is forbidden to the child's nonroots. -/
def graftCopy {F : SimpleGraph (R ⊕ N)} {H : SimpleGraph (Option M ⊕ A)}
    {G : SimpleGraph V} (y : N) (old : Copy F G) (block : M → V)
    (child : Copy H G) (hc : HasRoots child (portRoots (old (.inr y)) block))
    (hblock : Function.Injective block)
    (hOB : ∀ v m, old v ≠ block m)
    (hOF : ∀ v a, old v ≠ child (.inr a)) : Copy (graft F H y) G where
  toHom := {
    toFun := graftMap old block (fun a => child (.inr a))
    map_rel' := by
      have he (v : Option M ⊕ A) :
          graftMap old block (fun a => child (.inr a)) (childVertex y v) = child v := by
        rcases v with (_ | m) | a
        · exact (hc none).symm
        · exact (hc (some m)).symm
        · rfl
      intro v w hvw
      rcases hvw with h | h
      · obtain ⟨a, b, hab, rfl, rfl⟩ := (SimpleGraph.map_adj oldEmbedding F _ _).mp h
        change G.Adj (graftMap old block _ (oldVertex a))
          (graftMap old block _ (oldVertex b))
        rw [graftMap_old, graftMap_old]
        exact old.toHom.map_rel hab
      · obtain ⟨a, b, hab, rfl, rfl⟩ := (SimpleGraph.map_adj (childEmbedding y) H _ _).mp h
        change G.Adj (graftMap old block _ (childVertex y a))
          (graftMap old block _ (childVertex y b))
        rw [he, he]
        exact child.toHom.map_rel hab }
  injective' := graftMap_injective old block (fun a => child (.inr a)) old.injective
    hblock (child.injective.comp Sum.inr_injective) hOB hOF (by
      intro m a he
      have h := child.injective ((hc (some m)).trans he)
      cases h)

@[simp] theorem graftCopy_old {F : SimpleGraph (R ⊕ N)} {H : SimpleGraph (Option M ⊕ A)}
    {G : SimpleGraph V} (y : N) (old : Copy F G) (block : M → V)
    (child : Copy H G) (hc : HasRoots child (portRoots (old (.inr y)) block))
    (hblock : Function.Injective block) (hOB : ∀ v m, old v ≠ block m)
    (hOF : ∀ v a, old v ≠ child (.inr a)) (v : R ⊕ N) :
    graftCopy y old block child hc hblock hOB hOF (oldVertex v) = old v :=
  graftMap_old old block _ v

/-- Include all old vertices of a power in the enlarged power. -/
def oldPowerVertex : R ⊕ (P × N) → (R ⊕ M) ⊕ (P × (N ⊕ A))
  | .inl r => .inl (.inl r)
  | .inr (p, n) => .inr (p, .inl n)

@[simp] theorem card_graft_power [Fintype R] [Fintype N] [Fintype M] [Fintype A]
    [Fintype P] :
    Fintype.card ((R ⊕ M) ⊕ (P × (N ⊕ A))) =
      Fintype.card (R ⊕ (P × N)) + Fintype.card P * Fintype.card A + Fintype.card M := by
  simp only [Fintype.card_sum, Fintype.card_prod]
  ring

end Erdos571.Reservoir
