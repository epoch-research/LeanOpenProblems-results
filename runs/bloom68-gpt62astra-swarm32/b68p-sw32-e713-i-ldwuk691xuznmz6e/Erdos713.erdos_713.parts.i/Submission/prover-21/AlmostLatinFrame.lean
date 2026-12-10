import Submission.AlmostLatinPad
import Submission.W6Adapter
/-! # Clean graph tables as framed, linear incidence tables -/

noncomputable section
open Finset Function SimpleGraph.TripartiteFromTriangles
open scoped BigOperators Classical
namespace Erdos713.AlmostLatin

variable {P L : Type*} [Fintype P] [Fintype L] [Nonempty L]

abbrev Axis (R : P → L → Prop) (o : P) (f : Triple L) (i : Fin 3) :=
  ↥(coords R o (vec f i))

def lab (R : P → L → Prop) (o : P) (f : Triple L) (i : Fin 3) (t : table R o f) : Axis R o f i :=
  ⟨vec t.1.2 i, entry_coords t.property i⟩

def tripleEmb (R : P → L → Prop) (o : P) (f : Triple L) :
    table R o f ↪ Axis R o f 0 × Axis R o f 1 × Axis R o f 2 where
  toFun t := (lab R o f 0 t, lab R o f 1 t, lab R o f 2 t)
  inj' := by
    intro t t' ht
    apply Subtype.ext (pair_inj R o f (i:=0) (j:=1) (by decide) t.property t'.property ?_)
    exact Prod.ext (congrArg (fun s ↦ (s.1:P)) ht)
      (congrArg (fun s ↦ (s.2.1:P)) ht)

/-- Table with coordinates in three actual, disjoint axis classes. -/
def rawTable (R : P → L → Prop) (o : P) (f : Triple L) : Finset (Axis R o f 0 × Axis R o f 1 × Axis R o f 2) :=
  univ.map (tripleEmb R o f)

@[simp] lemma card_rawTable (R : P → L → Prop) (o : P) (f : Triple L) :
    (rawTable R o f).card = (table R o f).card := by simp [rawTable]

def rowEquiv (R : P → L → Prop) (o : P) (f : Triple L) : table R o f ≃ rawTable R o f :=
  Equiv.ofBijective (fun t ↦ ⟨tripleEmb R o f t, mem_map.mpr ⟨t, mem_univ _, rfl⟩⟩)
    ⟨fun _ _ h ↦ (tripleEmb R o f).injective (congrArg Subtype.val h),
     fun t ↦ by obtain ⟨a,_,ha⟩ := mem_map.mp t.property; exact ⟨a,Subtype.ext ha⟩⟩

lemma row_xy {R : P → L → Prop} {o : P} {f : Triple L} {i j : Fin 3}
    (hij : i ≠ j) {a b : table R o f}
    (hi : lab R o f i a = lab R o f i b) (hj : lab R o f j a = lab R o f j b) : a=b :=
  Subtype.ext (pair_inj R o f hij a.property b.property (Prod.ext (congrArg Subtype.val hi) (congrArg Subtype.val hj)))

instance rawTable_linear (R : P → L → Prop) (o : P) (f : Triple L) : ExplicitDisjoint (rawTable R o f) where
  inj₀ := by
    intro x y z x' hx hx'
    obtain ⟨a,_,ha⟩ := mem_map.mp hx
    obtain ⟨b,_,hb⟩ := mem_map.mp hx'
    have h := row_xy (i:=1) (j:=2) (by decide) (Eq.trans (congrArg (·.2.1) ha) (congrArg (·.2.1) hb).symm)
      (Eq.trans (congrArg (·.2.2) ha) (congrArg (·.2.2) hb).symm)
    subst b; exact congrArg Prod.fst (ha.symm.trans hb)
  inj₁ := by
    intro x y z y' hx hx'
    obtain ⟨a,_,ha⟩ := mem_map.mp hx
    obtain ⟨b,_,hb⟩ := mem_map.mp hx'
    have h := row_xy (i:=0) (j:=2) (by decide) (Eq.trans (congrArg Prod.fst ha) (congrArg Prod.fst hb).symm)
      (Eq.trans (congrArg (·.2.2) ha) (congrArg (·.2.2) hb).symm)
    subst b; exact congrArg (·.2.1) (ha.symm.trans hb)
  inj₂ := by
    intro x y z z' hx hx'
    obtain ⟨a,_,ha⟩ := mem_map.mp hx
    obtain ⟨b,_,hb⟩ := mem_map.mp hx'
    have h := row_xy (i:=0) (j:=1) (by decide) (Eq.trans (congrArg Prod.fst ha) (congrArg Prod.fst hb).symm)
      (Eq.trans (congrArg (·.2.1) ha) (congrArg (·.2.1) hb).symm)
    subst b; exact congrArg (·.2.2) (ha.symm.trans hb)

/-- The sharp table really is framed inside the trimmed incidence relation. It stays
framed after restoring arbitrarily many incidences. -/
def cleanFrame {R R' : P → L → Prop} {o : P} {f : Triple L} (h : (table R o f).Nonempty)
    (hmono : ∀ x a, R x a → R' x a) : W6Table.Frame R' (rawTable R o f) := by
  let I := Axis R o f
  let inv := (rowEquiv R o f).symm
  have X (i : Fin 3) (x : I i) : o ≠ (x:P) := (mem_filter.mp x.property).2.1.1
  have A (i j : Fin 3) (hij : i ≠ j) (x : I i) (y : I j) : (x:P) ≠ y := by
    intro he
    exact hij ((table_proper h).1 ((mem_filter.mp x.property).2.2.symm.trans <| (by rw [he]; exact (mem_filter.mp y.property).2.2)))
  have H (i : Fin 3) (x : I i) : R (x:P) (vec f i) := by
    exact (mem_nh (R:=flip R)).mp (mem_filter.mp x.property).1
  let p : Unit ⊕ I 0 ⊕ I 1 ⊕ I 2 → P := Sum.elim (fun _ ↦ o) (Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val))
  have hp : Injective p := by
    refine Injective.sumElim (fun _ _ _ ↦ rfl) (Injective.sumElim Subtype.val_injective
      (Injective.sumElim Subtype.val_injective Subtype.val_injective (A 1 2 (by decide))) ?_) ?_
    · rintro x (y|z)
      · exact A 0 1 (by decide) x y
      · exact A 0 2 (by decide) x z
    · rintro _ (x|y|z)
      · exact X 0 x
      · exact X 1 y
      · exact X 2 z
  let l : Fin 3 ⊕ ↥(rawTable R o f) → L := Sum.elim (vec f) (fun t ↦ (inv t).1.1)
  have hl : Injective l := by
    apply Injective.sumElim (table_proper h).1
    · intro t u htu
      exact inv.injective (Subtype.ext (support_inj R o f (inv t).property (inv u).property htu))
    · intro i t
      exact (row_entry (inv t).property i).2.2.2.1
  refine ⟨⟨p,hp⟩, ⟨l,hl⟩, fun i ↦ hmono _ _ ((table_proper h).2 i),
    fun x ↦ hmono _ _ (H 0 x), fun y ↦ hmono _ _ (H 1 y), fun z ↦ hmono _ _ (H 2 z), ?_⟩
  intro z
  have hiz := (rowEquiv R o f).apply_symm_apply z
  have hi0 : (vec (inv z).1.2 0 : P) = z.1.1 := congrArg (fun t ↦ (t.1.1:P)) hiz
  have hi1 : (vec (inv z).1.2 1 : P) = z.1.2.1 := congrArg (fun t ↦ (t.1.2.1:P)) hiz
  have hi2 : (vec (inv z).1.2 2 : P) = z.1.2.2 := congrArg (fun t ↦ (t.1.2.2:P)) hiz
  change R' (z.1.1 : P) (inv z).1.1 ∧ R' (z.1.2.1 : P) (inv z).1.1 ∧ R' (z.1.2.2 : P) (inv z).1.1
  exact ⟨hmono _ _ (hi0 ▸ (row_entry (inv z).property 0).1),
    hmono _ _ (hi1 ▸ (row_entry (inv z).property 1).1),hmono _ _ (hi2 ▸ (row_entry (inv z).property 2).1)⟩

end Erdos713.AlmostLatin
