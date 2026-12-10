import Mathlib

/-! # Counting literal output sets of a product of sparse local lookups

The decoder enumerates an arbitrary public menu of primitive records (macro indices,
pads, repeats, full volatile coordinates, etc.). Only the *local lookup address*, not
this menu, indexes a stable factor's observation table. The root rank is retained, even
when two actual roots have the same observations. `emit` may inspect the whole table,
for example to reject a two-root row with coincident left or right colors.
-/
set_option autoImplicit false
noncomputable section
namespace E66ProfileCode
open Finset

variable {I V H N Key : Type*} {P R O : I → Type*}

/-- A fixed-length row with a canonically chosen ordering of the actual witnesses.
Two equal observations are not conflated when testing a collision in `emit`. -/
def row {α β : Type*} (s : Finset α) (f : α → β) {b : ℕ} (j : Fin b) : Option β :=
  if hj : j.val<s.card then some (f (s.equivFin.symm ⟨j.val,hj⟩)) else none

theorem row_spec {α β : Type*} (s : Finset α) (f : α → β) {b : ℕ} (hb : s.card≤b) (y : β) :
    (∃ j : Fin b, row s f j = some y) ↔ ∃ x∈s, f x=y := by
  classical
  constructor
  · rintro ⟨j,hj⟩
    unfold row at hj
    split at hj
    · rename_i h
      exact ⟨_,(s.equivFin.symm ⟨j.val,h⟩).property,Option.some_inj.mp hj⟩
    · contradiction
  · rintro ⟨x,hx,rfl⟩
    let i := s.equivFin ⟨x,hx⟩
    refine ⟨⟨i.val,i.isLt.trans_le hb⟩,?_⟩
    rw [row,dif_pos i.isLt]
    change some (f (s.equivFin.symm (s.equivFin ⟨x,hx⟩))) = some (f x)
    rw [Equiv.symm_apply_apply]

abbrev Table (P O : I → Type*) (b : I → ℕ) := (i : I) → P i → Fin (b i) → Option (O i)

def observe (b : I → ℕ) (roots : (i : I) → P i → Finset (R i))
    (obs : (i : I) → P i → R i → O i) : Table P O b := fun i p ↦ row (roots i p) (obs i p)

/-- Uncoded existential join on the original root spaces `R i`. This is a literal
union of finite sets, not a list of multiplicities, expectations, or graph isomorphism types. -/
def join [Fintype I] (menu : Finset V) (addr : V → (i : I) → P i)
    (roots : (i : I) → P i → Finset (R i)) (obs : (i : I) → P i → R i → O i)
    (emit : V → ((i : I) → O i) → Finset Key) : Finset Key := by
  classical
  exact menu.biUnion fun v ↦
    (Fintype.piFinset (fun i ↦ roots i (addr v i))).biUnion fun x ↦
      emit v (fun i ↦ obs i (addr v i) (x i))

/-- Set of observations in a table row *for enumeration*. The full row is still
available for a goodness/collision test. -/
def entries {β : Type*} {b : ℕ} (r : Fin b → Option β) : Finset β := by
  classical exact univ.biUnion fun i ↦ (r i).toFinset

@[simp] theorem mem_entries {β : Type*} {b : ℕ} {r : Fin b → Option β} {x : β} :
    x∈entries r ↔ ∃ j, r j = some x := by
  classical simp [entries,Option.mem_def]

/-- One code is used even when `addr v i` for different i requests unrelated local
poses. There is no enumeration of all global carries in the size of a single table. -/
def decode [Fintype I] {b : I → ℕ} (menu : Finset V) (addr : V → (i : I) → P i)
    (t : Table P O b) (emit : V → ((i : I) → O i) → Finset Key) : Finset Key := by
  classical
  exact menu.biUnion fun v ↦
    (Fintype.piFinset (fun i ↦ entries (t i (addr v i)))).biUnion (emit v)

theorem join_eq_decode [Fintype I] (menu : Finset V) (addr : V → (i : I) → P i)
    (b : I → ℕ) (roots : (i : I) → P i → Finset (R i)) (obs : (i : I) → P i → R i → O i)
    (hb : ∀ i p, (roots i p).card ≤ b i) (emit : V → ((i : I) → O i) → Finset Key) :
    join menu addr roots obs emit = decode menu addr (observe b roots obs) emit := by
  classical
  ext k
  simp only [join,decode,mem_biUnion,Fintype.mem_piFinset,mem_entries,observe,row_spec _ _ (hb _ _)]
  constructor
  · rintro ⟨v,hv,x,hx,hk⟩
    exact ⟨v,hv,fun i ↦ obs i (addr v i) (x i),fun i ↦ ⟨x i,hx i,rfl⟩,hk⟩
  · rintro ⟨v,hv,y,hy,hk⟩
    choose x hx he using hy
    exact ⟨v,hv,x,hx,by simpa only [he] using hk⟩

/-- **Product coding bound.** Headers only cost their observed image size; arbitrary
fixed external tables/functions used by `menu`, `addr`, `emit` cost nothing. The
output can in particular be a set of ordered pairs of natural coin keys. -/
theorem card_joins [Fintype I] [∀ i, Fintype (P i)] [∀ i, Fintype (O i)]
    [DecidableEq Key] [DecidableEq H]
    (band : Finset N) (head : N → H) (menu : H → Finset V) (addr : H → V → (i : I) → P i)
    (b : I → ℕ) (roots : N → (i : I) → P i → Finset (R i))
    (obs : N → (i : I) → P i → R i → O i) (hb : ∀ n∈band, ∀ i p, (roots n i p).card ≤ b i)
    (emit : H → Table P O b → V → ((i : I) → O i) → Finset Key) :
    (band.image (fun n ↦ join (menu (head n)) (addr (head n)) (roots n) (obs n)
      (emit (head n) (observe b (roots n) (obs n))))).card ≤
      (band.image head).card * ∏ i, ((Fintype.card (O i)+1) ^ b i) ^ Fintype.card (P i) := by
  classical
  let D (z : H × Table P O b) := decode (menu z.1) (addr z.1) z.2 (emit z.1 z.2)
  refine (card_le_card (t := (((band.image head) ×ˢ (univ : Finset (Table P O b))).image D)) ?_).trans
    (card_image_le.trans ?_)
  · apply image_subset_iff.mpr
    intro n hn
    refine mem_image.mpr ⟨(head n,observe b (roots n) (obs n)),by simp [mem_image_of_mem head hn],?_⟩
    exact (join_eq_decode _ _ _ _ _ (hb n hn) _).symm
  · rw [card_product,card_univ]
    change _ * Fintype.card ((i : I) → P i → Fin (b i) → Option (O i)) ≤ _
    simp only [Fintype.card_pi,Fintype.card_option,Fintype.card_fin,prod_const,card_univ]
    exact le_rfl

/-- Join a bounded menu of epoch-pair charts. A *union of their actual key sets*
has at most the product of their respective profile counts. -/
theorem card_combine [Fintype I] [DecidableEq Key] [∀ i, DecidableEq (O i)]
    (band : Finset N) (out : (i : I) → N → O i) (combine : ((i : I) → O i) → Key) :
    (band.image (fun n ↦ combine (fun i ↦ out i n))).card ≤ ∏ i, (band.image (out i)).card := by
  classical
  refine (card_le_card (t := (Fintype.piFinset (fun i ↦ band.image (out i))).image combine) ?_).trans
    (card_image_le.trans (Fintype.card_piFinset _).le)
  apply image_subset_iff.mpr
  intro n hn
  exact mem_image.mpr ⟨_,Fintype.mem_piFinset.mpr (fun i ↦ mem_image_of_mem _ hn),rfl⟩

end E66ProfileCode
