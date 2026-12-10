import Submission.E713.QuotCount

open SimpleGraph Finset
open scoped Classical BigOperators

noncomputable section
namespace E713.Port.Quotient

variable {V : Type*}

/-- Enumerate actual clusters and then the four actual vertices in each cluster. -/
def block (K : Finset (Finset V)) (u : Fin K.card) : Finset V := K.equivFin.symm u

theorem block_mem (K : Finset (Finset V)) (u : Fin K.card) : block K u ∈ K :=
  (K.equivFin.symm u).property

theorem block_inj (K : Finset (Finset V)) : Function.Injective (block K) :=
  Subtype.val_injective.comp K.equivFin.symm.injective

def slots {K : Finset (Finset V)} (h4 : ∀ S ∈ K, S.card = 4) (u : Fin K.card) :
    Fin 4 ≃ ↥(block K u) := (equivFinOfCardEq (h4 _ (block_mem K u))).symm

def fullGraph (G : SimpleGraph V) (K : Finset (Finset V)) (h4 : ∀ S ∈ K, S.card = 4) :
    SimpleGraph (Fin K.card) where
  Adj u v := Full G (block K u) (block K v)
  symm := ⟨fun _ _ h => full_flip h⟩
  loopless := ⟨fun u h => by
    let x := slots h4 u 0
    exact G.irrefl (h x x.property x x.property)⟩

theorem block_sum (K : Finset (Finset V)) (f : Finset V → ℕ) :
    ∑ u, f (block K u) = ∑ S ∈ K, f S :=
  (K.equivFin.symm.sum_comp (fun S => f S.val)).trans (sum_coe_sort K f)

theorem fullGraph_darts (G : SimpleGraph V) (K : Finset (Finset V)) (h4 : ∀ S ∈ K, S.card = 4) :
    Darts (fullGraph G K h4) = fullCount G K := by
  calc Darts (fullGraph G K h4) = ∑ u, ∑ v, bit (fullGraph G K h4) u v :=
         sum_congr rfl (fun u _ => degree_bit (fullGraph G K h4) u)
    _ = ∑ u, ∑ T ∈ K, if Full G (block K u) T then 1 else 0 :=
         sum_congr rfl (fun u _ => block_sum K (fun T => if Full G (block K u) T then 1 else 0))
    _ = _ := block_sum K (fun S => ∑ T ∈ K, if Full G S T then 1 else 0)

def slotMap {K : Finset (Finset V)} (h4 : ∀ S ∈ K, S.card = 4) (x : Fin K.card × Fin 4) : V :=
  slots h4 x.1 x.2

theorem slotMap_inj {K : Finset (Finset V)} (h4 : ∀ S ∈ K, S.card = 4)
    (hd : (K : Set (Finset V)).PairwiseDisjoint id) : Function.Injective (slotMap h4) := by
  rintro ⟨u,j⟩ ⟨v,k⟩ h
  have he : u = v := by
    by_contra hne
    have hs : Disjoint (block K u) (block K v) :=
      hd (block_mem K u) (block_mem K v) (fun e => hne (block_inj K e))
    exact (disjoint_iff_ne.mp hs _ (slots h4 u j).property _ (slots h4 v k).property) h
  subst v; congr 1
  exact (slots h4 u).injective (Subtype.ext h)

/-- The homomorphism into the original graph is injective, not just a block count. -/
def fullCopy (G : SimpleGraph V) (K : Finset (Finset V)) (h4 : ∀ S ∈ K, S.card = 4)
    (hd : (K : Set (Finset V)).PairwiseDisjoint id) : Copy (Blow4 (fullGraph G K h4)) G :=
  ⟨⟨slotMap h4, fun {x y} h => h _ (slots h4 x.1 x.2).property _ (slots h4 y.1 y.2).property⟩,
   slotMap_inj h4 hd⟩

theorem covered_card [DecidableEq V] (K : Finset (Finset V)) (h4 : ∀ S ∈ K, S.card = 4)
    (hd : (K : Set (Finset V)).PairwiseDisjoint id) :
    (K.biUnion id).card = 4 * K.card := by
  calc _ = ∑ S ∈ K, S.card := card_biUnion hd
    _ = ∑ _S ∈ K, 4 := sum_congr rfl h4
    _ = _ := by simp [Nat.mul_comm]

end E713.Port.Quotient
