import Submission.Proof713.AliasMixTransfer

/-! The forbidden uniform triple test. Its last term is indexed by a bad pair
of possibly coincident alternative joins `(W,K)` and weighted by `cd W K`.
Thus it does not require a pointwise codegree bound, even on the two lines of a socket. -/
open Finset SimpleGraph Function
open scoped Classical
noncomputable section
namespace Erdos713.AliasLow
open Erdos713.Seq
variable {V : Type*} [Fintype V]

def flags (G : SimpleGraph V) : Finset (V × V) := univ.filter fun e => G.Adj e.1 e.2

def evilPair (G : SimpleGraph V) (t : ℕ) : Finset (V × V) :=
  badPairs G ∪ flags G ∪ poor G t ∪ (atyp G ×ˢ univ)

def evil (G : SimpleGraph V) (t : ℕ) : Finset (Three V) :=
  ((evilPair G t ×ˢ (univ : Finset V)).image (fun e => (e.1.1,e.1.2,e.2))) ∪
  (badPairs G).biUnion (fun e => (nbr G e.1 ×ˢ nbr G e.1).image (fun ax => (ax.1,ax.2,e.2))) ∪
  (badPairs G).biUnion (fun e => common G e.1 e.2 ×ˢ (nbr G e.1 ×ˢ nbr G e.2))

lemma evil_spec (G : SimpleGraph V) (t : ℕ) {a x p : V} (h : (a,x,p) ∉ evil G t) :
    ¬bad G a x ∧ ¬G.Adj a x ∧ (a,x) ∉ poor G t ∧ typical G a ∧
    ∀ W ∈ common G a x, ¬bad G W p ∧ ∀ K ∈ common G a p, ¬bad G W K := by
  have hn := not_or.mp (fun hh => h (mem_union.mpr hh))
  have hn' := not_or.mp (fun hh => hn.1 (mem_union.mpr hh))
  have he : (a,x) ∉ evilPair G t := fun e => hn'.1 (mem_image.mpr
    ⟨((a,x),p),mem_product.mpr ⟨e,mem_univ _⟩,rfl⟩)
  unfold evilPair at he
  simp only [mem_union,mem_badPairs,flags,mem_filter,mem_product,atyp,mem_univ,true_and,and_true,
    not_or,not_not] at he
  refine ⟨he.1.1.1,he.1.1.2,he.1.2,he.2,?_⟩
  intro W hW; have ha := mem_nbr.mpr (mem_common.mp hW).1.symm
  have hx := mem_nbr.mpr (mem_common.mp hW).2.symm
  refine ⟨fun hw => hn'.2 (mem_biUnion.mpr ⟨(W,p),mem_badPairs.mpr hw,mem_image.mpr
    ⟨(a,x),mem_product.mpr ⟨ha,hx⟩,rfl⟩⟩),?_⟩
  intro K hK hbad; apply hn.2; exact mem_biUnion.mpr ⟨(W,K),mem_badPairs.mpr hbad,
    mem_product.mpr ⟨mem_common.mpr ⟨(mem_common.mp hW).1.symm,(mem_common.mp hK).1.symm⟩,
    mem_product.mpr ⟨hx,mem_nbr.mpr (mem_common.mp hK).2.symm⟩⟩⟩

/-- Explicit cubic error budget for the tests. -/
def evilBudget (n D L q B : ℕ) := ((11+q*(1+10*L))*B + n*D)*n + 2*D^2*B

lemma evil_card (G : SimpleGraph V) {D t q L : ℕ} (hd : ∀ v, (nbr G v).card ≤ D)
    (hD : D ≤ q*t) (ht : 0 < t) (hL : D^2 ≤ L*nv V) :
    (evil G t).card ≤ evilBudget (nv V) D L q (defect G) := by
  have hf : (flags G).card ≤ nv V * D := by
    have e : (flags G).card = ∑ a, (nbr G a).card := by
      simp only [flags,card_eq_sum_ones,sum_filter,Fintype.sum_prod_type]
      simp [show ∀ a, (univ.filter (G.Adj a)) = nbr G a by intro a; ext; simp]
    rw [e]; simpa [nv] using sum_le_sum (s := univ) fun a _ => hd a
  have hp : (poor G t).card ≤ q*((1+10*L)*defect G) := by
    apply Nat.le_of_mul_le_mul_left (c := t) _ ht
    have h := (poor_bound G hd hL t).trans (Nat.mul_le_mul_right _ hD)
    exact h.trans_eq (by ac_rfl)
  have ep : (evilPair G t).card ≤ (11+q*(1+10*L))*defect G + nv V*D := by
    let A := badPairs G ∪ flags G; let F := A ∪ poor G t
    have h₁ : A.card ≤ _ := card_union_le (badPairs G) (flags G)
    have h₂ : F.card ≤ _ := card_union_le A (poor G t)
    have h₃ : (evilPair G t).card ≤ F.card + (atyp G).card*nv V := by
      simpa [F,A,evilPair,nv] using card_union_le F (atyp G ×ˢ (univ : Finset V))
    nlinarith only [h₁,h₂,h₃,defect_spec G,Nat.zero_le (∑ e ∈ badPairs G, cd G e.1 e.2),atyp_small G,hf,hp]
  let P := (evilPair G t ×ˢ (univ : Finset V)).image (fun e => (e.1.1,e.1.2,e.2))
  let A := (badPairs G).biUnion (fun e => (nbr G e.1 ×ˢ nbr G e.1).image (fun ax => (ax.1,ax.2,e.2)))
  let K := (badPairs G).biUnion (fun e => common G e.1 e.2 ×ˢ (nbr G e.1 ×ˢ nbr G e.2))
  have hP : P.card ≤ (evilPair G t).card*nv V := by
    simpa only [card_product,card_univ,nv] using (card_image_le (s := (evilPair G t) ×ˢ (univ : Finset V)) (f := fun e => (e.1.1,e.1.2,e.2)))
  have hA : A.card ≤ (badPairs G).card * D^2 := calc
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _e ∈ badPairs G, D^2 := sum_le_sum fun e _ => card_image_le.trans (by
      rw [card_product,sq]; exact Nat.mul_le_mul (hd _) (hd _))
    _ = _ := by simp
  have hK : K.card ≤ (∑ e ∈ badPairs G, cd G e.1 e.2)*D^2 := calc
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ e ∈ badPairs G, cd G e.1 e.2 * D^2 := sum_le_sum fun e _ => by
      simp only [card_product,cd,sq]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (hd _) (hd _))
    _ = _ := (sum_mul ..).symm
  have hh : (evil G t).card ≤ (P ∪ A).card + K.card := card_union_le ..
  have h := Nat.mul_le_mul_right (nv V) ep
  have hz := congrArg (·*D^2) (defect_spec G)
  unfold evilBudget; nlinarith only [hh, card_union_le P A,hP,h,hA,hK,hz,Nat.zero_le (D^2 * defect G)]

end Erdos713.AliasLow
