import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fin.Embedding

/-!
.                                                   

                                                                                      
                                                                                    
                                                                                     
                                                                          

                                                                                    
                                                                                        
                                                                                      
                                                                                         
                                                                                        
-/

namespace DependGrid

open Finset MvPolynomial
open scoped Classical

noncomputable section

variable {σ τ K : Type*}

/-- .                                                                                  
                                                               -/
def ProjectionRelations [CommSemiring K] (E : Finset (σ → K)) (r D : ℕ) : Prop :=
  ∀ j : Fin r ↪ σ, ∃ p : MvPolynomial (Fin r) K,
    p ≠ 0 ∧ p.totalDegree ≤ D ∧ ∀ x ∈ E, eval (x ∘ j) p = 0

/-- .                                                                -/
theorem ProjectionRelations.project [CommSemiring K] [DecidableEq (τ → K)]
    {E : Finset (σ → K)} {r D : ℕ} (H : ProjectionRelations E r D) (j : τ ↪ σ) :
    ProjectionRelations (E.image (fun x ↦ x ∘ j)) r D := by
  intro f
  obtain ⟨p, hp, hd, hz⟩ := H (f.trans j)
  refine ⟨p, hp, hd, fun y hy ↦ ?_⟩
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  exact hz x hx

/-- .                                                                               -/
theorem ProjectionRelations.of_card_lt [CommSemiring K] [Fintype σ] (E : Finset (σ → K))
    {r D : ℕ} (hr : Fintype.card σ < r) : ProjectionRelations E r D := by
  intro j
  have hj : r ≤ Fintype.card σ := by simpa using Fintype.card_le_of_embedding j
  exact (hr.not_ge hj).elim

private lemma empty_of_arity_zero [CommSemiring K] {E : Finset (σ → K)} {D : ℕ}
    (H : ProjectionRelations E 0 D) : E = ∅ := by
  obtain ⟨p, hp, -, hz⟩ := H (.ofIsEmpty (α := Fin 0) (β := σ))
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  have h := hz x hx
  rw [p.eq_C_of_isEmpty, eval_C] at h
  exact hp (by rw [p.eq_C_of_isEmpty, h, map_zero])

/-- .                                                                             
                                                                  -/
private lemma relation_on_large_fibers [CommRing K] [IsDomain K] {r : ℕ}
    (p : MvPolynomial (Fin (r + 1)) K) (hp : p ≠ 0) :
    ∃ q : MvPolynomial (Fin r) K, q ≠ 0 ∧ q.totalDegree ≤ p.totalDegree ∧
      ∀ (y : Fin r → K) (A : Finset K), p.totalDegree < A.card →
        (∀ a ∈ A, eval (Fin.cons a y) p = 0) → eval y q = 0 := by
  let P := MvPolynomial.finSuccEquiv K r p
  have hP : P ≠ 0 := (MvPolynomial.finSuccEquiv K r).map_ne_zero_iff.mpr hp
  have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  refine ⟨P.leadingCoeff, hlc, ?_, ?_⟩
  · exact (Nat.le_add_right _ _).trans (totalDegree_coeff_finSuccEquiv_add_le p P.natDegree hlc)
  · intro y A hcard hzero
    have hdeg : (P.map (eval y)).natDegree ≤ p.totalDegree := calc
      _ ≤ P.natDegree := Polynomial.natDegree_map_le
      _ = p.degreeOf 0 := natDegree_finSuccEquiv p
      _ ≤ _ := degreeOf_le_totalDegree p 0
    have hmap : P.map (eval y) = 0 :=
      Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ A
        (fun a ha ↦ (eval_eq_eval_mv_eval' y a p).symm.trans (hzero a ha))
        (hdeg.trans_lt hcard)
    rw [Polynomial.leadingCoeff, ← Polynomial.coeff_map, hmap, Polynomial.coeff_zero]

section Fibers

variable {α : Type*} [DecidableEq α] {n : ℕ}

private def tails (E : Finset (Fin (n + 1) → α)) : Finset (Fin n → α) :=
  E.image (fun x ↦ Fin.tail x)

private def heads (E : Finset (Fin (n + 1) → α)) (y : Fin n → α) : Finset α :=
  (E.filter (fun x ↦ Fin.tail x = y)).image (fun x ↦ x 0)

private def largeTails (E : Finset (Fin (n + 1) → α)) (D : ℕ) : Finset (Fin n → α) :=
  (tails E).filter (fun y ↦ D < (heads E y).card)

private lemma cons_mem_of_mem_heads {E : Finset (Fin (n + 1) → α)} {y : Fin n → α} {a : α}
    (ha : a ∈ heads E y) : Fin.cons a y ∈ E := by
  obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
  obtain ⟨hxE, htail⟩ := mem_filter.mp hx
  rw [← htail, Fin.cons_self_tail]
  exact hxE

private lemma card_heads (E : Finset (Fin (n + 1) → α)) (y : Fin n → α) :
    (heads E y).card = (E.filter (fun x ↦ Fin.tail x = y)).card := by
  apply card_image_of_injOn
  intro x hx z hz h
  change x 0 = z 0 at h
  rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail z, (mem_filter.mp hx).2, (mem_filter.mp hz).2, h]

/-- .                                                                     -/
private lemma card_le_split (E : Finset (Fin (n + 1) → α)) (D S : ℕ)
    (hS : (E.image (fun x ↦ x 0)).card ≤ S) :
    E.card ≤ D * (tails E).card + S * (largeTails E D).card := by
  calc
    E.card = ∑ y ∈ tails E, (heads E y).card := by
      simp only [card_heads, tails]
      exact card_eq_sum_card_image _ E
    _ ≤ ∑ y ∈ tails E, (D + if D < (heads E y).card then S else 0) := by
      refine sum_le_sum fun y _ ↦ ?_
      split_ifs with h
      · have hle : (heads E y).card ≤ S :=
          (card_le_card (image_subset_image (filter_subset _ E))).trans hS
        exact hle.trans (Nat.le_add_left ..)
      · simpa using le_of_not_gt h
    _ = _ := by simp [sum_add_distrib, sum_ite, largeTails, mul_comm]

end Fibers

/-- .                                                                                -/
private def prepend {r n : ℕ} (j : Fin r ↪ Fin n) : Fin (r + 1) ↪ Fin (n + 1) where
  toFun := Fin.cons 0 (Fin.succ ∘ j)
  inj' := Fin.cons_injective_of_injective (by rintro ⟨i, hi⟩; exact Fin.succ_ne_zero _ hi)
    ((Fin.succ_injective n).comp j.injective)

private lemma largeTails_relations [CommRing K] [IsDomain K] [DecidableEq K] {n r D : ℕ}
    {E : Finset (Fin (n + 1) → K)} (H : ProjectionRelations E (r + 1) D) :
    ProjectionRelations (largeTails E D) r D := by
  intro j
  obtain ⟨p, hp, hd, hz⟩ := H (prepend j)
  obtain ⟨q, hq, hdeg, hcoeff⟩ := relation_on_large_fibers p hp
  refine ⟨q, hq, hdeg.trans hd, fun y hy ↦ ?_⟩
  apply hcoeff (y ∘ j) (heads E y) (hd.trans_lt (mem_filter.mp hy).2)
  intro a ha
  have hcomp : (Fin.cons a y) ∘ prepend j = Fin.cons a (y ∘ j) := by
    funext i
    cases i using Fin.cases <;> simp [prepend, Function.comp_def]
  rw [← hcomp]
  exact hz _ (cons_mem_of_mem_heads ha)

--                                                                       
--                                                                     
private def weight (S : ℕ) : ℕ → ℕ
  | 0 => 0
  | h + 1 => (S + 1) ^ h

private lemma mul_weight_le (S r : ℕ) : S * weight S r ≤ weight S (r + 1) := by
  cases r with
  | zero => simp [weight]
  | succ k =>
    simpa only [weight, pow_succ'] using Nat.mul_le_mul_right ((S + 1) ^ k) (Nat.le_succ S)

private lemma card_le_fin [CommRing K] [IsDomain K] [DecidableEq K] (n r D S : ℕ)
    (E : Finset (Fin n → K))
    (hS : ∀ i, (E.image (fun x ↦ x i)).card ≤ S) (H : ProjectionRelations E r D) :
    E.card ≤ (D + 1) ^ n * weight S r := by
  induction n generalizing r with
  | zero =>
    cases r with
    | zero => simp [empty_of_arity_zero H]
    | succ h =>
      simpa only [pow_zero, one_mul, weight] using
        (card_le_one_of_subsingleton E).trans (Nat.one_le_pow' h S)
  | succ n ih =>
    cases r with
    | zero => simp [empty_of_arity_zero H]
    | succ h =>
      have hT (i : Fin n) : ((tails E).image (fun y ↦ y i)).card ≤ S := by
        rw [tails, image_image]
        exact hS i.succ
      have hB (i : Fin n) : ((largeTails E D).image (fun y ↦ y i)).card ≤ S :=
        (card_le_card (image_subset_image (filter_subset _ (tails E)))).trans (hT i)
      have weak := ih (h + 1) (tails E) hT (H.project (Fin.succEmb n))
      have strong := ih h (largeTails E D) hB (largeTails_relations H)
      calc
        E.card ≤ _ := card_le_split E D S (hS 0)
        _ ≤ D * ((D + 1) ^ n * weight S (h + 1)) + S * ((D + 1) ^ n * weight S h) :=
          Nat.add_le_add (Nat.mul_le_mul_left D weak) (Nat.mul_le_mul_left S strong)
        _ ≤ D * ((D + 1) ^ n * weight S (h + 1)) + (D + 1) ^ n * weight S (h + 1) := by
          rw [Nat.mul_left_comm S]
          exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (mul_weight_le S h)) _
        _ = _ := by rw [pow_succ', mul_assoc, add_mul, one_mul]

/-- .                                                                                      
                                                                                          
                                                                     

                                                                                           
                                                                                         
                                                              -/
theorem card_le_of_projection_relations [CommRing K] [IsDomain K] [DecidableEq K] [Fintype σ]
    (E : Finset (σ → K)) {S h D : ℕ} (hS : ∀ i, (E.image (fun x ↦ x i)).card ≤ S)
    (H : ProjectionRelations E (h + 1) D) :
    E.card ≤ (D + 1) ^ Fintype.card σ * (S + 1) ^ h := by
  let j := (Fintype.equivFin σ).symm
  have hsize (i : Fin (Fintype.card σ)) :
      ((E.image (fun x ↦ x ∘ j)).image (fun y ↦ y i)).card ≤ S := by
    rw [image_image]
    exact hS (j i)
  have bound := card_le_fin _ (h + 1) D S _ hsize (H.project j.toEmbedding)
  rwa [card_image_of_injective E j.surjective.injective_comp_right] at bound

/-- .                                                                                 -/
theorem card_le_of_mem_coordinate_sets [CommRing K] [IsDomain K] [Fintype σ]
    (E : Finset (σ → K)) (A : σ → Finset K) {S h D : ℕ} (hA : ∀ i, (A i).card ≤ S)
    (hmem : ∀ x ∈ E, ∀ i, x i ∈ A i) (H : ProjectionRelations E (h + 1) D) :
    E.card ≤ (D + 1) ^ Fintype.card σ * (S + 1) ^ h := by
  apply card_le_of_projection_relations E _ H
  intro i
  exact (card_le_card (image_subset_iff.mpr (fun x hx ↦ hmem x hx i))).trans (hA i)

/-- .                                                                           -/
theorem card_le_of_unary_relations [CommRing K] [IsDomain K] [Fintype σ]
    (E : Finset (σ → K)) {D : ℕ} (H : ProjectionRelations E 1 D) :
    E.card ≤ (D + 1) ^ Fintype.card σ := by
  have hS (i : σ) : (E.image (fun x ↦ x i)).card ≤ E.card := card_image_le
  simpa using card_le_of_projection_relations (h := 0) E hS H

/-- .                                                                                 -/
example (A : Finset ℚ) :
    (A.image (fun a (_ : Fin 2) ↦ a)).card ≤ 4 * (A.card + 1) := by
  let E := A.image (fun a (_ : Fin 2) ↦ a)
  have hmem : ∀ x ∈ E, ∀ i, x i ∈ A := by
    intro x hx i
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    exact ha
  have H : ProjectionRelations E (1 + 1) 1 := by
    intro j
    refine ⟨X 0 - X 1, sub_ne_zero.mpr (X_injective.ne (by decide : (0 : Fin 2) ≠ 1)), ?_, ?_⟩
    · exact (totalDegree_sub _ _).trans (by simp)
    · intro x hx
      obtain ⟨a, _, rfl⟩ := mem_image.mp hx
      simp [Function.comp_def]
  simpa only [Fintype.card_fin, pow_one, show (1 + 1 : ℕ) ^ 2 = 4 by decide] using
    card_le_of_mem_coordinate_sets E (fun _ ↦ A) (fun _ ↦ le_rfl) hmem H

end

end DependGrid
