import Submission.Pattern
import Submission.BalanceSigns

/-!
## Rounding the patterns

For each row (outside vertex) there are two matchings `A i`, `B i` with
union a cycle `C i`. Partition the rows into two classes. Rows in the first
class *supply* `A i` and *request* `C i`. Rows in the second class only
supply `B i`. Hence the discrepancy of supply and demand at each pair only
depends on `B`. Choose the signs to bound this discrepancy, then trim some
requests and allocate the supplies. An allocation is a wiring: each edge of
a requested cycle is to be routed through its assigned outside vertex.
-/
namespace EG
open Finset
variable {V : Type*} [DecidableEq V]

namespace Wiring
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Bounds on both the shortage and the excess at each column. -/
lemma columns {Y D : Finset α} {A B : α → Finset β} {e : β} {m : ℕ}
    (h : ∀ i ∈ Y, Disjoint (A i) (B i)) (hd : D ⊆ Y)
    (d : (col (Y \ D) B e).card ≤ (col D B e).card + m ∧
         (col D B e).card ≤ (col (Y \ D) B e).card + m) :
    let C := fun i => A i ∪ B i
    let M := fun i => if i ∈ D then A i else B i
    (col Y M e).card ≤ (col D C e).card + m ∧
    (col D C e).card ≤ (col Y M e).card + m := by
  intro C M
  have e₁ : col D C e = col D A e ∪ col D B e := by
    ext i
    simp [C]; tauto
  have e₂ : col Y M e = col D A e ∪ col (Y \ D) B e := by
    ext i
    by_cases hi : i ∈ D
    · simp [M,hi,hd hi]
    · simp [M,hi]
  have d₁ : Disjoint (col D A e) (col D B e) := by
    rw [disjoint_left]
    intro i hi hj
    exact disjoint_left.mp (h i (hd (mem_col.mp hi).1)) (mem_col.mp hi).2 (mem_col.mp hj).2
  have d₂ : Disjoint (col D A e) (col (Y \ D) B e) := by
    rw [disjoint_left]
    intro i hi hj
    exact (mem_sdiff.mp (mem_col.mp hj).1).2 (mem_col.mp hi).1
  rw [e₁,e₂,card_union_of_disjoint d₁,card_union_of_disjoint d₂]
  omega

/-- The total number of supplied pairs is at most the number requested after
trimming, plus two error terms (excess and trimming). -/
lemma total {Y D R : Finset α} {P : Finset β} {M C : α → Finset β} {k m : ℕ}
    (hd : D ⊆ Y) (hr : R ⊆ D)
    (sup : ∀ i ∈ Y, M i ⊆ P) (req : ∀ i ∈ Y, C i ⊆ P)
    (bound : ∀ i ∈ Y, (C i).card ≤ k)
    (ex : ∀ e ∈ P, (col Y M e).card ≤ (col D C e).card + m)
    (tr : D.card ≤ R.card + P.card * (k+m)) :
    ∑ i ∈ Y, (M i).card ≤ (∑ i ∈ R, (C i).card) + P.card*(k+m)*k + P.card*m := by
  have s : (D \ R).card ≤ P.card * (k+m) := by
    have := card_sdiff_add_card_eq_card hr; omega
  have loss : ∑ i ∈ D \ R, (C i).card ≤ P.card * (k+m) * k := by
    calc
      _ ≤ ∑ _i ∈ D \ R, k := sum_le_sum fun i hi => bound i (hd (mem_sdiff.mp hi).1)
      _ = _ := sum_const_nat (m := k) fun _ _ => rfl
      _ ≤ _ := Nat.mul_le_mul_right _ s
  calc
    _ = ∑ e ∈ P, (col Y M e).card := (sum_cols sup).symm
    _ ≤ ∑ e ∈ P, ((col D C e).card + m) := sum_le_sum ex
    _ = (∑ i ∈ D, (C i).card) + P.card*m := by
      rw [sum_add_distrib, sum_cols (C := C) (I := D) (fun i hi => req i (hd hi)),
        sum_const_nat (m := m) fun _ _ => rfl]
    _ ≤ _ := by rw [← sum_sdiff hr]; omega
end Wiring

/-- Pair assignments that can be used simultaneously in all rows of `R`. -/
structure Wired (N : V → Finset V) (Y R : Finset V) (C : V → ES V)
    (f : V → Sym2 V → V) : Prop where
  supply : ∀ i ∈ R, ∀ e ∈ C i, f i e ∈ Y ∧ e.toFinset ⊆ N (f i e)
  row : ∀ i ∈ R, Set.InjOn (f i) (C i)
  sep : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → ∀ e ∈ C i, ∀ d ∈ C j,
    f i e = f j d → Disjoint e.toFinset d.toFinset

lemma On.pair_sub {E : ES V} {X : Finset V} (g : On E X) {e} (h : e ∈ E) : e.toFinset ⊆ X := by
  induction e with | _ a b =>
    rw [Sym2.toFinset_mk_eq]; exact insert_subset (g.left h) (singleton_subset_iff.mpr (g.right h))

lemma wire [Nonempty V] {N : V → Finset V} {Y : Finset V} {A B : V → ES V}
    {P : ES V} {k m : ℕ} (p : ∀ i ∈ Y, Pattern (N i) (A i) (B i))
    (req : ∀ i ∈ Y, A i ∪ B i ⊆ P) (sz : ∀ i ∈ Y, (A i ∪ B i).card ≤ k)
    (h : Y.card * P.card ≤ m^2) :
    let C := fun i => A i ∪ B i
    ∃ R ⊆ Y, ∃ f, Wired N Y R C f ∧
      ∑ y ∈ Y, (N y).card ≤ 2 * ((∑ i ∈ R, (C i).card) + P.card*(k+m)*k + P.card*m)
        + Y.card*3 := by
  intro C
  obtain ⟨D,hd,sign⟩ := sign_rows B Y P h
  let M (i : V) := if i ∈ D then A i else B i
  have facts (i : V) (hi : i ∈ Y) : M i ⊆ C i ∧ Pairs (M i) ∧ (N i).card ≤ 2*(M i).card + 3 := by
    have t := p i hi
    by_cases he : i ∈ D
    · rw [show M i = A i from if_pos he]
      exact ⟨subset_union_left,t.left,t.size⟩
    · rw [show M i = B i from if_neg he]
      exact ⟨subset_union_right,t.right,t.eq ▸ t.size⟩
  have co : ∀ e ∈ P, (col Y M e).card ≤ (col D C e).card + m ∧
      (col D C e).card ≤ (col Y M e).card + m :=
    fun e he => Wiring.columns (fun i hi => (p i hi).sep) hd (sign e he)
  obtain ⟨R,hr,tr,slack⟩ := trim (col Y M) (C := C) (I := D) (fun i hi => req i (hd hi))
    (fun e he => (co e he).2) k
  have ry := hr.trans hd
  obtain ⟨f,supply,row,inj⟩ := allocate (col Y M) (C := C) (fun i hi => sz i (ry hi)) slack
  refine ⟨R,ry,f,⟨?_,row,?_⟩,?_⟩
  · intro i hi e he
    obtain ⟨hy,hm⟩ := mem_col.mp (supply i hi e he)
    exact ⟨hy,(p _ hy).on.pair_sub ((facts _ hy).1 hm)⟩
  · intro i hi j hj ne e he d hd eq
    obtain ⟨hy,hm⟩ := mem_col.mp (supply i hi e he)
    have hd' := (mem_col.mp (supply j hj d hd)).2
    rw [← eq] at hd'
    have ed : e ≠ d := by
      rintro rfl
      exact ne (inj e (mem_col.mpr ⟨hi,he⟩) (mem_col.mpr ⟨hj,hd⟩) eq)
    exact (facts _ hy).2.1 hm hd' ed
  · have t := Wiring.total (M := M) (C := C) hd hr
      (fun i hi => (facts i hi).1.trans (req i hi)) req sz (fun e he => (co e he).1) tr
    calc
      _ ≤ ∑ y ∈ Y, (2 * (M y).card + 3) := sum_le_sum fun y hy => (facts y hy).2.2
      _ ≤ _ := by
        rw [sum_add_distrib,← mul_sum,sum_const_nat (m := 3) fun _ _ => rfl]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left _ t) _
end EG
