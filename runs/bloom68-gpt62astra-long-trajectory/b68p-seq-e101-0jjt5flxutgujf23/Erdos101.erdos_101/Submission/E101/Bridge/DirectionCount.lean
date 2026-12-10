import Mathlib

/-! # Two counts on the assigned rows, without completing their relation

A value is popular if it occurs on a linear number of rows. Once the
*whole* difference set is linear in size, choose a popular vector for each
direction meeting the popular rows. Its entire fiber has that direction.
-/
namespace E101.Bridge.Direction
open Finset Function
open scoped Classical
noncomputable section
variable {ι D V : Type*}

/-- Pruning values of a single function on the given rows. `J` allows the
list of values (e.g. all differences) to cost a constant times `n`. -/
theorem popular_rows (P : Finset ι) (v : ι → V) {k J n : ℕ} (hJ : 0 < J)
    (width : (P.image v).card ≤ J*n) (mass : n*n ≤ k*P.card) :
    let f w := (P.filter fun p => v p = w).card
    n*n ≤ (2*k)*(P.filter fun p => n ≤ (2*k*J)*f (v p)).card := by
  let f w := (P.filter fun p => v p = w).card
  let good w := n ≤ (2*k*J)*f w
  let bad := (P.image v).filter fun w => ¬good w
  have cnt : (P.filter fun p => ¬good (v p)).card = ∑ w ∈ bad, f w := by
    rw [sum_card_fiberwise_eq_card_filter P bad v]
    congr 1; ext p; simp [bad]; intro hp _; exact ⟨p,hp,rfl⟩
  have small : (2*k)*(P.filter fun p => ¬good (v p)).card ≤ n*n := by
    apply Nat.le_of_mul_le_mul_left (c := J) _ hJ
    calc
      _ = ∑ w ∈ bad, (2*k*J)*f w := by rw [cnt,←mul_sum]; ring
      _ ≤ ∑ _ ∈ bad, n := sum_le_sum fun _ hw => (lt_of_not_ge (mem_filter.mp hw).2).le
      _ ≤ _ := by simpa [mul_assoc] using (Nat.mul_le_mul_right n ((card_filter_le ..).trans width))
  have split := P.card_filter_add_card_filter_not fun p => good (v p)
  have sum : (2*k)*(P.filter fun p => good (v p)).card + (2*k)*(P.filter fun p => ¬good (v p)).card = 2*(k*P.card) := by rw [←mul_add,split,mul_assoc]
  change n*n ≤ (2*k)*(P.filter fun p => good (v p)).card
  omega

/-- A linear cap per value forces a linear number of distinct values. -/
theorem many_values (P : Finset ι) (d : ι → D) {k n : ℕ} (hn : 0 < n) (mass : n*n ≤ k*P.card)
    (cap : ∀ u ∈ P.image d, (P.filter fun p => d p = u).card ≤ n) : n ≤ k*(P.image d).card := by
  apply Nat.le_of_mul_le_mul_right (c := n) _ hn
  calc
    _ ≤ k*P.card := mass
    _ = k*∑ u ∈ P.image d, (P.filter fun p => d p = u).card := congrArg (k*·) (card_eq_sum_card_fiberwise fun _ => mem_image_of_mem d)
    _ ≤ k*∑ _ ∈ P.image d, n := Nat.mul_le_mul_left _ (sum_le_sum cap)
    _ = _ := by simp [mul_assoc]

/-- Pick **one** vector for each used direction, privately by direction, on
quadratically many of the original rows. No scale or vector is prescribed
on unused keys. -/
theorem private_values (P : Finset ι) (d : ι → D) (v : ι → V) [Nonempty V] {k J n : ℕ}
    (hn : 0 < n) (hJ : 0 < J) (mass : n*n ≤ k*P.card) (width : (P.image v).card ≤ J*n)
    (cap : ∀ u, (P.filter fun p => d p = u).card ≤ n)
    (key : ∀ p ∈ P, ∀ q ∈ P, v p = v q → d p = d q) :
    ∃ S ⊆ P, ∃ length : D → V, n*n ≤ ((2*k)*(2*k*J))*S.card ∧ ∀ p ∈ S, v p = length (d p) := by
  let f w := (P.filter fun p => v p = w).card
  let E := P.filter fun p => n ≤ (2*k*J)*f (v p)
  have e : n*n ≤ (2*k)*E.card := popular_rows P v hJ width mass
  have sub : E ⊆ P := filter_subset ..
  have enough := many_values E d hn e (fun u _ => (card_le_card (filter_subset_filter _ sub)).trans (cap u))
  let D' := E.image d
  let atKey (u : D') := (mem_image.mp u.property).choose
  have atData (u : D') : atKey u ∈ E ∧ d (atKey u) = u.val := (mem_image.mp u.property).choose_spec
  let length (u : D) := if h : u ∈ D' then v (atKey ⟨u,h⟩) else Classical.ofNonempty
  let S := P.filter fun p => v p = length (d p)
  have rows (u) (hu : u ∈ D') : n ≤ (2*k*J)*(S.filter fun p => d p = u).card := by
    let i := atKey ⟨u,hu⟩
    obtain ⟨hi,he⟩ := atData ⟨u,hu⟩
    apply (mem_filter.mp hi).2.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
    intro p hp
    obtain ⟨hp,hv⟩ := mem_filter.mp hp
    have eqn : d p = u := (key p hp i (sub hi) hv).trans he
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hp,by rw [eqn]; simpa only [length,dif_pos hu] using hv⟩,eqn⟩
  have sum : D'.card*n ≤ (2*k*J)*S.card := calc
    _ = ∑ _ ∈ D', n := by simp
    _ ≤ ∑ u ∈ D', (2*k*J)*(S.filter fun p => d p = u).card := sum_le_sum rows
    _ ≤ _ := by rw [←mul_sum,sum_card_fiberwise_eq_card_filter S D' d]; exact Nat.mul_le_mul_left _ (card_filter_le ..)
  refine ⟨S,filter_subset ..,length,?_,fun _ h => (mem_filter.mp h).2⟩
  calc n*n ≤ ((2*k)*D'.card)*n := Nat.mul_le_mul_right n enough
       _ = (2*k)*(D'.card*n) := by ring
       _ ≤ (2*k)*((2*k*J)*S.card) := Nat.mul_le_mul_left _ sum
       _ = _ := by ring

end
end E101.Bridge.Direction
