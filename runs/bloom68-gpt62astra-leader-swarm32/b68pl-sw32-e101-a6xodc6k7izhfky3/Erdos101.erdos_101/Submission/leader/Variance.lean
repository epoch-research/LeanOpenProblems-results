import Submission.PacketDefs

/-! # Exact variance under a two-packet split

For a fixed source row, each child is weighted by the cardinality of its
opposite part if it contains the row, and by zero otherwise. The total weight
and the total weighted rate are respectively the parent opposite size and the
parent degree. These counting identities include empty parts.
-/

namespace Erdos101.Packet
open Finset CompGeo Prune1
noncomputable section

variable {A E C : Type*}

private theorem sum_filter_card {B D : Type*} [DecidableEq D] [Fintype D]
    (s : Finset B) (f : B → D) : (∑ d, (s.filter fun b => f b = d).card) = s.card :=
  (card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)).symm

/-- A supported system with an empty opposite part has zero degree in every row. -/
private theorem card_mul_rate [DecidableEq A] {v : E → Fin 4 → A} {S : Fin 4 → Finset A}
    {T : Finset E} (hs : Supported v T S) (i l : Fin 4) (x : A) :
    (S l).card * rate v S T i l x = (degree v T i x : ℝ) := by
  by_cases hz : (S l).card = 0
  · have he : S l = ∅ := card_eq_zero.mp hz
    have ht : T = ∅ := eq_empty_iff_forall_notMem.mpr fun e h => by
      simpa [he] using hs e h l
    simp [ht, rate, degree]
  · rw [rate, mul_comm, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hz)]

private theorem sum_subdegree [DecidableEq A] [DecidableEq C] [Fintype C]
    (v : E → Fin 4 → A) (T : Finset E) (c : Fin 4 → A → C) (i : Fin 4) (x : A) :
    (∑ d : C × C, degree v (subedges v T c d) i x) = degree v T i x := by
  calc
    _ = ∑ d : C × C, ((T.filter fun e => v e i = x).filter fun e => colorPair v c e = d).card := by
      refine sum_congr rfl fun d _ => ?_
      unfold degree subedges
      rw [filter_comm]
    _ = _ := sum_filter_card _ _

private def rowWeight [DecidableEq A] [DecidableEq C] (S : Fin 4 → Finset A)
    (c : Fin 4 → A → C) (i l : Fin 4) (x : A) (d : C × C) : ℝ :=
  if x ∈ subpart S c d i then (subpart S c d l).card else 0

/-- Fixing the source color leaves exactly one copy of each opposite color. -/
private theorem sum_which [DecidableEq C] [Fintype C] (k : Bool) (I : C) (f : C → ℝ) :
    (∑ d : C × C, if I = which d k then f (which d (!k)) else 0) = ∑ J, f J := by
  cases k <;> simp [Fintype.sum_prod_type, sum_ite_irrel]

private theorem sum_rowWeight [DecidableEq A] [DecidableEq C] [Fintype C]
    (S : Fin 4 → Finset A) (c : Fin 4 → A → C) (k j h : Bool) (x : A) (hx : x ∈ S (slot k j)) :
    (∑ d, rowWeight S c (slot k j) (slot (!k) h) x d) = ((S (slot (!k) h)).card : ℝ) := by
  calc
    _ = ∑ J, ((cell S c (slot (!k) h) J).card : ℝ) := by
      simpa only [rowWeight, subpart, packetOf_slot, cell, mem_filter, hx, true_and] using
        sum_which k (c (slot k j) x) (fun J => ((cell S c (slot (!k) h) J).card : ℝ))
    _ = _ := by exact_mod_cast sum_filter_card (S (slot (!k) h)) (c (slot (!k) h))

private theorem rowWeight_mul_rate [DecidableEq A] [DecidableEq C]
    {v : E → Fin 4 → A} {S : Fin 4 → Finset A} {T : Finset E} {c : Fin 4 → A → C} {N K : ℕ}
    (hs : Supported v T S) (sp : Split S T v N K c) (i l : Fin 4) (x : A) (d : C × C) :
    rowWeight S c i l x d * rate v (subpart S c d) (subedges v T c d) i l x =
      (degree v (subedges v T c d) i x : ℝ) := by
  have hd := sub_support hs sp d
  by_cases hx : x ∈ subpart S c d i
  · rw [rowWeight, if_pos hx]
    exact card_mul_rate hd i l x
  · have hz : degree v (subedges v T c d) i x = 0 :=
      card_eq_zero.mpr <| filter_eq_empty_iff.mpr fun {e} he heq => hx (heq ▸ hd e he i)
    simp [rowWeight, hx, hz]

private theorem weighted_variance {D : Type*} [Fintype D] (w y : D → ℝ) (n q : ℝ)
    (hw : ∑ d, w d = n) (hy : ∑ d, w d * y d = n * q) :
    (∑ d, w d * (y d)^2) = n * q^2 + ∑ d, w d * (y d - q)^2 := by
  have expand (d) : w d * (y d - q)^2 = w d * (y d)^2 - (w d * y d) * (2*q) + w d * q^2 := by ring
  simp only [expand, sum_add_distrib, sum_sub_distrib, ← sum_mul, hw, hy]
  ring

private theorem row_variance [DecidableEq A] [DecidableEq C] [Fintype C]
    {v : E → Fin 4 → A} {S : Fin 4 → Finset A} {T : Finset E} {c : Fin 4 → A → C} {N K : ℕ}
    (hs : Supported v T S) (sp : Split S T v N K c) (k j h : Bool) (x : A) (hx : x ∈ S (slot k j)) :
    let i := slot k j
    let l := slot (!k) h
    let w := rowWeight S c i l x
    let y := fun d => rate v (subpart S c d) (subedges v T c d) i l x
    let q := rate v S T i l x
    (∑ d, w d * (y d)^2) = (S l).card * q^2 + ∑ d, w d * (y d - q)^2 := by
  dsimp only
  apply weighted_variance _ _ _ _ (sum_rowWeight S c k j h x hx)
  simp_rw [rowWeight_mul_rate hs sp, card_mul_rate hs]
  exact_mod_cast sum_subdegree v T c (slot k j) x

/-- Change the order from children then child rows to parent rows then children.
The indicator in `rowWeight` extends each child-row sum by zero. -/
private theorem sum_weighted_rows [DecidableEq A] [DecidableEq C] [Fintype C]
    (S : Fin 4 → Finset A) (c : Fin 4 → A → C) (i l : Fin 4) (F : C × C → A → ℝ) :
    (∑ d, (subpart S c d l).card * ∑ x ∈ subpart S c d i, F d x) =
      ∑ x ∈ S i, ∑ d, rowWeight S c i l x d * F d x := by
  calc
    _ = ∑ d, ∑ x ∈ S i, rowWeight S c i l x d * F d x := by
      refine sum_congr rfl fun d _ => ?_
      rw [mul_sum]
      calc
        _ = ∑ x ∈ subpart S c d i, rowWeight S c i l x d * F d x :=
          sum_congr rfl fun x hx => by simp [rowWeight, hx]
        _ = _ := sum_subset (filter_subset _ _) fun x _ hx => by simp [rowWeight, hx]
    _ = _ := sum_comm

private theorem energy_split [DecidableEq A] [DecidableEq C] [Fintype C]
    {v : E → Fin 4 → A} {S : Fin 4 → Finset A} {T : Finset E} {c : Fin 4 → A → C} {N K : ℕ}
    (hs : Supported v T S) (sp : Split S T v N K c) (k j h : Bool) :
    (∑ d, energy v (subpart S c d) (subedges v T c d) (slot k j) (slot (!k) h)) =
      energy v S T (slot k j) (slot (!k) h) + ∑ d, term v S T c d (slot k j) (slot (!k) h) := by
  let i := slot k j
  let l := slot (!k) h
  let w := rowWeight S c i l
  let y := fun d => rate v (subpart S c d) (subedges v T c d) i l
  let q := rate v S T i l
  calc
    _ = ∑ x ∈ S i, ∑ d, w x d * (y d x)^2 := sum_weighted_rows S c i l (fun d x => (y d x)^2)
    _ = ∑ x ∈ S i, ((S l).card * (q x)^2 + ∑ d, w x d * (y d x - q x)^2) :=
      sum_congr rfl fun x hx => row_variance hs sp k j h x hx
    _ = _ := by
      rw [sum_add_distrib]
      exact congrArg₂ (· + ·) (mul_sum (S i) (fun x => (q x)^2) ((S l).card : ℝ)).symm
        (sum_weighted_rows S c i l (fun d x => (y d x - q x)^2)).symm

private theorem sum_shadows {D : Type*} [Fintype D] (F : D → Bool → Bool → Bool → ℝ) :
    (∑ d, ∑ k, ∑ j, ∑ h, F d k j h) = ∑ k, ∑ j, ∑ h, ∑ d, F d k j h := by
  calc
    _ = ∑ k, ∑ d, ∑ j, ∑ h, F d k j h := sum_comm
    _ = _ := sum_congr rfl fun k _ => by
      calc
        _ = ∑ j, ∑ d, ∑ h, F d k j h := sum_comm
        _ = _ := sum_congr rfl fun _ _ => sum_comm

/-- The children's mass is conserved, and the increment in their total score
is exactly the average of the weighted squared changes in the eight shadows. -/
theorem score_split [DecidableEq A] [DecidableEq C] [Fintype C] (v : E → Fin 4 → A)
    (S : Fin 4 → Finset A) (T : Finset E) (c : Fin 4 → A → C) {N K : ℕ}
    (hs : Supported v T S) (sp : Split S T v N K c) :
    (∑ d : C × C, score v (subpart S c d) (subedges v T c d)) =
      score v S T + totalGain v S T c / 8 := by
  let f d k j h := energy v (subpart S c d) (subedges v T c d) (slot k j) (slot (!k) h)
  let e k j h := energy v S T (slot k j) (slot (!k) h)
  let z d k j h := term v S T c d (slot k j) (slot (!k) h)
  have he k j h : (∑ d, f d k j h) = e k j h + ∑ d, z d k j h := energy_split hs sp k j h
  have henergy : (∑ d, ∑ k, ∑ j, ∑ h, f d k j h) =
      (∑ k, ∑ j, ∑ h, e k j h) + ∑ d, ∑ k, ∑ j, ∑ h, z d k j h := by
    rw [sum_shadows f, sum_shadows z]
    simp only [he, sum_add_distrib]
  have hcard : (∑ d : C × C, ((subedges v T c d).card : ℝ)) = T.card := by
    exact_mod_cast sum_filter_card T (colorPair v c)
  change (∑ d, (((subedges v T c d).card : ℝ) + (∑ k, ∑ j, ∑ h, f d k j h) / 8)) =
    ((T.card : ℝ) + (∑ k, ∑ j, ∑ h, e k j h) / 8) + (∑ d, ∑ k, ∑ j, ∑ h, z d k j h) / 8
  rw [sum_add_distrib, hcard, ← sum_div, henergy, add_div, add_assoc]

end
end Erdos101.Packet


