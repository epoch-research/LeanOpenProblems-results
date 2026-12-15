import Submission.Touch
import Submission.Overloads

/-!
# Scope of a row in the offer protocol

Labels in one list can use information from one another only at strictly
increasing stages. So a bounded power of the incidence relation suffices.
-/

noncomputable section
namespace Erdos181.Palette
open Finset Law
variable {K M : ℕ} (p : Palette K) {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (l : I → Fin M ↪ J)

def size (M : ℕ) : ℕ → ℕ
  | 0 => M
  | k+1 => M + M*M*size M k

variable (h : ∀ y, #(bidders l y) ≤ M)

def incidence (h : ∀ y, #(bidders l y) ≤ M) : Scope I J M where
  uses i := univ.map (l i)
  users := bidders l
  spec := by simp [mem_bidders]
  fwd := by simp
  rev := h

def frame (h : ∀ y, #(bidders l y) ≤ M) : (k : ℕ) → Scope I J (size M k)
  | 0 => incidence l h
  | k+1 =>
    let v := incidence l h
    v.union ((v.comp v.flip).comp (frame h k))

def Agree (w z : Seeds K I J) (u : Finset J) : Prop :=
  ∀ y ∈ u, w.1 y = z.1 y ∧ w.2 y = z.2 y

omit [Fintype J] in
lemma own {i : I} (k : ℕ) (a : Fin M) : l i a ∈ (frame l h k).uses i := by
  cases k with
  | zero => exact mem_map.mpr ⟨a,mem_univ _,rfl⟩
  | succ k => exact mem_union_left _ (mem_map.mpr ⟨a,mem_univ _,rfl⟩)

omit [Fintype J] in
lemma share {i j : I} {k : ℕ} (a : Fin M) (hj : j ∈ bidders l (l i a)) :
    (frame l h k).uses j ⊆ (frame l h (k+1)).uses i :=
  fun _ hu ↦ mem_union_right _ (mem_biUnion.mpr
    ⟨j,mem_biUnion.mpr ⟨_,mem_map.mpr ⟨a,mem_univ _,rfl⟩,hj⟩,hu⟩)

omit [Fintype J] in
lemma agree_offers (k : ℕ) {w z : Seeds K I J} {i : I}
    (ha : Agree w z (frame l h k |>.uses i)) (a : Fin M) (s : ℕ) (hs : s ≤ k) :
    offers l w s (l i a) = offers l z s (l i a) := by
  induction k generalizing s i a with
  | zero => have : s = 0 := by omega
            subst s; rfl
  | succ k ih =>
    cases s with
    | zero => rfl
    | succ s =>
      have h₀ := ha _ (own l h (k+1) a)
      have he (j) (hj : j ∈ bidders l (l i a)) (b) :=
        ih (i := j) (fun _ hu ↦ ha _ (share l h a hj hu)) b s (by omega)
      have hpool : pool l (l i a) (offers l w s) = pool l (l i a) (offers l z s) := by
        ext j
        by_cases hj : l i a ∈ univ.map (l j)
        · have hje := he j (mem_filter.mpr ⟨mem_univ _,hj⟩)
          simp only [pool, mem_filter, hje]
        · simp only [pool,mem_filter,hj,false_and]
      have hself := he i ((mem_bidders l).mpr ⟨a,rfl⟩) a
      unfold offers Schedule.vary at hpool hself ⊢
      simp only [Schedule.run, step, h₀, hpool, hself]

omit [Fintype J] in
lemma agree_prev {w z : Seeds K I J} {i : I} (ha : Agree w z ((frame l h (K+1)).uses i))
    (a : Fin M) : prev l w (l i a) = prev l z (l i a) := by
  unfold prev
  rw [(ha _ (own l h _ a)).1]
  ext j
  by_cases hj : l i a ∈ univ.map (l j)
  · have hh : j ∈ bidders l (l i a) := mem_filter.mpr ⟨mem_univ _,hj⟩
    have hje b := agree_offers l h K (i := j) (w := w) (z := z)
      (fun _ hu ↦ ha _ (share l h a hh hu)) b _ (z.1 (l i a)).isLt.le
    simp only [pool, mem_filter, hje]
  · simp only [pool,mem_filter,hj,false_and]

omit [Fintype J] in
lemma agree_ready {w z : Seeds K I J} {i : I} (ha : Agree w z ((frame l h (K+1)).uses i))
    (s : ℕ) : p.ready l w i s ↔ p.ready l z i s := by
  unfold ready ok
  apply forall_congr'
  intro a
  rw [(ha _ (own l h _ a)).1, agree_prev l h ha a, agree_offers l h _ ha a K (by omega)]

omit [Fintype J] in
lemma agree_danger {w z : Seeds K I J} {i : I} (ha : Agree w z ((frame l h (K+2)).uses i)) :
    p.danger l i w ↔ p.danger l i z := by
  have hh (a : Fin M) (j) (hj : j ∈ bidders l (l i a)) :
      Agree w z ((frame l h (K+1)).uses j) := fun _ hu ↦ ha _ (share l h a hj hu)
  by_cases hm : Nonempty (Fin M)
  case neg => simp [danger,ready,not_nonempty_iff.mp hm]
  have self := hh (Classical.choice hm) i ((mem_bidders l).mpr ⟨_,rfl⟩)
  unfold danger overflow ok
  rw [p.agree_ready l h self]
  refine or_congr Iff.rfl ?_
  apply exists_congr
  intro a
  rw [(ha _ (own l h _ a)).1, agree_prev l h self a]
  apply and_congr_right
  intro _
  exact forall_congr' fun j ↦ forall_congr' fun hj ↦
    p.agree_ready l h (hh a j (bid_prev l z _ hj)) _

variable [NeZero M]

omit [Fintype J] in
lemma agree_result {w z : Seeds K I J} {i : I} (ha : Agree w z ((frame l h (K+2)).uses i)) :
    winner l w i = winner l z i ∧ (p.good l w i ↔ p.good l z i) := by
  have hh : Agree w z ((frame l h (K+1)).uses i) :=
    fun _ hu ↦ ha _ (share l h (i := i) 0 ((mem_bidders l).mpr ⟨_,rfl⟩) hu)
  have he : received l w i = received l z i := by
    ext a
    rw [mem_received,mem_received,agree_offers l h _ ha a K (by omega)]
  have h₀ a := (ha _ (own l h _ a)).1
  constructor
  · unfold winner
    simp only [he,h₀]
  · unfold good ok
    simp only [he,h₀,agree_prev l h hh]

end Erdos181.Palette
