import Submission.HeavyAPI

/-!
# Counting extensions of a prescribed window in a walk

The bound applies to walks (no injectivity assumption) and includes windows of length zero.
Peeling a vertex off either end of a sequence gives at most `D` choices over each fiber.
-/

namespace Erdos571.Heavy
open Finset

variable {V : Type*}

theorem follows_segment {G : SimpleGraph V} {j : ℕ} {p : Seq V j} (hp : Follows G p)
    (o m : ℕ) (h : o + m ≤ j) : Follows G (segment p o m h) := by
  intro i
  exact hp ⟨o + i.val, by omega⟩

theorem injective_segment {j : ℕ} {p : Seq V j} (hp : Function.Injective p)
    (o m : ℕ) (h : o + m ≤ j) : Function.Injective (segment p o m h) := by
  intro i i' hi
  have hv := congrArg Fin.val (hp hi)
  exact Fin.ext (Nat.add_left_cancel hv)

/-- Equal segments give equal values at any index of that window. -/
theorem eq_at_of_segment_eq {j o m : ℕ} {h : o + m ≤ j} {p q : Seq V j}
    (he : segment p o m h = segment q o m h) (i : Fin (j+1))
    (h₁ : o ≤ i.val) (h₂ : i.val ≤ o + m) : p i = q i := by
  have ht : i.val - o < m+1 := by omega
  have hv := congrFun he ⟨i.val-o, ht⟩
  have hx : (⟨o+(i.val-o), by omega⟩ : Fin (j+1)) = i := Fin.ext (by dsimp; omega)
  change p ⟨o+(i.val-o), _⟩ = q ⟨o+(i.val-o), _⟩ at hv
  rwa [hx] at hv

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (D : ℕ) (hD : ∀ w, G.degree w ≤ D)

include hD

private theorem peel_first {j : ℕ} (A : Finset (Seq V (j+1))) (T : Finset (Seq V j))
    (hA : ∀ p ∈ A, Follows G p ∧ (fun i : Fin (j+1) ↦ p i.succ) ∈ T) :
    A.card ≤ D * T.card := by
  classical
  let f (p : Seq V (j+1)) : Seq V j := fun i ↦ p i.succ
  apply card_le_mul_card_image_of_maps_to (f := f) (fun p hp ↦ (hA p hp).2) D
  intro t _
  apply le_trans _ (hD (t 0))
  change _ ≤ (G.neighborFinset (t 0)).card
  apply card_le_card_of_injOn (fun p : Seq V (j+1) ↦ p 0)
  · intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    rw [← congrFun he 0]
    exact (G.mem_neighborFinset _ _).mpr ((hA p hp).1 0).symm
  · intro p hp q hq he
    funext i
    refine Fin.cases he (fun t ↦ ?_) i
    exact congrFun ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) t

private theorem peel_last {j : ℕ} (A : Finset (Seq V (j+1))) (T : Finset (Seq V j))
    (hA : ∀ p ∈ A, Follows G p ∧ (fun i : Fin (j+1) ↦ p i.castSucc) ∈ T) :
    A.card ≤ D * T.card := by
  classical
  let f (p : Seq V (j+1)) : Seq V j := fun i ↦ p i.castSucc
  apply card_le_mul_card_image_of_maps_to (f := f) (fun p hp ↦ (hA p hp).2) D
  intro t _
  apply le_trans _ (hD (t (Fin.last j)))
  change _ ≤ (G.neighborFinset (t (Fin.last j))).card
  apply card_le_card_of_injOn (fun p : Seq V (j+1) ↦ p (Fin.last (j+1)))
  · intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    rw [← congrFun he (Fin.last j)]
    exact (G.mem_neighborFinset _ _).mpr ((hA p hp).1 (Fin.last j))
  · intro p hp q hq he
    funext i
    refine Fin.lastCases he (fun t ↦ ?_) i
    exact congrFun ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) t

open scoped Classical in
/-- An exact contiguous window has at most `D^(l-m)` extensions of length `l`. -/
theorem count_extensions {l : ℕ} (o m : ℕ) (h : o+m ≤ l) (q : Seq V m) :
    (univ.filter fun p : Seq V l ↦ Follows G p ∧ segment p o m h = q).card ≤ D^(l-m) := by
  classical
  induction l generalizing o m with
  | zero =>
    have hm : m = 0 := by omega
    subst m
    simp only [Nat.sub_zero, pow_zero]
    apply card_le_one.mpr
    intro p hp p' hp'
    funext i
    exact eq_at_of_segment_eq ((mem_filter.mp hp).2.2.trans (mem_filter.mp hp').2.2.symm)
      i (by omega) (by omega)
  | succ j ih =>
    by_cases hm : m = j+1
    · subst m
      simp only [Nat.sub_self, pow_zero]
      apply card_le_one.mpr
      intro p hp p' hp'
      funext i
      exact eq_at_of_segment_eq ((mem_filter.mp hp).2.2.trans (mem_filter.mp hp').2.2.symm)
        i (by omega) (by omega)
    have hmj : m ≤ j := by omega
    have hpwr : D * D^(j-m) = D^(j+1-m) := by
      rw [show j+1-m = (j-m)+1 by omega, pow_succ']
    cases o with
    | zero =>
      have h' : 0+m ≤ j := by omega
      refine le_trans (peel_last G D hD _ (univ.filter fun t : Seq V j ↦
        Follows G t ∧ segment t 0 m h' = q) ?_) ((Nat.mul_le_mul_left D (ih 0 m h' q)).trans_eq hpwr)
      intro p hp
      have hp := (mem_filter.mp hp).2
      refine ⟨hp.1, mem_filter.mpr ⟨mem_univ _, ?_, hp.2⟩⟩
      intro i
      exact hp.1 i.castSucc
    | succ o =>
      have h' : o+m ≤ j := by omega
      refine le_trans (peel_first G D hD _ (univ.filter fun t : Seq V j ↦
        Follows G t ∧ segment t o m h' = q) ?_) ((Nat.mul_le_mul_left D (ih o m h' q)).trans_eq hpwr)
      intro p hp
      have hp := (mem_filter.mp hp).2
      refine ⟨hp.1, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩⟩
      · intro i
        exact hp.1 i.succ
      · refine Eq.trans ?_ hp.2
        funext i
        apply congrArg p
        apply Fin.ext
        dsimp [segment]
        omega

open scoped Classical in
/-- Number of walks pinned at any given position, including either endpoint. -/
theorem count_at {l : ℕ} (i : Fin (l+1)) (v : V) :
    (univ.filter fun p : Seq V l ↦ Follows G p ∧ p i = v).card ≤ D^l := by
  classical
  have hi : (i : ℕ)+0 ≤ l := by omega
  have hext := count_extensions G D hD i.val 0 hi (fun _ ↦ v)
  rw [Nat.sub_zero] at hext
  apply le_trans _ hext
  apply card_le_card
  intro p hp
  have ⟨hF,he⟩ := (mem_filter.mp hp).2
  refine mem_filter.mpr ⟨mem_univ _, hF, ?_⟩
  funext t
  exact Eq.trans (congrArg p (Fin.ext (by have := t.isLt; dsimp; omega))) he

open scoped Classical in
/-- Rooted walk count. -/
theorem count_rooted (l : ℕ) (v : V) :
    (univ.filter fun p : Seq V l ↦ Follows G p ∧ p 0 = v).card ≤ D^l :=
  count_at G D hD 0 v

open scoped Classical in
/-- Ending walk count. -/
theorem count_ending (l : ℕ) (v : V) :
    (univ.filter fun p : Seq V l ↦ Follows G p ∧ p (Fin.last l) = v).card ≤ D^l :=
  count_at G D hD (Fin.last l) v

open scoped Classical in
/-- Number of distinct vertices reached by a walk of prescribed length from `v`. -/
theorem count_reach (l : ℕ) (v : V) :
    (univ.filter fun w : V ↦ ∃ p : Seq V l, Follows G p ∧ p 0 = v ∧ p (Fin.last l) = w).card
      ≤ D^l := by
  classical
  let A := univ.filter fun p : Seq V l ↦ Follows G p ∧ p 0 = v
  calc
    _ ≤ (A.image (fun p ↦ p (Fin.last l))).card := by
      apply card_le_card
      intro w hw
      obtain ⟨p,hp,h₀,h₁⟩ := (mem_filter.mp hw).2
      exact mem_image.mpr ⟨p, mem_filter.mpr ⟨mem_univ _,hp,h₀⟩, h₁⟩
    _ ≤ A.card := card_image_le
    _ ≤ D^l := count_rooted G D hD l v

end Erdos571.Heavy
