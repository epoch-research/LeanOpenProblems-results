import Submission.Interfaces

/-! Finite counts for sequences of adjacent vertices and their endpoint fibers. -/

namespace E571.Heavy
noncomputable section
open Finset SimpleGraph
open scoped Classical

variable {α β W : Type}

/-- A finite map whose fibers in the target have size at most `N`. -/
theorem card_le_fibers (s : Finset α) (t : Finset β) (f : α → β) (N : ℕ)
    (hm : ∀ a ∈ s, f a ∈ t) (hc : ∀ b ∈ t, (s.filter fun a => f a = b).card ≤ N) :
    s.card ≤ t.card * N := by
  classical
  calc
    _ = ∑ b ∈ t, (s.filter fun a => f a = b).card := card_eq_sum_card_fiberwise hm
    _ ≤ ∑ _b ∈ t, N := sum_le_sum hc
    _ = _ := by simp

/-- Prefix and terminal determine a sequence. -/
theorem eq_of_init_last {n : ℕ} {p q : Fin (n+1) → W}
    (hi : (fun i : Fin n => p i.castSucc) = (fun i => q i.castSucc))
    (hl : p (Fin.last n) = q (Fin.last n)) : p = q := by
  funext i
  exact Fin.lastCases hl (fun t => congrFun hi t) i

/-- All consecutive-vertex sequences starting in `X`; repetitions are allowed. -/
def routes [Fintype W] (G : SimpleGraph W) (X : Finset W) (n : ℕ) : Finset (Seq W n) :=
  univ.filter fun p => p 0 ∈ X ∧ ∀ i : Fin n, G.Adj (p i.castSucc) (p i.succ)

@[simp] theorem mem_routes [Fintype W] {G : SimpleGraph W} {X : Finset W} {n : ℕ} {p : Seq W n} :
    p ∈ routes G X n ↔ p 0 ∈ X ∧ ∀ i : Fin n, G.Adj (p i.castSucc) (p i.succ) := by
  simp [routes]

theorem route_prefix [Fintype W] {G : SimpleGraph W} {X : Finset W} {n : ℕ}
    {p : Seq W (n+1)} (hp : p ∈ routes G X (n+1)) :
    (fun i => p i.castSucc) ∈ routes G X n := by
  obtain ⟨h,h'⟩ := mem_routes.mp hp
  exact mem_routes.mpr ⟨h, fun i => h' i.castSucc⟩

theorem route_tail [Fintype W] {G : SimpleGraph W} {n : ℕ} {p : Seq W (n+1)}
    (hp : Path G p) : (fun i => p i.succ) ∈ routes G {p (0 : Fin (n+1)).succ} n := by
  exact mem_routes.mpr ⟨mem_singleton_self _, fun i => hp.2 i.succ⟩

theorem card_routes [Fintype W] {G : SimpleGraph W} {Δ : ℕ} (hΔ : ∀ x, G.degree x ≤ Δ)
    (X : Finset W) (n : ℕ) : (routes G X n).card ≤ X.card * Δ^n := by
  classical
  induction n with
  | zero =>
    simp only [pow_zero, mul_one]
    refine card_le_card_of_injOn (fun p : Seq W 0 => p 0) (fun p hp => (mem_routes.mp hp).1) ?_
    intro p hp q hq he
    funext i; rw [Fin.eq_zero i]; exact he
  | succ n ih =>
    let ini (p : Seq W (n+1)) : Seq W n := fun i => p i.castSucc
    let fin (p : Seq W (n+1)) := p (Fin.last (n+1))
    calc
      _ ≤ (routes G X n).card * Δ := by
        apply card_le_fibers _ _ ini Δ (fun p hp => route_prefix hp)
        intro q hq
        refine le_trans (card_le_card_of_injOn (t := G.neighborFinset (q (Fin.last n))) fin ?_ ?_) (hΔ _)
        · intro p hp
          simp only [mem_coe, mem_filter] at hp
          obtain ⟨hpRoute,rfl⟩ := hp
          exact (G.mem_neighborFinset _ _).mpr ((mem_routes.mp hpRoute).2 (Fin.last n))
        · intro p hp u hu he
          simp only [mem_coe, mem_filter] at hp hu
          exact eq_of_init_last (hp.2.trans hu.2.symm) he
      _ ≤ (X.card * Δ^n) * Δ := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [pow_succ, Nat.mul_assoc]

/-- Partition a family by terminal, and then by its initial vertex. -/
theorem card_by_ends {j : ℕ} (Q : Finset (Seq W j)) (Y : Finset W) (N : W → Finset W)
    (hy : ∀ p ∈ Q, p (Fin.last j) ∈ Y) (hx : ∀ p ∈ Q, p 0 ∈ N (p (Fin.last j))) :
    Q.card = ∑ y ∈ Y, ∑ x ∈ N y, (fiber₂ Q x y).card := by
  classical
  rw [card_eq_sum_card_fiberwise (f := fun p : Seq W j => p (Fin.last j)) (t := Y) hy]
  apply sum_congr rfl
  intro y _
  rw [card_eq_sum_card_fiberwise (f := fun p : Seq W j => p 0) (t := N y) (by
    intro p hp
    obtain ⟨hmem,rfl⟩ := mem_filter.mp hp
    exact hx p hmem)]
  apply sum_congr rfl
  intro x _
  simp only [fiber₂, filter_filter, and_comm]

/-- If the pair has more paths than all possible forbidden hits, it can be plugged. -/
theorem plug_of_many [Fintype W] {j T F : ℕ} {G : SimpleGraph W} (S : Finset (Seq W j))
    (hp : ∀ p ∈ S, Path G p)
    (hm : ∀ x y z (i : Fin (j+1)), 0 < i.val → i.val < j → (fiber₃ S x y z i).card ≤ F)
    {x y : W} (hxy : (j+1) * (T*F) < (fiber₂ S x y).card) : Plug G j T x y := by
  classical
  intro s hs
  by_contra! hbad
  let I : Finset (Fin (j+1)) := univ.filter fun i => 0 < i.val ∧ i.val < j
  let U (i : Fin (j+1)) := s.biUnion fun z => fiber₃ S x y z i
  have hcover : fiber₂ S x y ⊆ I.biUnion U := by
    intro p hpf
    obtain ⟨hps,hx,hy⟩ := mem_filter.mp hpf
    obtain ⟨i,hi,hij,hmem⟩ := hbad p (hp p hps) hx hy
    exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi,hij⟩,
      mem_biUnion.mpr ⟨p i,hmem,mem_filter.mpr ⟨hpf,rfl⟩⟩⟩
  have hcost : (I.biUnion U).card ≤ (j+1) * (T*F) := calc
    _ ≤ ∑ i ∈ I, (U i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ I, T*F := by
      refine sum_le_sum fun i hi => ?_
      have hii := (mem_filter.mp hi).2
      calc
        _ ≤ ∑ z ∈ s, (fiber₃ S x y z i).card := card_biUnion_le
        _ ≤ ∑ _ ∈ s, F := sum_le_sum fun z _ => hm x y z i hii.1 hii.2
        _ = s.card * F := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ hs
    _ = I.card * (T*F) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (by simpa using card_le_univ I)
  exact hxy.not_ge ((card_le_card hcover).trans hcost)

end
end E571.Heavy
