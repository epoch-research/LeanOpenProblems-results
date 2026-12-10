import Submission.HeavyCounting
import Submission.HeavySelection

/-! Concentration at a second vertex and retention of rich pairs. -/

namespace E571.Heavy
noncomputable section
open Finset SimpleGraph
open scoped Classical

variable {W : Type}

abbrev Rich {j : ℕ} (S : Finset (Seq W j)) (T : ℕ) (x y : W) : Prop := T < (fiber₂ S x y).card

def richNb {j : ℕ} (S : Finset (Seq W j)) (T : ℕ) (X : Finset W) (y : W) : Finset W :=
  X.filter (Rich S T · y)

theorem volume {u v K d n : ℕ} (hx : u ≤ K*d) (hy : v ≤ (K*d)^(n+1)) :
    u*v ≤ K^(n+2) * d^(n+2) := calc
  _ ≤ (K*d)*(K*d)^(n+1) := Nat.mul_le_mul hx hy
  _ = _ := by rw [← pow_succ', mul_pow]

/-- Fix a second vertex. Count at most `F` paths per rich pair through this
vertex, and discard the terminals with insufficiently many rich neighbors. -/
theorem choose_rich [Fintype W] {n C F T K d a b : ℕ} (G : SimpleGraph W)
    (hΔ : ∀ x, G.degree x ≤ K*d) (S : Finset (Seq W (n+2))) (hp : ∀ p ∈ S, Path G p)
    (hm : ∀ x y z (i : Fin ((n+2)+1)), 0 < i.val → i.val < n+2 → (fiber₃ S x y z i).card ≤ F)
    (ha : C*F ≤ a) (hb : K^(n+2) ≤ b) (hb0 : 0 < b)
    (hheavy : Fintype.card W * d^(n+2) < C * (S.filter fun p => Rich S T (p 0) (p (Fin.last (n+2)))).card) :
    ∃ w : W, ∃ A : Finset W, A.card ≤ (K*d)^(n+1) ∧
      (∀ y ∈ A, (G.neighborFinset w).card ≤ (2*a*b) * (richNb S T (G.neighborFinset w) y).card) ∧
      d^(n+2) < (2*a) * ∑ y ∈ A, (richNb S T (G.neighborFinset w) y).card := by
  classical
  let i : Fin ((n+2)+1) := (0 : Fin (n+2)).succ
  let H := S.filter fun p => Rich S T (p 0) (p (Fin.last (n+2)))
  have hsum : H.card = ∑ w : W, (H.filter fun p => p i = w).card :=
    card_eq_sum_card_fiberwise (fun p _ => mem_univ (p i))
  have hlarge : (∑ _w : W, d^(n+2)) < ∑ w : W, C * (H.filter fun p => p i = w).card := by
    rw [← mul_sum, ← hsum]; simpa [H] using hheavy
  obtain ⟨w,_,hw⟩ := exists_lt_of_sum_lt hlarge
  let U := H.filter fun p => p i = w
  let X := G.neighborFinset w
  let Y := (routes G {w} (n+1)).image fun q => q (Fin.last (n+1))
  let N := richNb S T X
  have hY : Y.card ≤ (K*d)^(n+1) :=
    card_image_le.trans (by simpa using card_routes hΔ ({w} : Finset W) (n+1))
  have umem {p : Seq W (n+2)} (h : p ∈ U) : (p ∈ S ∧ Rich S T (p 0) (p (Fin.last (n+2)))) ∧ p i = w := by
    simpa only [U,H,mem_filter] using h
  have hy : ∀ p ∈ U, p (Fin.last (n+2)) ∈ Y := by
    intro p h
    obtain ⟨⟨hs,_⟩,hw'⟩ := umem h
    apply mem_image.mpr
    refine ⟨fun t => p t.succ,?_,rfl⟩
    rw [← hw']; exact route_tail (hp p hs)
  have hx : ∀ p ∈ U, p 0 ∈ N (p (Fin.last (n+2))) := by
    intro p h
    obtain ⟨⟨hs,hr⟩,hw'⟩ := umem h
    refine mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr ?_,hr⟩
    rw [← hw']; exact ((hp p hs).2 0).symm
  have hf : ∀ x y, (fiber₂ U x y).card ≤ F := by
    intro x y
    refine (card_le_card ?_).trans (hm x y w i (by simp [i]) (by simp [i]))
    intro p h
    obtain ⟨hu,hx',hy'⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(umem hu).1.1,hx',hy'⟩,(umem hu).2⟩
  have hbound : U.card ≤ (∑ y ∈ Y, (N y).card)*F := calc
    _ = ∑ y ∈ Y, ∑ x ∈ N y, (fiber₂ U x y).card := card_by_ends U Y N hy hx
    _ ≤ ∑ y ∈ Y, ∑ _x ∈ N y, F := sum_le_sum fun _ _ => sum_le_sum fun _ _ => hf _ _
    _ = _ := by simp [sum_mul]
  have hmass : d^(n+2) < a * ∑ y ∈ Y, (N y).card := calc
    _ < C * U.card := hw
    _ ≤ C * ((∑ y ∈ Y, (N y).card)*F) := Nat.mul_le_mul_left _ hbound
    _ = (C*F) * (∑ y ∈ Y, (N y).card) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ ha
  let A := Y.filter fun y => X.card ≤ (2*a*b)*(N y).card
  refine ⟨w,A,(card_filter_le ..).trans hY,fun _ h => (mem_filter.mp h).2,?_⟩
  exact trim_columns X Y N a b _ hb0 ((volume (hΔ w) hY).trans (Nat.mul_le_mul_right _ hb)) hmass

/-- Restore *all* original paths on the retained rich pairs, no longer
requiring a prescribed second vertex. -/
theorem all_rich_paths {j : ℕ} (S : Finset (Seq W j)) (T : ℕ) (X A : Finset W) :
    ∃ U ⊆ S, (∀ p ∈ U, p (Fin.last j) ∈ A ∧ p 0 ∈ X) ∧
      T * (∑ y ∈ A, (richNb S T X y).card) ≤ U.card := by
  classical
  let N := richNb S T X
  let U := S.filter fun p => p (Fin.last j) ∈ A ∧ p 0 ∈ N (p (Fin.last j))
  have hu {p} (h : p ∈ U) : p ∈ S ∧ p (Fin.last j) ∈ A ∧ p 0 ∈ N (p (Fin.last j)) := mem_filter.mp h
  refine ⟨U,filter_subset ..,fun p h => ⟨(hu h).2.1,(mem_filter.mp (hu h).2.2).1⟩,?_⟩
  rw [card_by_ends U A N (fun _ h => (hu h).2.1) (fun _ h => (hu h).2.2)]
  calc
    _ = ∑ y ∈ A, ∑ _x ∈ N y, T := by simp [N,mul_sum,mul_comm]
    _ ≤ _ := by
      refine sum_le_sum fun y hy => sum_le_sum fun x hx => ?_
      have hs : fiber₂ S x y ⊆ fiber₂ U x y := by
        intro p h
        obtain ⟨hps,hpx,hpy⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨hps,hpy ▸ hy,by rwa [hpx,hpy]⟩,hpx,hpy⟩
      exact (le_of_lt (mem_filter.mp hx).2).trans (card_le_card hs)

end
end E571.Heavy
