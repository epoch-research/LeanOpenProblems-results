import Submission.FrameBase

/-! First-moment identities and degree isolation, on the original vertex set. -/
namespace E713.Frame
open Finset SimpleGraph
noncomputable section
variable {X : Type*} [Fintype X] (G : SimpleGraph X)

abbrev deg (x : X) := (nb G x).card
open Classical in
def edgeBit (x y : X) : ℕ := if G.Adj x y then 1 else 0

theorem sum_bit (x : X) : ∑ y, edgeBit G x y = deg G x := by
  classical
  simp [edgeBit, deg, nb]
omit [Fintype X] in
theorem bit_symm (x y : X) : edgeBit G x y = edgeBit G y x := by
  classical
  simp only [edgeBit, adj_comm]

theorem co_bit (x y : X) : co G x y = ∑ z, edgeBit G z x * edgeBit G z y := by
  classical
  unfold co
  have : nb G x ∩ nb G y = univ.filter fun z => G.Adj x z ∧ G.Adj y z := by ext; simp
  rw [this, card_filter]; apply sum_congr rfl; intro z _
  by_cases hx : G.Adj z x <;> by_cases hy : G.Adj z y <;> simp [edgeBit,hx,hy,G.adj_comm x z,G.adj_comm y z]

theorem sum_deg_sq : ∑ x, deg G x ^ 2 = ∑ x, ∑ y, co G x y := by
  simp_rw [co_bit]; rw [sum_comm]; apply Eq.symm
  calc _ = ∑ x, ∑ z, ∑ y, edgeBit G z y * edgeBit G z x := by
          apply sum_congr rfl; intro x _; rw [sum_comm]
       _ = ∑ z, ∑ x, ∑ y, edgeBit G z y * edgeBit G z x := sum_comm
       _ = _ := by simp only [← sum_mul, sum_bit, ← mul_sum, sq]

open Classical in
theorem dirty_sum : cnt (Dirty G) = ∑ x, ∑ y, if Bad G (x,y) then co G x y else 0 := by
  rw [cnt_sum, ← univ_product_univ, sum_product' _ _ (fun p z => if Dirty G (p,z) then 1 else 0),
    ← univ_product_univ, sum_product' _ _ (fun x y => ∑ z, if Dirty G ((x,y),z) then 1 else 0)]
  apply sum_congr rfl; intro x _; apply sum_congr rfl; intro y _
  by_cases hb : Bad G (x,y)
  · simp only [Dirty, hb, true_and, if_true, co, sum_boole]
    change (univ.filter (fun z => G.Adj x z ∧ G.Adj y z)).card = (nb G x ∩ nb G y).card
    congr 1; ext; simp
  · simp [Dirty,hb]

/-- Diagonal witnesses cost the degree sum, and a singly covered ordinary
edge costs just one. All other unusable witnesses are in the multiplicity tail. -/
theorem dirty_le : cnt (Dirty G) ≤ tail G 2 + 2 * arcs G := by
  classical
  rw [dirty_sum]; unfold tail arcs
  have h (x y : X) : (if Bad G (x,y) then co G x y else 0) ≤
      (if x ≠ y ∧ 2 ≤ co G x y then co G x y else 0) +
      (if y = x then deg G x else 0) + edgeBit G x y := by
    by_cases e : y = x
    · subst y; simp [Bad, OK, co]
    · by_cases h2 : 2 ≤ co G x y
      · simp [e,Ne.symm e,h2]; split_ifs <;> omega
      · by_cases ha : G.Adj x y <;> by_cases h1 : co G x y = 1 <;>
          simp [Bad,OK,edgeBit,ha,h1,h2,e,Ne.symm e] <;> omega
  have H := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := univ) fun y _ => h x y
  simp only [sum_add_distrib, sum_bit, sum_ite_eq', mem_univ, if_true] at H
  unfold deg at H; omega

theorem balance : cnt (Bad G) + ∑ x, deg G x ^ 2 = Fintype.card X ^ 2 + cnt (Dirty G) := by
  classical
  rw [sum_deg_sq, dirty_sum, cnt_prod (fun x y => Bad G (x,y))]
  have h (x y : X) : (if Bad G (x,y) then 1 else 0) + co G x y =
      1 + (if Bad G (x,y) then co G x y else 0) := by
    by_cases hb : Bad G (x,y)
    · simp [hb]
    · have ho : OK G x y := not_not.mp hb
      simp [hb,ho.2.1]
  simpa [sum_add_distrib, sq] using sum_congr (s₁ := univ) rfl fun x _ =>
    sum_congr (s₁ := univ) rfl fun y _ => h x y

/-- A sharper upper bound is convenient *before* truncating. -/
theorem squares_le : ∑ x, deg G x ^ 2 ≤ Fintype.card X ^ 2 + tail G 2 + arcs G := by
  classical
  rw [sum_deg_sq]; unfold tail arcs
  have h (x y : X) : co G x y ≤ 1 + (if x ≠ y ∧ 2 ≤ co G x y then co G x y else 0) +
      (if y = x then deg G x else 0) := by
    by_cases e : y = x
    · subst y; simp [co]
    · by_cases h2 : 2 ≤ co G x y <;> simp [e,Ne.symm e,h2]; omega
  simpa [sum_add_distrib, sq] using sum_le_sum (s := univ) fun x _ =>
    sum_le_sum (s := univ) fun y _ => h x y

def isolate (D : ℕ) : SimpleGraph X where
  Adj x y := G.Adj x y ∧ deg G x ≤ D ∧ deg G y ≤ D
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

theorem isolate_le (D) : isolate G D ≤ G := fun _ _ h => h.1

theorem isolate_cap (D x) : deg (isolate G D) x ≤ D := by
  by_cases h : deg G x ≤ D
  · exact (card_le_card (show nb (isolate G D) x ⊆ nb G x from
      fun y hy => (in_nb _).mpr (((in_nb _).mp hy).1))).trans h
  · have he : nb (isolate G D) x = ∅ := eq_empty_iff_forall_notMem.mpr
          fun y hy => h (((in_nb _).mp hy).2.1)
    simp [deg,he]

theorem tail_mono {H : SimpleGraph X} (h : H ≤ G) (t : ℕ) : tail H t ≤ tail G t := by
  classical
  apply sum_le_sum; intro x _; apply sum_le_sum; intro y _
  have hc : co H x y ≤ co G x y := card_le_card (inter_subset_inter
    (fun _ hx => (in_nb _).mpr (h ((in_nb _).mp hx))) (fun _ hy => (in_nb _).mpr (h ((in_nb _).mp hy))))
  split_ifs with h1 h2 h3
  · exact hc
  · exact False.elim (h2 ⟨h1.1,h1.2.trans hc⟩)
  all_goals omega

theorem arcs_mono {H : SimpleGraph X} (h : H ≤ G) : arcs H ≤ arcs G :=
  sum_le_sum fun _ _ => card_le_card fun _ hy => (in_nb _).mpr (h ((in_nb _).mp hy))

theorem isolate_loss (D : ℕ) : arcs G ≤ arcs (isolate G D) +
    2 * ∑ x, if D < deg G x then deg G x else 0 := by
  classical
  let cut x y := if D < deg G x then edgeBit G x y else 0
  have h (x y : X) : edgeBit G x y ≤ edgeBit (isolate G D) x y + cut x y + cut y x := by
    by_cases hx : D < deg G x <;> by_cases hy : D < deg G y <;> by_cases he : G.Adj x y <;>
      simp only [edgeBit,cut,isolate,G.adj_comm y x] <;> split_ifs <;> simp_all
  have hc (x : X) : ∑ y, cut x y = if D < deg G x then deg G x else 0 := by
    dsimp [cut]; split_ifs <;> simp [sum_bit]
  have hs := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := univ) fun y _ => h x y
  simp only [sum_add_distrib, sum_bit, hc] at hs
  rw [sum_comm (f := fun x y => cut y x)] at hs
  simp only [hc, arcs, two_mul, add_assoc] at *
  exact hs

/-- The quadratic cost of varying around a specified degree. -/
theorem variance (m : ℝ) : ∑ x, ((deg G x : ℝ) - m)^2 =
    (∑ x, deg G x ^ 2 : ℕ) - 2*m*(arcs G) + (Fintype.card X : ℝ)*m^2 := by
  push_cast; unfold arcs; push_cast
  simp_rw [sub_sq, mul_right_comm (2:ℝ) _ m, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  simp

end
end E713.Frame
