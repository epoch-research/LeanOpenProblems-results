import Submission.LightListsCount
import Submission.LightListsCutoffs
import Submission.LightListsPacket
import Submission.LightListsRoles

namespace T571
open Finset LightLists

/-- The heavy-path estimate, applied at successively chosen admissibility cutoffs,
produces a large role-separated two-anchor packet with bounded multiplicities. -/
theorem lists_of_heavy (D : Diagram) (m : ℕ) : Heavy D m → Lists D m := by
  classical
  intro hh K
  let l := m+3
  let A := precision (m+1) l K
  obtain ⟨f,dmin,h₁,mono,spec⟩ := cutoffs hh K A (precision_pos ..)
  let H := (2 * 2^l) * (l+1)^(l+1)
  let C := H + f (m+1) + f (m+1)^2
  refine ⟨C, max dmin (2*l), by dsimp [C, H]; positivity, ?_⟩
  intro X inst ne G c d proper almost hd free
  have hmin : dmin ≤ d := (le_max_left ..).trans hd
  have hdeg : 2*l ≤ d := (le_max_right ..).trans hd
  have small (j : ℕ) (hpos : 0 < j) (hj : j ≤ m+1) :
      A * (bulky G f j).card ≤ Fintype.card X * d^j := by
    by_cases he : j=1
    · subst j
      simp [bulky_one_empty G f h₁.ge]
    · exact spec j (by omega) hj X G c d proper almost hmin free _
        (fun p hp ↦ ((mem_admissible G f).mp (mem_filter.mp hp).1).1)
        (bulky_caps G f mono j) (bulky_big G f)
  obtain ⟨S,hs,many⟩ := many_clean almost hdeg small
  obtain ⟨u,v,avg⟩ := best_ends S
  let T := Fiber S u v
  have ht (p) (hp : p ∈ T) : IsPath G p ∧ p 0 = u ∧ p (Fin.last l) = v :=
    ⟨(hs p (mem_filter.mp hp).1).1, (mem_filter.mp hp).2⟩
  obtain ⟨P,sub,thin,roles⟩ := separate_roles T (fun p hp ↦ (ht p hp).1.1)
  have packet (p) (hp : p ∈ P) := ht p (sub hp)
  have clean (p) (hp : p ∈ P) := (hs p (mem_filter.mp (sub hp)).1).2
  let n := Fintype.card X
  have hC : H ≤ C := by dsimp [C]; omega
  have big : d^l ≤ C * n * P.card := by
    apply Nat.le_of_mul_le_mul_left (c := n) _ Fintype.card_pos
    calc
      n * d^l ≤ (2 * 2^l) * S.card := many
      _ ≤ (2 * 2^l) * ((n*n) * T.card) := Nat.mul_le_mul_left _ avg
      _ ≤ (2 * 2^l) * ((n*n) * ((l+1)^(l+1) * P.card)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ thin)
      _ = n * (H * n * P.card) := by dsimp [H]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hC))
  have nonempty : P.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn, card_empty, mul_zero] at big
    have hpos : 0 < d := by dsimp [l] at hdeg; omega
    exact (pow_pos hpos l).not_ge big
  have distinct : u ≠ v := by
    obtain ⟨p,hp⟩ := nonempty
    obtain ⟨path,hu,hv⟩ := packet p hp
    intro eq
    have hi := congrArg Fin.val (path.1 (hu.trans (eq.trans hv.symm)))
    change 0 = m+3 at hi
    omega
  refine ⟨u,v,P,distinct,packet,big,roles,?_,?_⟩
  · intro x y
    exact (pole_pair_le (fun p hp ↦ (packet p hp).2) clean x y).trans (by dsimp [C]; omega)
  · intro i z
    exact (middle_hit_le mono (fun p hp ↦ (packet p hp).2) clean i z).trans (by dsimp [C]; omega)

end T571
