import Submission.ApexPaths
import Submission.HeavyBroom

/-! # Extracting a terminal broom from rich endpoints -/

namespace Erdos571.Heavy

open Erdos571.ApexPaths SimpleGraph Finset

/-- Forbid the first steps of the paths in `P` as well as `Z`. Since the first step
is interior, richness supplies an avoiding path to `y` that is not already in `P`. -/
private theorem fresh_rich_path {V : Type} {G : SimpleGraph V} {h R : ℕ} {x y : V}
    {Y Z : Finset V} (hh : 2 ≤ h) (hrich : Rich G h R x y)
    (hx : x ∉ Z) (hy : y ∈ Y) (hyZ : y ∉ Z) (P : Finset (Seq V h))
    (hP : #Z + #P ≤ R) :
    ∃ p : Seq V h, BroomPathFrom G Y Z x p ∧ p (Fin.last h) = y ∧ p ∉ P := by
  classical
  let i : Fin (h+1) := ⟨1, by omega⟩
  let S := P.image (fun p => p i)
  have hS : #(Z ∪ S) ≤ R :=
    (card_union_le _ _).trans ((Nat.add_le_add_left card_image_le _).trans hP)
  obtain ⟨p, hp, hstart, hend, hav⟩ := hrich (Z ∪ S) hS
  refine ⟨p, ⟨hp, hstart, hend.symm ▸ hy, ?_⟩, hend, ?_⟩
  · intro k
    by_cases h0 : k.val = 0
    · rwa [show k = 0 from Fin.ext h0, hstart]
    by_cases hl : k.val = h
    · rwa [show k = Fin.last h from Fin.ext hl, hend]
    exact fun hk => hav k (by omega) (by omega) (mem_union_left _ hk)
  · intro hpP
    exact hav i Nat.zero_lt_one hh (mem_union_right _ (mem_image_of_mem _ hpP))

/-- Sufficiently many rich endpoints, at the scale `d^(h-1)`, force a terminal
broom even after forbidding a bounded set of vertices. -/
theorem richBroom (s t r h K A Zmax : ℕ) (hh : 2 ≤ h) (hr : r < h) (hK : 1 ≤ K) :
    ∃ R₀ D : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d R : ℕ),
      D ≤ d → R₀ ≤ R → (∀ v, G.degree v ≤ K*d) → ∀ (x : V) (Y Z : Finset V),
      x ∉ Z → Z.card ≤ Zmax → d^(h-1) ≤ A*Y.card → (∀ y ∈ Y, Rich G h R x y) →
      ∃ B : Broom G Y s t r, Disjoint B.footprint Z := by
  classical
  let C := broomCost s t r * K^(h-1)
  let N := 2*A*(C+1)
  refine ⟨Zmax + N, A * (2*Zmax) + 1, ?_⟩
  intro V _ G _ d R hd hR hdeg x Y Z hx hZ hY hrich
  have hdpos : 0 < d := by omega
  have hdle : d ≤ d^(h-1) := Nat.le_self_pow (by omega) d
  -- The strict inequality cancels `A` without a separate division or positivity assumption.
  have hYlarge : 2 * Zmax < #Y := Nat.lt_of_mul_lt_mul_left (hd.trans (hdle.trans hY))
  have hhalf : #Y ≤ 2 * #(Y \ Z) := by
    have := card_le_card_sdiff_add_card (s := Y) (t := Z)
    omega
  let F := univ.filter (fun p : Seq V h => BroomPathFrom G Y Z x p)
  have hF (p) (hp : p ∈ F) : BroomPathFrom G Y Z x p := (mem_filter.mp hp).2
  -- Count `F` by last vertex: every fiber above `Y \ Z` contains at least `N` paths.
  have hcount : N * #(Y \ Z) ≤ #F := by
    apply mul_card_image_le_card_of_maps_to (f := fun p : Seq V h => p (Fin.last h))
      (fun p hp => mem_sdiff.mpr ⟨(hF p hp).last_mem, (hF p hp).avoid _⟩)
    intro y hy
    obtain ⟨hyY, hyZ⟩ := mem_sdiff.mp hy
    let P := F.filter (fun p => p (Fin.last h) = y)
    change N ≤ #P
    by_contra! hsmall
    obtain ⟨p, hp, hend, hnew⟩ := fresh_rich_path hh (hrich y hyY) hx hyY hyZ P (by omega)
    have hpF : p ∈ F := mem_filter.mpr ⟨mem_univ _, hp⟩
    exact hnew (mem_filter.mpr ⟨hpF, hend⟩)
  have hbig : broomCost s t r * (K*d)^(h-1) < #F := calc
    _ = C * d^(h-1) := by rw [mul_pow, ← mul_assoc]
    _ < (C+1) * d^(h-1) := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self C) (pow_pos hdpos _)
    _ ≤ (C+1) * (A * (2 * #(Y \ Z))) := Nat.mul_le_mul_left _ (hY.trans (Nat.mul_le_mul_left A hhalf))
    _ = N * #(Y \ Z) := by dsimp [N]; ac_rfl
    _ ≤ #F := hcount
  obtain ⟨B, hBZ, _⟩ := extract_broom_from_long (Nat.mul_pos hK hdpos) hdeg hr F hF hbig
  exact ⟨B, hBZ⟩

end Erdos571.Heavy
