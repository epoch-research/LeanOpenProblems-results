import Submission.LightAPI

/-! # Position-coloring a family of frames with common endpoints -/

namespace E571

variable {V : Type*} [Fintype V]

open Classical in
/-- Correct the coloring on the frame and record the overwritten colors. Together
these determine the original coloring, so the cost is at most `(r+1)^(r+1)`. -/
private theorem count_posColored {r : ℕ} (p : PFrame V r) (hp : Function.Injective p) :
    (Finset.univ : Finset (V → Fin (r+1))).card ≤
      (r+1)^(r+1) * (Finset.univ.filter (fun c => PosColored c p)).card := by
  classical
  let W := (Finset.univ : Finset (Fin (r+1) → Fin (r+1)))
  let G := Finset.univ.filter (fun c => PosColored c p)
  let encode (c : V → Fin (r+1)) := (c ∘ p, Function.extend p id c)
  calc
    _ ≤ (W ×ˢ G).card := by
      apply Finset.card_le_card_of_injOn encode
      · intro c _
        exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, fun i => hp.extend_apply id c i⟩⟩
      · intro c _ d _ h
        funext v
        by_cases hv : ∃ i, p i = v
        · obtain ⟨i, rfl⟩ := hv
          exact congrFun (congrArg Prod.fst h) i
        · have he : Function.extend p id c v = Function.extend p id d v :=
            congrFun (congrArg Prod.snd h) v
          simpa only [Function.extend_apply' _ _ _ hv] using he
    _ = _ := by simp [W, G]

open Classical in
/-- Average the number of position-colored frames over all colorings. -/
private theorem exists_posColoring {r : ℕ} (C : Finset (PFrame V r))
    (hi : ∀ p ∈ C, Function.Injective p) :
    ∃ c : V → Fin (r+1), C.card ≤ (r+1)^(r+1) * (C.filter (PosColored c)).card := by
  classical
  let A := (Finset.univ : Finset (V → Fin (r+1)))
  let K := (r+1)^(r+1)
  have hswap : (∑ p ∈ C, (A.filter (fun c => PosColored c p)).card) =
      ∑ c ∈ A, (C.filter (PosColored c)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have havg : (∑ _c ∈ A, C.card) ≤ ∑ c ∈ A, K * (C.filter (PosColored c)).card := calc
    _ = ∑ _p ∈ C, A.card := by simp [Nat.mul_comm]
    _ ≤ ∑ p ∈ C, K * (A.filter (fun c => PosColored c p)).card :=
      Finset.sum_le_sum fun p hp => count_posColored p (hi p hp)
    _ = _ := by rw [← Finset.mul_sum, ← Finset.mul_sum, hswap]
  obtain ⟨c, _, hc⟩ := Finset.exists_le_of_sum_le (s := A) Finset.univ_nonempty havg
  exact ⟨c, hc⟩

/-- Select a position coloring and a single ordered endpoint pair, losing at most
`(r+1)^(r+1) * (Fintype.card V)^2` in cardinality. -/
theorem color_and_fix (r : ℕ) (C : Finset (PFrame V r)) (hs : C.Nonempty)
    (hi : ∀ p ∈ C, Function.Injective p) :
    ∃ c : V → Fin (r+1), ∃ x y : V, ∃ T ⊆ C,
      (∀ p ∈ T, PosColored c p ∧ p 0 = x ∧ p (Fin.last r) = y) ∧
      C.card ≤ (r+1)^(r+1) * (Fintype.card V)^2 * T.card := by
  classical
  obtain ⟨c, hc⟩ := exists_posColoring C hi
  let S := C.filter (PosColored c)
  let ends (p : PFrame V r) := (p 0, p (Fin.last r))
  let E (z : V × V) := S.filter (fun p => ends p = z)
  obtain ⟨p₀, _⟩ := hs
  let : Nonempty V := ⟨p₀ 0⟩
  obtain ⟨z, hz⟩ := Finite.exists_max (fun z => (E z).card)
  have hS : S.card ≤ (Fintype.card V)^2 * (E z).card := calc
    _ = ∑ w, (E w).card := Finset.card_eq_sum_card_fiberwise (f := ends)
      (fun _ _ => Finset.mem_univ _)
    _ ≤ ∑ _w : V × V, (E z).card := Finset.sum_le_sum (fun w _ => hz w)
    _ = _ := by simp [pow_two]
  refine ⟨c, z.1, z.2, E z, (Finset.filter_subset _ _).trans (Finset.filter_subset _ _), ?_, ?_⟩
  · intro p hp
    obtain ⟨hpS, he⟩ := Finset.mem_filter.mp hp
    exact ⟨(Finset.mem_filter.mp hpS).2, congrArg Prod.fst he, congrArg Prod.snd he⟩
  · simpa only [Nat.mul_assoc] using hc.trans (Nat.mul_le_mul_left _ hS)

end E571
