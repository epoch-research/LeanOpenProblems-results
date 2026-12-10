import Submission.InvBase

/-!
# Exceptional directed incidences

For an ordinary graph the two mate lists at a spine need not be disjoint.
A common label gives an *adjacent* high pair and puts the other endpoint in
one list for that pair. The high-pair multiplicity pays a factor of `L`.
-/

namespace Inv713
open SimpleGraph Finset
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V]

/-- Number of directed graph incidences satisfying `p`. -/
def tiltCount (G : SimpleGraph V) (p : V → V → Prop) : ℕ :=
  ∑ x, ((nb G x).filter (p x)).card

theorem tiltCount_sum (G : SimpleGraph V) (p : V → V → Prop) :
    tiltCount G p = ∑ x, ∑ y ∈ nb G x, if p x y then 1 else 0 := by
  simp only [tiltCount, card_filter]

theorem tilt_sum_swap {A : Type*} [AddCommMonoid A] (G : SimpleGraph V) (f : V → V → A) :
    (∑ x, ∑ y ∈ nb G x, f x y) = ∑ x, ∑ y ∈ nb G x, f y x := by
  have he (x : V) (g : V → A) : (∑ y ∈ nb G x, g y) = ∑ y, if G.Adj x y then g y else 0 := by
    simpa only [mem_nb] using (sum_ite_mem_eq (nb G x) g).symm
  simp_rw [he]
  rw [sum_comm]
  exact sum_congr rfl fun y _ ↦ sum_congr rfl fun x _ ↦ by rw [G.adj_comm]

theorem tiltCount_swap (G : SimpleGraph V) (p : V → V → Prop) :
    tiltCount G p = tiltCount G (fun x y ↦ p y x) := by
  simp only [tiltCount_sum]; exact tilt_sum_swap G _

private theorem tiltCount_le_add (G : SimpleGraph V) (p q t : V → V → Prop)
    (hp : ∀ x y, p x y → q x y ∨ t x y) : tiltCount G p ≤ tiltCount G q + tiltCount G t := by
  simp only [tiltCount_sum, ← sum_add_distrib]
  refine sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ ?_
  by_cases h : p x y
  · rcases hp x y h with hq | ht <;> simp [*]
  · simp [h]

/-- The two endpoints are not both in the retained vertex set. -/
def tiltTouch (U : Finset V) (x y : V) : Prop := ¬ (x ∈ U ∧ y ∈ U)

/-- A directed-edge count, not a vertex count: removing these edges leaves
exactly the mass of `restrict G U`. -/
theorem tiltCount_touch (G : SimpleGraph V) (U : Finset V) :
    tiltCount G (tiltTouch U) = mass G - mass (restrict G U) := by
  have hnb (x : V) : nb (restrict G U) x = (nb G x).filter fun y ↦ x ∈ U ∧ y ∈ U := by
    ext y; simp [restrict]
  have hc : tiltCount G (tiltTouch U) + mass (restrict G U) = mass G := by
    simp only [tiltCount, mass, hnb, ← sum_add_distrib]
    refine sum_congr rfl fun x _ ↦ ?_
    simp only [card_filter, ← sum_add_distrib]
    rw [card_eq_sum_ones]
    refine sum_congr rfl fun y _ ↦ ?_
    by_cases hxy : x ∈ U ∧ y ∈ U <;> simp [tiltTouch, hxy]
  omega

theorem tilt_hi_comm (G : SimpleGraph V) (L : ℕ) (x z : V) : hi G L x z ↔ hi G L z x := by
  rw [hi, hi, cd_comm G x z, ne_comm]

theorem tilt_strong_comm (G : SimpleGraph V) (L r : ℕ) (x y : V) :
    strong G L r x y ↔ strong G L r y x := by rw [strong, strong, union_comm]

/-- Only `n*s` directed strong incidences can start outside `good`. -/
theorem tilt_strong_from_le (G : SimpleGraph V) (L r s : ℕ) :
    tiltCount G (fun x y ↦ x ∉ good G L r s ∧ strong G L r x y) ≤ Fintype.card V * s := by
  have hc (x : V) : ((nb G x).filter (fun y ↦ x ∉ good G L r s ∧ strong G L r x y)).card ≤ s := by
    by_cases hx : x ∈ good G L r s
    · simp [hx]
    · have hh : ¬ s ≤ ((nb G x).filter (strong G L r x)).card := by simpa [good] using hx
      apply (card_le_card (t := (nb G x).filter (strong G L r x)) ?_).trans (le_of_lt (lt_of_not_ge hh))
      intro y hy
      exact mem_filter.mpr ⟨(mem_filter.mp hy).1, (mem_filter.mp hy).2.2⟩
  simpa [tiltCount] using sum_le_sum (s := univ) (fun x _ ↦ hc x)

/-- When both orientations are counted, the strong edges *touching* the
complement of `good` cost at most twice the one-sided bound. -/
theorem tilt_strong_touch_le (G : SimpleGraph V) (L r s : ℕ) :
    tiltCount G (fun x y ↦ tiltTouch (good G L r s) x y ∧ strong G L r x y) ≤
      2 * Fintype.card V * s := by
  let f (x y : V) := x ∉ good G L r s ∧ strong G L r x y
  have hcover (x y : V) (hq : tiltTouch (good G L r s) x y ∧ strong G L r x y) : f x y ∨ f y x := by
    by_cases hx : x ∈ good G L r s
    · exact Or.inr ⟨fun hy ↦ hq.1 ⟨hx, hy⟩, (tilt_strong_comm ..).mp hq.2⟩
    · exact Or.inl ⟨hx, hq.2⟩
  have h := tiltCount_le_add G _ f (fun x y ↦ f y x) hcover
  rw [← tiltCount_swap G f] at h
  have hs : tiltCount G f ≤ Fintype.card V * s := tilt_strong_from_le ..
  rw [Nat.mul_assoc]
  omega

/-- The total size of the directed mate lists is exactly the ordered
high-pair wedge mass. -/
theorem tilt_heavySum_eq (G : SimpleGraph V) (L : ℕ) :
    heavySum G L = ∑ x, ∑ v ∈ nb G x, h G L x v := by
  have hp (x z : V) : (if hi G L x z then cd G x z else 0) =
      ∑ v ∈ nb G x, if z ∈ nb G v ∧ hi G L x z then 1 else 0 := by
    by_cases hh : hi G L x z
    · rw [if_pos hh, cd, co, ← filter_mem_eq_inter, card_filter]
      refine sum_congr rfl fun v _ ↦ ?_
      simp [hh, G.adj_comm z v]
    · simp [hh]
  unfold heavySum
  simp_rw [hp]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [sum_boole]
  change ((univ : Finset V).filter (fun z ↦ z ∈ nb G v ∧ hi G L x z)).card = (mates G L x v).card
  apply congrArg Finset.card
  ext z
  simp [mates]

theorem tilt_heavySum_le (G : SimpleGraph V) (L K : ℕ)
    (hK : ∀ x y, G.Adj x y → h G L x y ≤ K) : heavySum G L ≤ mass G * K := by
  rw [tilt_heavySum_eq]
  calc
    _ ≤ ∑ x, ∑ _v ∈ nb G x, K := sum_le_sum fun x _ ↦ sum_le_sum fun v hv ↦ hK x v ((mem_nb ..).mp hv)
    _ = _ := by simp [mass, sum_mul]

/-- The opposed lists at the spine have an ordinary label in common. -/
def tiltOverlap (G : SimpleGraph V) (L : ℕ) (x y : V) : Prop :=
  ¬ Disjoint (mates G L x y) (mates G L y x)

/-- Counting overlap by triples costs at most `K` per adjacent high ordered
pair; the factor `L` is paid by its codegree. -/
theorem tilt_overlap_mul_le (G : SimpleGraph V) (L K : ℕ)
    (hK : ∀ x y, G.Adj x y → h G L x y ≤ K) :
    tiltCount G (tiltOverlap G L) * L ≤ heavySum G L * K := by
  let score (x y z : V) : ℕ := if hi G L x z ∧ hi G L z y then 1 else 0
  have hlocal (x y : V) : (if tiltOverlap G L x y then 1 else 0) ≤ ∑ z ∈ nb G x, score x y z := by
    by_cases ho : tiltOverlap G L x y
    · obtain ⟨z, hz₁, hz₂⟩ := not_disjoint_iff.mp ho
      obtain ⟨_, hzx⟩ := mem_filter.mp hz₁
      obtain ⟨hz, hzy⟩ := mem_filter.mp hz₂
      have he : score x y z = 1 := if_pos ⟨hzx, (tilt_hi_comm ..).mp hzy⟩
      rw [if_pos ho, ← he]
      exact single_le_sum (f := score x y) (fun _ _ ↦ Nat.zero_le _) hz
    · simp [ho]
  have hz (x z : V) : (∑ y ∈ nb G x, score x y z) = if hi G L x z then h G L z x else 0 := by
    by_cases hhi : hi G L x z
    · simp only [score, hhi, true_and, if_true, h, mates, card_filter]
    · simp [score, hhi]
  have hsum : tiltCount G (tiltOverlap G L) ≤
      ∑ x, ∑ z ∈ nb G x, if hi G L x z then h G L z x else 0 := by
    rw [tiltCount_sum]
    refine sum_le_sum fun x _ ↦ ?_
    calc
      _ ≤ ∑ y ∈ nb G x, ∑ z ∈ nb G x, score x y z := sum_le_sum fun y _ ↦ hlocal x y
      _ = ∑ z ∈ nb G x, ∑ y ∈ nb G x, score x y z := sum_comm
      _ = _ := sum_congr rfl fun z _ ↦ hz x z
  calc
    _ ≤ (∑ x, ∑ z ∈ nb G x, if hi G L x z then h G L z x else 0) * L := Nat.mul_le_mul_right _ hsum
    _ ≤ ∑ x, ∑ z ∈ nb G x, (if hi G L x z then cd G x z else 0) * K := by
      simp only [sum_mul]
      refine sum_le_sum fun x _ ↦ sum_le_sum fun z hzx ↦ ?_
      by_cases hh : hi G L x z
      · simp only [if_pos hh]
        rw [Nat.mul_comm (cd G x z)]
        exact Nat.mul_le_mul (hK z x ((mem_nb ..).mp hzx).symm) hh.2
      · simp [hh]
    _ ≤ ∑ x, ∑ z, (if hi G L x z then cd G x z else 0) * K :=
      sum_le_sum fun _ _ ↦ sum_le_sum_of_subset (subset_univ _)
    _ = _ := by simp only [heavySum, sum_mul]

/-- Explicit `O(m K²/L)` directed overlap bound, with natural-number division. -/
theorem tilt_overlap_le (G : SimpleGraph V) (L K : ℕ) (hL : 0 < L)
    (hK : ∀ x y, G.Adj x y → h G L x y ≤ K) :
    tiltCount G (tiltOverlap G L) ≤ mass G * K^2 / L := by
  apply (Nat.le_div_iff_mul_le hL).mpr
  calc
    _ ≤ heavySum G L * K := tilt_overlap_mul_le G L K hK
    _ ≤ (mass G * K) * K := Nat.mul_le_mul_right _ (tilt_heavySum_le G L K hK)
    _ = _ := by ring

/-- Exceptional mixed/outside incidences are precisely those for which the
ordinary strict lower rate will not be required. -/
def tiltExceptional (G : SimpleGraph V) (U : Finset V) (L r : ℕ) (x y : V) : Prop :=
  tiltTouch U x y ∧ (strong G L r x y ∨ tiltOverlap G L x y)

theorem tilt_exceptional_count_le (G : SimpleGraph V) (L r s K : ℕ) (hL : 0 < L)
    (hK : ∀ x y, G.Adj x y → h G L x y ≤ K) :
    tiltCount G (tiltExceptional G (good G L r s) L r) ≤
      2 * Fintype.card V * s + mass G * K^2 / L := by
  apply (tiltCount_le_add G _ (fun x y ↦ tiltTouch (good G L r s) x y ∧ strong G L r x y)
    (tiltOverlap G L) ?_).trans (Nat.add_le_add (tilt_strong_touch_le ..) (tilt_overlap_le G L K hL hK))
  rintro x y ⟨ht, hs | ho⟩
  · exact Or.inl ⟨ht, hs⟩
  · exact Or.inr ho

end
end Inv713
