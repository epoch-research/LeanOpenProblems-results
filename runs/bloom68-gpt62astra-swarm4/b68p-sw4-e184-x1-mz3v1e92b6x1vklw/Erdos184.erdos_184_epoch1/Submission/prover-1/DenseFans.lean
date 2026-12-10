import Submission.DenseTypes

/-!
# Descending fans within dense cells

Grow a region from the neighbors of each target, recruiting vertices with many
neighbors already inside. A cut count bounds how many are recruited. We use a
block estimate on the remaining cardinalities, entirely in natural numbers:
`100` blocks of `2 * b ^ 4` steps suffice, since each block shrinks the
remainder by a factor of `b + 1`.
-/

open SimpleGraph Finset

namespace EGDense

variable {V : Type*}

/-- Double-count the cut by the degrees of vertices on its second side. -/
private theorem cross_sum_right (G : SimpleGraph V) (a s : Finset V) :
    cross G a s = ∑ z ∈ s, (nb G a z).card := by
  classical
  have := G.symm
  calc
    cross G a s = cross G s a := Rel.card_interedges_comm (r := G.Adj) a s
    _ = _ := by simp only [cross, nb, card_filter, sum_product]

/-- If values bounded by `a` have average at least `a/d`, a fraction at least
`1/(2*d)` must be at least `a/(2*d)`. All thresholds are division-free. -/
private theorem many_above_threshold (s : Finset V) (f : V → ℕ) (a d : ℕ)
    (ha : 0 < a) (hf : ∀ x ∈ s, f x ≤ a) (havg : a * s.card ≤ d * ∑ x ∈ s, f x) :
    s.card ≤ (2 * d) * (s.filter fun x ↦ a ≤ (2 * d) * f x).card := by
  classical
  let k := 2 * d
  let g := s.filter fun x ↦ a ≤ k * f x
  have hg : g ⊆ s := filter_subset _ _
  have hsmall (x) (hx : x ∈ s \ g) : k * f x ≤ a := by
    apply le_of_lt (lt_of_not_ge _)
    exact fun h ↦ (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1, h⟩)
  have hsum : k * (∑ x ∈ s, f x) ≤ a * s.card + a * (k * g.card) := calc
    _ = ∑ x ∈ s, k * f x := mul_sum ..
    _ = (∑ x ∈ s \ g, k * f x) + ∑ x ∈ g, k * f x := (sum_sdiff hg).symm
    _ ≤ (∑ _x ∈ s \ g, a) + ∑ _x ∈ g, k * a := Nat.add_le_add (sum_le_sum hsmall)
      (sum_le_sum fun x hx ↦ Nat.mul_le_mul_left k (hf x (hg hx)))
    _ = (s \ g).card * a + g.card * (k * a) := by simp
    _ ≤ s.card * a + g.card * (k * a) := by gcongr; exact sdiff_subset
    _ = a * s.card + a * (k * g.card) := by ac_rfl
  have h : a * s.card + a * s.card ≤ a * s.card + a * (k * g.card) := calc
    _ = 2 * (a * s.card) := by omega
    _ ≤ 2 * (d * ∑ x ∈ s, f x) := Nat.mul_le_mul_left _ havg
    _ = k * (∑ x ∈ s, f x) := (mul_assoc ..).symm
    _ ≤ _ := hsum
  exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_left h) ha

/-- A purely discrete exhaustion bound. During a block of `s` steps the
remaining size is at least the size at the end. Summing the guaranteed
losses gives `(k + s) * r (t + s) ≤ k * r t`. Thus a block of `k * b` steps cuts the
remainder by a factor of `b + 1`, and `n` blocks suffice if `r 0 ≤ b ^ n`. -/
private theorem exhausted {r : ℕ → ℕ} {k b n : ℕ} (hk : 0 < k) (hn : n ≠ 0)
    (hstep : ∀ t, k * r (t + 1) + r t ≤ k * r t) (h₀ : r 0 ≤ b ^ n) :
    r (n * (k * b)) = 0 := by
  have hmono (t : ℕ) : r (t + 1) ≤ r t :=
    Nat.le_of_mul_le_mul_left ((Nat.le_add_right _ _).trans (hstep t)) hk
  have block (t s : ℕ) : (k + s) * r (t + s) ≤ k * r t := by
    induction s with
    | zero => simp
    | succ s ih =>
      calc
        (k + (s + 1)) * r (t + (s + 1)) =
            (k * r (t + s + 1) + r (t + s + 1)) + s * r (t + s + 1) := by
          rw [← Nat.add_assoc t]; ring
        _ ≤ k * r (t + s) + s * r (t + s) := Nat.add_le_add
          ((Nat.add_le_add_left (hmono _) _).trans (hstep _)) (Nat.mul_le_mul_left _ (hmono _))
        _ = (k + s) * r (t + s) := (add_mul ..).symm
        _ ≤ _ := ih
  have shrink (t : ℕ) : (b + 1) * r (t + k * b) ≤ r t := by
    apply Nat.le_of_mul_le_mul_left _ hk
    calc
      k * ((b + 1) * r (t + k * b)) = (k + k * b) * r (t + k * b) := by ring
      _ ≤ _ := block _ _
  have iterate (j : ℕ) : (b + 1) ^ j * r (j * (k * b)) ≤ r 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, Nat.succ_mul, mul_assoc]
      exact (Nat.mul_le_mul_left _ (shrink _)).trans ih
  by_contra hne
  have hr := Nat.mul_le_mul_left ((b + 1) ^ n) (Nat.one_le_iff_ne_zero.mpr hne)
  rw [mul_one] at hr
  exact (Nat.not_lt_of_ge ((hr.trans (iterate n)).trans h₀))
    (Nat.pow_lt_pow_left (Nat.lt_succ_self b) hn)

open Classical in
/-- Vertices of the cell outside `a` with at least the threshold number
of neighbors inside `a`. -/
private noncomputable def recruits (G : SimpleGraph V) (k : ℕ) (c a : Finset V) : Finset V :=
  (c \ a).filter fun x ↦ a.card ≤ k * (nb G a x).card

open Classical in
private theorem recruits_sub (G : SimpleGraph V) (k : ℕ) (c a : Finset V) :
    recruits G k c a ⊆ c \ a := filter_subset _ _

section Regions

variable [Fintype V] {G : SimpleGraph V} {b : ℕ}

open Classical in
private noncomputable def region (C : CellData G b) (y : V) : ℕ → Finset V
  | 0 => nb G (fiber C.lab (C.lab y)) y
  | t + 1 =>
    let a := region C y t
    a ∪ recruits G (2 * b ^ 3) (fiber C.lab (C.lab y)) a

private theorem region_mono (C : CellData G b) (y : V) : Monotone (region C y) := by
  classical
  exact monotone_nat_of_le_succ fun _ ↦ subset_union_left

private theorem region_sub (C : CellData G b) (y : V) (t : ℕ) :
    region C y t ⊆ fiber C.lab (C.lab y) := by
  classical
  induction t with
  | zero => exact filter_subset _ _
  | succ t ih => exact union_subset ih ((recruits_sub ..).trans sdiff_subset)

private theorem region_size (C : CellData G b) (y : V) (t : ℕ) :
    b ^ 93 ≤ (region C y t).card :=
  (C.deg y).trans (card_le_card (region_mono C y (Nat.zero_le t)))

open Classical in
private theorem remainder_step (C : CellData G b) (y : V) (hb : 0 < b) (t : ℕ) :
    let c := fiber C.lab (C.lab y)
    let k := 2 * b ^ 3
    k * (c \ region C y (t + 1)).card + (c \ region C y t).card ≤
      k * (c \ region C y t).card := by
  let c := fiber C.lab (C.lab y)
  let k := 2 * b ^ 3
  let a := region C y t
  let s := c \ a
  let g := recruits G k c a
  have hcount : s.card ≤ k * g.card := by
    apply many_above_threshold s (fun z ↦ (nb G a z).card) a.card (b ^ 3)
    · exact (pow_pos hb 93).trans_le (region_size C y t)
    · exact fun z _ ↦ card_filter_le _ _
    · rw [← cross_sum_right]
      exact C.expand _ a (region_sub C y t)
  have hsplit : (c \ region C y (t + 1)).card + g.card = s.card := by
    change (c \ (a ∪ g)).card + g.card = (c \ a).card
    rw [show c \ (a ∪ g) = (c \ a) \ g from (sdiff_sdiff c a g).symm]
    exact card_sdiff_add_card_eq_card (recruits_sub ..)
  calc
    k * (c \ region C y (t + 1)).card + s.card ≤
        k * (c \ region C y (t + 1)).card + k * g.card := Nat.add_le_add_left hcount _
    _ = k * s.card := by rw [← mul_add, hsplit]

private theorem covered (C : CellData G b) (hb : 15 ≤ b) (hhi : Fintype.card V ≤ b ^ 100)
    (y : V) : fiber C.lab (C.lab y) ⊆ region C y (b ^ 6) := by
  classical
  let c := fiber C.lab (C.lab y)
  let k := 2 * b ^ 3
  let r (t : ℕ) := (c \ region C y t).card
  have hbpos : 0 < b := by omega
  have hk : 0 < k := by dsimp [k]; positivity
  have h₀ : r 0 ≤ b ^ 100 := (card_le_univ _).trans hhi
  have hz : r (100 * (k * b)) = 0 := exhausted hk (by decide : 100 ≠ 0)
    (remainder_step C y hbpos) h₀
  have ht : 100 * (k * b) ≤ b ^ 6 := calc
    _ = 200 * b ^ 4 := by dsimp [k]; ring
    _ ≤ b ^ 2 * b ^ 4 := Nat.mul_le_mul_right _
      ((by decide : 200 ≤ 15 ^ 2).trans (Nat.pow_le_pow_left hb 2))
    _ = b ^ 6 := by rw [← pow_add]
  exact (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hz)).trans (region_mono C y ht)

end Regions

open Classical in
/-- The least entry time, with an arbitrary zero value for unreachable vertices. -/
private noncomputable def firstEntry (A : ℕ → Finset V) (x : V) : ℕ :=
  if h : ∃ t, x ∈ A t then Nat.find h else 0

private theorem firstEntry_le {A : ℕ → Finset V} {x : V} {t : ℕ} (h : x ∈ A t) :
    firstEntry A x ≤ t := by
  classical
  have hx : ∃ n, x ∈ A n := ⟨t, h⟩
  rw [firstEntry, dif_pos hx]
  exact Nat.find_min' hx h

private theorem mem_firstEntry {A : ℕ → Finset V} {x : V} (h : ∃ t, x ∈ A t) :
    x ∈ A (firstEntry A x) := by
  classical
  rw [firstEntry, dif_pos h]
  exact Nat.find_spec h

/-- The internal descending fans exist for `b ≥ 15`, with only an upper bound
on the graph order. -/
theorem exists_fanData_of_card_le [Fintype V] (G : SimpleGraph V) (b : ℕ) (hb : 15 ≤ b)
    (hhi : Fintype.card V ≤ b ^ 100) (C : CellData G b) : Nonempty (FanData G b C) := by
  classical
  let A := region C
  let L (y x : V) := firstEntry (A y) x
  let D (y x : V) := if C.lab x = C.lab y ∧ L y x ≠ 0 then
    nb G (A y (L y x - 1)) x else ∅
  have hcover (y x : V) (h : C.lab x = C.lab y) : x ∈ A y (b ^ 6) :=
    covered C hb hhi y ((mem_fiber ..).mpr h)
  have hlevel (y x : V) (h : C.lab x = C.lab y) : x ∈ A y (L y x) :=
    mem_firstEntry ⟨b ^ 6, hcover y x h⟩
  have hbpos : 0 < b := by omega
  have hk : 0 < 2 * b ^ 3 := by positivity
  have hnum : (2 * b ^ 3) * b ^ 88 ≤ b ^ 93 := calc
    _ = 2 * b ^ 91 := by rw [mul_assoc, ← pow_add]
    _ ≤ b ^ 2 * b ^ 91 := Nat.mul_le_mul_right _
      ((by decide : 2 ≤ 15 ^ 2).trans (Nat.pow_le_pow_left hb 2))
    _ = _ := by rw [← pow_add]
  refine ⟨{ level := L, bound := ?_, zero := ?_, down := D, large := ?_, mem := ?_ }⟩
  · intro y x h
    exact firstEntry_le (hcover y x h)
  · intro y x h hz
    have hx := hlevel y x h
    rw [hz] at hx
    exact ((mem_nb ..).mp hx).2.symm
  · intro y x h hne
    simp only [D, if_pos (And.intro h hne)]
    let t := L y x - 1
    have ht : t + 1 = L y x := by dsimp [t]; omega
    have hx : x ∈ A y (t + 1) := by rw [ht]; exact hlevel y x h
    have hold : x ∉ A y t := by
      intro hx₀
      have : L y x ≤ t := firstEntry_le hx₀
      omega
    have hnew : x ∈ recruits G (2 * b ^ 3) (fiber C.lab (C.lab y)) (A y t) :=
      (mem_union.mp hx).resolve_left hold
    have hthresh : (A y t).card ≤ (2 * b ^ 3) * (nb G (A y t) x).card :=
      (mem_filter.mp hnew).2
    exact Nat.le_of_mul_le_mul_left (hnum.trans ((region_size C y t).trans hthresh)) hk
  · intro y x u hu
    by_cases h : C.lab x = C.lab y ∧ L y x ≠ 0
    · have hnb : u ∈ nb G (A y (L y x - 1)) x := by simpa only [D, if_pos h] using hu
      obtain ⟨huA, hxu⟩ := (mem_nb ..).mp hnb
      have huC : C.lab u = C.lab y := (mem_fiber ..).mp (region_sub C y _ huA)
      have hule : L y u ≤ L y x - 1 := firstEntry_le huA
      exact ⟨hxu, huC.trans h.1.symm, by have := h.2; omega⟩
    · simp [D, h] at hu

/-- Fan existence in the large-`b` size window. -/
theorem exists_fanData [Fintype V] (G : SimpleGraph V) (b : ℕ) (hb : 1000 ≤ b)
    (_hlo : b ^ 99 ≤ Fintype.card V) (hhi : Fintype.card V ≤ b ^ 100) (C : CellData G b) :
    Nonempty (FanData G b C) :=
  exists_fanData_of_card_le G b (by omega) hhi C

end EGDense
