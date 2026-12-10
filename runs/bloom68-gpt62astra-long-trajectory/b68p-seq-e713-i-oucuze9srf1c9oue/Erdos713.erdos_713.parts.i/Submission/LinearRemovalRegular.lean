import Mathlib

/-!
# Simultaneous regularization of ternary relations

The partition is a coloring of the common vertex set, not an equipartition.
`Regular` tests all rectangular subsets, with error relative to the **whole**
box. The cell parameter need not be exactly the cell mean. Instead, on each
bad box we take a step of size `η` towards a discrepancy witness and clip the
result to `[0,1]`. The decrease of squared prediction error pays for the full
volume of that box. One common refinement encodes all the witnesses at once.
-/

namespace Shadow713.LinearRemoval

open Finset
noncomputable section
universe u

/-- Ordered ternary tuple, in the slot order specified by a pattern row. -/
abbrev Triple (X : Type*) := Fin 3 → X

open scoped Classical in
/-- A fiber of the vertex coloring. -/
def part {X C : Type*} [Fintype X] (p : X → C) (c : C) : Finset X :=
  univ.filter (p · = c)

/-- The Cartesian product of the coordinate sets, represented as a finset of maps. -/
def box {I X : Type*} [Fintype I] [DecidableEq I] (P : I → Finset X) := Fintype.piFinset P

@[simp] theorem mem_part {X C : Type*} [Fintype X] {p : X → C} {c x} :
    x ∈ part p c ↔ p x = c := by simp [part]

@[simp] theorem mem_box {I X : Type*} [Fintype I] [DecidableEq I] {P : I → Finset X} {x} :
    x ∈ box P ↔ ∀ i, x i ∈ P i := Fintype.mem_piFinset

@[simp] theorem card_box {I X : Type*} [Fintype I] [DecidableEq I] (P : I → Finset X) :
    (box P).card = ∏ i, (P i).card := Fintype.card_piFinset _

theorem sum_boxes {I X C : Type*} [Fintype I] [DecidableEq I] [Fintype X] [Fintype C]
    (p : X → C) (f : (I → X) → ℝ) :
    ∑ c : I → C, ∑ x ∈ box (part p ∘ c), f x = ∑ x, f x := by
  classical
  convert Finset.sum_fiberwise univ (fun x : I → X ↦ p ∘ x) f using 2 with c
  congr 1
  ext x
  simp [Function.comp_def, funext_iff]

/-- A (relative, unnormalized) rectangular discrepancy test. -/
def Regular {X : Type*} (f : Triple X → ℝ) (P : Fin 3 → Finset X) (d η : ℝ) : Prop :=
  ∀ W : Fin 3 → Finset X, (∀ i, W i ⊆ P i) →
    |∑ x ∈ box W, (f x - d)| ≤ η * (box P).card

open scoped Classical in
/-- Weight charged for a single irregular box. -/
def badWeight {X : Type*} (f : Triple X → ℝ) (P : Fin 3 → Finset X) (d η : ℝ) : ℝ :=
  if Regular f P d η then 0 else (box P).card

private def clip (a : ℝ) := max 0 (min 1 a)

private theorem clip_mem (a : ℝ) : clip a ∈ Set.Icc 0 1 :=
  ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩

private theorem clip_loss (a y : ℝ) (hy : y ∈ Set.Icc 0 1) :
    (y - clip a)^2 ≤ (y - a)^2 := by
  obtain ⟨hy₀, hy₁⟩ := hy
  unfold clip
  rcases le_total a 0 with ha|ha
  · rw [min_eq_right (ha.trans zero_le_one), max_eq_left ha]
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  · rcases le_total a 1 with hb|hb
    · rw [min_eq_right hb, max_eq_right ha]
    · rw [min_eq_left hb, max_eq_right zero_le_one]
      nlinarith [mul_nonneg (by linarith : 0 ≤ a-1) (by linarith : 0 ≤ a+1-2*y)]

open scoped Classical in
private theorem fit_box {X : Type*} (f : Triple X → ℝ) (hf : ∀ x, f x ∈ Set.Icc 0 1)
    (P : Fin 3 → Finset X) (d η : ℝ) (hd : d ∈ Set.Icc 0 1) (hη : 0 < η) :
    ∃ (W : Fin 3 → Finset X) (v : ℝ), v ∈ Set.Icc 0 1 ∧
      (∑ x ∈ box P, (f x - (if x ∈ box W then v else d))^2) +
        η^2 * badWeight f P d η ≤ ∑ x ∈ box P, (f x - d)^2 := by
  classical
  by_cases h : Regular f P d η
  · exact ⟨P, d, hd, by simp [badWeight, h]⟩
  have hh := h
  unfold Regular at hh
  push Not at hh
  obtain ⟨W, hW, hw⟩ := hh
  have hsub : box W ⊆ box P := Fintype.piFinset_subset _ _ hW
  let e := ∑ x ∈ box W, (f x - d)
  have he : η * (box P).card < |e| := hw
  obtain ⟨s, hs, hse⟩ : ∃ s : ℝ, s^2 = η^2 ∧ η^2 * (box P).card ≤ s*e := by
    by_cases hpos : 0 ≤ e
    · rw [abs_of_nonneg hpos] at he
      exact ⟨η, rfl, by nlinarith [mul_le_mul_of_nonneg_left he.le hη.le]⟩
    · rw [abs_of_neg (lt_of_not_ge hpos)] at he
      exact ⟨-η, by ring, by nlinarith [mul_le_mul_of_nonneg_left he.le hη.le]⟩
  refine ⟨W, clip (d+s), clip_mem _, ?_⟩
  rw [badWeight, if_neg h]
  have hcost : (∑ x ∈ box W, (s^2 - (2*s)*(f x-d))) + η^2 * (box P).card ≤ 0 := by
    rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, hs]
    change (box W).card * η^2 - 2*s*e + _ ≤ 0
    have hc : ((box W).card : ℝ) ≤ (box P).card := by exact_mod_cast card_le_card hsub
    nlinarith [mul_le_mul_of_nonneg_right hc (sq_nonneg η)]
  have hinner : ∀ x ∈ box W, (f x - clip (d+s))^2 ≤
      (f x - d)^2 + (s^2 - (2*s)*(f x-d)) := by
    intro x _
    calc _ ≤ (f x - (d+s))^2 := clip_loss _ _ (hf x)
         _ = _ := by ring
  have hi := sum_le_sum hinner
  rw [sum_add_distrib] at hi
  rw [← sum_sdiff hsub (f := fun x ↦ (f x - (if x ∈ box W then clip (d+s) else d))^2),
      ← sum_sdiff hsub (f := fun x ↦ (f x-d)^2)]
  have hout : (∑ x ∈ box P \ box W, (f x - (if x ∈ box W then clip (d+s) else d))^2) =
      ∑ x ∈ box P \ box W, (f x - d)^2 := by
    apply sum_congr rfl
    exact fun x hx ↦ by rw [if_neg (mem_sdiff.mp hx).2]
  have hin : (∑ x ∈ box W, (f x - (if x ∈ box W then clip (d+s) else d))^2) =
      ∑ x ∈ box W, (f x - clip (d+s))^2 := sum_congr rfl fun x hx ↦ by rw [if_pos hx]
  linarith

/-- Total irregular volume, summed over all row-specific relations. -/
def badMass {m k : ℕ} {X : Type*} [Fintype X] (f : Fin m → Triple X → ℝ)
    (p : X → Fin k) (d : Fin m → Triple (Fin k) → ℝ) (η : ℝ) : ℝ :=
  ∑ i, ∑ c, badWeight (f i) (part p ∘ c) (d i c) η

private def loss {m k : ℕ} {X : Type*} [Fintype X] (f : Fin m → Triple X → ℝ)
    (p : X → Fin k) (d : Fin m → Triple (Fin k) → ℝ) : ℝ :=
  ∑ i, ∑ x, (f i x - d i (p ∘ x))^2

private abbrev Palette (m k : ℕ) := Fin k × (Fin m → Triple (Fin k) → Fin 3 → Bool)

private def next (m k : ℕ) := Fintype.card (Palette m k)

private theorem improve {m k : ℕ} {X : Type*} [Fintype X] (f : Fin m → Triple X → ℝ)
    (hf : ∀ i x, f i x ∈ Set.Icc 0 1) (p : X → Fin k) (d : Fin m → Triple (Fin k) → ℝ)
    (hd : ∀ i c, d i c ∈ Set.Icc 0 1) (η : ℝ) (hη : 0 < η) :
    ∃ (q : X → Fin (next m k)) (a : Fin m → Triple (Fin (next m k)) → ℝ),
      (∀ i c, a i c ∈ Set.Icc 0 1) ∧ loss f q a + η^2 * badMass f p d η ≤ loss f p d := by
  classical
  choose W v hv hfit using fun i c ↦ fit_box (f i) (hf i) (part p ∘ c) (d i c) η (hd i c) hη
  let g : Palette m k ≃ Fin (next m k) := Fintype.equivFin _
  let q : X → Fin (next m k) := fun x ↦ g (p x, fun i c j ↦ decide (x ∈ W i c j))
  let old (t : Triple (Fin (next m k))) : Triple (Fin k) := fun j ↦ (g.symm (t j)).1
  let a (i : Fin m) (t : Triple (Fin (next m k))) :=
    if ∀ j, (g.symm (t j)).2 i (old t) j = true then v i (old t) else d i (old t)
  refine ⟨q, a, fun i t ↦ ?_, ?_⟩
  · dsimp only [a]; split <;> first | apply hv | apply hd
  have hold (x : Triple X) : old (q ∘ x) = p ∘ x := by ext j; simp [old,q]
  have ha (i) (x : Triple X) : a i (q ∘ x) =
      if x ∈ box (W i (p ∘ x)) then v i (p ∘ x) else d i (p ∘ x) := by
    simp [a, hold, q, Function.comp_apply]
  have hloc (i : Fin m) (c : Triple (Fin k)) :
      (∑ x ∈ box (part p ∘ c), (f i x - a i (q ∘ x))^2) +
        η^2 * badWeight (f i) (part p ∘ c) (d i c) η ≤
      ∑ x ∈ box (part p ∘ c), (f i x - d i (p ∘ x))^2 := by
    have hc (x) (hx : x ∈ box (part p ∘ c)) : p ∘ x = c :=
      funext fun j ↦ (mem_part (p := p)).mp (mem_box.mp hx j)
    convert hfit i c using 1
    · congr 1
      exact sum_congr rfl fun x hx ↦ by rw [ha, hc x hx]
    · exact sum_congr rfl fun x hx ↦ by rw [hc x hx]
  have h := sum_le_sum (s := univ) fun i _ ↦ sum_le_sum (s := univ) fun c _ ↦ hloc i c
  simpa only [sum_add_distrib, sum_boxes, ← mul_sum, loss, badMass] using h

-- A uniform upper bound on the number of colors in a search of at most `n` steps.
private def bound (m : ℕ) : ℕ → ℕ → ℕ
  | 0, k => k
  | n+1, k => max k (bound m n (next m k))

private theorem search {m : ℕ} {X : Type*} [Fintype X] (f : Fin m → Triple X → ℝ)
    (hf : ∀ i x, f i x ∈ Set.Icc 0 1) (η β : ℝ) (hη : 0 < η) (n k : ℕ)
    (p : X → Fin k) (d : Fin m → Triple (Fin k) → ℝ) (hd : ∀ i c, d i c ∈ Set.Icc 0 1)
    (hbudget : loss f p d < n * (η^2 * β) * (Fintype.card X : ℝ)^3) :
    ∃ (l : ℕ) (q : X → Fin l) (a : Fin m → Triple (Fin l) → ℝ), l ≤ bound m n k ∧
      (∀ i c, a i c ∈ Set.Icc 0 1) ∧ badMass f q a η ≤ β * (Fintype.card X : ℝ)^3 := by
  induction n generalizing k with
  | zero =>
    simp only [Nat.cast_zero, zero_mul] at hbudget
    have hn : 0 ≤ loss f p d := by unfold loss; positivity
    exact (not_lt_of_ge hn hbudget).elim
  | succ n ih =>
    by_cases hg : badMass f p d η ≤ β * (Fintype.card X : ℝ)^3
    · exact ⟨k,p,d,le_max_left ..,hd,hg⟩
    obtain ⟨q, a, ha, hh⟩ := improve f hf p d hd η hη
    have hb : loss f q a < n * (η^2 * β) * (Fintype.card X : ℝ)^3 := by
      rw [Nat.cast_succ] at hbudget
      nlinarith only [hbudget, hh, mul_le_mul_of_nonneg_left (le_of_not_ge hg) (sq_nonneg η)]
    obtain ⟨l, q', a', hl, rest⟩ := ih _ q a ha hb
    exact ⟨l, q', a', hl.trans (le_max_right ..), rest⟩

/-- A common coloring of bounded complexity for `m` functions on ordered triples.
Apart from boxes of total volume at most `β |X|³` (summed over all rows), the
corresponding scalar model passes every relative rectangular discrepancy test. -/
theorem regularize (m : ℕ) (η β : ℝ) (hη : 0 < η) (hβ : 0 < β) :
    ∃ K : ℕ, 0 < K ∧ ∀ (X : Type u) [Fintype X] [Nonempty X] (f : Fin m → Triple X → ℝ),
      (∀ i x, f i x ∈ Set.Icc 0 1) →
      ∃ (k : ℕ) (p : X → Fin k) (d : Fin m → Triple (Fin k) → ℝ), k ≤ K ∧
        (∀ i c, d i c ∈ Set.Icc 0 1) ∧ badMass f p d η ≤ β * (Fintype.card X : ℝ)^3 := by
  have hpos : 0 < η^2*β := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt ((m : ℝ)/(η^2*β))
  refine ⟨bound m n 1 + 1, Nat.zero_lt_succ _, ?_⟩
  intro X _ _ f hf
  let p : X → Fin 1 := fun _ ↦ 0
  let d : Fin m → Triple (Fin 1) → ℝ := fun _ _ ↦ 0
  have hbound : loss f p d ≤ (m : ℝ)*(Fintype.card X : ℝ)^3 := by
    calc loss f p d ≤ ∑ _ : Fin m, ∑ _ : Triple X, (1 : ℝ) := by
           apply sum_le_sum; intro i _; apply sum_le_sum; intro x _
           obtain ⟨hl, hu⟩ := hf i x
           dsimp only [d]; rw [sub_zero]
           nlinarith [mul_nonneg hl (sub_nonneg.mpr hu)]
         _ = _ := by simp [Triple]
  have hc : 0 < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
  have hh := hbound.trans_lt (mul_lt_mul_of_pos_right ((div_lt_iff₀ hpos).mp hn) (pow_pos hc 3))
  obtain ⟨k,q,a,hk,rest⟩ := search f hf η β hη n 1 p d (by simp [d]) hh
  exact ⟨k,q,a,Nat.le_succ_of_le hk,rest⟩

end
end Shadow713.LinearRemoval
