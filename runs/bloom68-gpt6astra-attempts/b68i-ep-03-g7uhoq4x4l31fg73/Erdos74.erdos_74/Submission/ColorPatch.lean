import Submission.GraphCore

/-!
# Splicing two-colorings through a three-color annulus

A four-layer palette interpolates between two proper two-colorings.  It gives a
three-coloring that preserves a prescribed inner coloring and agrees with a
prescribed two-coloring beyond the annulus.  A block-pigeonhole argument also
finds a width-three annulus avoiding a finite set of center levels, with bound
`S.card * (2 * R + 4) + 3 < r`.
-/

namespace Erdos74Counterexample

open SimpleGraph

universe u
variable {V : Type u}

/-- The four-layer interpolation palette.  Layer zero uses `q`, and layers at
least three use `p`.  The two intermediate layers use the third color only
where the two two-colorings disagree. -/
def splicePalette (i : ℕ) (p q : Fin 2) : Fin 3 :=
  if i = 0 then colorIncl q
  else if 3 ≤ i then colorIncl p
  else if q = p then colorIncl p
  else if p = 0 then 2
  else if i = 1 then 0 else 1

@[simp] theorem splicePalette_zero (p q : Fin 2) :
    splicePalette 0 p q = colorIncl q := by
  simp [splicePalette]

theorem splicePalette_of_three_le {i : ℕ} (hi : 3 ≤ i) (p q : Fin 2) :
    splicePalette i p q = colorIncl p := by
  simp [splicePalette, hi, show i ≠ 0 by omega]

/-- Adjacent layers of the palette are compatible whenever both input
colorings assign different colors to the two endpoints. -/
theorem splicePalette_ne {i j : ℕ} {p p' q q' : Fin 2}
    (hi : i ≤ 3) (hj : j ≤ 3)
    (hij : i ≤ j + 1) (hji : j ≤ i + 1)
    (hp : p ≠ p') (hq : q ≠ q') :
    splicePalette i p q ≠ splicePalette j p' q' := by
  fin_cases p <;> fin_cases p' <;> try contradiction
  all_goals fin_cases q <;> fin_cases q' <;> try contradiction
  all_goals
    interval_cases i <;> interval_cases j <;>
      norm_num [splicePalette, colorIncl] at * <;> decide

/-- Preserve `c` through level `a`, then interpolate from `q` to `p`. -/
def spliceColor (level : V → ℕ) (p q : V → Fin 2) (c : V → Fin 3)
    (a : ℕ) (v : V) : Fin 3 :=
  if level v ≤ a then c v
  else splicePalette (level v - a) (p v) (q v)

theorem spliceColor_eq_inner (level : V → ℕ) (p q : V → Fin 2)
    (c : V → Fin 3) (a : ℕ) {v : V} (hv : level v ≤ a) :
    spliceColor level p q c a v = c v := by
  simp [spliceColor, hv]

theorem spliceColor_eq_outer (level : V → ℕ) (p q : V → Fin 2)
    (c : V → Fin 3) (a : ℕ) {v : V} (hv : a + 3 ≤ level v) :
    spliceColor level p q c a v = colorIncl (p v) := by
  rw [spliceColor, if_neg (by omega)]
  exact splicePalette_of_three_le (by omega) _ _

theorem spliceColor_eq_palette (level : V → ℕ) (p q : V → Fin 2)
    (c : V → Fin 3) (a : ℕ)
    (hcq : ∀ v, level v = a → c v = colorIncl (q v))
    {v : V} (hv : a ≤ level v) :
    spliceColor level p q c a v = splicePalette (level v - a) (p v) (q v) := by
  unfold spliceColor
  split_ifs with h
  · have heq : level v = a := by omega
    rw [hcq v heq, heq, Nat.sub_self, splicePalette_zero]
  · rfl

/-- The generic palette-splicing theorem.  The level function changes by at
most one along an edge.  The coloring `p` is proper outside level `a`, `q` is
proper on the closed annulus `[a,a+3]`, and `c` is proper inside level `a`.
Only agreement of `c` with `q` on the boundary level `a` is needed. -/
theorem spliceColor_proper (G : SimpleGraph V) (level : V → ℕ)
    (p q : V → Fin 2) (c : V → Fin 3) (a : ℕ)
    (hlevel : ∀ ⦃v w⦄, G.Adj v w →
      level v ≤ level w + 1 ∧ level w ≤ level v + 1)
    (hp : ∀ ⦃v w⦄, G.Adj v w → a ≤ level v → a ≤ level w → p v ≠ p w)
    (hq : ∀ ⦃v w⦄, G.Adj v w →
      a ≤ level v → level v ≤ a + 3 →
      a ≤ level w → level w ≤ a + 3 → q v ≠ q w)
    (hc : ∀ ⦃v w⦄, G.Adj v w → level v ≤ a → level w ≤ a → c v ≠ c w)
    (hcq : ∀ v, level v = a → c v = colorIncl (q v)) :
    Proper₃ G (spliceColor level p q c a) := by
  intro v w hvw
  obtain ⟨hvw', hwv'⟩ := hlevel hvw
  by_cases hinner : level v ≤ a ∧ level w ≤ a
  · rw [spliceColor_eq_inner level p q c a hinner.1,
      spliceColor_eq_inner level p q c a hinner.2]
    exact hc hvw hinner.1 hinner.2
  by_cases houter : a + 3 ≤ level v ∧ a + 3 ≤ level w
  · rw [spliceColor_eq_outer level p q c a houter.1,
      spliceColor_eq_outer level p q c a houter.2]
    exact fun heq => hp hvw (by omega) (by omega) (colorIncl_injective heq)
  have hva : a ≤ level v := by omega
  have hwa : a ≤ level w := by omega
  have hvb : level v ≤ a + 3 := by omega
  have hwb : level w ≤ a + 3 := by omega
  rw [spliceColor_eq_palette level p q c a hcq hva,
    spliceColor_eq_palette level p q c a hcq hwa]
  exact splicePalette_ne (by omega) (by omega) (by omega) (by omega)
    (hp hvw hva hwa) (hq hvw hva hvb hwa hwb)

/-- Splicing preserves the entire inner coloring as well as prescribing the
outer coloring.  The agreement assumption is only on the boundary. -/
theorem exists_spliceColor (G : SimpleGraph V) (level : V → ℕ)
    (p q : V → Fin 2) (c : V → Fin 3) (a : ℕ)
    (hlevel : ∀ ⦃v w⦄, G.Adj v w →
      level v ≤ level w + 1 ∧ level w ≤ level v + 1)
    (hp : ∀ ⦃v w⦄, G.Adj v w → a ≤ level v → a ≤ level w → p v ≠ p w)
    (hq : ∀ ⦃v w⦄, G.Adj v w →
      a ≤ level v → level v ≤ a + 3 →
      a ≤ level w → level w ≤ a + 3 → q v ≠ q w)
    (hc : ∀ ⦃v w⦄, G.Adj v w → level v ≤ a → level w ≤ a → c v ≠ c w)
    (hcq : ∀ v, level v = a → c v = colorIncl (q v)) :
    ∃ d : V → Fin 3, Proper₃ G d ∧
      (∀ v, level v ≤ a → d v = c v) ∧
      (∀ v, a + 3 ≤ level v → d v = colorIncl (p v)) := by
  refine ⟨spliceColor level p q c a,
    spliceColor_proper G level p q c a hlevel hp hq hc hcq, ?_, ?_⟩
  · exact fun _ hv => spliceColor_eq_inner level p q c a hv
  · exact fun _ hv => spliceColor_eq_outer level p q c a hv

/-- A convenient splicing API with agreement on the whole annulus, and just
the properness and outer agreement in the conclusion. -/
theorem splice (G : SimpleGraph V) (level : V → ℕ)
    (p q : V → Fin 2) (c : V → Fin 3) (a : ℕ)
    (hlevel : ∀ ⦃v w⦄, G.Adj v w →
      level v ≤ level w + 1 ∧ level w ≤ level v + 1)
    (hp : ∀ ⦃v w⦄, G.Adj v w → a ≤ level v → a ≤ level w → p v ≠ p w)
    (hq : ∀ ⦃v w⦄, G.Adj v w →
      a ≤ level v → level v ≤ a + 3 →
      a ≤ level w → level w ≤ a + 3 → q v ≠ q w)
    (hc : ∀ ⦃v w⦄, G.Adj v w → level v ≤ a → level w ≤ a → c v ≠ c w)
    (hcq : ∀ v, a ≤ level v → level v ≤ a + 3 → c v = colorIncl (q v)) :
    ∃ d : V → Fin 3, Proper₃ G d ∧
      ∀ v, a + 3 ≤ level v → d v = colorIncl (p v) := by
  obtain ⟨d, hd, _, hout⟩ := exists_spliceColor G level p q c a hlevel hp hq hc
    (fun v hv => hcq v (by omega) (by omega))
  exact ⟨d, hd, hout⟩

/-- Among `S.card + 1` annuli with starts spaced by `2 * R + 4`, one is
farther than `R` from every prescribed center level.  Thus the constant in
the bound is `2 * R + 4`, not a larger block-spacing constant. -/
theorem exists_annulus_avoiding (S : Finset V) (level : V → ℕ) (R r : ℕ)
    (hr : S.card * (2 * R + 4) + 3 < r) :
    ∃ a : ℕ, 1 ≤ a ∧ a + 3 ≤ r ∧
      ∀ v ∈ S, ∀ j : ℕ, a ≤ j → j ≤ a + 3 → R < Nat.dist j (level v) := by
  classical
  let I := Fin (S.card + 1)
  let start : I → ℕ := fun i => i.val * (2 * R + 4) + 1
  have hstart (i : I) : 1 ≤ start i ∧ start i + 3 ≤ r := by
    have hmul : i.val * (2 * R + 4) ≤ S.card * (2 * R + 4) :=
      Nat.mul_le_mul_right _ (by have := i.isLt; omega)
    dsimp [start]
    omega
  by_contra hn
  push Not at hn
  have hbad : ∀ i : I, ∃ v : {v // v ∈ S}, ∃ j : ℕ,
      start i ≤ j ∧ j ≤ start i + 3 ∧ Nat.dist j (level v.val) ≤ R := by
    intro i
    obtain ⟨v, hv, j, hj⟩ := hn (start i) (hstart i).1 (hstart i).2
    exact ⟨⟨v, hv⟩, j, hj⟩
  choose center idx hidx using hbad
  have no_pair (i j : I) (hij : i.val < j.val) (heq : center i = center j) :
      False := by
    have hgap : start i + (2 * R + 4) ≤ start j := by
      have hmul := Nat.mul_le_mul_right (2 * R + 4) (Nat.succ_le_of_lt hij)
      simp only [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] at hmul
      dsimp [start]
      omega
    have hi := hidx i
    have hj := hidx j
    rw [heq] at hi
    simp only [Nat.dist] at hi hj
    omega
  have hcard : Fintype.card {v // v ∈ S} < Fintype.card I := by
    simp [I]
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt center hcard
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact no_pair i j hlt heq
  · exact no_pair j i hlt heq.symm

/-- The annulus bound in terms of an upper bound `2 * t` for the number of
centers. -/
theorem exists_annulus_avoiding_of_card_le (S : Finset V) (level : V → ℕ)
    (R r t : ℕ) (hS : S.card ≤ 2 * t)
    (hr : (2 * t) * (2 * R + 4) + 3 < r) :
    ∃ a : ℕ, 1 ≤ a ∧ a + 3 ≤ r ∧
      ∀ v ∈ S, ∀ j : ℕ, a ≤ j → j ≤ a + 3 → R < Nat.dist j (level v) := by
  apply exists_annulus_avoiding S level R r
  have hmul := Nat.mul_le_mul_right (2 * R + 4) hS
  omega

/-- An inequality-only version of annulus avoidance, useful without unfolding
natural-number distance. -/
theorem exists_annulus_separated (S : Finset V) (level : V → ℕ) (R r : ℕ)
    (hr : S.card * (2 * R + 4) + 3 < r) :
    ∃ a : ℕ, 1 ≤ a ∧ a + 3 ≤ r ∧
      ∀ v ∈ S, ∀ j : ℕ, a ≤ j → j ≤ a + 3 →
        j + R < level v ∨ level v + R < j := by
  obtain ⟨a, ha, har, hfar⟩ := exists_annulus_avoiding S level R r hr
  refine ⟨a, ha, har, ?_⟩
  intro v hv j hja hjb
  have hdist := hfar v hv j hja hjb
  simp only [Nat.dist] at hdist
  omega

end Erdos74Counterexample
