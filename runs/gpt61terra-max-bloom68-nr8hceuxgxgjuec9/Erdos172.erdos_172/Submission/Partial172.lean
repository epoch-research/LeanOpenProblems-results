import Submission.Graham252

/-!
# A partial result for Erdős 172

This module does not assume the full conjecture.  For at most three colors it
proves the exact finite-set property when the requested cardinality is at most
two, with a uniform bound of 252 on every nonempty subset sum and product.
Zero is permitted, as in the original statement.  The proof splits into two
cases: either a positive number has the color of zero, or the positive
integers use at most two colors and the finite Graham certificate applies.

It also proves the property for arbitrarily many generators whenever the
coloring is periodic.  None of these results settles the unrestricted problem.
-/

open scoped BigOperators

namespace Partial172

/-- A monochromatic four-point pair gives the exact subtype-indexed finite-set
property, with an explicit bound on all sums and products. -/
private theorem witness_pair_with_height {r : ℕ} (f : ℕ → Fin r) {a b : ℕ}
    (hab : a < b) (h₁ : f a = f b) (h₂ : f a = f (a + b))
    (h₃ : f a = f (a * b)) :
    ∃ A : Finset ℕ, A.card = 2 ∧ ∃ c : Fin r, ∀ S : Finset A,
      S.Nonempty → f (∑ x ∈ S, (x : ℕ)) = c ∧ f (∏ x ∈ S, (x : ℕ)) = c ∧
        (∑ x ∈ S, (x : ℕ)) ≤ max (a + b) (a * b) ∧
        (∏ x ∈ S, (x : ℕ)) ≤ max (a + b) (a * b) := by
  classical
  let A : Finset ℕ := {a, b}
  have hcard : A.card = 2 := by simp [A, ne_of_lt hab]
  refine ⟨A, hcard, f a, ?_⟩
  intro S hS
  let T : Finset ℕ := S.image Subtype.val
  have hTne : T.Nonempty := Finset.image_nonempty.mpr hS
  have he (x : ℕ) (hx : x ∈ T) : x = a ∨ x = b := by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    have hh : z.val ∈ ({a, b} : Finset ℕ) := z.property
    rcases Finset.mem_insert.mp hh with h | h
    · exact Or.inl h
    · exact Or.inr (Finset.mem_singleton.mp h)
  have hTcases : T = {a} ∨ T = {b} ∨ T = {a, b} := by
    by_cases ha : a ∈ T
    · by_cases hb : b ∈ T
      · right; right
        ext x
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · exact he x
        · rintro (rfl | rfl) <;> assumption
      · left
        ext x
        simp only [Finset.mem_singleton]
        constructor
        · intro hx
          rcases he x hx with h | h
          · exact h
          · subst x; exact (hb hx).elim
        · intro h; subst x; exact ha
    · right; left
      have hb : b ∈ T := by
        obtain ⟨x, hx⟩ := hTne
        rcases he x hx with h | h
        · subst x; exact (ha hx).elim
        · subst x; exact hx
      ext x
      simp only [Finset.mem_singleton]
      constructor
      · intro hx
        rcases he x hx with h | h
        · subst x; exact (ha hx).elim
        · exact h
      · intro h; subst x; exact hb
  have hs : (∑ x ∈ T, x) = ∑ x ∈ S, (x : ℕ) := by
    exact Finset.sum_image Subtype.val_injective.injOn
  have hp : (∏ x ∈ T, x) = ∏ x ∈ S, (x : ℕ) := by
    exact Finset.prod_image Subtype.val_injective.injOn
  rw [← hs, ← hp]
  have haN : a ≤ max (a + b) (a * b) := by
    have := le_max_left (a + b) (a * b)
    omega
  have hbN : b ≤ max (a + b) (a * b) := by
    have := le_max_left (a + b) (a * b)
    omega
  rcases hTcases with h | h | h
  · simp [h, haN]
  · simp [h, h₁.symm, hbN]
  · simp [h, ne_of_lt hab, h₂.symm, h₃.symm]

private theorem bounded_witness_pair {r N : ℕ} (f : ℕ → Fin r) {a b : ℕ}
    (hab : a < b) (hs : a + b ≤ N) (hp : a * b ≤ N)
    (h₁ : f a = f b) (h₂ : f a = f (a + b)) (h₃ : f a = f (a * b)) :
    ∃ A : Finset ℕ, A.card = 2 ∧ ∃ c : Fin r, ∀ S : Finset A,
      S.Nonempty → (∑ x ∈ S, (x : ℕ)) ≤ N ∧ (∏ x ∈ S, (x : ℕ)) ≤ N ∧
        f (∑ x ∈ S, (x : ℕ)) = c ∧ f (∏ x ∈ S, (x : ℕ)) = c := by
  obtain ⟨A, hcard, c, h⟩ := witness_pair_with_height f hab h₁ h₂ h₃
  refine ⟨A, hcard, c, ?_⟩
  intro S hS
  obtain ⟨h1, h2, h3, h4⟩ := h S hS
  exact ⟨le_trans h3 (max_le hs hp), le_trans h4 (max_le hs hp), h1, h2⟩

/-- Encode the two colors different from `d` injectively into `Fin 2`. -/
private def shrink (d a : Fin 3) : Fin 2 := if a = d + 1 then 0 else 1

private theorem shrink_inj_ne :
    ∀ d a b : Fin 3, a ≠ d → b ≠ d → shrink d a = shrink d b → a = b := by
  decide

/-- For three colors there are exactly two generators; all their nonempty
subset sums and products have the same color and are at most 252. -/
theorem three_colors_pair_bounded (color : ℕ → Fin 3) :
    ∃ A : Finset ℕ, A.card = 2 ∧ ∃ c : Fin 3, ∀ S : Finset A,
      S.Nonempty → (∑ x ∈ S, (x : ℕ)) ≤ 252 ∧ (∏ x ∈ S, (x : ℕ)) ≤ 252 ∧
        color (∑ x ∈ S, (x : ℕ)) = c ∧ color (∏ x ∈ S, (x : ℕ)) = c := by
  by_cases hzero : ∃ x : ℕ, 0 < x ∧ x ≤ 252 ∧ color x = color 0
  · obtain ⟨x, hx, hxb, hfx⟩ := hzero
    apply bounded_witness_pair color hx (by simpa using hxb) (by simp) hfx.symm
    · simpa using hfx.symm
    · simp
  · have hne : ∀ x : ℕ, 0 < x → x ≤ 252 → color x ≠ color 0 := by
      intro x hx hxb h
      exact hzero ⟨x, hx, hxb, h⟩
    let g : ℕ → Fin 2 := fun x => shrink (color 0) (color x)
    obtain ⟨a, b, ha, hab, hs, hp, h1, h2, h3⟩ := Graham.mono_pair_fin2 g
    apply bounded_witness_pair color hab hs hp
    · exact shrink_inj_ne (color 0) (color a) (color b) (hne a ha (by omega))
        (hne b (by omega) (by omega)) h1
    · exact shrink_inj_ne (color 0) (color a) (color (a + b)) (hne a ha (by omega))
        (hne (a + b) (by omega) hs) h2
    · exact shrink_inj_ne (color 0) (color a) (color (a * b)) (hne a ha (by omega))
        (hne (a * b) (Nat.mul_pos ha (by omega)) hp) h3

/-- The same bounded result for any number of colors at most three. -/
theorem at_most_three_colors_pair_bounded (n : ℕ) (color : ℕ → Fin n) (hn : n ≤ 3) :
    ∃ A : Finset ℕ, A.card = 2 ∧ ∃ c : Fin n, ∀ S : Finset A,
      S.Nonempty → (∑ x ∈ S, (x : ℕ)) ≤ 252 ∧ (∏ x ∈ S, (x : ℕ)) ≤ 252 ∧
        color (∑ x ∈ S, (x : ℕ)) = c ∧ color (∏ x ∈ S, (x : ℕ)) = c := by
  let f : ℕ → Fin 3 := fun x => Fin.castLE hn (color x)
  obtain ⟨A, hcard, c, h⟩ := three_colors_pair_bounded f
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  let a' : A := ⟨a, ha⟩
  have ha' : f a = c := by
    have hx := (h {a'} (by simp)).2.2.1
    simpa [a'] using hx
  refine ⟨A, hcard, color a, ?_⟩
  intro S hS
  obtain ⟨hs, hp, hcs, hcp⟩ := h S hS
  refine ⟨hs, hp, ?_, ?_⟩
  · apply Fin.castLE_injective hn
    exact hcs.trans ha'.symm
  · apply Fin.castLE_injective hn
    exact hcp.trans ha'.symm

/-- An exact-specification subcase: at most three colors and target size at
most two.  The quantification over `Finset A` is the one used in the problem. -/
theorem erdos_172_at_most_three_colors (n : ℕ) (color : ℕ → Fin n) (m : ℕ)
    (hn : n ≤ 3) (hm : m ≤ 2) :
    ∃ A : Finset ℕ, A.card ≥ m ∧ ∃ c, ∀ S : Finset A,
      S.Nonempty → color (∑ x ∈ S, (x : ℕ)) = c ∧
        color (∏ x ∈ S, (x : ℕ)) = c := by
  obtain ⟨A, hcard, c, h⟩ := at_most_three_colors_pair_bounded n color hn
  refine ⟨A, ?_, c, ?_⟩
  · omega
  · intro S hS
    exact ⟨(h S hS).2.2.1, (h S hS).2.2.2⟩

/-- The requested three-color specialization. -/
theorem erdos_172_three_colors (color : ℕ → Fin 3) (m : ℕ) (hm : m ≤ 2) :
    ∃ A : Finset ℕ, A.card ≥ m ∧ ∃ c, ∀ S : Finset A,
      S.Nonempty → color (∑ x ∈ S, (x : ℕ)) = c ∧
        color (∏ x ∈ S, (x : ℕ)) = c :=
  erdos_172_at_most_three_colors 3 color m (by decide) hm

/-- If the multiples of a positive `q` have the color of zero, they supply
arbitrarily large positive finite witnesses. -/
theorem multiples_construction {K : Type*} (color : ℕ → K) {q : ℕ}
    (hq : 0 < q) (hcolor : ∀ t, q ∣ t → color t = color 0) (m : ℕ) :
    ∃ A : Finset ℕ, A.card = m ∧ (∀ x ∈ A, 0 < x) ∧
      ∀ S : Finset A, S.Nonempty →
        color (∑ x ∈ S, (x : ℕ)) = color 0 ∧
        color (∏ x ∈ S, (x : ℕ)) = color 0 := by
  let f : ℕ → ℕ := fun i => q * (i + 1)
  have hf : Function.Injective f := by
    intro i j hij
    have h := Nat.mul_left_cancel hq hij
    omega
  let A := (Finset.range m).image f
  have hcard : A.card = m := by simp [A, Finset.card_image_of_injective _ hf]
  have hdvd : ∀ x ∈ A, q ∣ x := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact dvd_mul_right q (i + 1)
  have hpos : ∀ x ∈ A, 0 < x := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact Nat.mul_pos hq (Nat.zero_lt_succ i)
  refine ⟨A, hcard, hpos, ?_⟩
  intro S hS
  have hsum : q ∣ ∑ x ∈ S, (x : ℕ) :=
    Finset.dvd_sum fun x _ => hdvd x.val x.property
  obtain ⟨x, hx⟩ := hS
  have hprod : q ∣ ∏ x ∈ S, (x : ℕ) :=
    dvd_trans (hdvd x.val x.property) (Finset.dvd_prod_of_mem (fun x : A => (x : ℕ)) hx)
  exact ⟨hcolor _ hsum, hcolor _ hprod⟩

/-- Every periodic coloring, with any color type, has positive witnesses of
all finite sizes. -/
theorem periodic_color {K : Type*} (color : ℕ → K) (q : ℕ) (hq : 0 < q)
    (hperiod : ∀ t, color (t + q) = color t) (m : ℕ) :
    ∃ A : Finset ℕ, A.card = m ∧ (∀ x ∈ A, 0 < x) ∧
      ∀ S : Finset A, S.Nonempty →
        color (∑ x ∈ S, (x : ℕ)) = color 0 ∧
        color (∏ x ∈ S, (x : ℕ)) = color 0 := by
  apply multiples_construction color hq ?_ m
  intro t ht
  obtain ⟨k, rfl⟩ := ht
  induction k with
  | zero => simp
  | succ k ih =>
      simpa only [Nat.mul_succ] using (hperiod (q * k)).trans ih

/-- As a further exact-specification subcase, one color works at every size. -/
theorem erdos_172_one_color (color : ℕ → Fin 1) (m : ℕ) :
    ∃ A : Finset ℕ, A.card ≥ m ∧ ∃ c, ∀ S : Finset A,
      S.Nonempty → color (∑ x ∈ S, (x : ℕ)) = c ∧
        color (∏ x ∈ S, (x : ℕ)) = c := by
  obtain ⟨A, hcard, _, h⟩ := periodic_color color 1 (by decide)
    (fun _ => Subsingleton.elim _ _) m
  exact ⟨A, hcard.ge, color 0, h⟩

#print axioms three_colors_pair_bounded
#print axioms at_most_three_colors_pair_bounded
#print axioms erdos_172_at_most_three_colors
#print axioms erdos_172_three_colors
#print axioms multiples_construction
#print axioms periodic_color
#print axioms erdos_172_one_color

end Partial172
