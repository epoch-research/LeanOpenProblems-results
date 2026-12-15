import Mathlib

open Finset Asymptotics Filter
open scoped BigOperators Classical

namespace E571SquareLower

/-- A tagged point `(x,y)` or a tagged (nonvertical) line `(m,b)`. -/
abbrev Vertices (F : Type*) := (F × F) ⊕ (F × F)

/-- Incidence: `(x,y)` is on `y = mx + b`.  No two points or two lines are joined. -/
def incidenceRel {F : Type*} [Mul F] [Add F] : Vertices F → Vertices F → Prop
  | Sum.inl p, Sum.inr l => p.2 = l.1 * p.1 + l.2
  | Sum.inr l, Sum.inl p => p.2 = l.1 * p.1 + l.2
  | _, _ => False

def incidenceGraph (F : Type*) [Mul F] [Add F] : SimpleGraph (Vertices F) where
  Adj := incidenceRel
  symm.symm := by
    intro u v h
    cases u <;> cases v <;> exact h
  loopless.irrefl := by
    intro u
    cases u <;> simp [incidenceRel]

/-- Two distinct points cannot both lie on two distinct nonvertical lines. -/
theorem no_incidence_rectangle {F : Type*} [Field F]
    (P Q L K : F × F) (hPQ : P ≠ Q) (hLK : L ≠ K)
    (hPL : P.2 = L.1 * P.1 + L.2)
    (hPK : P.2 = K.1 * P.1 + K.2)
    (hQL : Q.2 = L.1 * Q.1 + L.2)
    (hQK : Q.2 = K.1 * Q.1 + K.2) : False := by
  rcases P with ⟨x, y⟩
  rcases Q with ⟨x', y'⟩
  rcases L with ⟨m, b⟩
  rcases K with ⟨m', b'⟩
  dsimp only at *
  have hz : (m - m') * (x - x') = 0 := by
    linear_combination -hPL + hPK + hQL - hQK
  rcases mul_eq_zero.mp hz with hm | hx
  · have hmm : m = m' := sub_eq_zero.mp hm
    apply hLK
    apply Prod.ext hmm
    subst m'
    linear_combination hPK - hPL
  · have hxx : x = x' := sub_eq_zero.mp hx
    apply hPQ
    apply Prod.ext hxx
    subst x'
    linear_combination hPL - hQL

/-- The incidence graph contains no copy of the 4-cycle, not even a non-induced one. -/
theorem incidenceGraph_square_free (F : Type*) [Field F] :
    (SimpleGraph.cycleGraph 4).Free (incidenceGraph F) := by
  rintro ⟨f⟩
  have h01 := f.toHom.map_adj (by decide : (SimpleGraph.cycleGraph 4).Adj 0 1)
  have h12 := f.toHom.map_adj (by decide : (SimpleGraph.cycleGraph 4).Adj 1 2)
  have h23 := f.toHom.map_adj (by decide : (SimpleGraph.cycleGraph 4).Adj 2 3)
  have h30 := f.toHom.map_adj (by decide : (SimpleGraph.cycleGraph 4).Adj 3 0)
  change (incidenceGraph F).Adj (f 0) (f 1) at h01
  change (incidenceGraph F).Adj (f 1) (f 2) at h12
  change (incidenceGraph F).Adj (f 2) (f 3) at h23
  change (incidenceGraph F).Adj (f 3) (f 0) at h30
  have h02 : f 0 ≠ f 2 := f.injective.ne (by decide : (0 : Fin 4) ≠ 2)
  have h13 : f 1 ≠ f 3 := f.injective.ne (by decide : (1 : Fin 4) ≠ 3)
  cases h0 : f 0 with
  | inl p =>
    cases h1 : f 1 with
    | inl p' => rw [h0, h1] at h01; exact h01
    | inr l =>
      cases h2 : f 2 with
      | inr l' => rw [h1, h2] at h12; exact h12
      | inl q =>
        cases h3 : f 3 with
        | inl q' => rw [h2, h3] at h23; exact h23
        | inr k =>
          rw [h0, h1] at h01
          rw [h1, h2] at h12
          rw [h2, h3] at h23
          rw [h3, h0] at h30
          apply no_incidence_rectangle p q l k
          · simpa only [h0, h2, ne_eq, Sum.inl.injEq] using h02
          · simpa only [h1, h3, ne_eq, Sum.inr.injEq] using h13
          · exact h01
          · exact h30
          · exact h12
          · exact h23
  | inr l =>
    cases h1 : f 1 with
    | inr l' => rw [h0, h1] at h01; exact h01
    | inl p =>
      cases h2 : f 2 with
      | inl p' => rw [h1, h2] at h12; exact h12
      | inr k =>
        cases h3 : f 3 with
        | inr k' => rw [h2, h3] at h23; exact h23
        | inl q =>
          rw [h0, h1] at h01
          rw [h1, h2] at h12
          rw [h2, h3] at h23
          rw [h3, h0] at h30
          apply no_incidence_rectangle p q l k
          · simpa only [h1, h3, ne_eq, Sum.inl.injEq] using h13
          · simpa only [h0, h2, ne_eq, Sum.inr.injEq] using h02
          · exact h01
          · exact h12
          · exact h30
          · exact h23

/-- Every point is incident to exactly one line of each slope. -/
theorem degree_point {F : Type*} [Field F] [Fintype F] (p : F × F) :
    (incidenceGraph F).degree (Sum.inl p) = Fintype.card F := by
  classical
  rw [← (incidenceGraph F).card_neighborFinset_eq_degree]
  have hset : (incidenceGraph F).neighborFinset (Sum.inl p) =
      Finset.univ.image (fun m : F => (Sum.inr (m, p.2 - m * p.1) : Vertices F)) := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, mem_image, mem_univ, true_and]
    cases v with
    | inl q =>
      change False ↔ ∃ m : F, Sum.inr (m, p.2 - m * p.1) = Sum.inl q
      simp
    | inr l =>
      rcases l with ⟨m, b⟩
      change p.2 = m * p.1 + b ↔
        ∃ m' : F, Sum.inr (m', p.2 - m' * p.1) = Sum.inr (m, b)
      simp only [Sum.inr.injEq, Prod.mk.injEq, exists_eq_left]
      simp [sub_eq_iff_eq_add, add_comm]
  rw [hset, Finset.card_image_of_injective]
  · simp
  · intro a b h
    exact congrArg Prod.fst (Sum.inr.inj h)

/-- Every nonvertical line is incident to exactly one point of each abscissa. -/
theorem degree_line {F : Type*} [Field F] [Fintype F] (l : F × F) :
    (incidenceGraph F).degree (Sum.inr l) = Fintype.card F := by
  classical
  rw [← (incidenceGraph F).card_neighborFinset_eq_degree]
  have hset : (incidenceGraph F).neighborFinset (Sum.inr l) =
      Finset.univ.image (fun x : F => (Sum.inl (x, l.1 * x + l.2) : Vertices F)) := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, mem_image, mem_univ, true_and]
    cases v with
    | inl p =>
      rcases p with ⟨x, y⟩
      change y = l.1 * x + l.2 ↔
        ∃ x' : F, Sum.inl (x', l.1 * x' + l.2) = Sum.inl (x, y)
      simp [eq_comm]
    | inr k =>
      change False ↔ ∃ x : F, Sum.inl (x, l.1 * x + l.2) = Sum.inr k
      simp
  rw [hset, Finset.card_image_of_injective]
  · simp
  · intro a b h
    exact congrArg Prod.fst (Sum.inl.inj h)

/-- There are twice the square of the field size many vertices. -/
theorem card_vertices (F : Type*) [Fintype F] :
    Fintype.card (Vertices F) = 2 * (Fintype.card F)^2 := by
  simp only [Vertices, Fintype.card_sum, Fintype.card_prod]
  ring

/-- The incidence graph has exactly the cube of the field size many edges. -/
theorem card_edges (F : Type*) [Field F] [Fintype F] :
    #((incidenceGraph F).edgeFinset) = (Fintype.card F)^3 := by
  classical
  have hdeg : ∀ v, (incidenceGraph F).degree v = Fintype.card F := by
    intro v
    cases v with
    | inl p => exact degree_point p
    | inr l => exact degree_line l
  have h : 2 * (Fintype.card F)^3 = 2 * #((incidenceGraph F).edgeFinset) := by
    calc
      2 * (Fintype.card F)^3 = Fintype.card (Vertices F) * Fintype.card F := by
        rw [card_vertices]; ring
      _ = ∑ v, (incidenceGraph F).degree v := by simp [hdeg]
      _ = 2 * #((incidenceGraph F).edgeFinset) :=
        (incidenceGraph F).sum_degrees_eq_twice_card_edges
  omega

/-- Adding isolated vertices preserves `H`-freeness when `H` itself has no isolated vertices.
The copy here is a genuinely non-induced graph copy. -/
theorem free_map_of_no_isolated {A V W : Type*} {H : SimpleGraph A} {G : SimpleGraph V}
    (hno : ∀ a, ∃ b, H.Adj a b) (hfree : H.Free G) (e : V ↪ W) :
    H.Free (G.map e) := by
  classical
  rintro ⟨f⟩
  have hrange : ∀ a, ∃ v : V, e v = f a := by
    intro a
    obtain ⟨b, hab⟩ := hno a
    have hadj : (G.map e).Adj (f a) (f b) := f.toHom.map_adj hab
    obtain ⟨v, w, hvw, hv, hw⟩ := (SimpleGraph.map_adj e G _ _).mp hadj
    exact ⟨v, hv⟩
  choose g hg using hrange
  apply hfree
  refine ⟨⟨⟨g, ?_⟩, ?_⟩⟩
  · intro a b hab
    apply SimpleGraph.map_adj_apply.mp
    rw [hg a, hg b]
    exact f.toHom.map_adj hab
  · intro a b hab
    apply f.injective
    change f a = f b
    change g a = g b at hab
    rw [← hg a, ← hg b, hab]

/-- A smaller H-free graph can be padded up to n vertices, when H has no isolated vertices. -/
theorem edge_le_extremal_of_card_le {A V : Type*} [Fintype V]
    {H : SimpleGraph A} {G : SimpleGraph V} {n : ℕ}
    (hno : ∀ a, ∃ b, H.Adj a b) (hfree : H.Free G) (hcard : Fintype.card V ≤ n) :
    #G.edgeFinset ≤ SimpleGraph.extremalNumber n H := by
  classical
  let e : V ↪ Fin n := (Function.Embedding.nonempty_of_card_le (by simpa using hcard)).some
  have h := SimpleGraph.card_edgeFinset_le_extremalNumber (free_map_of_no_isolated hno hfree e)
  rw [Fintype.card_fin, SimpleGraph.card_edgeFinset_map] at h
  exact h

/-- Every vertex in C4 is incident to an edge. -/
theorem cycle_four_no_isolated : ∀ a : Fin 4, ∃ b, (SimpleGraph.cycleGraph 4).Adj a b := by
  intro a
  fin_cases a
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨0, by decide⟩

/-- The p³ construction gives a lower bound at every size n ≥ 2p². -/
theorem prime_cube_le_extremalNumber (p n : ℕ) (hp : Nat.Prime p) (hn : 2 * p^2 ≤ n) :
    p^3 ≤ SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph 4) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have hcard : Fintype.card (Vertices (ZMod p)) ≤ n := by
    simpa only [card_vertices, ZMod.card] using hn
  have h := edge_le_extremal_of_card_le cycle_four_no_isolated
    (incidenceGraph_square_free (ZMod p)) hcard
  simpa [card_edges, ZMod.card] using h

/-- A Bertrand prime simultaneously satisfies `2p² ≤ n ≤ 8p²`. -/
theorem exists_comparable_prime (n : ℕ) (hn : 8 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ 2 * p^2 ≤ n ∧ n ≤ 8 * p^2 := by
  let k := Nat.sqrt (n / 8)
  have hk : 0 < k := Nat.sqrt_pos.mpr (Nat.div_pos hn (by decide))
  obtain ⟨p, hp, hkp, hpk⟩ := Nat.exists_prime_lt_and_le_two_mul k (by omega)
  have hsqrtlo : k^2 ≤ n / 8 := Nat.sqrt_le' (n / 8)
  have hsqrthi : n / 8 < (k + 1)^2 := by
    simpa only [k, Nat.succ_eq_add_one] using Nat.lt_succ_sqrt' (n / 8)
  have hdivlo := Nat.mul_div_le n 8
  have hdivhi := Nat.div_add_mod n 8
  have hmod := Nat.mod_lt n (by decide : 0 < 8)
  have hp2 : p^2 ≤ (2*k)^2 := Nat.pow_le_pow_left hpk 2
  have hk2 : (k+1)^2 ≤ p^2 := Nat.pow_le_pow_left (by omega : k+1 ≤ p) 2
  refine ⟨p, hp, ?_, ?_⟩ <;> nlinarith

/-- An explicit eventual polynomial lower bound on the C4 extremal number. -/
theorem cubic_le_extremal_sq (n : ℕ) (hn : 8 ≤ n) :
    n^3 ≤ 512 * (SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph 4))^2 := by
  obtain ⟨p, hp, hsmall, hlarge⟩ := exists_comparable_prime n hn
  have hedges := prime_cube_le_extremalNumber p n hp hsmall
  calc
    n^3 ≤ (8 * p^2)^3 := Nat.pow_le_pow_left hlarge 3
    _ = 512 * (p^3)^2 := by ring
    _ ≤ 512 * (SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph 4))^2 := by
      gcongr

/-- An explicit real-power form of the lower bound. -/
theorem rpow_le_extremal (n : ℕ) (hn : 8 ≤ n) :
    (n : ℝ) ^ ((3 : ℝ) / 2) ≤
      23 * (SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph 4) : ℝ) := by
  have hpoly : (n : ℝ)^3 ≤
      512 * (SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph 4) : ℝ)^2 := by
    exact_mod_cast cubic_le_extremal_sq n hn
  have hrpow : ((n : ℝ) ^ ((3 : ℝ) / 2))^2 = (n : ℝ)^3 := by
    rw [← Real.rpow_mul_natCast (by positivity : (0 : ℝ) ≤ n) (3 / 2) 2]
    norm_num [Real.rpow_natCast]
  have hx : 0 ≤ (n : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
  have he : 0 ≤ (SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph 4) : ℝ) := by positivity
  apply (sq_le_sq₀ hx (show 0 ≤ 23 * (SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph 4) : ℝ) by positivity)).mp
  rw [hrpow]
  nlinarith [sq_nonneg (SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph 4) : ℝ)]

/-- The 3/2-power is big-O of the extremal number for the 4-cycle. -/
theorem rpow_three_halves_isBigO :
    (fun n : ℕ => (n : ℝ) ^ ((3 : ℝ) / 2)) =O[atTop]
      (fun n : ℕ => (SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph 4) : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 23 ?_
  filter_upwards [eventually_ge_atTop 8] with n hn
  have h := rpow_le_extremal n hn
  have hx : 0 ≤ (n : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
  have he : 0 ≤ (SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph 4) : ℝ) := by positivity
  simpa only [Real.norm_eq_abs, abs_of_nonneg hx, abs_of_nonneg he] using h

end E571SquareLower
