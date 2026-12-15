import Submission.Cubic

/-!
# A quadratic Ramsey bound for the hypercube

This independent module proves, for every `n`, the unconditional bound
`R(Q_n) ≤ 16 * 4^n`.  It does not prove the conjectured linear bound and does
not import the problem statement in `Submission.Spec`.

The dependent-random-choice step samples `n+1` vertices and keeps a small
family of bad `n`-tuples instead of removing one vertex per tuple.  A uniformly
permuted injection of the first part of the graph avoids the bad tuples by a
union bound.  A matching embeds the second part.  All counting is finite;
Jensen's inequality is used only to lower-bound the degree power sum.

Main results:
* `bipartite_graph_monochromatic_quadratic`: a monochromatic copy of every
  bipartite graph on at most `2^n` vertices with maximum degree at most `n`;
* `cube_ramsey_witness`, `cube_ramsey_le_four_pow`, and
  `cube_ramsey_quadratic`: the cube bound, including `n = 0`.

This is an independent formal bound, not a claim of a new mathematical result.
-/

namespace Erdos181Quadratic

open Finset SimpleGraph Erdos181Density
open scoped BigOperators

noncomputable section

open Classical in
/-- Power-sum lower bound for a half-dense square relation. -/
theorem half_dense_power_sum (N t : ℕ) (hN : 0 < N)
    (R : Fin N → Fin N → Prop)
    (hdense : N * N ≤ 2 * ∑ x : Fin N, (univ.filter (R x) : Finset (Fin N)).card) :
    N * N ^ t ≤ 2 ^ t * ∑ x : Fin N, ((univ.filter (R x) : Finset (Fin N)).card) ^ t := by
  classical
  let deg : Fin N → ℕ := fun x => (univ.filter (R x) : Finset (Fin N)).card
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hd : (N : ℝ) * N ≤ 2 * ∑ x : Fin N, (deg x : ℝ) := by
    exact_mod_cast hdense
  have hw : (∑ _x : Fin N, (N : ℝ)⁻¹) = 1 := by
    simp [ne_of_gt hNr]
  have hm := Real.pow_arith_mean_le_arith_mean_pow
    (univ : Finset (Fin N)) (fun _ => (N : ℝ)⁻¹) (fun x => (deg x : ℝ))
    (by intro x hx; positivity) hw (by intro x hx; positivity) t
  have hmean : ((∑ x : Fin N, (deg x : ℝ)) / N) ^ t ≤
      (∑ x : Fin N, (deg x : ℝ) ^ t) / N := by
    simpa only [← Finset.mul_sum, div_eq_inv_mul] using hm
  have havg : (N : ℝ) / 2 ≤ (∑ x : Fin N, (deg x : ℝ)) / N := by
    apply (le_div_iff₀ hNr).2
    nlinarith
  have hpow : ((N : ℝ) / 2) ^ t ≤
      (∑ x : Fin N, (deg x : ℝ) ^ t) / N := by
    apply (pow_le_pow_left₀ (by positivity) havg t).trans hmean
  have hmul : (N : ℝ) * ((N : ℝ) / 2) ^ t ≤ ∑ x : Fin N, (deg x : ℝ) ^ t := by
    have := (le_div_iff₀ hNr).1 hpow
    nlinarith
  have hprod : (2 : ℝ) ^ t * ((N : ℝ) / 2) ^ t = (N : ℝ) ^ t := by
    rw [← mul_pow]
    congr 1
    ring
  have hfinal : (N : ℝ) * (N : ℝ) ^ t ≤
      (2 : ℝ) ^ t * ∑ x : Fin N, (deg x : ℝ) ^ t := by
    calc
      _ = (2 : ℝ) ^ t * ((N : ℝ) * ((N : ℝ) / 2) ^ t) := by
        calc
          _ = (N : ℝ) * ((2 : ℝ) ^ t * ((N : ℝ) / 2) ^ t) := by rw [hprod]
          _ = _ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hmul (by positivity)
  exact_mod_cast hfinal


variable {X Y : Type*} [Fintype X] [Fintype Y]

open Classical in
/-- A weighted first-moment form of dependent random choice.  Unlike the
vertex-deletion form, this keeps the sample together with a bound on its bad
ordered tuples. -/
theorem exists_sample_few_bad (R : X → Y → Prop) (a m r t p : ℕ)
    (hnum : a * p * Fintype.card Y ^ t +
        Fintype.card X * m * (Fintype.card X ^ r * m ^ t) <
      p * ∑ x : X, ((univ.filter (R x) : Finset Y).card) ^ t) :
    ∃ T : Fin t → Y, a < (sample R T).card ∧
      m * (badSample R m (r := r) T).card < p := by
  classical
  have hbad := sum_badSample_le R m r t
  have hex : ∃ T : Fin t → Y,
      a * p + Fintype.card X * m * (badSample R m (r := r) T).card <
        p * (sample R T).card := by
    by_contra hn
    have hall : ∀ T : Fin t → Y, p * (sample R T).card ≤
        a * p + Fintype.card X * m * (badSample R m (r := r) T).card := by
      intro T
      exact Nat.le_of_not_gt (fun h => hn ⟨T, h⟩)
    have hsum : p * (∑ T : Fin t → Y, (sample R T).card) ≤
        a * p * Fintype.card Y ^ t +
          Fintype.card X * m * ∑ T : Fin t → Y, (badSample R m (r := r) T).card := by
      calc
        _ = ∑ T : Fin t → Y, p * (sample R T).card := by rw [Finset.mul_sum]
        _ ≤ ∑ T : Fin t → Y,
              (a * p + Fintype.card X * m * (badSample R m (r := r) T).card) :=
          Finset.sum_le_sum (fun T _ => hall T)
        _ = _ := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_id]
          ring
    have hsum' := hsum.trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left (Fintype.card X * m) hbad) _)
    rw [sum_sample_eq R t] at hsum'
    exact (not_le_of_gt hnum) hsum'
  obtain ⟨T, hT⟩ := hex
  have ha : a < (sample R T).card := by
    apply Nat.lt_of_mul_lt_mul_right (a := p)
    calc
      a * p ≤ a * p + Fintype.card X * m * (badSample R m (r := r) T).card :=
        Nat.le_add_right _ _
      _ < p * (sample R T).card := hT
      _ = (sample R T).card * p := Nat.mul_comm _ _
  have hcard : (sample R T).card ≤ Fintype.card X := Finset.card_le_univ _
  have hbad' : Fintype.card X * (m * (badSample R m (r := r) T).card) <
      Fintype.card X * p := by
    calc
      _ ≤ a * p + Fintype.card X * m * (badSample R m (r := r) T).card := by
        nlinarith
      _ < p * (sample R T).card := hT
      _ ≤ p * Fintype.card X := Nat.mul_le_mul_left p hcard
      _ = _ := by ring
  exact ⟨T, ha, Nat.lt_of_mul_lt_mul_left hbad'⟩

/-- A positive power of two is twice the preceding power. -/
lemma half_cube_card (n : ℕ) (hn : 0 < n) :
    2 ^ n = 2 * 2 ^ (n - 1) := by
  calc
    _ = 2 ^ (n - 1 + 1) := by rw [Nat.sub_add_cancel hn]
    _ = 2 * 2 ^ (n - 1) := by rw [pow_succ]; ring

/-- The dimension is at most half the number of vertices, in positive dimension. -/
lemma dim_le_half_card (n : ℕ) (hn : 0 < n) : n ≤ 2 ^ (n - 1) := by
  have h := Nat.lt_pow_self (n := n - 1) (a := 2) (by decide)
  omega

/-- Integer form of the numerical DRC inequality.  With `m = 2^n`,
we take a half-host of size `8m²`, sample `n+1` vertices, and seek a
sample of size at least `3m`. -/
lemma quadratic_scaled_numeric (n : ℕ) (hn : 0 < n) :
    let N := 2 ^ (2 * n + 3)
    let m := 2 ^ n
    let a := 3 * m
    let p := (5 * 2 ^ (n - 1)) ^ n
    let t := n + 1
    (2 * m) * (a * p * N ^ t + N * m * (N ^ n * m ^ t)) < p * N * N ^ t := by
  dsimp only
  let m := 2 ^ n
  let d := 2 ^ (n - 1)
  let N := 2 ^ (2 * n + 3)
  let a := 3 * m
  let p := (5 * d) ^ n
  let t := n + 1
  have hm : m = 2 * d := by simpa [m, d] using half_cube_card n hn
  have hNeq : N = 8 * (m * m) := by
    dsimp [N, m]
    rw [show 2 * n + 3 = 3 + 2 * n by omega, pow_add, pow_mul, ← mul_pow]
    norm_num
  have hdpos : 0 < d := by dsimp [d]; positivity
  have hsmall : m * m ^ n < p := by
    have hbase : 2 * m < 5 * d := by rw [hm]; nlinarith
    have hp := Nat.pow_lt_pow_left hbase (Nat.ne_of_gt hn)
    have heq : (2 * m) ^ n = m * m ^ n := by simp [mul_pow, m]
    simpa only [heq, p] using hp
  have hfirst : 4 * ((2 * m) * a * p) = 3 * (p * N) := by
    rw [hNeq]
    dsimp [a]
    ring
  have hsecond : 4 * ((2 * m) * m * (m ^ n * m)) < p * N := by
    calc
      _ = (8 * (m * m)) * (m * m ^ n) := by ring
      _ < (8 * (m * m)) * p := by
        apply Nat.mul_lt_mul_of_pos_left hsmall
        dsimp [m]
        positivity
      _ = p * N := by rw [hNeq]; ring
  have hfour : 4 * ((2 * m) * (a * p + m * (m ^ n * m))) < 4 * (p * N) := by
    calc
      _ = 4 * ((2 * m) * a * p) + 4 * ((2 * m) * m * (m ^ n * m)) := by ring
      _ < 3 * (p * N) + p * N := Nat.add_lt_add_of_le_of_lt hfirst.le hsecond
      _ = _ := by ring
  have hquot : (2 * m) * (a * p + m * (m ^ n * m)) < p * N :=
    Nat.lt_of_mul_lt_mul_left hfour
  have hfactor : 0 < N * N ^ n := by dsimp [N]; positivity
  calc
    _ = ((2 * m) * (a * p + m * (m ^ n * m))) * (N * N ^ n) := by
      rw [pow_succ, pow_succ]
      ring
    _ < (p * N) * (N * N ^ n) := Nat.mul_lt_mul_of_pos_right hquot hfactor
    _ = p * N * N ^ t := by dsimp [t]; rw [pow_succ]; ring


open Classical in
/-- A half-dense relation has a large sample with sufficiently few bad tuples
for a union bound over at most `2^n` prescribed neighborhoods. -/
theorem half_dense_sample (n : ℕ) (hn : 0 < n)
    (R : Fin (2 ^ (2 * n + 3)) → Fin (2 ^ (2 * n + 3)) → Prop)
    (hdense : (2 ^ (2 * n + 3)) * (2 ^ (2 * n + 3)) ≤
      2 * ∑ x, ((univ.filter (R x) : Finset (Fin (2 ^ (2 * n + 3)))).card)) :
    ∃ T : Fin (n + 1) → Fin (2 ^ (2 * n + 3)),
      3 * 2 ^ n ≤ (sample R T).card ∧
      2 ^ n * (badSample R (2 ^ n) (r := n) T).card <
        (5 * 2 ^ (n - 1)) ^ n := by
  classical
  let N := 2 ^ (2 * n + 3)
  let m := 2 ^ n
  let a := 3 * m
  let p := (5 * 2 ^ (n - 1)) ^ n
  let t := n + 1
  have hpower : N * N ^ t ≤ (2 * m) * ∑ x : Fin N,
      ((univ.filter (R x) : Finset (Fin N)).card) ^ t := by
    simpa [N, m, t, pow_succ, Nat.mul_comm] using
      half_dense_power_sum N t (Nat.two_pow_pos _) R hdense
  have hnumscaled : (2 * m) * (a * p * N ^ t + N * m * (N ^ n * m ^ t)) <
      p * N * N ^ t := by
    simpa [N, m, a, p, t] using quadratic_scaled_numeric n hn
  have hupper : p * N * N ^ t ≤
      (2 * m) * (p * ∑ x : Fin N, ((univ.filter (R x) : Finset (Fin N)).card) ^ t) := by
    calc
      _ = p * (N * N ^ t) := by ring
      _ ≤ p * ((2 * m) * ∑ x : Fin N,
          ((univ.filter (R x) : Finset (Fin N)).card) ^ t) := Nat.mul_le_mul_left p hpower
      _ = _ := by ring
  have hnum : a * p * Fintype.card (Fin N) ^ t +
      Fintype.card (Fin N) * m * (Fintype.card (Fin N) ^ n * m ^ t) <
      p * ∑ x : Fin N, ((univ.filter (R x) : Finset (Fin N)).card) ^ t := by
    simpa using Nat.lt_of_mul_lt_mul_left (hnumscaled.trans_le hupper)
  obtain ⟨T, hT, hbad⟩ := exists_sample_few_bad R a m n t p hnum
  exact ⟨T, hT.le, hbad⟩

/-- Relabel an injective tuple by a permutation of its codomain. -/
def relabel {Z : Type*} {r : ℕ} (e : Fin r ↪ Z) (σ : Equiv.Perm Z) : Fin r ↪ Z :=
  e.trans σ.toEmbedding

open Classical in
/-- All fibers of the map from permutations to relabeled injective tuples
have the same size. -/
lemma relabel_fiber_card {Z : Type*} [Fintype Z] {r : ℕ}
    (e d₁ d₂ : Fin r ↪ Z) :
    (univ.filter (fun σ : Equiv.Perm Z => relabel e σ = d₁)).card =
      (univ.filter (fun σ : Equiv.Perm Z => relabel e σ = d₂)).card := by
  classical
  obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_extending_pair d₁ d₂ d₁.injective d₂.injective
  let shift : Equiv.Perm Z ≃ Equiv.Perm Z :=
    { toFun := fun σ => σ.trans τ
      invFun := fun σ => σ.trans τ.symm
      left_inv := by intro σ; ext x; simp
      right_inv := by intro σ; ext x; simp }
  have hiff : ∀ σ : Equiv.Perm Z, relabel e σ = d₁ ↔ relabel e (shift σ) = d₂ := by
    intro σ
    constructor
    · intro h
      ext i
      have hi := DFunLike.congr_fun h i
      change σ (e i) = d₁ i at hi
      change τ (σ (e i)) = d₂ i
      rw [hi]
      exact hτ i
    · intro h
      ext i
      apply τ.injective
      have hi := DFunLike.congr_fun h i
      change τ (σ (e i)) = d₂ i at hi
      exact hi.trans (hτ i).symm
  have h := Fintype.card_congr (Equiv.subtypeEquiv
    (p := fun σ => relabel e σ = d₁) (q := fun σ => relabel e σ = d₂) shift hiff)
  simpa only [Fintype.card_subtype] using h

open Classical in
/-- Uniformity of a relabeled injective tuple, in integer counting form. -/
lemma relabel_preimage_card {Z : Type*} [Fintype Z] {r : ℕ}
    (e : Fin r ↪ Z) (bad : Finset (Fin r ↪ Z)) :
    (univ.filter (fun σ : Equiv.Perm Z => relabel e σ ∈ bad)).card *
        Fintype.card (Fin r ↪ Z) =
      bad.card * Fintype.card (Equiv.Perm Z) := by
  classical
  let c := (univ.filter (fun σ : Equiv.Perm Z => relabel e σ = e)).card
  have htotal : Fintype.card (Equiv.Perm Z) = Fintype.card (Fin r ↪ Z) * c := by
    calc
      _ = (univ.filter (fun σ : Equiv.Perm Z => relabel e σ ∈ (univ : Finset (Fin r ↪ Z)))).card := by simp
      _ = ∑ d : Fin r ↪ Z, (univ.filter (fun σ : Equiv.Perm Z => relabel e σ = d)).card := by
        symm
        exact Finset.sum_card_fiberwise_eq_card_filter univ univ (relabel e)
      _ = ∑ _d : Fin r ↪ Z, c := by
        apply Finset.sum_congr rfl
        intro d _
        exact relabel_fiber_card e d e
      _ = _ := by simp
  have hbad : (univ.filter (fun σ : Equiv.Perm Z => relabel e σ ∈ bad)).card = bad.card * c := by
    calc
      _ = ∑ d ∈ bad, (univ.filter (fun σ : Equiv.Perm Z => relabel e σ = d)).card := by
        symm
        exact Finset.sum_card_fiberwise_eq_card_filter univ bad (relabel e)
      _ = ∑ _d ∈ bad, c := by
        apply Finset.sum_congr rfl
        intro d _
        exact relabel_fiber_card e d e
      _ = _ := by simp
  rw [hbad, htotal]
  ring

open Classical in
/-- A union bound for finitely many injective tuples under a common uniformly
chosen permutation. -/
theorem exists_permutation_avoiding {Z B : Type*} [Fintype Z] [Fintype B] {r : ℕ}
    (e : B → (Fin r ↪ Z)) (bad : Finset (Fin r ↪ Z))
    (h : Fintype.card B * bad.card < Fintype.card (Fin r ↪ Z)) :
    ∃ σ : Equiv.Perm Z, ∀ b, relabel (e b) σ ∉ bad := by
  classical
  by_contra hn
  let badPerm : B → Finset (Equiv.Perm Z) := fun b =>
    univ.filter (fun σ => relabel (e b) σ ∈ bad)
  have hsub : (univ : Finset (Equiv.Perm Z)) ⊆ univ.biUnion badPerm := by
    intro σ hσ
    by_contra hh
    have good : ∀ b, relabel (e b) σ ∉ bad := by
      intro b hb
      apply hh
      exact mem_biUnion.mpr ⟨b, mem_univ _, mem_filter.mpr ⟨mem_univ _, hb⟩⟩
    exact hn ⟨σ, good⟩
  have hsum : Fintype.card (Equiv.Perm Z) ≤ ∑ b : B, (badPerm b).card := by
    calc
      _ = (univ : Finset (Equiv.Perm Z)).card := by simp
      _ ≤ (univ.biUnion badPerm).card := card_le_card hsub
      _ ≤ ∑ b : B, (badPerm b).card := card_biUnion_le
  have hsum_eq : Fintype.card (Fin r ↪ Z) * ∑ b : B, (badPerm b).card =
      Fintype.card B * bad.card * Fintype.card (Equiv.Perm Z) := by
    calc
      _ = ∑ b : B, Fintype.card (Fin r ↪ Z) * (badPerm b).card := by rw [Finset.mul_sum]
      _ = ∑ _b : B, bad.card * Fintype.card (Equiv.Perm Z) := by
        apply Finset.sum_congr rfl
        intro b _
        rw [Nat.mul_comm]
        exact relabel_preimage_card (e b) bad
      _ = _ := by simp [Nat.mul_assoc]
  have hpos : 0 < Fintype.card (Equiv.Perm Z) := Fintype.card_pos
  have hlt := Nat.mul_lt_mul_of_pos_right h hpos
  have habsurd : Fintype.card (Fin r ↪ Z) * Fintype.card (Equiv.Perm Z) <
      Fintype.card (Fin r ↪ Z) * Fintype.card (Equiv.Perm Z) := by
    calc
      _ ≤ Fintype.card (Fin r ↪ Z) * ∑ b : B, (badPerm b).card :=
        Nat.mul_le_mul_left _ hsum
      _ = _ := hsum_eq
      _ < _ := hlt
  exact (Nat.lt_irrefl _) habsurd


variable {A B : Type*} [Fintype A] [Fintype B]

open Classical in
/-- Embed a finite bipartite relation when the sample has few bad tuples.
The extra `r` vertices in the size hypothesis are only dummy vertices, used
to pad every prescribed neighborhood to an injective `r`-tuple. -/
theorem embed_relation_few_bad (P : A → B → Prop) (R : X → Y → Prop)
    (m r t : ℕ) (T : Fin t → Y)
    (hleft : Fintype.card A + r ≤ (sample R T).card)
    (hright : Fintype.card B ≤ m)
    (hdegree : ∀ b, (univ.filter (fun a : A => P a b)).card ≤ r)
    (hbad : m * (badSample R m (r := r) T).card < (sample R T).card.descFactorial r) :
    ∃ f : A → X, ∃ g : B → Y, Function.Injective f ∧
      (∀ a, f a ∈ sample R T) ∧ Function.Injective g ∧
      ∀ a b, P a b → R (f a) (g b) := by
  classical
  let U := sample R T
  let Z := {x // x ∈ U}
  let A' := A ⊕ Fin r
  have hA : Fintype.card A' ≤ Fintype.card Z := by
    simpa [A', Z, Fintype.card_coe] using hleft
  have hr : r ≤ Fintype.card A' := by simp [A']
  obtain ⟨f₀⟩ : Nonempty (A' ↪ Z) := Function.Embedding.nonempty_of_card_le hA
  have hpad : ∀ b : B, ∃ e : Fin r ↪ A', ∀ a : A, P a b → ∃ i, e i = Sum.inl a := by
    intro b
    let S : Finset A' := (univ.filter (fun a : A => P a b)).image Sum.inl
    have hS : S.card ≤ r := Finset.card_image_le.trans (hdegree b)
    obtain ⟨S', hSS', _, hcard⟩ :=
      Finset.exists_subsuperset_card_eq (Finset.subset_univ S) hS (by simpa using hr)
    let e : Fin r ≃ {a // a ∈ S'} := Fintype.equivOfCardEq (by simp [hcard])
    refine ⟨e.toEmbedding.trans (Function.Embedding.subtype _), ?_⟩
    intro a hab
    have ha : Sum.inl a ∈ S' := hSS' (Finset.mem_image.mpr ⟨a, by simp [hab], rfl⟩)
    refine ⟨e.symm ⟨Sum.inl a, ha⟩, ?_⟩
    simp
  choose e he using hpad
  let eU : B → (Fin r ↪ Z) := fun b => (e b).trans f₀
  let bad : Finset (Fin r ↪ Z) := univ.filter (fun d =>
    (common R (univ.image (fun i => (d i).val))).card < m)
  have hbadcard : bad.card ≤ (badSample R m (r := r) T).card := by
    apply Finset.card_le_card_of_injOn (fun d : Fin r ↪ Z => fun i => (d i).val)
    · intro d hd
      apply (mem_badSample R m T _).2
      refine ⟨(mem_filter.mp hd).2, ?_⟩
      intro i
      exact (d i).property
    · intro d hd d' hd' h
      ext i
      exact congrFun h i
  have hcount : Fintype.card B * bad.card < Fintype.card (Fin r ↪ Z) := by
    have h1 := Nat.mul_le_mul hright hbadcard
    have h2 := h1.trans_lt hbad
    simpa [Z, U, Fintype.card_embedding_eq, Fintype.card_coe] using h2
  obtain ⟨σ, hσ⟩ := exists_permutation_avoiding eU bad hcount
  let f : A → X := fun a => (σ (f₀ (Sum.inl a))).val
  have hfinj : Function.Injective f := by
    intro a a' h
    have h' : σ (f₀ (Sum.inl a)) = σ (f₀ (Sum.inl a')) := Subtype.ext h
    have := f₀.injective (σ.injective h')
    exact Sum.inl.inj this
  have hfmem : ∀ a, f a ∈ U := fun a => (σ (f₀ (Sum.inl a))).property
  let candidates : B → Finset Y := fun b =>
    common R ((univ.filter (fun a : A => P a b)).image f)
  have hlarge : ∀ b, m ≤ (candidates b).card := by
    intro b
    let d := relabel (eU b) σ
    have hgood : m ≤ (common R (univ.image (fun i => (d i).val))).card := by
      by_contra hh
      apply hσ b
      exact mem_filter.mpr ⟨mem_univ _, Nat.lt_of_not_ge hh⟩
    have hsub : (univ.filter (fun a : A => P a b)).image f ⊆
        univ.image (fun i => (d i).val) := by
      intro x hx
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
      obtain ⟨i, hi⟩ := he b a (mem_filter.mp ha).2
      apply mem_image.mpr
      refine ⟨i, mem_univ _, ?_⟩
      change (σ (f₀ ((e b) i))).val = (σ (f₀ (Sum.inl a))).val
      rw [hi]
    have hsubcommon : common R (univ.image (fun i => (d i).val)) ⊆ candidates b := by
      intro y hy
      apply (mem_common R _ _).2
      intro x hx
      exact (mem_common R _ _).1 hy x (hsub hx)
    exact hgood.trans (card_le_card hsubcommon)
  have hHall : ∀ S : Finset B, S.card ≤ (S.biUnion candidates).card := by
    intro S
    by_cases heS : S.Nonempty
    · obtain ⟨b, hb⟩ := heS
      have hsub : candidates b ⊆ S.biUnion candidates := by
        intro y hy
        exact mem_biUnion.mpr ⟨b, hb, hy⟩
      exact (Finset.card_le_univ S).trans
        (hright.trans ((hlarge b).trans (card_le_card hsub)))
    · simp [Finset.not_nonempty_iff_eq_empty.mp heS]
  obtain ⟨g, hginj, hgmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' candidates).1 hHall
  refine ⟨f, g, hfinj, hfmem, hginj, ?_⟩
  intro a b hab
  have ha : f a ∈ (univ.filter (fun a : A => P a b)).image f := by
    exact mem_image.mpr ⟨a, by simp [hab], rfl⟩
  exact (mem_common R _ _).1 (hgmem b) (f a) ha


open Classical in
/-- Graph form of the few-bad-tuples embedding lemma; the two images land in
opposite halves of the host. -/
theorem embed_graph_few_bad {V : Type*} [Fintype V] {N : ℕ}
    (G : SimpleGraph V) (C : SimpleGraph (Fin (N + N)))
    (r m t : ℕ) (T : Fin t → Fin N)
    (hbip : G.IsBipartite) (hcard : Fintype.card V ≤ m)
    (hdegree : ∀ v, G.degree v ≤ r)
    (hU : m + r ≤ (sample (crossRel C) T).card)
    (hbad : m * (badSample (crossRel C) m (r := r) T).card <
      (sample (crossRel C) T).card.descFactorial r) : G.IsContained C := by
  classical
  obtain ⟨c⟩ := hbip
  let A := {v : V // c v = 0}
  let B := {v : V // c v ≠ 0}
  let P : A → B → Prop := fun a b => G.Adj a.val b.val
  have hcardA : Fintype.card A + r ≤ (sample (crossRel C) T).card :=
    (Nat.add_le_add_right ((Fintype.card_subtype_le (fun v : V => c v = 0)).trans hcard) r).trans hU
  have hcardB : Fintype.card B ≤ m :=
    (Fintype.card_subtype_le (fun v : V => c v ≠ 0)).trans hcard
  have hP : ∀ b : B, (univ.filter (fun a : A => P a b)).card ≤ r := by
    intro b
    let S : Finset A := univ.filter (fun a : A => P a b)
    have himage : (S.image (fun a => a.val)) ⊆ G.neighborFinset b.val := by
      intro v hv
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
      have hadj : G.Adj a.val b.val := (Finset.mem_filter.mp ha).2
      exact (G.mem_neighborFinset b.val a.val).2 hadj.symm
    calc
      (univ.filter (fun a : A => P a b)).card = (S.image (fun a => a.val)).card :=
        (Finset.card_image_of_injective S Subtype.val_injective).symm
      _ ≤ (G.neighborFinset b.val).card := Finset.card_le_card himage
      _ = G.degree b.val := rfl
      _ ≤ r := hdegree b.val
  obtain ⟨f, g, hfinj, hfU, hginj, hpres⟩ :=
    embed_relation_few_bad P (crossRel C) m r t T hcardA hcardB hP hbad
  let phi : V → Fin N ⊕ Fin N := fun v =>
    if hv : c v = 0 then Sum.inl (f ⟨v, hv⟩) else Sum.inr (g ⟨v, hv⟩)
  have hphiinj : Function.Injective phi := by
    intro x y heq
    dsimp [phi] at heq
    by_cases hx : c x = 0 <;> by_cases hy : c y = 0
    · simp only [dif_pos hx, dif_pos hy, Sum.inl.injEq] at heq
      exact congrArg Subtype.val (hfinj heq)
    · simp [hx, hy] at heq
    · simp [hx, hy] at heq
    · simp only [dif_neg hx, dif_neg hy, Sum.inr.injEq] at heq
      exact congrArg Subtype.val (hginj heq)
  refine ⟨{toHom := {toFun := fun v => finSumFinEquiv (phi v), map_rel' := ?_}, injective' := finSumFinEquiv.injective.comp hphiinj}⟩
  intro x y hxy
  have hcol : c x ≠ c y := c.valid hxy
  have hc1 : ∀ z : Fin 2, z ≠ 0 → z = 1 := by
    intro z hz
    fin_cases z <;> simp_all
  have hcross : (c x = 0 ∧ c y ≠ 0) ∨ (c x ≠ 0 ∧ c y = 0) := by
    by_cases hx : c x = 0
    · exact Or.inl ⟨hx, by intro hy; exact hcol (hx.trans hy.symm)⟩
    · by_cases hy : c y = 0
      · exact Or.inr ⟨hx, hy⟩
      · exact (hcol ((hc1 _ hx).trans (hc1 _ hy).symm)).elim
  rcases hcross with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · have hh := hpres ⟨x, hx⟩ ⟨y, hy⟩ hxy
    simpa [phi, hx, hy, crossRel, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right] using hh
  · have hh := (hpres ⟨y, hy⟩ ⟨x, hx⟩ hxy.symm).symm
    simpa [phi, hx, hy, crossRel, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right] using hh

open Classical in
/-- Every half-dense bipartite host with `2^(2n+3)` vertices on each side
contains every bipartite graph with at most `2^n` vertices and degree at most
`n`. -/
theorem half_dense_graph_contains {V : Type*} [Fintype V]
    (G : SimpleGraph V) (n : ℕ) (hn : 0 < n)
    (C : SimpleGraph (Fin (2 ^ (2 * n + 3) + 2 ^ (2 * n + 3))))
    (hdense : (2 ^ (2 * n + 3)) * (2 ^ (2 * n + 3)) ≤
      2 * ∑ x, ((univ.filter (crossRel C x) : Finset (Fin (2 ^ (2 * n + 3)))).card))
    (hbip : G.IsBipartite) (hcard : Fintype.card V ≤ 2 ^ n)
    (hdegree : ∀ v, G.degree v ≤ n) : G.IsContained C := by
  classical
  obtain ⟨T, hU, hbad⟩ := half_dense_sample n hn (crossRel C) hdense
  have hm : 2 ^ n = 2 * 2 ^ (n - 1) := half_cube_card n hn
  have hdim : n ≤ 2 ^ (n - 1) := dim_le_half_card n hn
  have hsize : 2 ^ n + n ≤ (sample (crossRel C) T).card := by
    omega
  have hbase : 5 * 2 ^ (n - 1) ≤ (sample (crossRel C) T).card + 1 - n := by
    omega
  have hfactorial : (5 * 2 ^ (n - 1)) ^ n ≤ (sample (crossRel C) T).card.descFactorial n := by
    exact (Nat.pow_le_pow_left hbase n).trans (Nat.pow_sub_le_descFactorial _ n)
  have hbad' : 2 ^ n * (badSample (crossRel C) (2 ^ n) (r := n) T).card <
      (sample (crossRel C) T).card.descFactorial n := hbad.trans_le hfactorial
  exact embed_graph_few_bad G C n (2 ^ n) (n + 1) T hbip hcard hdegree hsize hbad'


set_option maxHeartbeats 2000000 in
open Classical in
/-- Every bipartite graph of order at most `2^n` and maximum degree at most
`n` occurs monochromatically on `2^(2n+4)` vertices, for positive `n`. -/
theorem bipartite_graph_monochromatic_quadratic {V : Type*} [Fintype V]
    (G : SimpleGraph V) (n : ℕ) (hn : 0 < n)
    (hbip : G.IsBipartite) (hcard : Fintype.card V ≤ 2 ^ n)
    (hdegree : ∀ v, G.degree v ≤ n) :
    ∀ C : SimpleGraph (Fin (2 ^ (2 * n + 4))), G.IsContained C ∨ G.IsContained Cᶜ := by
  classical
  let N := 2 ^ (2 * n + 3)
  have hN : N + N = 2 ^ (2 * n + 4) := by
    dsimp [N]
    have he : 2 * n + 4 = (2 * n + 3) + 1 := by omega
    have hp : 2 ^ (2 * n + 4) = 2 ^ (2 * n + 3) * 2 := by
      conv_lhs => rw [he, pow_succ]
    rw [hp]
    omega
  have hwitness : ∀ C : SimpleGraph (Fin (N + N)), G.IsContained C ∨ G.IsContained Cᶜ := by
    intro C
    let R : Fin N → Fin N → Prop := crossRel C
    rcases relation_or_complement_half_dense N R with hR | hR
    · left
      exact half_dense_graph_contains G n hn C hR hbip hcard hdegree
    · have hR' : N * N ≤ 2 * ∑ x : Fin N,
          (univ.filter (crossRel Cᶜ x) : Finset (Fin N)).card := by
        rw [crossRel_compl]
        simpa only [R] using hR
      right
      exact half_dense_graph_contains G n hn Cᶜ hR' hbip hcard hdegree
  rw [← hN]
  exact hwitness

open Classical in
/-- An explicit Ramsey bound for every bounded-degree bipartite graph. -/
theorem bipartite_graph_ramsey_bound {V : Type*} [Fintype V]
    (G : SimpleGraph V) (n : ℕ) (hn : 0 < n)
    (hbip : G.IsBipartite) (hcard : Fintype.card V ≤ 2 ^ n)
    (hdegree : ∀ v, G.degree v ≤ n) :
    diagonalGraphRamsey G ≤ 2 ^ (2 * n + 4) :=
  Nat.sInf_le (bipartite_graph_monochromatic_quadratic G n hn hbip hcard hdegree)

open Classical in
/-- Every two-colouring of the complete graph on `2^(2n+4)` vertices contains
an `n`-cube in one of its colours. -/
theorem cube_ramsey_witness (n : ℕ) :
    ∀ C : SimpleGraph (Fin (2 ^ (2 * n + 4))),
      (hypercube n).IsContained C ∨ (hypercube n).IsContained Cᶜ := by
  classical
  by_cases hn : n = 0
  · subst n
    intro C
    left
    rw [cube_zero_eq_bot, bot_isContained_iff_card_le]
    simp
  · apply bipartite_graph_monochromatic_quadratic (hypercube n) n (Nat.pos_of_ne_zero hn)
    · exact cube_bipartite n
    · simp
    · intro v
      rw [cube_degree n v]

/-- The numerical quadratic host bound is strictly smaller than the earlier
cubic host bound, in every dimension. -/
theorem quadratic_host_lt_cubic_host (n : ℕ) :
    2 ^ (2 * n + 4) < 2 ^ (3 * n + 11) :=
  Nat.pow_lt_pow_right (by decide) (by omega)

/-- Unconditional quadratic Ramsey-number bound for every hypercube. -/
theorem cube_ramsey_le_pow (n : ℕ) :
    diagonalGraphRamsey (hypercube n) ≤ 2 ^ (2 * n + 4) :=
  Nat.sInf_le (cube_ramsey_witness n)

/-- The bound written as `16 * 4^n`. -/
theorem cube_ramsey_le_four_pow (n : ℕ) :
    diagonalGraphRamsey (hypercube n) ≤ 16 * 4 ^ n := by
  have heq : 2 ^ (2 * n + 4) = 16 * 4 ^ n := by
    rw [show 2 * n + 4 = 4 + 2 * n by omega, pow_add, pow_mul]
    norm_num
  simpa only [heq] using cube_ramsey_le_pow n

/-- Equivalently, the Ramsey number is at most 16 times the square of the
number of cube vertices. -/
theorem cube_ramsey_quadratic (n : ℕ) :
    diagonalGraphRamsey (hypercube n) ≤ 16 * (Fintype.card (Fin n → Bool)) ^ 2 := by
  have heq : 4 ^ n = (2 ^ n) ^ 2 := by
    rw [← pow_mul]
    rw [show n * 2 = 2 * n by omega, pow_mul]
    norm_num
  simpa [Fintype.card_fun, ← heq] using cube_ramsey_le_four_pow n

end
end Erdos181Quadratic
