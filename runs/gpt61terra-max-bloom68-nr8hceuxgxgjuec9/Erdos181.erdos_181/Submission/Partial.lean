import FormalConjecturesUtil

/-!
# Independent partial results on hypercube Ramsey numbers

This module proves finite Ramsey-number bounds, reformulations of the uniform
linear upper-bound assertion, and a standard split-coloring lower bound.  It
neither imports nor assumes the problem statement in `Submission/Spec.lean`.
In particular, it does not establish the uniform linear upper bound itself.

For the lower bound, the first color is a clique on `2^(d+1)-1` vertices,
with `2^d-1` further isolated vertices.  A `(d+1)`-cube cannot occur in that
color because every vertex has a neighbor.  In the complementary color, a
perfect matching of the cube forces at least `2^d` vertices into the second
part.  These are ordinary (not necessarily induced) graph copies.
-/

namespace Erdos181Partial

open SimpleGraph

section

variable {M : ℕ} (C : SimpleGraph (Fin M))

private noncomputable def colorOfGraph (C : SimpleGraph (Fin M)) (e : Finset (Fin M)) : Bool := by
  classical
  exact decide (∃ u ∈ e, ∃ v ∈ e, C.Adj u v)

private lemma colorOfGraph_pair (x y : Fin M) :
    colorOfGraph C {x, y} = true ↔ C.Adj x y := by
  classical
  simp only [colorOfGraph, decide_eq_true_eq, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨u, (rfl | rfl), v, (rfl | rfl), h⟩
    · exact (C.irrefl h).elim
    · exact h
    · exact h.symm
    · exact (C.irrefl h).elim
  · intro h
    exact ⟨x, Or.inl rfl, y, Or.inr rfl, h⟩

private lemma monoCopy {α : Type*} [Fintype α] (G : SimpleGraph α)
    (S : Finset (Fin M)) (hS : S.card = Fintype.card α)
    (hclique : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → C.Adj x y) : G.IsContained C := by
  classical
  let e : α ≃ {x // x ∈ S} := Fintype.equivOfCardEq (by simpa using hS.symm)
  have hinj : Function.Injective (fun a : α => (e a).val) := by
    intro x y hxy
    apply e.injective
    exact Subtype.ext hxy
  refine ⟨{toHom := {toFun := fun a => (e a).val, map_rel' := ?_}, injective' := hinj}⟩
  intro x y hxy
  exact hclique _ (e x).property _ (e y).property (hinj.ne hxy.ne)

end

private theorem ramseyWitness {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) :
    ∀ C : SimpleGraph (Fin ((Fintype.card β + Fintype.card α).choose (Fintype.card β))),
      G.IsContained C ∨ H.IsContained Cᶜ := by
  classical
  intro C
  have hprop : Combinatorics.Diagonal.HasRamseyProperty
      ((Fintype.card β + Fintype.card α).choose (Fintype.card β))
      (Fintype.card β) (Fintype.card α) :=
    Combinatorics.Diagonal.hasRamseyProperty_choose (Fintype.card β) (Fintype.card α)
  specialize hprop (colorOfGraph C) Finset.univ (by simp)
  rcases hprop with ⟨S, _, hS, hs⟩ | ⟨S, _, hS, hs⟩
  · right
    apply monoCopy Cᶜ H S hS
    intro x hx y hy hxy
    rw [SimpleGraph.compl_adj]
    refine ⟨hxy, ?_⟩
    intro h
    have hfalse := hs {x, y} (by simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]; exact ⟨hx, hy⟩) (Finset.card_pair hxy)
    have htrue : colorOfGraph C {x, y} = true := (colorOfGraph_pair C x y).2 h
    rw [htrue] at hfalse
    contradiction
  · left
    apply monoCopy C G S hS
    intro x hx y hy hxy
    apply (colorOfGraph_pair C x y).1
    exact hs {x, y} (by simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]; exact ⟨hx, hy⟩) (Finset.card_pair hxy)

theorem graphRamsey_set_nonempty {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) :
    {n : ℕ | ∀ C : SimpleGraph (Fin n), G.IsContained C ∨ H.IsContained Cᶜ}.Nonempty := by
  exact ⟨_, ramseyWitness G H⟩

theorem graphRamsey_le_choose {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) :
    graphRamsey G H ≤ (Fintype.card β + Fintype.card α).choose (Fintype.card β) := by
  apply Nat.sInf_le
  exact ramseyWitness G H

theorem diag_le_four_pow_card {α : Type*} [Fintype α] (G : SimpleGraph α) :
    diagonalGraphRamsey G ≤ 4 ^ Fintype.card α := by
  have h := graphRamsey_le_choose G G
  have hchoose : (Fintype.card α + Fintype.card α).choose (Fintype.card α) =
      Nat.centralBinom (Fintype.card α) := by
    simp [Nat.centralBinom, two_mul]
  exact h.trans (hchoose ▸ Nat.centralBinom_le_four_pow _)

theorem card_le_diag {α : Type*} [Fintype α] (G : SimpleGraph α) :
    Fintype.card α ≤ diagonalGraphRamsey G := by
  apply le_csInf (graphRamsey_set_nonempty G G)
  intro m hm
  have hh : G.IsContained (⊥ : SimpleGraph (Fin m)) ∨
      G.IsContained (⊥ : SimpleGraph (Fin m))ᶜ := hm (⊥ : SimpleGraph (Fin m))
  rcases hh with h | h
  all_goals simpa using Fintype.card_le_of_embedding h.some.toEmbedding

theorem cube_bounds (n : ℕ) :
    2 ^ n ≤ diagonalGraphRamsey (hypercube n) ∧
      diagonalGraphRamsey (hypercube n) ≤ 4 ^ (2 ^ n) := by
  constructor
  · simpa [Fintype.card_fun] using card_le_diag (hypercube n)
  · simpa [Fintype.card_fun] using diag_le_four_pow_card (hypercube n)

theorem cube_zero_eq_bot : hypercube 0 = ⊥ := by
  ext u v
  simp [hypercube_adj]

theorem cube_zero_ramsey : diagonalGraphRamsey (hypercube 0) = 1 := by
  have hupper : diagonalGraphRamsey (hypercube 0) ≤ 1 := by
    apply Nat.sInf_le
    intro C
    left
    rw [cube_zero_eq_bot, bot_isContained_iff_card_le]
    simp
  have hlower := (cube_bounds 0).1
  simp only [pow_zero] at hlower
  omega

theorem cube_one_ramsey : diagonalGraphRamsey (hypercube 1) = 2 := by
  have hupper : diagonalGraphRamsey (hypercube 1) ≤ 2 := by
    apply Nat.sInf_le
    intro C
    have hcard : (Finset.univ : Finset (Fin 2)).card = Fintype.card (Fin 1 → Bool) := by
      simp
    by_cases hadj : C.Adj 0 1
    · left
      apply monoCopy C (hypercube 1) Finset.univ hcard
      intro x _ y _ hxy
      fin_cases x <;> fin_cases y <;> simp_all [hadj.symm]
    · right
      apply monoCopy Cᶜ (hypercube 1) Finset.univ hcard
      have hadj' : Cᶜ.Adj 0 1 := by simpa [SimpleGraph.compl_adj] using hadj
      intro x _ y _ hxy
      fin_cases x <;> fin_cases y <;> simp_all [hadj'.symm]
  have hlower := (cube_bounds 1).1
  simp only [pow_one] at hlower
  omega

theorem cube_uniform_bound_suffices (K : ℕ) (hK : 0 < K)
    (h : ∀ n, ∀ C : SimpleGraph (Fin (K * 2 ^ n)),
      (hypercube n).IsContained C ∨ (hypercube n).IsContained Cᶜ) :
    ∃ C > (0 : ℝ), ∀ n : ℕ,
      (diagonalGraphRamsey (hypercube n) : ℝ) ≤ C * 2 ^ n := by
  refine ⟨K, Nat.cast_pos.mpr hK, ?_⟩
  intro n
  have hnat : diagonalGraphRamsey (hypercube n) ≤ K * 2 ^ n := Nat.sInf_le (h n)
  exact_mod_cast hnat

/- ## Reductions between real bounds, natural bounds, and colorings -/

theorem nat_real_linear_iff (r : ℕ → ℕ) :
    (∃ C > (0 : ℝ), ∀ n : ℕ, (r n : ℝ) ≤ C * 2 ^ n) ↔
      (∃ K : ℕ, ∀ n, r n ≤ K * 2 ^ n) := by
  constructor
  · rintro ⟨C, hC, h⟩
    obtain ⟨K, hK⟩ := exists_nat_gt C
    refine ⟨K, fun n => ?_⟩
    have hreal : (r n : ℝ) ≤ (K : ℝ) * 2 ^ n :=
      (h n).trans (mul_le_mul_of_nonneg_right (le_of_lt hK) (by positivity))
    exact_mod_cast hreal
  · rintro ⟨K, h⟩
    refine ⟨(K : ℝ) + 1, by positivity, fun n => ?_⟩
    have hreal : (r n : ℝ) ≤ (K : ℝ) * 2 ^ n := by exact_mod_cast h n
    exact hreal.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

theorem not_nat_real_linear_iff (r : ℕ → ℕ) :
    (¬ ∃ C > (0 : ℝ), ∀ n : ℕ, (r n : ℝ) ≤ C * 2 ^ n) ↔
      (∀ K : ℕ, ∃ n : ℕ, K * 2 ^ n < r n) := by
  rw [nat_real_linear_iff]
  simp

def RamseyProperty {α : Type*} [Fintype α] (G : SimpleGraph α) (N : ℕ) : Prop :=
  ∀ C : SimpleGraph (Fin N), G.IsContained C ∨ G.IsContained Cᶜ

lemma RamseyProperty.mono {α : Type*} [Fintype α] {G : SimpleGraph α}
    {N M : ℕ} (h : RamseyProperty G N) (hNM : N ≤ M) : RamseyProperty G M := by
  intro C
  let f : Fin N → Fin M := Fin.castLE hNM
  have hf : Function.Injective f := Fin.castLE_injective hNM
  have hc : (C.comap f).IsContained C := by
    refine ⟨⟨⟨f, ?_⟩, hf⟩⟩
    intro a b hab
    exact hab
  have hccompl : (C.comap f)ᶜ.IsContained Cᶜ := by
    refine ⟨⟨⟨f, ?_⟩, hf⟩⟩
    intro a b hab
    rw [SimpleGraph.compl_adj] at hab ⊢
    exact ⟨hf.ne hab.1, hab.2⟩
  rcases h (C.comap f) with hG | hG
  · exact Or.inl (hG.trans hc)
  · exact Or.inr (hG.trans hccompl)

theorem diag_le_iff_property {α : Type*} [Fintype α] (G : SimpleGraph α) (N : ℕ) :
    diagonalGraphRamsey G ≤ N ↔ RamseyProperty G N := by
  constructor
  · intro h
    have hmin : RamseyProperty G (diagonalGraphRamsey G) := by
      exact Nat.sInf_mem (graphRamsey_set_nonempty G G)
    exact hmin.mono h
  · intro h
    exact Nat.sInf_le h

theorem diag_gt_iff_bad_coloring {α : Type*} [Fintype α] (G : SimpleGraph α) (N : ℕ) :
    N < diagonalGraphRamsey G ↔
      ∃ C : SimpleGraph (Fin N), ¬ G.IsContained C ∧ ¬ G.IsContained Cᶜ := by
  classical
  calc
    N < diagonalGraphRamsey G ↔ ¬ diagonalGraphRamsey G ≤ N := (not_le).symm
    _ ↔ ¬ RamseyProperty G N := not_congr (diag_le_iff_property G N)
    _ ↔ ∃ C : SimpleGraph (Fin N), ¬ G.IsContained C ∧ ¬ G.IsContained Cᶜ := by
      simp only [RamseyProperty, not_forall, not_or]

/-- The real uniform bound is equivalent to a natural-number uniform bound. -/
theorem cube_uniform_iff_nat :
    (∃ C > (0 : ℝ), ∀ n : ℕ, (diagonalGraphRamsey (hypercube n) : ℝ) ≤ C * 2 ^ n) ↔
      (∃ K : ℕ, ∀ n : ℕ, diagonalGraphRamsey (hypercube n) ≤ K * 2 ^ n) :=
  nat_real_linear_iff (fun n => diagonalGraphRamsey (hypercube n))

/-- The uniform bound is precisely the existence of one positive natural multiplier
for which every coloring of `K * 2^n` vertices contains a monochromatic `n`-cube. -/
theorem cube_uniform_iff_ramsey_property :
    (∃ C > (0 : ℝ), ∀ n : ℕ, (diagonalGraphRamsey (hypercube n) : ℝ) ≤ C * 2 ^ n) ↔
      (∃ K : ℕ, 0 < K ∧ ∀ n : ℕ, RamseyProperty (hypercube n) (K * 2 ^ n)) := by
  constructor
  · intro h
    obtain ⟨K, hK⟩ := cube_uniform_iff_nat.mp h
    have hKpos : 0 < K := by
      have hlower := (cube_bounds 0).1
      have hupper := hK 0
      simp only [pow_zero, Nat.mul_one] at hlower hupper
      omega
    exact ⟨K, hKpos, fun n => (diag_le_iff_property _ _).mp (hK n)⟩
  · rintro ⟨K, _, hK⟩
    exact cube_uniform_iff_nat.mpr ⟨K, fun n => (diag_le_iff_property _ _).mpr (hK n)⟩

/-- Disproving the uniform bound is equivalent to finding, for every natural
multiplier, some dimension and a coloring avoiding both monochromatic cubes. -/
theorem cube_disproof_iff_bad_coloring :
    (¬ ∃ C > (0 : ℝ), ∀ n : ℕ, (diagonalGraphRamsey (hypercube n) : ℝ) ≤ C * 2 ^ n) ↔
      (∀ K : ℕ, ∃ n : ℕ, ∃ C : SimpleGraph (Fin (K * 2 ^ n)),
        ¬ (hypercube n).IsContained C ∧ ¬ (hypercube n).IsContained Cᶜ) := by
  rw [not_nat_real_linear_iff]
  simp only [diag_gt_iff_bad_coloring]

/- ## A classical coloring lower bound, using a perfect matching -/

private def splitClique (a b : ℕ) : SimpleGraph (Fin (a+b)) where
  Adj x y := x ≠ y ∧ x.val < a ∧ y.val < a
  symm.symm := fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩
  loopless.irrefl := fun _ h => h.1 rfl

private def ends {d : ℕ} (u : Fin d → Bool) (b : Bool) : Fin (d+1) → Bool :=
  Fin.cases b u

private lemma ends_tail {d : ℕ} (u : Fin d → Bool) (b : Bool) (j : Fin d) :
    ends u b j.succ = u j := by simp [ends]

private lemma ends_adj {d : ℕ} (u : Fin d → Bool) :
    (hypercube (d+1)).Adj (ends u false) (ends u true) := by
  classical
  have h : (Finset.univ.filter fun i : Fin (d+1) =>
      ends u false i ≠ ends u true i) = {0} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [ends]
    · simp [ends]
  simp only [hypercube_adj, h, Finset.card_singleton]

private def cubeFlip2 {n : ℕ} (u : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  Function.update u i (!u i)

private lemma flip_adj {n : ℕ} (u : Fin n → Bool) (i : Fin n) :
    (hypercube n).Adj u (cubeFlip2 u i) := by
  classical
  have h : (Finset.univ.filter fun j : Fin n => u j ≠ cubeFlip2 u i j) = {i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases hj : j = i
    · subst j
      simp [cubeFlip2]
    · simp [cubeFlip2, hj]
  simp only [hypercube_adj, h, Finset.card_singleton]

private theorem splitClique_no_red (d : ℕ) :
    ¬ (hypercube (d+1)).IsContained (splitClique (2^(d+1)-1) (2^d-1)) := by
  classical
  rintro ⟨f⟩
  let a := 2^(d+1)-1
  have ha (x : Fin (d+1) → Bool) : (f x).val < a := by
    have h := f.toHom.map_adj (flip_adj x 0)
    exact h.2.1
  let g : (Fin (d+1) → Bool) → Fin a := fun x => ⟨(f x).val, ha x⟩
  have hg : Function.Injective g := by
    intro x y h
    apply f.injective
    apply Fin.ext
    have hv := congrArg (fun z : Fin a => z.val) h
    exact hv
  have hcard := Fintype.card_le_of_injective g hg
  have hbad : 2^(d+1) ≤ 2^(d+1)-1 := by simpa [a] using hcard
  have hp : 0 < 2^(d+1) := by positivity
  omega

private theorem splitClique_no_blue (d : ℕ) :
    ¬ (hypercube (d+1)).IsContained (splitClique (2^(d+1)-1) (2^d-1))ᶜ := by
  classical
  rintro ⟨f⟩
  let a := 2^(d+1)-1
  let b := 2^d-1
  let choice : (Fin d → Bool) → Bool :=
    fun u => if a ≤ (f (ends u false)).val then false else true
  have hchoice (u : Fin d → Bool) : a ≤ (f (ends u (choice u))).val := by
    by_cases h : a ≤ (f (ends u false)).val
    · simp [choice, h]
    · have hEdge := f.toHom.map_adj (ends_adj u)
      rw [SimpleGraph.compl_adj] at hEdge
      have hnot : ¬ ((f (ends u false)).val < a ∧ (f (ends u true)).val < a) := by
        intro hsmall
        exact hEdge.2 ⟨hEdge.1, hsmall.1, hsmall.2⟩
      have h' : a ≤ (f (ends u true)).val := by omega
      simpa [choice, h] using h'
  let g : (Fin d → Bool) → Fin b := fun u =>
    ⟨(f (ends u (choice u))).val - a, by
      have hv := (f (ends u (choice u))).isLt
      have hh := hchoice u
      change (f (ends u (choice u))).val < a + b at hv
      omega⟩
  have hg : Function.Injective g := by
    intro u v h
    have hval := congrArg Fin.val h
    have hu := hchoice u
    have hv := hchoice v
    have h' : f (ends u (choice u)) = f (ends v (choice v)) := by
      apply Fin.ext
      change (f (ends u (choice u))).val - a = (f (ends v (choice v))).val - a at hval
      omega
    have hEnds := f.injective h'
    funext j
    have ht := congrFun hEnds j.succ
    simpa only [ends_tail] using ht
  have hcard := Fintype.card_le_of_injective g hg
  have hbad : 2^d ≤ 2^d-1 := by simpa [b] using hcard
  have hp : 0 < 2^d := by positivity
  omega

/-- A coloring of the specified size in which neither color contains a `(d+1)`-cube. -/
theorem cube_split_coloring_witness (d : ℕ) :
    ∃ C : SimpleGraph (Fin ((2 ^ (d + 1) - 1) + (2 ^ d - 1))),
      ¬ (hypercube (d + 1)).IsContained C ∧
        ¬ (hypercube (d + 1)).IsContained Cᶜ :=
  ⟨splitClique _ _, splitClique_no_red d, splitClique_no_blue d⟩

/-- Lower bound expressed using the two sizes in the split coloring. -/
theorem cube_classical_lower_bound (d : ℕ) :
    (2^(d+1)-1) + (2^d-1) + 1 ≤ diagonalGraphRamsey (hypercube (d+1)) := by
  apply Nat.succ_le_of_lt
  exact (diag_gt_iff_bad_coloring _ _).mpr (cube_split_coloring_witness d)

/-- For a positive-dimensional cube, the split coloring gives
`R(Q_(d+1)) ≥ 2^(d+1) + 2^d - 1`. -/
theorem cube_lower_clean (d : ℕ) :
    2^(d+1) + 2^d - 1 ≤ diagonalGraphRamsey (hypercube (d+1)) := by
  have h := cube_classical_lower_bound d
  have hpos₁ : 0 < 2^d := by positivity
  have hpos₂ : 0 < 2^(d+1) := by positivity
  omega

/-- The lower bound, cast to the real numbers without truncated subtraction. -/
theorem cube_lower_real (d : ℕ) :
    (2 : ℝ) ^ (d + 1) + 2 ^ d - 1 ≤
      (diagonalGraphRamsey (hypercube (d + 1)) : ℝ) := by
  have hpos : 1 ≤ (2 : ℕ) ^ (d + 1) + 2 ^ d := by
    have h := Nat.one_le_pow d 2 (by decide)
    omega
  have h : (((2 : ℕ) ^ (d + 1) + 2 ^ d - 1 : ℕ) : ℝ) ≤
      (diagonalGraphRamsey (hypercube (d + 1)) : ℝ) := by
    exact_mod_cast cube_lower_clean d
  simpa only [Nat.cast_sub hpos, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_one] using h

/-- The coloring lower bound normalized by the number of cube vertices. -/
theorem cube_ratio_lower (d : ℕ) :
    (3 : ℝ) / 2 - 1 / (2 : ℝ) ^ (d + 1) ≤
      (diagonalGraphRamsey (hypercube (d + 1)) : ℝ) / (2 : ℝ) ^ (d + 1) := by
  have hpos : (0 : ℝ) < 2 ^ (d + 1) := by positivity
  apply (le_div_iff₀ hpos).2
  have heq : ((3 : ℝ) / 2 - 1 / (2 : ℝ) ^ (d + 1)) * (2 : ℝ) ^ (d + 1) =
      (2 : ℝ) ^ (d + 1) + 2 ^ d - 1 := by
    rw [pow_succ]
    field_simp
    ring
  rw [heq]
  exact cube_lower_real d

/-- Any real multiplier giving a uniform bound for all cubes is at least `3 / 2`.
The proof uses the split-coloring bound and the Archimedean unboundedness of powers
of two; no positivity assumption on the multiplier is needed. -/
theorem cube_uniform_constant_ge_three_halves (C : ℝ)
    (hC : ∀ n : ℕ, (diagonalGraphRamsey (hypercube n) : ℝ) ≤ C * 2 ^ n) :
    (3 : ℝ) / 2 ≤ C := by
  by_contra hlt
  have hδ : 0 < (3 : ℝ) / 2 - C := by linarith
  obtain ⟨d, hd⟩ := pow_unbounded_of_one_lt
    (1 / ((3 : ℝ) / 2 - C)) (show (1 : ℝ) < 2 by norm_num)
  have hd' : 1 < (2 : ℝ) ^ d * ((3 : ℝ) / 2 - C) :=
    (div_lt_iff₀ hδ).mp hd
  have hlow := cube_lower_real d
  have hupp := hC (d + 1)
  rw [pow_succ] at hlow hupp
  nlinarith

/-- Every real multiplier below `3 / 2` fails in at least one dimension. -/
theorem cube_constant_below_three_halves_fails (C : ℝ) (hC : C < (3 : ℝ) / 2) :
    ∃ n : ℕ, C * 2 ^ n < (diagonalGraphRamsey (hypercube n) : ℝ) := by
  by_contra h
  push Not at h
  have hh := cube_uniform_constant_ge_three_halves C h
  linarith

/-- A natural-number uniform multiplier must be at least two. -/
theorem cube_uniform_nat_multiplier_ge_two (K : ℕ)
    (hK : ∀ n : ℕ, diagonalGraphRamsey (hypercube n) ≤ K * 2 ^ n) : 2 ≤ K := by
  have h : 5 ≤ diagonalGraphRamsey (hypercube 2) := by
    simpa using cube_lower_clean 1
  have hk : diagonalGraphRamsey (hypercube 2) ≤ K * 4 := by
    simpa using hK 2
  omega

end Erdos181Partial
