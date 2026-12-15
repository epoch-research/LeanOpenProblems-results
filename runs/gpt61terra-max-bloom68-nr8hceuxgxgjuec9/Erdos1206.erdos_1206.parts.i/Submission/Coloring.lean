import Submission.Squarefree

/-!
# Squarefree density and the finite-coloring reduction

A uniform elementary lower bound for squarefree positive integers, followed by a
conditional pigeonhole reduction to cube-Sidon colorings. No coloring is constructed.
-/

open Filter Finset
open Erdos1206.SquarefreeReduction

namespace Erdos1206.Coloring

/-- A positive nonsquarefree number has a square divisor with root at least 2. -/
lemma exists_nontrivial_square_dvd {n : ℕ} (hn : 0 < n) (hs : ¬ Squarefree n) :
    ∃ k : ℕ, 2 ≤ k ∧ k ^ 2 ∣ n := by
  obtain ⟨t, k, ht, hk, hdecomp, hsf⟩ := Nat.sq_mul_squarefree_of_pos hn
  have hk2 : 2 ≤ k := by
    by_contra h
    have : k = 1 := by omega
    subst k
    simp only [one_pow, one_mul] at hdecomp
    exact hs (hdecomp ▸ hsf)
  exact ⟨k, hk2, ⟨t, hdecomp.symm⟩⟩

/-- The complement of the squarefree roots has cardinal at most
`⌊N/4⌋ + ⌊N/2⌋`. The two classes may overlap; only a union bound is used. -/
theorem nonsquarefree_card_le (N : ℕ) :
    ((Icc 1 N).filter (fun n => ¬ Squarefree n)).card ≤ N / 4 + N / 2 := by
  classical
  let fourMultiples := (Ioc 0 N).filter (fun n => 4 ∣ n)
  have hcover : (Icc 1 N).filter (fun n => ¬ Squarefree n) ⊆
      fourMultiples ∪ squareTail N 2 := by
    intro n hn
    obtain ⟨hnI, hnns⟩ := Finset.mem_filter.mp hn
    have hnpos : 0 < n := (Finset.mem_Icc.mp hnI).1
    obtain ⟨k, hk, hdiv⟩ := exists_nontrivial_square_dvd hnpos hnns
    by_cases hk2 : k = 2
    · apply Finset.mem_union_left
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_Ioc.mpr ⟨hnpos, (Finset.mem_Icc.mp hnI).2⟩,
        by simpa [hk2] using hdiv⟩
    · apply Finset.mem_union_right
      exact mem_squareTail_of_dvd hnI (by omega) hdiv
  calc
    _ ≤ (fourMultiples ∪ squareTail N 2).card := Finset.card_le_card hcover
    _ ≤ fourMultiples.card + (squareTail N 2).card := Finset.card_union_le _ _
    _ ≤ N / 4 + N / 2 := by
      apply Nat.add_le_add
      · dsimp [fourMultiples]
        exact (Nat.Ioc_filter_dvd_card_eq_div N 4).le
      · exact squareTail_card_le_nat N 2 (by decide)

/-- Every interval `[1,N]` contains at least `N/4` squarefree roots.
This holds uniformly, including at `N = 0`. -/
theorem squarefreeInterval_card_lower (N : ℕ) :
    N ≤ 4 * (squarefreeInterval N).card := by
  classical
  have hpartition : (squarefreeInterval N).card +
      ((Icc 1 N).filter (fun n => ¬ Squarefree n)).card = N := by
    simpa [squarefreeInterval] using
      (Finset.card_filter_add_card_filter_not (s := Icc 1 N) Squarefree)
  have hbad := nonsquarefree_card_le N
  omega

/-- The elements of a finite ambient set given color `i` by a coloring whose
    domain is exactly the ambient set. -/
noncomputable def colorFiber {r : ℕ} {U : Finset ℕ}
    (χ : ↥U → Fin r) (i : Fin r) : Finset ℕ := by
  classical
  exact (U.attach.filter (fun x => χ x = i)).image Subtype.val

lemma mem_colorFiber {r : ℕ} {U : Finset ℕ} {χ : ↥U → Fin r}
    {i : Fin r} {n : ℕ} :
    n ∈ colorFiber χ i ↔ ∃ hn : n ∈ U, χ ⟨n, hn⟩ = i := by
  classical
  constructor
  · intro hn
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
    exact ⟨x.property, (Finset.mem_filter.mp hx).2⟩
  · rintro ⟨hn, hχ⟩
    apply Finset.mem_image.mpr
    refine ⟨⟨n, hn⟩, Finset.mem_filter.mpr ⟨by simp, hχ⟩, rfl⟩

lemma colorFiber_subset {r : ℕ} {U : Finset ℕ} (χ : ↥U → Fin r) (i : Fin r) :
    colorFiber χ i ⊆ U := by
  intro n hn
  exact (mem_colorFiber.mp hn).choose

lemma colorFiber_card {r : ℕ} {U : Finset ℕ} (χ : ↥U → Fin r) (i : Fin r) :
    (colorFiber χ i).card = (U.attach.filter (fun x => χ x = i)).card := by
  classical
  exact Finset.card_image_of_injective _ Subtype.val_injective

/-- Finite pigeonhole principle, stated in natural arithmetic with no floor loss. -/
theorem exists_large_colorFiber {r : ℕ} (hr : 0 < r) {U : Finset ℕ}
    (χ : ↥U → Fin r) : ∃ i : Fin r, U.card ≤ r * (colorFiber χ i).card := by
  classical
  have hsum : U.card = ∑ i : Fin r, (colorFiber χ i).card := by
    calc
      U.card = U.attach.card := Finset.card_attach.symm
      _ = ∑ i : Fin r, (U.attach.filter (fun x => χ x = i)).card :=
        Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
      _ = ∑ i : Fin r, (colorFiber χ i).card := by
        apply Finset.sum_congr rfl
        intro i hi
        exact (colorFiber_card χ i).symm
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin r))
    (fun i => (colorFiber χ i).card) ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  refine ⟨i, ?_⟩
  calc
    U.card = ∑ j : Fin r, (colorFiber χ j).card := hsum
    _ ≤ ∑ _j : Fin r, (colorFiber χ i).card := by
      apply Finset.sum_le_sum
      intro j hj
      exact hmax j hj
    _ = r * (colorFiber χ i).card := by simp

/-- Some color contains at least a `1/(4r)` fraction of all roots. -/
theorem exists_dense_squarefree_fiber {N r : ℕ} (hr : 0 < r)
    (χ : ↥(squarefreeInterval N) → Fin r) :
    ∃ i : Fin r, N ≤ 4 * r * (colorFiber χ i).card := by
  obtain ⟨i, hi⟩ := exists_large_colorFiber hr χ
  refine ⟨i, ?_⟩
  calc
    N ≤ 4 * (squarefreeInterval N).card := squarefreeInterval_card_lower N
    _ ≤ 4 * (r * (colorFiber χ i).card) := Nat.mul_le_mul_left 4 hi
    _ = 4 * r * (colorFiber χ i).card := by rw [Nat.mul_assoc]

/-- Given a Sidon coloring at one scale, one color produces a Sidon set of
    squarefree cubes of size at least `N/(4r)`. -/
theorem coloring_squarefree_witness {N r : ℕ} (hr : 0 < r)
    (χ : ↥(squarefreeInterval N) → Fin r)
    (hχ : ∀ i : Fin r, CubeSidon (colorFiber χ i)) :
    ∃ S : Finset ℕ,
      S ⊆ (squarefreeInterval N).image (fun n => n ^ 3) ∧
      IsSidon (S : Set ℕ) ∧
      (1 / (4 * (r : ℝ))) * (N : ℝ) ≤ (S.card : ℝ) := by
  classical
  obtain ⟨i, hi⟩ := exists_dense_squarefree_fiber hr χ
  refine ⟨(colorFiber χ i).image (fun n => n ^ 3),
    Finset.image_subset_image (colorFiber_subset χ i),
    (cubeSidon_iff_image _).1 (hχ i), ?_⟩
  rw [Finset.card_image_of_injective _ (Nat.pow_left_injective (by decide : 3 ≠ 0))]
  have hrR : 0 < (r : ℝ) := by exact_mod_cast hr
  have hdenom : 0 < 4 * (r : ℝ) := by positivity
  have hcardR : (N : ℝ) ≤ 4 * (r : ℝ) * ((colorFiber χ i).card : ℝ) := by
    exact_mod_cast hi
  have hratio : (N : ℝ) / (4 * (r : ℝ)) ≤ ((colorFiber χ i).card : ℝ) := by
    apply (div_le_iff₀ hdenom).2
    nlinarith [hcardR]
  convert hratio using 1; ring

/-- An eventual supply of local colorings gives the stronger squarefree-cube
    conclusion, with the explicit constant `1/(4r)`. -/
theorem coloring_explicit_density {r : ℕ} (hr : 0 < r)
    (hcolor : ∀ᶠ N : ℕ in Filter.atTop,
      ∃ χ : ↥(squarefreeInterval N) → Fin r,
        ∀ i : Fin r, CubeSidon (colorFiber χ i)) :
    ∀ᶠ N : ℕ in Filter.atTop, ∃ S : Finset ℕ,
      S ⊆ (squarefreeInterval N).image (fun n => n ^ 3) ∧
      IsSidon (S : Set ℕ) ∧
      (1 / (4 * (r : ℝ))) * (N : ℝ) ≤ (S.card : ℝ) := by
  filter_upwards [hcolor] with N hN
  obtain ⟨χ, hχ⟩ := hN
  exact coloring_squarefree_witness hr χ hχ

/-- Conditional reduction: an eventually available `r`-coloring with
    cube-Sidon color fibers implies the exact cube-set density assertion. -/
theorem erdos1206_of_eventual_coloring {r : ℕ} (hr : 0 < r)
    (hcolor : ∀ᶠ N : ℕ in Filter.atTop,
      ∃ χ : ↥(squarefreeInterval N) → Fin r,
        ∀ i : Fin r, CubeSidon (colorFiber χ i)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N in Filter.atTop, ∃ S : Finset ℕ,
      S ⊆ (Finset.Icc 1 N).image (fun n => n ^ 3) ∧
      IsSidon (S : Set ℕ) ∧ c * (N : ℝ) ≤ (S.card : ℝ) := by
  have hrR : 0 < (r : ℝ) := by exact_mod_cast hr
  refine ⟨1 / (4 * (r : ℝ)), by positivity, ?_⟩
  filter_upwards [coloring_explicit_density hr hcolor] with N hN
  obtain ⟨S, hsub, hs, hcard⟩ := hN
  have hinterval : squarefreeInterval N ⊆ Icc 1 N := by
    classical
    exact Finset.filter_subset _ _
  exact ⟨S, hsub.trans (Finset.image_subset_image hinterval), hs, hcard⟩

/-- A global coloring has no nontrivial monochromatic cube-sum collisions
    among squarefree roots. No hypothesis on nonsquarefree inputs is imposed. -/
def GlobalNoMonoCubeCollisions {r : ℕ} (χ : ℕ → Fin r) : Prop :=
  ∀ a b c d : ℕ,
    Squarefree a → Squarefree b → Squarefree c → Squarefree d →
    χ a = χ b → χ a = χ c → χ a = χ d →
    a ^ 3 + b ^ 3 = c ^ 3 + d ^ 3 →
    (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- Restricting a global no-collision coloring to any squarefree interval
    gives cube-Sidon color fibers. -/
lemma global_colorFiber_sidon {r : ℕ} {χ : ℕ → Fin r}
    (hχ : GlobalNoMonoCubeCollisions χ) (N : ℕ) :
    ∀ i : Fin r, CubeSidon
      (colorFiber (fun n : ↥(squarefreeInterval N) => χ n.1) i) := by
  intro i a ha b hb c hc d hd heq
  let χN : ↥(squarefreeInterval N) → Fin r := fun n => χ n.1
  have hsf : ∀ n ∈ colorFiber χN i, Squarefree n :=
    (subset_squarefreeInterval_iff.mp (colorFiber_subset χN i)).2
  have hca : χ a = i := (mem_colorFiber.mp ha).choose_spec
  have hcb : χ b = i := (mem_colorFiber.mp hb).choose_spec
  have hcc : χ c = i := (mem_colorFiber.mp hc).choose_spec
  have hcd : χ d = i := (mem_colorFiber.mp hd).choose_spec
  exact hχ a b c d (hsf a ha) (hsf b hb) (hsf c hc) (hsf d hd)
    (hca.trans hcb.symm) (hca.trans hcc.symm) (hca.trans hcd.symm) heq

/-- A global coloring yields the explicit `1/(4r)` bound for every `N`,
    not merely for sufficiently large `N`. -/
theorem global_coloring_explicit_density {r : ℕ} (hr : 0 < r)
    (χ : ℕ → Fin r) (hχ : GlobalNoMonoCubeCollisions χ) :
    ∀ N : ℕ, ∃ S : Finset ℕ,
      S ⊆ (squarefreeInterval N).image (fun n => n ^ 3) ∧
      IsSidon (S : Set ℕ) ∧
      (1 / (4 * (r : ℝ))) * (N : ℝ) ≤ (S.card : ℝ) := by
  intro N
  exact coloring_squarefree_witness hr
    (fun n : ↥(squarefreeInterval N) => χ n.1) (global_colorFiber_sidon hχ N)

/-- A global finite coloring with no monochromatic cube-sum collisions among
    squarefree roots implies the exact cube-set density assertion. -/
theorem erdos1206_of_global_coloring {r : ℕ} (hr : 0 < r)
    (χ : ℕ → Fin r) (hχ : GlobalNoMonoCubeCollisions χ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N in Filter.atTop, ∃ S : Finset ℕ,
      S ⊆ (Finset.Icc 1 N).image (fun n => n ^ 3) ∧
      IsSidon (S : Set ℕ) ∧ c * (N : ℝ) ≤ (S.card : ℝ) := by
  apply erdos1206_of_eventual_coloring hr
  apply Filter.Eventually.of_forall
  intro N
  exact ⟨fun n => χ n.1, global_colorFiber_sidon hχ N⟩

#print axioms nonsquarefree_card_le
#print axioms squarefreeInterval_card_lower
#print axioms exists_large_colorFiber
#print axioms exists_dense_squarefree_fiber
#print axioms coloring_squarefree_witness
#print axioms coloring_explicit_density
#print axioms erdos1206_of_eventual_coloring
#print axioms global_colorFiber_sidon
#print axioms global_coloring_explicit_density
#print axioms erdos1206_of_global_coloring

end Erdos1206.Coloring
