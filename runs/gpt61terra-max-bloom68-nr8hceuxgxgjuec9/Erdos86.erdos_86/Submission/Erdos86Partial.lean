import FormalConjecturesUtil

/-!
# A classical finite bound for square-free subgraphs of the hypercube

Write `N = 2^n`, `E = H.edgeSet.ncard`, and let `d(u)` be the number of
selected cube edges incident with a vertex `u`.  If `H ≤ hypercube n` and
`H` contains no copy of `cycleGraph 4`, we prove

    8 * E^2 ≤ 4 * N * E + n * (n - 1) * N^2.

The proof double-counts ordered pairs of selected directions at their common
vertex.  For fixed distinct directions, the involution flipping both
coordinates pairs opposite vertices of each square; they cannot both support
a selected two-path.  This gives `2 * ∑ d(u)(d(u)-1) ≤ N*n*(n-1)`.
The handshaking lemma and Cauchy–Schwarz then imply the displayed bound.

We also prove that the fraction of the full cube's edges has square at most
`1/2 + 1/(2n)` when `n > 0`, and hence that any fixed density strictly above
`1/√2` eventually forces a 4-cycle.  This is a partial result, not the
conjectured `1/2` threshold.  The file does not import `Spec.lean` or use
its statements.
-/

open SimpleGraph Finset

namespace Erdos86Partial

/-- Toggle coordinate `i` of a cube vertex. -/
def flip {n : ℕ} (u : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  Function.update u i (!u i)

lemma flip_adj {n : ℕ} (u : Fin n → Bool) (i : Fin n) :
    (hypercube n).Adj u (flip u i) := by
  rw [hypercube_adj]
  have hfilter : ({j : Fin n | u j ≠ flip u i j} : Finset (Fin n)) = {i} := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    by_cases hji : j = i
    · subst j
      simp [flip]
    · simp [flip, hji]
  rw [hfilter]
  simp

lemma adj_exists_flip {n : ℕ} {u v : Fin n → Bool} (h : (hypercube n).Adj u v) :
    ∃ i, v = flip u i := by
  rw [hypercube_adj] at h
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h
  have hdiff (j : Fin n) : u j ≠ v j ↔ j = i := by
    have := Finset.ext_iff.mp hi j
    simpa using this
  refine ⟨i, ?_⟩
  funext j
  by_cases hji : j = i
  · subst j
    have hne := (hdiff i).mpr rfl
    cases hu : u i <;> cases hv : v i <;> simp_all [flip]
  · have heq : u j = v j := not_ne_iff.mp (fun hne => hji ((hdiff j).mp hne))
    simp [flip, Function.update_of_ne hji, heq]

lemma flip_injective {n : ℕ} (u : Fin n → Bool) : Function.Injective (flip u) := by
  intro i j h
  by_contra hij
  have hval := congrFun h i
  simp [flip, Function.update_of_ne hij] at hval

/-- Four distinct vertices joined cyclically give a copy of `C₄`. -/
lemma square_of_four {V : Type*} (G : SimpleGraph V) {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) : cycleGraph 4 ⊑ G := by
  classical
  let f : Fin 4 → V := ![a,b,c,d]
  have hinj : Function.Injective f := by
    have h1 := hab.ne
    have h2 := hbc.ne
    have h3 := hcd.ne
    have h4 := hda.ne
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f]
  refine ⟨{ toHom := { toFun := f, map_rel' := ?_ }, injective' := hinj }⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num [cycleGraph_adj] at hij
  all_goals first
    | (exfalso; revert hij; decide)
    | simpa [f] using hab
    | simpa [f] using hab.symm
    | simpa [f] using hbc
    | simpa [f] using hbc.symm
    | simpa [f] using hcd
    | simpa [f] using hcd.symm
    | simpa [f] using hda
    | simpa [f] using hda.symm

/-- Flips in two coordinates commute. -/
lemma flip_commute {n : ℕ} (u : Fin n → Bool) (i j : Fin n) :
    flip (flip u i) j = flip (flip u j) i := by
  funext k
  by_cases hki : k = i
  · subst k
    by_cases hij : i = j
    · subst j; rfl
    · simp [flip, hij, Ne.symm hij]
  · by_cases hkj : k = j
    · subst k
      simp [flip, hki, Ne.symm hki]
    · simp [flip, hki, hkj]

/-- Flipping one coordinate twice returns the original vertex. -/
lemma flip_same {n : ℕ} (u : Fin n → Bool) (i : Fin n) : flip (flip u i) i = u := by
  funext k
  by_cases hki : k = i
  · subst k
    simp [flip]
  · simp [flip, hki]


/-- The coordinate directions of the edges incident with a vertex. -/
noncomputable def directions {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (u : Fin n → Bool) : Finset (Fin n) := by
  classical
  exact univ.filter fun i => H.Adj u (flip u i)

@[simp] lemma mem_directions {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (u : Fin n → Bool) (i : Fin n) :
    i ∈ directions H u ↔ H.Adj u (flip u i) := by
  classical
  simp [directions]

/-- Directions count the ordinary graph degree for a subgraph of the cube. -/
lemma card_directions_eq_degree {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    [DecidableRel H.Adj] (hle : H ≤ hypercube n) (u : Fin n → Bool) :
    (directions H u).card = H.degree u := by
  classical
  have heq : H.neighborFinset u = (directions H u).image (flip u) := by
    ext v
    simp only [mem_neighborFinset, mem_image, mem_directions]
    constructor
    · intro huv
      obtain ⟨i, hi⟩ := adj_exists_flip (hle huv)
      exact ⟨i, by simpa [← hi] using huv, hi.symm⟩
    · rintro ⟨i, hi, rfl⟩
      exact hi
  rw [← card_neighborFinset_eq_degree, heq, card_image_of_injective _ (flip_injective u)]

/-- Flipping both coordinates is an involution, for all coordinates. -/
lemma flip_two_involutive {n : ℕ} (i j : Fin n) :
    Function.Involutive (fun u : Fin n → Bool => flip (flip u i) j) := by
  intro u
  simp only [flip_commute (flip u i) j i, flip_same]

/-- Two occupied paths through opposite vertices would complete a 4-cycle. -/
lemma opposite_paths_form_square {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (u : Fin n → Bool) (i j : Fin n) (hij : i ≠ j)
    (hi : H.Adj u (flip u i)) (hj : H.Adj u (flip u j))
    (hoi : H.Adj (flip (flip u i) j) (flip (flip (flip u i) j) i))
    (hoj : H.Adj (flip (flip u i) j) (flip (flip (flip u i) j) j)) :
    cycleGraph 4 ⊑ H := by
  have hoi' : H.Adj (flip (flip u i) j) (flip u j) := by
    simpa only [flip_commute (flip u i) j i, flip_same] using hoi
  have hoj' : H.Adj (flip (flip u i) j) (flip u i) := by
    simpa only [flip_same] using hoj
  have hac : u ≠ flip (flip u i) j := by
    intro heq
    have hv := congrFun heq i
    simp [flip, hij] at hv
  have hbd : flip u i ≠ flip u j := (flip_injective u).ne hij
  exact square_of_four H hi hoj'.symm hoi' hj.symm hac hbd

/-- For fixed distinct directions, at most half the vertices carry both edges. -/
lemma opposite_path_bound {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hfree : ¬ cycleGraph 4 ⊑ H) (i j : Fin n) (hij : i ≠ j) :
    2 * (univ.filter (fun u : Fin n → Bool =>
      i ∈ directions H u ∧ j ∈ directions H u)).card ≤ 2 ^ n := by
  classical
  let t : Finset (Fin n → Bool) := univ.filter (fun u =>
    i ∈ directions H u ∧ j ∈ directions H u)
  let opp : (Fin n → Bool) → (Fin n → Bool) := fun u => flip (flip u i) j
  have hinv : Function.Involutive opp := flip_two_involutive i j
  have hdisj : Disjoint t (t.image opp) := by
    apply Finset.disjoint_left.mpr
    intro u hu huopp
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp huopp
    have hv' : i ∈ directions H v ∧ j ∈ directions H v := (Finset.mem_filter.mp hv).2
    have hu' : i ∈ directions H (opp v) ∧ j ∈ directions H (opp v) :=
      (Finset.mem_filter.mp hu).2
    apply hfree
    exact opposite_paths_form_square H v i j hij
      ((mem_directions H v i).mp hv'.1) ((mem_directions H v j).mp hv'.2)
      ((mem_directions H (opp v) i).mp hu'.1) ((mem_directions H (opp v) j).mp hu'.2)
  have himage : (t.image opp).card = t.card := card_image_of_injective t hinv.injective
  have hcard := Finset.card_le_univ (t ∪ t.image opp)
  rw [Finset.card_union_of_disjoint hdisj, himage] at hcard
  simpa [t, ← two_mul] using hcard


/-- The total number of ordered selected two-paths, counted at their centres.
    For each ordered pair of coordinates, opposite centres cannot both be selected. -/
theorem ordered_paths_bound {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hfree : ¬ cycleGraph 4 ⊑ H) :
    2 * (∑ u : Fin n → Bool, (directions H u).offDiag.card) ≤
      2 ^ n * (n * (n - 1)) := by
  classical
  let D : Finset (Fin n × Fin n) := (univ : Finset (Fin n)).offDiag
  have hDcard : D.card = n * (n - 1) := by
    simp only [D, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, Nat.mul_sub_one]
  have hcount (u : Fin n → Bool) : (directions H u).offDiag.card =
      ∑ p ∈ D, if p.1 ∈ directions H u ∧ p.2 ∈ directions H u then 1 else 0 := by
    rw [← Finset.card_filter]
    congr 1
    ext p
    simp [D, Finset.mem_offDiag, and_left_comm, and_comm]
  have hswap : (∑ u : Fin n → Bool, (directions H u).offDiag.card) =
      ∑ p ∈ D, (univ.filter (fun u : Fin n → Bool =>
        p.1 ∈ directions H u ∧ p.2 ∈ directions H u)).card := by
    simp_rw [hcount, Finset.card_filter]
    exact Finset.sum_comm
  have hsum : (∑ p ∈ D, 2 * (univ.filter (fun u : Fin n → Bool =>
      p.1 ∈ directions H u ∧ p.2 ∈ directions H u)).card) ≤
      ∑ _p ∈ D, 2 ^ n := by
    apply Finset.sum_le_sum
    intro p hp
    have hp' : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    exact opposite_path_bound H hfree p.1 p.2 hp'
  rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hDcard, ← hswap] at hsum
  simpa [mul_comm] using hsum

/-- The off-diagonal ordered pairs plus the diagonal have cardinality `|s|²`. -/
lemma offDiag_card_add_card {α : Type*} (s : Finset α) :
    s.offDiag.card + s.card = s.card ^ 2 := by
  rw [Finset.offDiag_card, Nat.sub_add_cancel (Nat.le_mul_self s.card), pow_two]

/-- Handshaking, stated in terms of the selected coordinate directions. -/
lemma sum_card_directions {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hle : H ≤ hypercube n) :
    (∑ u : Fin n → Bool, (directions H u).card) = 2 * H.edgeSet.ncard := by
  classical
  simp_rw [card_directions_eq_degree H hle]
  have hh := H.sum_degrees_eq_twice_card_edges
  have hncard : H.edgeSet.ncard = H.edgeFinset.card := Set.ncard_eq_toFinset_card' _
  rw [← hncard] at hh
  exact hh


/-- Every coordinate direction is present in the full cube. -/
lemma directions_cube (n : ℕ) (u : Fin n → Bool) :
    directions (hypercube n) u = univ := by
  classical
  ext i
  simp only [mem_directions, mem_univ, iff_true]
  exact flip_adj u i

/-- The hypercube has `n * 2^n` directed edges. -/
theorem cube_edges_twice (n : ℕ) :
    2 * (hypercube n).edgeSet.ncard = n * 2 ^ n := by
  classical
  have h := sum_card_directions (hypercube n) le_rfl
  simp only [directions_cube, card_univ, Fintype.card_fin, sum_const, nsmul_eq_mul] at h
  have hc : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
  rw [hc] at h
  simpa [mul_comm] using h.symm

/-- The denominator used below is exactly the number of edges of the cube. -/
theorem cube_edges (n : ℕ) :
    (hypercube n).edgeSet.ncard = n * 2 ^ (n - 1) := by
  have hd := cube_edges_twice n
  by_cases hn : 0 < n
  · have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn]
      simp [pow_succ, mul_comm]
    rw [hpow] at hd
    nlinarith
  · have : n = 0 := by omega
    subst n
    simp_all

/-- The two-path count bounds the sum of the squares of the vertex degrees. -/
theorem degree_square_bound {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hle : H ≤ hypercube n) (hfree : ¬ cycleGraph 4 ⊑ H) :
    2 * (∑ u : Fin n → Bool, (directions H u).card ^ 2) ≤
      4 * H.edgeSet.ncard + 2 ^ n * (n * (n - 1)) := by
  classical
  have hsum : (∑ u : Fin n → Bool, (directions H u).offDiag.card) +
      (∑ u : Fin n → Bool, (directions H u).card) =
      ∑ u : Fin n → Bool, (directions H u).card ^ 2 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u _
    exact offDiag_card_add_card (directions H u)
  have ht := ordered_paths_bound H hfree
  have hd := sum_card_directions H hle
  nlinarith

/-- Classical finite C₄-free bound.  The right-hand term uses natural subtraction,
so this includes dimensions zero and one without side conditions. -/
theorem square_free_edge_bound {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hle : H ≤ hypercube n) (hfree : ¬ cycleGraph 4 ⊑ H) :
    8 * H.edgeSet.ncard ^ 2 ≤
      4 * 2 ^ n * H.edgeSet.ncard + n * (n - 1) * (2 ^ n) ^ 2 := by
  classical
  have hcs : (∑ u : Fin n → Bool, (directions H u).card) ^ 2 ≤
      2 ^ n * ∑ u : Fin n → Bool, (directions H u).card ^ 2 := by
    simpa using (sq_sum_le_card_mul_sum_sq (s := univ)
      (f := fun u : Fin n → Bool => (directions H u).card))
  rw [sum_card_directions H hle] at hcs
  have hdeg := degree_square_bound H hle hfree
  calc
    8 * H.edgeSet.ncard ^ 2 = 2 * (2 * H.edgeSet.ncard) ^ 2 := by ring
    _ ≤ 2 * (2 ^ n * ∑ u : Fin n → Bool, (directions H u).card ^ 2) :=
      Nat.mul_le_mul_left 2 hcs
    _ = 2 ^ n * (2 * ∑ u : Fin n → Bool, (directions H u).card ^ 2) := by ring
    _ ≤ 2 ^ n * (4 * H.edgeSet.ncard + 2 ^ n * (n * (n - 1))) :=
      Nat.mul_le_mul_left (2 ^ n) hdeg
    _ = 4 * 2 ^ n * H.edgeSet.ncard + n * (n - 1) * (2 ^ n) ^ 2 := by ring


/-- Every subgraph has at most all the edges of the cube, in doubled form. -/
lemma subgraph_edges_twice_bound {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hle : H ≤ hypercube n) : 2 * H.edgeSet.ncard ≤ n * 2 ^ n := by
  classical
  rw [← sum_card_directions H hle]
  calc
    ∑ u : Fin n → Bool, (directions H u).card ≤ ∑ _u : Fin n → Bool, n := by
      apply Finset.sum_le_sum
      intro u _
      simpa using Finset.card_le_univ (directions H u)
    _ = n * 2 ^ n := by simp [mul_comm]

/-- A convenient consequence of the sharper quadratic bound. -/
theorem square_free_simplified_bound {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hle : H ≤ hypercube n) (hfree : ¬ cycleGraph 4 ⊑ H) :
    8 * H.edgeSet.ncard ^ 2 ≤ n * (n + 1) * (2 ^ n) ^ 2 := by
  have hbound := square_free_edge_bound H hle hfree
  have hupper := subgraph_edges_twice_bound H hle
  have hsub : n * (n - 1) + n = n ^ 2 := by
    rw [Nat.mul_sub_one, Nat.sub_add_cancel (Nat.le_mul_self n), pow_two]
  calc
    8 * H.edgeSet.ncard ^ 2 ≤
        4 * 2 ^ n * H.edgeSet.ncard + n * (n - 1) * (2 ^ n) ^ 2 := hbound
    _ = (2 * 2 ^ n) * (2 * H.edgeSet.ncard) + n * (n - 1) * (2 ^ n) ^ 2 := by ring
    _ ≤ (2 * 2 ^ n) * (n * 2 ^ n) + n * (n - 1) * (2 ^ n) ^ 2 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left (2 * 2 ^ n) hupper) _
    _ = (n * (n - 1) + n + n) * (2 ^ n) ^ 2 := by ring
    _ = (n ^ 2 + n) * (2 ^ n) ^ 2 := by rw [hsub]
    _ = n * (n + 1) * (2 ^ n) ^ 2 := by ring

/-- Quantitative density form: for positive `n`, the square of the fraction of
cube edges retained is at most `1/2 + 1/(2n)`. -/
theorem square_free_density_square_bound {n : ℕ} (hn : 0 < n)
    (H : SimpleGraph (Fin n → Bool)) (hle : H ≤ hypercube n)
    (hfree : ¬ cycleGraph 4 ⊑ H) :
    ((H.edgeSet.ncard : ℝ) / ((n : ℝ) * 2 ^ (n - 1))) ^ 2 ≤
      1 / 2 + 1 / (2 * (n : ℝ)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : (0 : ℝ) < 2 ^ (n - 1 : ℕ) := by positivity
  have hpow : (2 : ℝ) ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn]
    simp [pow_succ, mul_comm]
  have hsN := square_free_simplified_bound H hle hfree
  have hs : 8 * (H.edgeSet.ncard : ℝ) ^ 2 ≤
      (n : ℝ) * ((n : ℝ) + 1) * (2 * 2 ^ (n - 1 : ℕ)) ^ 2 := by
    rw [← hpow]
    exact_mod_cast hsN
  rw [div_pow]
  apply (div_le_iff₀ (sq_pos_of_pos (mul_pos hnR hp))).2
  have hrhs : (1 / 2 + 1 / (2 * (n : ℝ))) * (((n : ℝ) * 2 ^ (n - 1)) ^ 2) =
      ((n : ℝ) * ((n : ℝ) + 1) * (2 ^ (n - 1 : ℕ)) ^ 2) / 2 := by
    field_simp [ne_of_gt hnR]
  rw [hrhs]
  nlinarith [hs]



/-- The density bound with the number of edges of the full cube as denominator. -/
theorem square_free_density_ratio_bound {n : ℕ} (hn : 0 < n)
    (H : SimpleGraph (Fin n → Bool)) (hle : H ≤ hypercube n)
    (hfree : ¬ cycleGraph 4 ⊑ H) :
    ((H.edgeSet.ncard : ℝ) / ((hypercube n).edgeSet.ncard : ℝ)) ^ 2 ≤
      1 / 2 + 1 / (2 * (n : ℝ)) := by
  simpa only [cube_edges, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
    square_free_density_square_bound hn H hle hfree

/-- Any fixed density strictly above `1 / √2` forces a square in all sufficiently
large dimensions.  This is weaker than the Erdős 86 conjectured threshold `1/2`. -/
theorem square_in_dense_subgraph_eventually (δ : ℝ) (hδ : 1 / Real.sqrt 2 < δ) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ H : SimpleGraph (Fin n → Bool),
      H ≤ hypercube n →
      δ * n * 2 ^ (n - 1 : ℕ) ≤ (H.edgeSet.ncard : ℝ) →
      cycleGraph 4 ⊑ H := by
  have hrootpos : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
  have hroot : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hδpos : 0 < δ := lt_trans hrootpos hδ
  have hδsq : (1 / Real.sqrt 2 : ℝ) ^ 2 < δ ^ 2 :=
    (sq_lt_sq₀ hrootpos.le hδpos.le).2 hδ
  have hgap : 0 < δ ^ 2 - 1 / 2 := by linarith
  obtain ⟨m, hm⟩ := exists_nat_gt ((1 : ℝ) / (2 * (δ ^ 2 - 1 / 2)))
  filter_upwards [Filter.eventually_ge_atTop (max m 1)] with n hn H hle hsize
  by_contra hfree
  have hnpos : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hnm : m ≤ n := le_trans (le_max_left m 1) hn
  have hnmR : (m : ℝ) ≤ n := by exact_mod_cast hnm
  have hnlarge : (1 : ℝ) / (2 * (δ ^ 2 - 1 / 2)) < n := lt_of_lt_of_le hm hnmR
  have hsmall : (1 : ℝ) / (2 * (n : ℝ)) < δ ^ 2 - 1 / 2 := by
    apply (div_lt_iff₀ (by positivity)).2
    have ht := (div_lt_iff₀ (show (0 : ℝ) < 2 * (δ ^ 2 - 1 / 2) by positivity)).1 hnlarge
    nlinarith [ht]
  have hdenpos : (0 : ℝ) < (n : ℝ) * 2 ^ (n - 1 : ℕ) := by positivity
  have hdensity : δ ≤ (H.edgeSet.ncard : ℝ) / ((n : ℝ) * 2 ^ (n - 1 : ℕ)) := by
    apply (le_div_iff₀ hdenpos).2
    simpa only [mul_assoc] using hsize
  have hdensity_nonneg : 0 ≤ (H.edgeSet.ncard : ℝ) / ((n : ℝ) * 2 ^ (n - 1 : ℕ)) :=
    div_nonneg (Nat.cast_nonneg _) hdenpos.le
  have hsq := (sq_le_sq₀ hδpos.le hdensity_nonneg).2 hdensity
  have hupper := square_free_density_square_bound hnpos H hle hfree
  linarith

/-- The form above translated to the epsilon notation used in the specification. -/
theorem erdos86_above_classical_threshold (ε : ℝ)
    (hε : 1 / Real.sqrt 2 - 1 / 2 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ H : SimpleGraph (Fin n → Bool),
      H ≤ hypercube n →
      (1 / 2 + ε) * n * 2 ^ (n - 1 : ℕ) ≤ (H.edgeSet.ncard : ℝ) →
      cycleGraph 4 ⊑ H := by
  apply square_in_dense_subgraph_eventually (1 / 2 + ε)
  linarith

#print axioms opposite_paths_form_square
#print axioms opposite_path_bound
#print axioms ordered_paths_bound
#print axioms sum_card_directions
#print axioms cube_edges_twice
#print axioms cube_edges
#print axioms degree_square_bound
#print axioms square_free_edge_bound
#print axioms subgraph_edges_twice_bound
#print axioms square_free_simplified_bound
#print axioms square_free_density_square_bound
#print axioms square_free_density_ratio_bound
#print axioms square_in_dense_subgraph_eventually
#print axioms erdos86_above_classical_threshold

end Erdos86Partial
