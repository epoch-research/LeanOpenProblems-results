import FormalConjecturesUtil

/-! # Pruning and near-totality of the quotient used in a characteristic-sensitive construction

All counts below are on an ordinary finite simple graph. Pruning is done without
losing a factor of two on its edge density. The complementary counting loss in a
partial-linear incidence graph is the number of ordered pairs with no witness. -/

open Finset Fintype SimpleGraph
open scoped Classical

namespace Erdos713.QuotientPrep

variable {V : Type*} (G : SimpleGraph V)

/-- Number of directed incidences restricted to a finite vertex subset. -/
noncomputable def arcs (s : Finset V) : ℕ :=
  ∑ x ∈ s, (s.filter (G.Adj x)).card

theorem arcs_erase [DecidableEq V] (s : Finset V) (x : V) (hx : x ∈ s) :
    arcs G (s.erase x) + 2 * (s.filter (G.Adj x)).card = arcs G s := by
  classical
  have h (y : V) : (s.filter (G.Adj y)).card = ((s.erase x).filter (G.Adj y)).card +
      (if G.Adj x y then 1 else 0) := by
    rw [Finset.filter_erase]
    by_cases hxy : G.Adj x y
    · simpa [hxy] using (Finset.card_erase_add_one (s := s.filter (G.Adj y))
          (Finset.mem_filter.mpr ⟨hx, hxy.symm⟩)).symm
    · have h' : x ∉ s.filter (G.Adj y) := by simpa [hx, G.adj_comm y x] using hxy
      simp [hxy, h']
  have h' : ∑ y ∈ s.erase x, (if G.Adj x y then 1 else 0 : ℕ) = (s.filter (G.Adj x)).card := by
    rw [← Finset.card_filter, Finset.filter_erase]
    simp
  unfold arcs
  rw [← s.sum_erase_add (fun y => (s.filter (G.Adj y)).card) hx]
  conv_rhs => lhs; arg 2; intro y; rw [h y]
  rw [Finset.sum_add_distrib, h']
  omega

/-- A finite `k`-core pays at most `k` edges per vertex it discards, including
when the core is empty. No global minimum degree on the input is assumed. -/
theorem exists_core (s : Finset V) (k : ℕ) :
    ∃ t ⊆ s, (∀ x ∈ t, k ≤ (t.filter (G.Adj x)).card) ∧
      arcs G s ≤ arcs G t + 2 * k * (s.card - t.card) := by
  classical
  let score (t : Finset V) := arcs G t + 2*k*(s.card - t.card)
  obtain ⟨t, htmem, ht⟩ := Finset.exists_max_image s.powerset score ⟨s, Finset.mem_powerset.mpr Subset.rfl⟩
  have htS := Finset.mem_powerset.mp htmem
  refine ⟨t, htS, ?_, ?_⟩
  · intro x hx
    have hte := ht (t.erase x) (Finset.mem_powerset.mpr <| (Finset.erase_subset x t).trans htS)
    have hcard := Finset.card_erase_add_one hx
    have hle := Finset.card_le_card htS
    have hsub : s.card - (t.erase x).card = s.card - t.card + 1 := by omega
    dsimp [score] at hte
    rw [hsub, Nat.mul_add, Nat.mul_one] at hte
    have he := arcs_erase G t x hx
    omega
  · simpa [score] using ht s (Finset.mem_powerset.mpr Subset.rfl)

section Induce

variable [Fintype V]

/-- Keeping a finset of vertices amounts to restricting each old neighborhood
to the finset. The fingerprint here is independent of induced-graph typecasts. -/
theorem degree_induce_eq (s : Finset V) (x : (s : Set V)) :
    (G.induce (s : Set V)).degree x = (s.filter (G.Adj x.1)).card := by
  classical
  have he := congrArg Finset.card (SimpleGraph.map_neighborFinset_induce (s := (s : Set V))
    (G := G) x)
  rw [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree] at he
  rw [← SimpleGraph.card_neighborSet_eq_degree, Fintype.card_eq_nat_card] at he ⊢
  rw [he]
  congr 1
  ext y
  simp [and_comm]

theorem arcs_eq_twice_induce (s : Finset V) :
    arcs G s = 2 * (G.induce (s : Set V)).edgeFinset.card := by
  classical
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
  simp_rw [degree_induce_eq]
  have h : (univ : Finset (s : Set V)) = s.attach := by ext; simp
  rw [h]
  exact (Finset.sum_attach s (fun i : V => (s.filter (G.Adj i)).card)).symm

theorem exists_pruned (k : ℕ) :
    ∃ s : Finset V, (∀ x : (s : Set V), k ≤ (G.induce (s : Set V)).degree x) ∧
       G.edgeFinset.card ≤ (G.induce (s : Set V)).edgeFinset.card + k*(Fintype.card V-s.card) := by
  classical
  obtain ⟨s, -, hmind, harc⟩ := exists_core G Finset.univ k
  refine ⟨s, fun x => ?_, ?_⟩
  · rw [degree_induce_eq]
    exact hmind x.1 x.2
  · have heuniv : arcs G Finset.univ = 2*G.edgeFinset.card := by
      simpa [arcs, ← G.neighborFinset_eq_filter, SimpleGraph.card_neighborFinset_eq_degree]
        using G.sum_degrees_eq_twice_card_edges
    rw [heuniv, arcs_eq_twice_induce, Finset.card_univ] at harc
    rw [Nat.mul_assoc] at harc
    omega


/-- Prepare a dense induced subgraph for finite incidence counting. The order
parameter `q` need not be integral. If `2*k ≤ ε*q`, removing vertices of degree
less than `k` changes the normalized order and directed edge count by at most
`3*ε` and `2*ε`, respectively. -/
theorem exists_pruned_dense (k : ℕ) {q ε : ℝ} (hq : 0 < q) (hε : 0 ≤ ε)
    (hlo : (1-ε)*(Fintype.card V : ℝ)*q ≤ (2:ℝ)*G.edgeFinset.card)
    (hhi : ∀ x, (G.degree x : ℝ) ≤ (1+ε)*q)
    (hk : 2*(k:ℝ) ≤ ε*q) :
    ∃ s : Finset V, (∀ x : (s : Set V), k ≤ (G.induce (s : Set V)).degree x) ∧
      (∀ x : (s : Set V), ((G.induce (s : Set V)).degree x : ℝ) ≤ (1+ε)*q) ∧
      (1-3*ε)*(Fintype.card V : ℝ) ≤ s.card ∧
      (1-2*ε)*(Fintype.card V : ℝ)*q ≤ (2:ℝ)*(G.induce (s : Set V)).edgeFinset.card := by
  classical
  obtain ⟨s, hmind, hcnt⟩ := exists_pruned G k
  let C := G.induce (s : Set V)
  change G.edgeFinset.card ≤ C.edgeFinset.card + k*(Fintype.card V-s.card) at hcnt
  have hs : (s.card : ℝ) ≤ Fintype.card V := by exact_mod_cast s.card_le_univ
  have hcnt' : (G.edgeFinset.card : ℝ) ≤ C.edgeFinset.card + (k:ℝ)*Fintype.card V := by
    exact_mod_cast hcnt.trans (by gcongr; apply Nat.sub_le)
  have hhi' (x : (s : Set V)) : (C.degree x : ℝ) ≤ (1+ε)*q := by
    apply le_trans _ (hhi x.1)
    exact_mod_cast (show C.degree x ≤ G.degree x.1 by
      rw [show C.degree x = (s.filter (G.Adj x.1)).card from degree_induce_eq G s x,
          ← G.card_neighborFinset_eq_degree]
      apply Finset.card_le_card; intro v hv; exact (G.mem_neighborFinset x.1 v).mpr (Finset.mem_filter.mp hv).2)
  have hkeep : (1-2*ε)*(Fintype.card V : ℝ)*q ≤ 2*C.edgeFinset.card := by
    nlinarith only [hlo,hcnt',mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (Fintype.card V) : 0 ≤ (Fintype.card V : ℝ))]
  have hsum : 2*(C.edgeFinset.card : ℝ) ≤ (s.card : ℝ)*((1+ε)*q) := by
    calc
      2*(C.edgeFinset.card : ℝ) = ∑ x, (C.degree x : ℝ) := by exact_mod_cast C.sum_degrees_eq_twice_card_edges.symm
      _ ≤ ∑ _x : (s : Set V), (1+ε)*q := Finset.sum_le_sum (fun x _ => hhi' x)
      _ = _ := by simp
  have hcard' : (1-2*ε)*(Fintype.card V : ℝ) ≤ (s.card : ℝ)*(1+ε) := by
    apply (mul_le_mul_iff_left₀ hq).mp
    simpa [mul_assoc] using hkeep.trans hsum
  exact ⟨s, hmind, hhi', by nlinarith only [hcard',mul_le_mul_of_nonneg_left hs hε], hkeep⟩

end Induce

section Codegree
variable [Fintype V]

/-- The number of joins of `x` and `y` in the incidence double cover of `G`. -/
noncomputable def codegree (x y : V) : ℕ :=
  (G.neighborFinset x ∩ G.neighborFinset y).card

/-- The ordered pairs of distinct labels for which the join is not defined. -/
noncomputable def missing : Finset (V×V) :=
  univ.filter (fun p => p.1 ≠ p.2 ∧ codegree G p.1 p.2 = 0)

@[simp] theorem codegree_self (x : V) : codegree G x x = G.degree x := by
  simp [codegree]

theorem codegree_eq_sum (x y : V) :
    codegree G x y = ∑ z, (if G.Adj z x then 1 else 0 : ℕ)*(if G.Adj z y then 1 else 0) := by
  classical
  calc
    _ = (univ.filter (fun z => G.Adj z x ∧ G.Adj z y)).card := by
      unfold codegree; congr 1; ext z; simp [G.adj_comm x z, G.adj_comm y z]
    _ = _ := by
      rw [Finset.card_filter]
      apply Finset.sum_congr rfl
      intro z hz
      by_cases hx : G.Adj z x <;> by_cases hy : G.Adj z y <;> simp [hx, hy]

/-- Double count all walks of length two, including the diagonal. -/
theorem sum_codegree_eq_sum_degree_sq : ∑ x, ∑ y, codegree G x y = ∑ z, G.degree z ^ 2 := by
  classical
  rw [show (fun z : V => G.degree z ^ 2) = (fun z => (∑ x, (if G.Adj z x then 1 else 0 : ℕ)) ^ 2)
      from by funext z; congr 1; rw [← Finset.card_filter, ← G.neighborFinset_eq_filter, SimpleGraph.card_neighborFinset_eq_degree]]
  simp_rw [codegree_eq_sum]
  conv_lhs => arg 2; intro x; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z hz
  rw [sq, Finset.sum_mul]
  simp_rw [Finset.mul_sum]

theorem missing_card_eq_sum : (missing G).card =
    ∑ x, ∑ y, (if x ≠ y ∧ codegree G x y = 0 then 1 else 0 : ℕ) := by
  classical
  rw [missing, Finset.card_filter, Fintype.sum_prod_type]

/-- In a partial-linear graph each off-diagonal pair is either missing or joined once.
This is an exact identity with the usual diagonal convention, even for empty `V`. -/
theorem missing_add_sum_degree_sq (hlin : ∀ x y : V, x ≠ y → codegree G x y ≤ 1) :
    (missing G).card + ∑ x, G.degree x ^ 2 =
       Fintype.card V*(Fintype.card V-1) + 2*G.edgeFinset.card := by
  classical
  have hxy (x y : V) : (if x ≠ y ∧ codegree G x y = 0 then 1 else 0 : ℕ) + codegree G x y
      = (if y = x then G.degree x else 1) := by
    by_cases h : x = y
    · subst y; simp
    · have hw := hlin x y h
      by_cases h' : codegree G x y = 0
      · simp [h, Ne.symm h, h']
      · simp [h, Ne.symm h, h']; omega
  have hfix (x : V) : (∑ y : V, (if y=x then G.degree x else 1)) =
        Fintype.card V-1 + G.degree x := by
    have hex : (univ.filter (fun y : V => y=x)) = {x} := by ext y; simp
    rw [Finset.sum_ite, hex]
    simp [Finset.filter_ne', Nat.add_comm]
  rw [missing_card_eq_sum, ← sum_codegree_eq_sum_degree_sq, ← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_add_distrib, hxy, hfix]
  simp [Finset.sum_add_distrib, SimpleGraph.sum_degrees_eq_twice_card_edges]

/-- The exact (integer) quantitative near-totality consequence of Cauchy--Schwarz. -/
theorem missing_bound (hlin : ∀ x y : V, x ≠ y → codegree G x y ≤ 1) :
    Fintype.card V*(missing G).card + (2*G.edgeFinset.card)^2 ≤
      Fintype.card V^3 + Fintype.card V*(2*G.edgeFinset.card) := by
  classical
  have h := missing_add_sum_degree_sq G hlin
  have cs : (2*G.edgeFinset.card)^2 ≤ Fintype.card V * ∑ v, G.degree v ^ 2 := by
    have hh := Finset.sum_mul_sq_le_sq_mul_sq (R := ℕ) Finset.univ (fun _ : V => 1) (G.degree ·)
    simpa [SimpleGraph.sum_degrees_eq_twice_card_edges] using hh
  calc
    _ ≤ Fintype.card V * ((missing G).card + ∑ v, G.degree v ^ 2) :=
      by rw [Nat.mul_add]; omega
    _ ≤ _ := by
      rw [h, Nat.mul_add]
      gcongr
      calc
        _ ≤ Fintype.card V * (Fintype.card V * Fintype.card V) := by gcongr; omega
        _ = _ := by ring


/-- Convert the four-neighbor (no square) property into the finset API. -/
theorem codegree_le_one_of_linear
    (hlin : ∀ ⦃x y z w : V⦄, x ≠ y → G.Adj x z → G.Adj y z → G.Adj x w → G.Adj y w → z = w)
    (x y : V) (hne : x ≠ y) : codegree G x y ≤ 1 := by
  classical
  rw [codegree, Finset.card_le_one]
  intro a ha b hb
  rcases Finset.mem_inter.mp ha with ⟨ha1, ha2⟩
  rcases Finset.mem_inter.mp hb with ⟨hb1, hb2⟩
  exact hlin hne ((G.mem_neighborFinset x a).mp ha1) ((G.mem_neighborFinset y a).mp ha2)
      ((G.mem_neighborFinset x b).mp hb1) ((G.mem_neighborFinset y b).mp hb2)

@[simp] theorem mem_missing_iff (x y : V) : (x,y) ∈ missing G ↔
    x ≠ y ∧ ¬ ∃ z : V, G.Adj x z ∧ G.Adj y z := by
  classical
  have h : codegree G x y = 0 ↔ ¬ ∃ z : V, G.Adj x z ∧ G.Adj y z := by
    rw [codegree, Finset.card_eq_zero, ← Finset.not_nonempty_iff_eq_empty]
    simp [Finset.Nonempty]
  simp [missing,h]

/-- Near the sharp coefficient at `q = √|V|`, few pairs of distinct vertices
can be missing a common neighbor. There is no hypothesis on the minimum degree. -/
theorem missing_relative {q ε : ℝ} (hq : 0 < q) (hq' : q^2 = Fintype.card V)
    (hε : ε ≤ 1)
    (hlo : (1-ε)*(Fintype.card V : ℝ)*q ≤ (2:ℝ)*G.edgeFinset.card)
    (hhi : (2:ℝ)*G.edgeFinset.card ≤ (1+ε)*(Fintype.card V : ℝ)*q)
    (hlin : ∀ x y : V, x ≠ y → codegree G x y ≤ 1) :
    ((missing G).card : ℝ) ≤ (2*ε+(1+ε)/q)*(Fintype.card V : ℝ)^2 := by
  classical
  let N : ℝ := Fintype.card V
  let B : ℝ := 2*G.edgeFinset.card
  let A : ℝ := (missing G).card
  change q ^ 2 = N at hq'
  change (1-ε)*N*q ≤ B at hlo
  change B ≤ (1+ε)*N*q at hhi
  change A ≤ (2*ε+(1+ε)/q)*N^2
  have hN : 0 < N := hq' ▸ sq_pos_of_pos hq
  have hc : N*A + B^2 ≤ N^3 + N*B := by
    dsimp [N,A,B]; exact_mod_cast missing_bound G hlin
  have hsq : ((1-ε)*N*q)^2 ≤ B^2 := pow_le_pow_left₀ (mul_nonneg (mul_nonneg (sub_nonneg.mpr hε) hN.le) hq.le) hlo 2
  have heq : ((1-ε)*N*q)^2 = (1-ε)^2*N^3 := by rw [mul_pow, hq']; ring
  rw [heq] at hsq
  have h : N*A ≤ N*(B+(2*ε-ε^2)*N^2) := by nlinarith only [hc,hsq]
  have h' : A ≤ B+(2*ε-ε^2)*N^2 := le_of_mul_le_mul_left h hN
  calc
    A ≤ (1+ε)*N*q + (2*ε)*N^2 := by
      apply h'.trans
      gcongr
      linarith only [sq_nonneg ε]
    _ = _ := by field_simp; rw [← hq']; ring


/-- The same bound using the order of a graph *before* isolated-vertex trimming.
Here `q^2` is merely an upper bound on the present order. -/
theorem missing_ambient {q ε : ℝ} (hq : 0 < q) (hV : (Fintype.card V : ℝ) ≤ q^2)
    (hε : ε ≤ 1)
    (hlo : (1-ε)*q^3 ≤ (2:ℝ)*G.edgeFinset.card)
    (hhi : (2:ℝ)*G.edgeFinset.card ≤ (1+ε)*q^3)
    (hlin : ∀ x y : V, x ≠ y → codegree G x y ≤ 1) :
    ((missing G).card : ℝ) ≤ (2*ε+(1+ε)/q)*q^4 := by
  classical
  let N : ℝ := Fintype.card V
  let B : ℝ := 2*G.edgeFinset.card
  let A : ℝ := (missing G).card
  change N ≤ q^2 at hV
  change (1-ε)*q^3 ≤ B at hlo
  change B ≤ (1+ε)*q^3 at hhi
  change A ≤ (2*ε+(1+ε)/q)*q^4
  have hc : N*A+B^2 ≤ N^3+N*B := by
    dsimp [N,A,B]; exact_mod_cast missing_bound G hlin
  have hsq := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hε) (pow_nonneg hq.le 3)) hlo 2
  have hN : 0 < N ∨ N = 0 := by have : 0 ≤ N := Nat.cast_nonneg _; rcases eq_or_lt_of_le this with h | h <;> grind
  have hm : N*((1-ε)^2*q^4) ≤ ((1-ε)*q^3)^2 := calc
    _ ≤ q^2*((1-ε)^2*q^4) := mul_le_mul_of_nonneg_right hV (by positivity)
    _ = _ := by ring
  have hn : N^3 ≤ N*q^4 := calc
    N^3 = N*(N*N) := by ring
    _ ≤ N*(q^2*q^2) := by have : 0 ≤ N := Nat.cast_nonneg _; gcongr
    _ = _ := by ring
  have hε0 : 0 ≤ ε := by nlinarith only [hlo,hhi,pow_pos hq 3]
  rcases hN with hN | hN
  · have ha : N*A ≤ N*(B+(2*ε-ε^2)*q^4) := by nlinarith only [hc,hsq,hm,hn]
    have ha' : A ≤ B+(2*ε-ε^2)*q^4 := le_of_mul_le_mul_left ha hN
    calc
      A ≤ (1+ε)*q^3 + (2*ε)*q^4 := by
        apply ha'.trans
        gcongr
        linarith only [sq_nonneg ε]
      _ = _ := by field_simp; ring
  · have hZ : Fintype.card V = 0 := by simpa only [N,Nat.cast_eq_zero] using hN
    have : IsEmpty V := Fintype.card_eq_zero_iff.mp hZ
    have hA : A=0 := by simp [A,missing]
    rw [hA]; positivity

end Codegree

open Filter Topology in
/-- As the ambient order tends to infinity, asymptotic saturation at coefficient
one for *directed* edges forces the missing-pair density to go to zero. The
abstract vertex types may vary with the index. -/
theorem missing_density_tendsto_zero {ι : Type*} {l : Filter ι} {W : ι → Type*}
    [∀ i, Fintype (W i)] (Q : ∀ i, SimpleGraph (W i)) {q : ι → ℝ}
    (hq : Tendsto q l atTop) (hqV : ∀ᶠ i in l, (Fintype.card (W i) : ℝ) ≤ q i ^ 2)
    (hsat : Tendsto (fun i => (2:ℝ)*(Q i).edgeFinset.card / (q i ^ 3)) l (𝓝 1))
    (hlin : ∀ᶠ i in l, ∀ x y : W i, x ≠ y → codegree (Q i) x y ≤ 1) :
    Tendsto (fun i => ((missing (Q i)).card : ℝ) / q i ^ 4) l (𝓝 0) := by
  classical
  let ρ (i : ι) : ℝ := (2:ℝ)*(Q i).edgeFinset.card / (q i ^ 3)
  let ε (i : ι) : ℝ := |ρ i-1|
  have he : Tendsto ε l (𝓝 0) := by
    simpa only [ε,ρ,Real.norm_eq_abs] using (tendsto_iff_norm_sub_tendsto_zero.mp hsat)
  have hinv : Tendsto (fun i => (q i)⁻¹) l (𝓝 0) := hq.inv_tendsto_atTop
  have hu : Tendsto (fun i => 2*ε i + (1+ε i)/q i) l (𝓝 0) := by
    have h1 : Tendsto (fun i => (2:ℝ)*ε i) l (𝓝 (2*0)) := tendsto_const_nhds.mul he
    have h2 : Tendsto (fun i => (1:ℝ)+ε i) l (𝓝 (1+0)) := tendsto_const_nhds.add he
    simpa only [mul_zero, add_zero, div_eq_mul_inv] using h1.add (h2.mul hinv)
  have hpos : ∀ᶠ i in l, 0 < q i := hq.eventually_gt_atTop 0
  apply squeeze_zero' _ _ hu
  · filter_upwards with i; positivity
  · filter_upwards [hpos,hqV,hlin,he.eventually_le_const (by norm_num : (0:ℝ)<1)] with i hqi hi hl heps
    rw [div_le_iff₀ (pow_pos hqi 4)]
    apply missing_ambient _ hqi hi heps _ _ hl
    · apply (le_div_iff₀ (pow_pos hqi 3)).mp
      change 1-ε i ≤ ρ i
      dsimp [ε]; linarith only [neg_abs_le (ρ i-1)]
    · apply (div_le_iff₀ (pow_pos hqi 3)).mp
      change ρ i ≤ 1+ε i
      dsimp [ε]; linarith only [le_abs_self (ρ i-1)]

end Erdos713.QuotientPrep
