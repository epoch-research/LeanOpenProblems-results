import FormalConjecturesUtil

/-! A sorry-free check using standard classical axioms of the alpha=1 boundary of Erdős 571. -/

open Filter Finset SimpleGraph

namespace LinearWitness

/-- The forbidden graph is the path on three vertices, with the middle vertex labelled 0. -/
def H : SimpleGraph (Fin 3) := starGraph 0

instance : DecidableRel H.Adj := inferInstanceAs (DecidableRel (starGraph (0 : Fin 3)).Adj)

lemma H_bipartite : H.IsBipartite := (isTree_starGraph (0 : Fin 3)).isBipartite

/-- Any pair of distinct neighbours of a vertex gives a (non-induced) copy of H. -/
lemma H_contained_of_two_neighbors {V : Type*} (G : SimpleGraph V)
    {u v w : V} (huv : G.Adj u v) (huw : G.Adj u w) (hvw : v ≠ w) : H ⊑ G := by
  let f : Fin 3 → V := ![u, v, w]
  have hfu : u ≠ v := huv.ne
  have hfw : u ≠ w := huw.ne
  have hfinj : Function.Injective f := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all [f]
  refine ⟨⟨⟨f, ?_⟩, hfinj⟩⟩
  intro x y hxy
  fin_cases x <;> fin_cases y <;>
    simp_all [H, starGraph_adj, f, SimpleGraph.Adj.symm]

/-- A graph is H-free if and only if every vertex has degree at most one. -/
lemma H_free_iff_degree_le_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : H.Free G ↔ ∀ v, G.degree v ≤ 1 := by
  classical
  constructor
  · intro hfree u
    rw [← G.card_neighborFinset_eq_degree u, Finset.card_le_one_iff]
    intro v w hv hw
    by_contra hne
    exact hfree (H_contained_of_two_neighbors G
      (by simpa using hv) (by simpa using hw) hne)
  · intro hdeg hc
    obtain ⟨copy⟩ := hc
    have h := copy.degree_le (0 : Fin 3)
    have hc : H.degree 0 = 2 := by
      change (starGraph (0 : Fin 3)).degree 0 = 2
      rw [degree_starGraph_center]
      decide
    rw [hc] at h
    have h' := hdeg (copy 0)
    omega

lemma upper (n : ℕ) : extremalNumber n H ≤ n / 2 := by
  classical
  have h' := extremalNumber_le_iff (V := Fin n) H (n / 2)
  simp only [Fintype.card_fin] at h'
  apply h'.2
  intro G inst hfree
  have hdeg := (H_free_iff_degree_le_one G).mp hfree
  have hsum : (∑ v : Fin n, G.degree v) ≤ n := by
    calc
      (∑ v : Fin n, G.degree v) ≤ ∑ _v : Fin n, 1 :=
        Finset.sum_le_sum (fun v _ => hdeg v)
      _ = n := by simp
  rw [G.sum_degrees_eq_twice_card_edges] at hsum
  omega

/-- The matching of consecutive pairs, leaving the final vertex isolated if n is odd. -/
def M (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ u.val / 2 = v.val / 2
  symm := ⟨by
    intro u v h
    exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    intro u h
    exact h.1 rfl⟩

instance (n : ℕ) : DecidableRel (M n).Adj := by
  change DecidableRel (fun (u v : Fin n) => u ≠ v ∧ u.val / 2 = v.val / 2)
  infer_instance

lemma M_degree_le_one (n : ℕ) (u : Fin n) : (M n).degree u ≤ 1 := by
  classical
  rw [← (M n).card_neighborFinset_eq_degree u, Finset.card_le_one_iff]
  intro v w hv hw
  have hv' : u ≠ v ∧ u.val / 2 = v.val / 2 := by
    exact ((M n).mem_neighborFinset u v).mp hv
  have hw' : u ≠ w ∧ u.val / 2 = w.val / 2 := by
    exact ((M n).mem_neighborFinset u w).mp hw
  have huv : u.val ≠ v.val := fun h => hv'.1 (Fin.ext h)
  have huw : u.val ≠ w.val := fun h => hw'.1 (Fin.ext h)
  apply Fin.ext
  omega

lemma M_free (n : ℕ) : H.Free (M n) :=
  (H_free_iff_degree_le_one (M n)).mpr (M_degree_le_one n)

/-- First vertex in the i-th pair. -/
def left (n : ℕ) (i : Fin (n / 2)) : Fin n :=
  ⟨2 * i.val, by have := i.isLt; omega⟩

/-- Second vertex in the i-th pair. -/
def right (n : ℕ) (i : Fin (n / 2)) : Fin n :=
  ⟨2 * i.val + 1, by have := i.isLt; omega⟩

lemma left_right_adj (n : ℕ) (i : Fin (n / 2)) : (M n).Adj (left n i) (right n i) := by
  simp only [M]
  constructor
  · intro h
    have := congrArg Fin.val h
    simp only [left, right] at this
    omega
  · simp only [left, right]
    omega

/-- Every pair contributes a different edge. -/
def pairEdge (n : ℕ) (i : Fin (n / 2)) : (M n).edgeSet :=
  ⟨s(left n i, right n i), (mem_edgeSet (M n)).mpr (left_right_adj n i)⟩

lemma pairEdge_injective (n : ℕ) : Function.Injective (pairEdge n) := by
  intro i j hij
  have h := congrArg Subtype.val hij
  dsimp only [pairEdge] at h
  rw [Sym2.eq_iff] at h
  rcases h with h | h
  · have h0 := congrArg Fin.val h.1
    simp only [left] at h0
    apply Fin.ext
    omega
  · have h0 := congrArg Fin.val h.1
    simp only [left, right] at h0
    omega

lemma lower (n : ℕ) : n / 2 ≤ extremalNumber n H := by
  classical
  have h := Fintype.card_le_of_injective (pairEdge n) (pairEdge_injective n)
  have h' : n / 2 ≤ #(M n).edgeFinset := by
    simpa only [Fintype.card_fin, card_edgeSet] using h
  have h'' := card_edgeFinset_le_extremalNumber (M_free n)
  simp only [Fintype.card_fin] at h''
  exact h'.trans h''

theorem exact_ex (n : ℕ) : extremalNumber n H = n / 2 :=
  le_antisymm (upper n) (lower n)

/-- The precise lower endpoint has the required two-sided linear growth. -/
theorem linear_theta : Asymptotics.IsTheta atTop
    (fun n : ℕ => (extremalNumber n H : ℝ)) (fun n : ℕ => (n : ℝ)) := by
  constructor
  · apply Asymptotics.IsBigO.of_bound 1
    filter_upwards [] with n
    have h : (n / 2 : ℕ) ≤ n := Nat.div_le_self n 2
    have h' : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
    simpa [exact_ex, Real.norm_eq_abs] using h'
  · apply Asymptotics.IsBigO.of_bound 3
    filter_upwards [eventually_ge_atTop 2] with n hn
    have h : n ≤ 3 * (n / 2) := by omega
    have h' : (n : ℝ) ≤ 3 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast h
    simpa [exact_ex, Real.norm_eq_abs] using h'

theorem endpoint :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      Asymptotics.IsTheta atTop
        (fun n : ℕ => (extremalNumber n G : ℝ))
        (fun n : ℕ => (n : ℝ) ^ ((1 : ℚ) : ℝ)) := by
  refine ⟨3, H, H_bipartite, ?_⟩
  simpa using linear_theta

end LinearWitness

