import Submission.InvCluster

/-!
# Fin-indexed reconstruction and a vertex-coverage certificate

The degree-square bound is a finite route to full vertex coverage, independent
of any forbidden-subgraph hypothesis. If the retained mass is asymptotic to
`√r n^(3/2)` and the exceptional mass is `o(n²)`, Cauchy on the retained
vertices forces their number to be asymptotic to `n`.
-/

namespace Inv713
open SimpleGraph Finset
open scoped Classical
noncomputable section

variable {V W : Type*} [Fintype V] [Fintype W]

/-- Keeping the diagonal accounts for exactly the extra `mass G` term. -/
theorem cluster_degree_sq_le (G : SimpleGraph V) (C : Finset (Finset V)) (r : ℕ)
    (hsize : ∀ B ∈ C, B.card ≤ r) :
    (∑ x, (nb G x).card^2) ≤ r * (Fintype.card V)^2 +
      badMass G univ (fun v w ↦ co G v w ∉ C) + mass G := by
  let c (v x : V) : ℕ := if x ∈ nb G v then 1 else 0
  have hd (x : V) : (∑ v, c v x) = (nb G x).card := by
    rw [card_eq_sum_ite (subset_univ (nb G x))]
    apply sum_congr rfl
    intro v _
    simp only [c, mem_nb]
    rw [G.adj_comm v x]
  have hc (v w : V) : cd G v w = ∑ x, c v x * c w x := by
    unfold cd
    rw [card_eq_sum_ite (subset_univ (co G v w))]
    refine sum_congr rfl fun x _ ↦ ?_
    by_cases hv : x ∈ nb G v <;> by_cases hw : x ∈ nb G w <;>
      simp only [co, mem_inter, c, hv, hw] <;> decide
  have hpair (v w : V) : cd G v w ≤ r +
      (if v ≠ w ∧ co G v w ∉ C then cd G v w else 0) + (if w = v then (nb G v).card else 0) := by
    by_cases h : w = v
    · subst w
      simp [cd, co]
    · by_cases hC : co G v w ∈ C
      · simpa [cd, h, hC] using hsize _ hC
      · simp [h, Ne.symm h, hC]
  calc
    _ = ∑ x, ∑ v, ∑ w, c v x * c w x := by simp only [← mul_sum, ← sum_mul, hd, sq]
    _ = ∑ v, ∑ w, ∑ x, c v x * c w x := sum_comm.trans (sum_congr rfl fun _ _ ↦ sum_comm)
    _ = ∑ v, ∑ w, cd G v w := by simp_rw [← hc]
    _ ≤ ∑ v, ∑ w, (r + (if v ≠ w ∧ co G v w ∉ C then cd G v w else 0) +
        (if w = v then (nb G v).card else 0)) := sum_le_sum fun _ _ ↦ sum_le_sum fun _ _ ↦ hpair _ _
    _ = r * (Fintype.card V)^2 + badMass G univ (fun v w ↦ co G v w ∉ C) + mass G := by
      simp [badMass, mass, sum_add_distrib, sq]
      ac_rfl

private theorem cluster_sum_embedding_le (e : W ↪ V) (f : V → ℕ) :
    (∑ x, f (e x)) ≤ ∑ y, f y := by
  calc
    _ = ∑ y ∈ univ.map e, f y := (sum_map univ e f).symm
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

/-- The mass of a contained graph is at most the mass of the host. -/
theorem cluster_mass_contained_le {H : SimpleGraph W} {G : SimpleGraph V}
    (hHG : H.IsContained G) : mass H ≤ mass G := by
  obtain ⟨e⟩ := hHG
  calc
    _ ≤ ∑ x, (nb G (e x)).card := sum_le_sum fun x _ ↦ e.degree_le x
    _ ≤ _ := cluster_sum_embedding_le e.toEmbedding (fun y ↦ (nb G y).card)

/-- Cauchy applied on the vertex set of a contained graph, not on the host. -/
theorem cluster_contained_sq_le {H : SimpleGraph W} (G : SimpleGraph V)
    (C : Finset (Finset V)) (r : ℕ) (hsize : ∀ B ∈ C, B.card ≤ r)
    (hHG : H.IsContained G) :
    (mass H)^2 ≤ Fintype.card W * (r * (Fintype.card V)^2 +
      badMass G univ (fun v w ↦ co G v w ∉ C) + mass G) := by
  obtain ⟨e⟩ := hHG
  have hdeg : (∑ x, (nb H x).card^2) ≤ ∑ y, (nb G y).card^2 := by
    calc
      _ ≤ ∑ x, (nb G (e x)).card^2 := sum_le_sum fun x _ ↦ Nat.pow_le_pow_left (e.degree_le x) _
      _ ≤ _ := cluster_sum_embedding_le e.toEmbedding (fun y ↦ (nb G y).card^2)
  calc
    _ ≤ Fintype.card W * ∑ x, (nb H x).card^2 := by
      simpa only [mass, card_univ, Nat.cast_id] using
        (sq_sum_le_card_mul_sum_sq (s := univ) (f := fun x ↦ (nb H x).card))
    _ ≤ _ := Nat.mul_le_mul_left _ (hdeg.trans (cluster_degree_sq_le G C r hsize))

/-- A full uniform blowup multiplies the directed edge count by `r²`. -/
theorem cluster_mass_liftG (D : SimpleGraph V) (r : ℕ) :
    mass (liftG D r) = r^2 * mass D := by
  have hn (z : V × Fin r) : nb (liftG D r) z = (nb D z.1) ×ˢ (univ : Finset (Fin r)) := by
    ext y
    simp [liftG]
  unfold mass
  simp only [hn, card_product, card_univ, Fintype.card_fin, Fintype.sum_prod_type, sum_const,
    nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, sq, Nat.cast_id]
  ring

/-- Canonical up to the equivalence used by `SimpleGraph.overFin`; independent
of `t`, the sequence index and any choices of subsequences. -/
def clusterFinG (G : SimpleGraph V) (C : Finset (Finset V)) : SimpleGraph (Fin C.card) :=
  (clusterG G C).overFin (Fintype.card_coe C)

omit [Fintype V] [Fintype W] in
private def clusterLiftIso {D : SimpleGraph V} {D' : SimpleGraph W} (e : D ≃g D') (r : ℕ) :
    liftG D r ≃g liftG D' r where
  __ := e.toEquiv.prodCongr (Equiv.refl (Fin r))
  map_rel_iff' := e.map_rel_iff

/-- The same Fin-indexed base works for every positive threshold. The quadratic
bound is a coverage certificate: after normalizing by `n³`, it gives the
required asymptotic lower bound on `r * C.card / n`. -/
theorem cluster_reconstruction_fin (G : SimpleGraph V) (C : Finset (Finset V)) (r : ℕ)
    (hr : 0 < r) (hsize : ∀ B ∈ C, B.card = r) (hdis : (C : Set (Finset V)).PairwiseDisjoint id) :
    let D := clusterFinG G C
    let n := Fintype.card V
    let E := badMass G univ (fun v w ↦ co G v w ∉ C)
    (liftG D r).IsContained G ∧ r * C.card ≤ n ∧ r^2 * mass D ≤ mass G ∧
      (r^2 * mass D)^2 ≤ (r * C.card) * (r * n^2 + E + mass G) ∧
      ∀ t : ℕ, 0 < t → mass G ≤ r^2 * mass D + (2*r^2+2) * (n*t + E / t) := by
  dsimp only
  let e : clusterG G C ≃g clusterFinG G C := (clusterG G C).overFinIso (Fintype.card_coe C)
  have hcont : (liftG (clusterFinG G C) r).IsContained G :=
    (show (liftG (clusterFinG G C) r).IsContained (liftG (clusterG G C) r) from
      ⟨(clusterLiftIso e r).symm.toCopy⟩).trans (cluster_lift_contained G C r hsize hdis)
  have heq : mass (clusterG G C) = mass (clusterFinG G C) := by
    rw [mass_eq, mass_eq, e.card_edgeFinset_eq]
  refine ⟨hcont, cluster_order_le G C r hsize hdis, ?_, ?_, ?_⟩
  · simpa only [cluster_mass_liftG] using cluster_mass_contained_le hcont
  · simpa only [cluster_mass_liftG, Fintype.card_prod, Fintype.card_fin, Nat.mul_comm C.card r] using
      cluster_contained_sq_le G C r (fun B hB ↦ (hsize B hB).le) hcont
  · intro t ht
    rw [← heq]
    exact (cluster_reconstruction G C r t hr ht hsize hdis).2.2

/-- Eliminating the degree threshold gives a polynomial squared-error bound.
After division by `n³` the right hand side is a constant times `E/n² + 1/n`. -/
theorem cluster_reconstruction_fin_gap_sq (G : SimpleGraph V) (C : Finset (Finset V)) (r : ℕ)
    (hr : 0 < r) (hsize : ∀ B ∈ C, B.card = r) (hdis : (C : Set (Finset V)).PairwiseDisjoint id)
    (hn : 0 < Fintype.card V) :
    let D := clusterFinG G C
    let n := Fintype.card V
    let E := badMass G univ (fun v w ↦ co G v w ∉ C)
    (mass G - r^2 * mass D)^2 ≤ 16 * (2*r^2+2)^2 * n * (E+n) := by
  dsimp only
  let n := Fintype.card V
  let D := clusterFinG G C
  let E := badMass G univ (fun v w ↦ co G v w ∉ C)
  let k := 2*r^2+2
  let a := (E / n).sqrt
  let t := a+1
  have ht : 0 < t := Nat.zero_lt_succ _
  have hEa : a^2 * n ≤ E := (Nat.le_div_iff_mul_le hn).mp (Nat.sqrt_le' _)
  have hEt : E < t^2 * n := (Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_sqrt' _)
  have hdiv : E / t ≤ n*t := Nat.div_le_of_le_mul (by simpa [sq, Nat.mul_comm, Nat.mul_assoc,
    Nat.mul_left_comm] using hEt.le)
  have hgap₀ : mass G ≤ r^2 * mass D + k * (n*t + E/t) :=
    (cluster_reconstruction_fin G C r hr hsize hdis).2.2.2.2 t ht
  have hgap : mass G - r^2 * mass D ≤ k * (2 * (n*t)) := by
    have hm : k * (n*t + E/t) ≤ k * (2 * (n*t)) := Nat.mul_le_mul_left _ (by omega)
    omega
  have htsq : t^2 ≤ 4*(a^2+1) := by dsimp [t]; nlinarith only [Nat.le_mul_self a]
  calc
    _ ≤ (k * (2 * (n*t)))^2 := Nat.pow_le_pow_left hgap _
    _ = 4*k^2*n^2 * t^2 := by ring
    _ ≤ 4*k^2*n^2 * (4*(a^2+1)) := Nat.mul_le_mul_left _ htsq
    _ = 16*k^2*n * (a^2*n+n) := by ring
    _ ≤ 16*k^2*n * (E+n) := Nat.mul_le_mul_left _ (Nat.add_le_add_right hEa _)

end
end Inv713
