import Submission.EG184.DFS184
import Submission.EG184.Greedy184

/-!
# Hereditarily sparse banks are cheap

`HereditarySparse R γ η` bounds the edges of *every induced vertex set*, not just
those of `R` itself. In a graph of circumference at most `t`, apply `DFS184` with
batch size `t`: there are pieces of order at most `3t` and total order at most `2n`.
Their heredity bounds give `m ≤ 2 γ n (3t)^(1-η)`. Strip cycles by dyadic length
scales; the cost at each scale decays geometrically. No monotonicity of `cost`
under edge deletion is used.
-/

open SimpleGraph
open scoped Classical

namespace EG184Work

variable {V : Type*} [Fintype V] {R J : SimpleGraph V} {γ η : ℝ}

/-- Includes the empty set. We use `ncard` to avoid depending on choices of finite enumerations. -/
def HereditarySparse (R : SimpleGraph V) (γ η : ℝ) : Prop :=
  ∀ U : Set V, ((R.induce U).edgeSet.ncard : ℝ) ≤ γ * (U.ncard : ℝ) ^ (2 - η)

/-- Restricting the edge set preserves the certificate. -/
theorem HereditarySparse.mono (h : HereditarySparse R γ η) (hJR : J ≤ R) :
    HereditarySparse J γ η := by
  intro U
  have h' : J.induce U ≤ R.induce U := fun _ _ ha ↦ hJR ha
  exact le_trans (Nat.cast_le.mpr (Set.ncard_le_ncard (edgeSet_mono h'))) (h U)

/-- A finset interface, useful for the sampling argument. -/
theorem hereditarySparse_iff_finset : HereditarySparse R γ η ↔
    ∀ U : Finset V, ((R.induce (U : Set V)).edgeFinset.card : ℝ) ≤ γ * (U.card : ℝ) ^ (2 - η) := by
  simp_rw [edgeFinset_card, Set.fintypeCard_eq_ncard]
  constructor
  · intro h U
    simpa using h (U : Set V)
  · intro h U
    lift U to Finset V using U.toFinite
    simpa only [Set.ncard_coe_finset] using h U

/-- Bounded circumference forces few edges in any spanning subgraph of a sparse host. -/
theorem sparse_edges_of_cycle_cap (hs : HereditarySparse R γ η) (hJR : J ≤ R)
    (hγ : 0 ≤ γ) (hη : η ≤ 1) {t : ℕ} (ht : 2 ≤ t)
    (hc : ∀ a (p : J.Walk a a), p.IsCycle → p.length ≤ t) :
    (J.edgeFinset.card : ℝ) ≤ 2 * γ * (3 * (t : ℝ)) ^ (1 - η) * Fintype.card V := by
  obtain ⟨D, hD, hsmall, htotal⟩ := exists_dfs_packing_finset J (b := t) (by omega) ht hc
  have hsum : ∑ H ∈ D, Fintype.card H.verts ≤ 2 * Fintype.card V := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < t by omega)
    convert htotal using 1; ring
  have hedge : J.edgeFinset.card ≤ ∑ H ∈ D, H.edgeSet.ncard := by
    rw [edgeFinset_card, Set.fintypeCard_eq_ncard, ← hD.2]
    exact D.set_ncard_biUnion_le Subgraph.edgeSet
  have hpiece (H : J.Subgraph) (hH : H ∈ D) :
      (H.edgeSet.ncard : ℝ) ≤ γ * (3 * (t : ℝ)) ^ (1 - η) * Fintype.card H.verts := by
    have sub : H.coe ≤ R.induce H.verts := fun _ _ ha ↦ hJR (H.adj_sub ha)
    have hn : H.edgeSet.ncard ≤ (R.induce H.verts).edgeSet.ncard := by
      rw [← card_piece_edges H, edgeFinset_card, Set.fintypeCard_eq_ncard]
      exact Set.ncard_le_ncard (edgeSet_mono sub)
    have horder : (H.verts.ncard : ℝ) ≤ 3 * (t : ℝ) := by
      rw [← Set.fintypeCard_eq_ncard]
      exact_mod_cast (show Fintype.card H.verts ≤ 3*t by have := hsmall H hH; omega)
    have hp := Real.rpow_le_rpow (by positivity) horder (sub_nonneg.mpr hη)
    calc
      (H.edgeSet.ncard : ℝ) ≤ γ * (H.verts.ncard : ℝ) ^ (2 - η) := (Nat.cast_le.mpr hn).trans (hs _)
      _ = γ * (H.verts.ncard : ℝ) ^ (1 - η) * H.verts.ncard := by
        rw [show 2 - η = (1 - η) + 1 by ring,
          Real.rpow_add_one' (by positivity) (by linarith : 1 - η + 1 ≠ 0), mul_assoc]
      _ ≤ _ := by rw [Set.fintypeCard_eq_ncard]; gcongr
  calc
    (J.edgeFinset.card : ℝ) ≤ ∑ H ∈ D, (H.edgeSet.ncard : ℝ) := by exact_mod_cast hedge
    _ ≤ ∑ H ∈ D, γ * (3 * (t : ℝ)) ^ (1 - η) * Fintype.card H.verts := Finset.sum_le_sum hpiece
    _ = γ * (3 * (t : ℝ)) ^ (1 - η) * (∑ H ∈ D, Fintype.card H.verts : ℕ) := by
      push_cast; rw [Finset.mul_sum]
    _ ≤ γ * (3 * (t : ℝ)) ^ (1 - η) * (2 * Fintype.card V) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity); exact_mod_cast hsum
    _ = _ := by ring

/-- In particular, a density above the circumference bound exhibits an actual long cycle. -/
theorem sparse_exists_long_cycle (hs : HereditarySparse R γ η) (hJR : J ≤ R)
    (hγ : 0 ≤ γ) (hη : η ≤ 1) {t : ℕ} (ht : 2 ≤ t)
    (hm : 2 * γ * (3 * (t : ℝ)) ^ (1 - η) * Fintype.card V < J.edgeFinset.card) :
    ∃ (a : V) (p : J.Walk a a), p.IsCycle ∧ t < p.length := by
  by_contra! h
  exact hm.not_ge (sparse_edges_of_cycle_cap hs hJR hγ hη ht h)

/-- Strip down to circumference `t`, charging `t` *edges* for each unit of cost.
Keeping this as a multiplicative inequality avoids rounding at each scale. -/
theorem strip_to_cycle_cap (J : SimpleGraph V) (t : ℕ) :
    ∃ (H : SimpleGraph V) (k : ℕ), H ≤ J ∧
      (∀ a (p : H.Walk a a), p.IsCycle → p.length ≤ t) ∧
      k * t + H.edgeFinset.card ≤ J.edgeFinset.card ∧ cost J ≤ k + cost H := by
  by_cases h : ∀ a (p : J.Walk a a), p.IsCycle → p.length ≤ t
  · exact ⟨J, 0, le_rfl, h, by simp, by simp⟩
  push Not at h
  obtain ⟨a,p,hp,hl⟩ := h
  obtain ⟨J',hle,he,hcost⟩ := exists_cycle_residual p hp
  have hlt : J'.edgeFinset.card < J.edgeFinset.card := by omega
  obtain ⟨H,k,hH,hcap,hk,hk'⟩ := strip_to_cycle_cap J' t
  exact ⟨H,k+1,hH.trans hle,hcap,by rw [Nat.succ_mul]; omega,by omega⟩
termination_by J.edgeFinset.card

/-- Explicit coefficient of the uniform cost bound. -/
noncomputable def sparseCostCoeff (γ η : ℝ) : ℝ :=
  2 * γ * (6 : ℝ) ^ (1-η) / (1 - (2 : ℝ) ^ (1-η) / 2)

/-- Linear cost for *every* `J ≤ R`, using only the induced-edge bound on `R`. -/
theorem cost_le_of_hereditarySparse (hs : HereditarySparse R γ η) (hJR : J ≤ R)
    (hγ : 0 ≤ γ) (hη : 0 < η) (hη' : η ≤ 1) :
    (cost J : ℝ) ≤ sparseCostCoeff γ η * Fintype.card V := by
  let A := 2 * γ * (6 : ℝ) ^ (1-η)
  let r := (2 : ℝ) ^ (1-η)
  let q := r / 2
  let n : ℝ := Fintype.card V
  have hAn : 0 ≤ A * n := by dsimp [A,n]; positivity
  have hr : r < 2 := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2)
      (show 1-η < 1 by linarith)
  have hq : q < 1 := by dsimp [q]; linarith
  have hq0 : 0 ≤ q := by dsimp [q,r]; positivity
  have bound (G : SimpleGraph V) (hGR : G ≤ R) (i : ℕ)
      (hc : ∀ a (p : G.Walk a a), p.IsCycle → p.length ≤ 2^(i+1)) :
      (G.edgeFinset.card : ℝ) ≤ A * n * r ^ i := by
    have ht : 2 ≤ 2^(i+1) := by rw [pow_succ]; have := Nat.two_pow_pos i; omega
    have he := sparse_edges_of_cycle_cap hs hGR hγ hη' ht hc
    push_cast at he
    have hfac : (3:ℝ) * 2^(i+1) = 6 * 2^i := by rw [pow_succ]; ring
    rw [hfac, Real.mul_rpow (by norm_num) (by positivity),
      ← Real.rpow_natCast_mul (by norm_num), mul_comm (i : ℝ), Real.rpow_mul_natCast (by norm_num)] at he
    dsimp [A,n,r]; linarith
  have stage (i : ℕ) (G : SimpleGraph V) (hGR : G ≤ R)
      (hc : ∀ a (p : G.Walk a a), p.IsCycle → p.length ≤ 2^(i+1)) :
      (cost G : ℝ) ≤ A * n * ∑ j ∈ Finset.range (i+1), q^j := by
    induction i generalizing G with
    | zero =>
      simpa using (Nat.cast_le.mpr (cost_le_card_edgeFinset G) : (cost G : ℝ) ≤ _).trans (bound G hGR 0 hc)
    | succ i ih =>
      obtain ⟨H,k,hHG,hH,hk,hcost⟩ := strip_to_cycle_cap G (2^(i+1))
      have hk' : (k : ℝ) * 2^(i+1) ≤ A * n * r^(i+1) := by
        apply le_trans _ (bound G hGR (i+1) hc)
        exact_mod_cast (show k * 2^(i+1) ≤ G.edgeFinset.card by omega)
      have hpay : (k : ℝ) ≤ A * n * q^(i+1) := by
        dsimp [q]; rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
        exact hk'
      have hrem := ih H (hHG.trans hGR) hH
      have hcost' : (cost G : ℝ) ≤ k + (cost H : ℝ) := by exact_mod_cast hcost
      rw [Finset.sum_range_succ, mul_add]
      linarith
  let i := J.edgeFinset.card
  have hcap : ∀ a (p : J.Walk a a), p.IsCycle → p.length ≤ 2^(i+1) := by
    intro a p hp
    apply hp.isTrail.length_le_card_edgeFinset.trans
    have h := i.lt_two_pow_self
    change i ≤ 2^(i+1)
    rw [pow_succ]; omega
  have hgeom : ∑ j ∈ Finset.range (i+1), q^j ≤ 1 / (1-q) := by
    rw [geom_sum_eq hq.ne, ← neg_div_neg_eq]
    simp only [neg_sub]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq0 (i+1)]) (by linarith)
  exact (stage i J hJR hcap).trans <| (mul_le_mul_of_nonneg_left hgeom hAn).trans_eq (by
    dsimp [sparseCostCoeff,A,r,q,n]; ring)

/-- Integer-budget form, uniform in the vertex type, host, and unused subgraph. -/
theorem sparse_bank_cheap (hs : HereditarySparse R γ η) (hγ : 0 ≤ γ) (hη : 0 < η)
    (hη' : η ≤ 1) : ∀ J ≤ R, cost J ≤ ⌈sparseCostCoeff γ η⌉₊ * Fintype.card V := by
  intro J hJR
  have h := (cost_le_of_hereditarySparse hs hJR hγ hη hη').trans
    (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _))
  exact_mod_cast h


end EG184Work
