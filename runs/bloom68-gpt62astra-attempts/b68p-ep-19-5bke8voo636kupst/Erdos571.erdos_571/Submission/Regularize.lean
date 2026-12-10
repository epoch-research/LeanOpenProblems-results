import Submission.API

/-! Almost-regularization by maximizing the normalized number of induced edges. -/

namespace TuranReal
namespace Regularization

open Finset SimpleGraph

variable {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Degree into a specified vertex set. We work over the reals for the averaging steps. -/
private noncomputable def degTo (T : Finset V) (x : V) : ℝ :=
  ∑ y ∈ T, if G.Adj x y then 1 else 0

/-- Number of ordered adjacent pairs in `A × B`; the two sets may overlap. -/
private noncomputable def arcs (A B : Finset V) : ℝ := ∑ x ∈ A, degTo G B x

private lemma degTo_nonneg (T : Finset V) (x : V) : 0 ≤ degTo G T x := by
  simp [degTo]

private lemma degTo_mono {A B : Finset V} (h : A ⊆ B) (x : V) : degTo G A x ≤ degTo G B x := by
  simp only [degTo, sum_boole, Nat.cast_le]
  exact card_le_card (filter_subset_filter _ h)

private lemma arcs_mono {A B C D : Finset V} (h₁ : A ⊆ C) (h₂ : B ⊆ D) :
    arcs G A B ≤ arcs G C D := by
  calc
    arcs G A B ≤ arcs G A D := sum_le_sum fun x _ => degTo_mono G h₂ x
    _ ≤ arcs G C D := sum_le_sum_of_subset_of_nonneg h₁ fun x _ _ => degTo_nonneg G D x

private lemma arcs_comm (A B : Finset V) : arcs G A B = arcs G B A := by
  unfold arcs degTo
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by simp only [G.adj_comm x y]

/-- Deleting `H` destroys at most twice its total degree in ordered edges. -/
private lemma arcs_delete [DecidableEq V] {H S : Finset V} (h : H ⊆ S) :
    arcs G S S ≤ arcs G (S \ H) (S \ H) + 2 * arcs G H S := by
  classical
  have split (B : Finset V) : arcs G (S \ H) B + arcs G H B = arcs G S B := sum_sdiff h
  have h₁ := split S
  have h₂ := split (S \ H)
  rw [arcs_comm G S (S \ H)] at h₂
  have h₃ : arcs G H (S \ H) ≤ arcs G H S := arcs_mono G Subset.rfl sdiff_subset
  linarith

private lemma degTo_univ [Fintype V] (v : V) :
    degTo G univ v = (G.degree v : ℝ) := by
  rw [degTo, sum_boole, ← G.neighborFinset_eq_filter, G.card_neighborFinset_eq_degree]

private lemma arcs_univ [Fintype V] : arcs G univ univ = 2 * (G.edgeFinset.card : ℝ) := by
  simp only [arcs, degTo_univ]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

private lemma degTo_induce [Fintype V] (T : Finset V) (v : T) :
    degTo G T v = ((G.induce (T : Set V)).degree v : ℝ) := by
  rw [← degTo_univ]
  unfold degTo
  exact (sum_attach T (fun y => if G.Adj (v : V) y then (1 : ℝ) else 0)).symm

/-- Deterministic fixed-size sampling: a strict lower bound for the average weight
can be preserved on a subset of any prescribed positive size. If too few vertices
are above the threshold, keep all of them and fill up to the requested size. -/
private lemma sample (S : Finset V) (f : V → ℝ) {a : ℝ} {k : ℕ}
    (hk : 0 < k) (hks : k ≤ S.card) (ha : S.card * a < ∑ x ∈ S, f x) :
    ∃ W ⊆ S, W.card = k ∧ (k : ℝ) * a < ∑ x ∈ W, f x := by
  classical
  let B := S.filter fun x => a < f x
  have hB : B ⊆ S := filter_subset _ _
  rcases le_total k B.card with h | h
  · obtain ⟨W, hW, hc⟩ := exists_subset_card_eq h
    refine ⟨W, hW.trans hB, hc, ?_⟩
    have hne : W.Nonempty := card_pos.mp (hc ▸ hk)
    simpa [hc] using sum_lt_sum_of_nonempty hne (fun x hx => (mem_filter.mp (hW hx)).2)
  · obtain ⟨W, hBW, hW, hc⟩ := exists_subsuperset_card_eq hB h hks
    refine ⟨W, hW, hc, ?_⟩
    have hsmall : ∑ x ∈ S \ W, f x ≤ ∑ _x ∈ S \ W, a := by
      refine sum_le_sum fun x hx => le_of_not_gt fun hx' => ?_
      exact (mem_sdiff.mp hx).2 (hBW (mem_filter.mpr ⟨(mem_sdiff.mp hx).1, hx'⟩))
    have hsum : (∑ x ∈ S \ W, f x) + ∑ x ∈ W, f x = ∑ x ∈ S, f x := sum_sdiff hW
    have hcard : ((S \ W).card : ℝ) + k = S.card := by
      exact_mod_cast hc ▸ card_sdiff_add_card_eq_card hW
    rw [← hcard, add_mul, ← hsum] at ha
    simp only [sum_const, nsmul_eq_mul] at hsmall
    linarith

/-- Choose an induced subgraph maximizing the ordered-edge count divided by
`|S|^(1+ε)`. The empty set has score zero and cannot be the maximizer here. -/
private lemma density_maximizer [Fintype V] {q ε : ℝ} (hq : 0 < q)
    (hdense : q * ((univ : Finset V).card : ℝ) ^ (1 + ε) < arcs G univ univ) :
    ∃ (S : Finset V) (ρ : ℝ), S.Nonempty ∧ q < ρ ∧
      arcs G S S = ρ * (S.card : ℝ) ^ (1 + ε) ∧
      ∀ T : Finset V, arcs G T T ≤ ρ * (T.card : ℝ) ^ (1 + ε) := by
  classical
  let score (T : Finset V) := arcs G T T / (T.card : ℝ) ^ (1 + ε)
  have recover (T : Finset V) : arcs G T T = score T * (T.card : ℝ) ^ (1 + ε) := by
    rcases T.eq_empty_or_nonempty with rfl | hT
    · simp [score, arcs]
    · have h : 0 < (T.card : ℝ) := by exact_mod_cast card_pos.mpr hT
      exact (div_mul_cancel₀ _ (Real.rpow_pos_of_pos h _).ne').symm
  obtain ⟨S, _, hS⟩ := (univ : Finset (Finset V)).exists_max_image score univ_nonempty
  have cap (T : Finset V) : arcs G T T ≤ score S * (T.card : ℝ) ^ (1 + ε) :=
    (recover T).le.trans (mul_le_mul_of_nonneg_right (hS T (mem_univ _))
      (Real.rpow_nonneg (Nat.cast_nonneg T.card) _))
  have hq' : q < score S := by
    by_contra! h
    exact hdense.not_ge ((cap univ).trans (mul_le_mul_of_nonneg_right h
      (Real.rpow_nonneg (Nat.cast_nonneg (univ : Finset V).card) _)))
  refine ⟨S, score S, ?_, hq', recover S, cap⟩
  apply nonempty_iff_ne_empty.mpr
  intro he
  simpa [he, score, arcs] using hq.trans hq'

/-- If `k*t ≤ n` and `k^ε ≥ 16`, even a set of size `2*t` has very
small edge capacity at the maximizing density. -/
private lemma small_scale {ε k t n : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    (hk : 0 ≤ k) (ht : 0 ≤ t) (hkt : k * t ≤ n) (hkε : 16 ≤ k ^ ε) :
    (2*t) ^ (1+ε) ≤ t * n ^ ε / 4 := by
  have h₂ : (2 : ℝ) ^ ε ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hε'.le
  have htε := Real.rpow_nonneg ht ε
  have hpow : 16 * t ^ ε ≤ n ^ ε := calc
    _ ≤ k ^ ε * t ^ ε := mul_le_mul_of_nonneg_right hkε htε
    _ = (k*t) ^ ε := (Real.mul_rpow hk ht).symm
    _ ≤ _ := Real.rpow_le_rpow (mul_nonneg hk ht) hkt hε.le
  rw [Real.rpow_one_add' (by positivity) (by linarith), Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) ht]
  calc
    _ ≤ (2*t) * (2 * t ^ ε) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₂ htε) (by positivity)
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hpow ht]

/-- In the maximizer, discarding degrees above `k` times the average leaves
at least half the ordered edges. Otherwise sample `|H|` vertices `W` by their
degrees into the discarded set `H`: the many pairs in `W × H` exceed the
edge capacity of the induced subgraph on `H ∪ W`. -/
private lemma trim_high {S : Finset V} {ε ρ : ℝ} {k : ℕ}
    (hε : 0 < ε) (hε' : ε < 1) (hkε : 16 ≤ (k : ℝ) ^ ε)
    (hS : S.Nonempty) (hρ : 0 < ρ)
    (hm : arcs G S S = ρ * (S.card : ℝ) ^ (1+ε))
    (hmax : ∀ T : Finset V, arcs G T T ≤ ρ * (T.card : ℝ) ^ (1+ε)) :
    ∃ L ⊆ S, (ρ * (S.card : ℝ) ^ ε) * S.card / 2 ≤ arcs G L L ∧
      ∀ v ∈ L, degTo G S v ≤ (k : ℝ) * (ρ * (S.card : ℝ) ^ ε) := by
  classical
  let n : ℝ := S.card
  let p := ρ * n ^ ε
  have hn : 0 < n := by dsimp only [n]; exact_mod_cast card_pos.mpr hS
  have hp : 0 < p := mul_pos hρ (Real.rpow_pos_of_pos hn _)
  have htotal : arcs G S S = p*n := by
    rw [hm, Real.rpow_one_add' (by positivity) (by linarith)]
    dsimp only [p, n]; ring
  let H := S.filter fun x => (k : ℝ) * p < degTo G S x
  have hHS : H ⊆ S := filter_subset _ _
  have hHi : H.card * ((k : ℝ)*p) ≤ arcs G H S := by
    simpa only [sum_const, nsmul_eq_mul, arcs] using
      (sum_le_sum fun x (hx : x ∈ H) => (mem_filter.mp hx).2.le)
  have hsize : (k : ℝ) * H.card ≤ n := by
    apply (mul_le_mul_iff_right₀ hp).mp
    calc
      p * ((k : ℝ) * H.card) = H.card * ((k : ℝ)*p) := by ring
      _ ≤ arcs G S S := hHi.trans (arcs_mono G hHS Subset.rfl)
      _ = p*n := htotal
  have hlight : arcs G H S ≤ n*(p/4) := by
    by_contra! hlarge
    have hHpos : 0 < H.card := by
      apply card_pos.mpr <| nonempty_iff_ne_empty.mpr ?_
      intro he
      rw [he] at hlarge
      simp only [arcs, sum_empty] at hlarge
      exact (not_lt_of_ge (by positivity : 0 ≤ n*(p/4))) hlarge
    rw [arcs_comm G H S] at hlarge
    obtain ⟨W, _, hc, hmany⟩ := sample S (degTo G H) hHpos (card_le_card hHS) hlarge
    have hw : arcs G W H ≤ arcs G (H ∪ W) (H ∪ W) :=
      arcs_mono G subset_union_right subset_union_left
    have hcard : ((H ∪ W).card : ℝ) ≤ 2 * H.card := by
      exact_mod_cast (show (H ∪ W).card ≤ 2 * H.card by have := card_union_le H W; omega)
    have hscale := small_scale hε hε' (Nat.cast_nonneg k) (Nat.cast_nonneg H.card) hsize hkε
    have hb : arcs G W H ≤ (H.card : ℝ) * (p/4) := calc
      _ ≤ ρ * ((H ∪ W).card : ℝ) ^ (1+ε) := hw.trans (hmax _)
      _ ≤ ρ * (2 * H.card) ^ (1+ε) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hcard (by linarith)) hρ.le
      _ ≤ ρ * (H.card * n ^ ε / 4) := mul_le_mul_of_nonneg_left hscale hρ.le
      _ = _ := by dsimp only [p]; ring
    exact hb.not_gt hmany
  refine ⟨S \ H, sdiff_subset, ?_, ?_⟩
  · change p*n/2 ≤ arcs G (S \ H) (S \ H)
    linarith only [htotal, arcs_delete G hHS, hlight]
  · intro v hv
    exact le_of_not_gt fun h => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1, h⟩)

/-- Low-degree pruning via a surplus maximizer. Removing a single vertex
would increase the surplus if its degree in the current set were below `b/2`. -/
private lemma peel (L : Finset V) (b : ℝ) (hL : b * L.card < arcs G L L) :
    ∃ T ⊆ L, T.Nonempty ∧ ∀ v ∈ T, b ≤ 2 * degTo G T v := by
  classical
  let f (T : Finset V) := arcs G T T - b * T.card
  obtain ⟨T, hT, hm⟩ := L.powerset.exists_max_image f L.powerset_nonempty
  have hTL := mem_powerset.mp hT
  have hpos : 0 < f T := (sub_pos.mpr hL).trans_le (hm L (mem_powerset.mpr Subset.rfl))
  refine ⟨T, hTL, ?_, ?_⟩
  · apply nonempty_iff_ne_empty.mpr
    intro he
    simp [f, he, arcs] at hpos
  · intro v hv
    have hdel : arcs G T T ≤ arcs G (T.erase v) (T.erase v) + 2 * degTo G T v := by
      simpa only [sdiff_singleton_eq_erase, arcs, sum_singleton] using
        arcs_delete G (singleton_subset_iff.mpr hv)
    have hh := hm (T.erase v) (mem_powerset.mpr ((erase_subset v T).trans hTL))
    change arcs G (T.erase v) (T.erase v) - b * (T.erase v).card ≤ arcs G T T - b * T.card at hh
    have hc : ((T.erase v).card : ℝ) + 1 = T.card := by exact_mod_cast card_erase_add_one hv
    rw [← hc, mul_add, mul_one] at hh
    linarith only [hdel, hh]

/-- Almost-regular induced subgraph with any prescribed density coefficient `C`.
Here `p` is the average degree of the normalized-density maximizer, the low-degree
surplus costs `p/4` per vertex, and the final integer degree threshold is `⌈p/8⌉₊`.
In particular the ratio `8*k` is independent of `C` and of both graph orders. -/
theorem extract [Fintype V] {ε C : ℝ} {k : ℕ}
    (hε : 0 < ε) (hε' : ε < 1) (hk : 16 ≤ (k : ℝ) ^ ε) (hC : 0 < C)
    (hdense : 4*C * (Fintype.card V : ℝ) ^ (1+ε) < (G.edgeFinset.card : ℝ)) :
    ∃ (T : Finset V) (d : ℕ), T.Nonempty ∧
      (∀ v : T, d ≤ (G.induce (T : Set V)).degree v) ∧
      (∀ v : T, (G.induce (T : Set V)).degree v ≤ 8*k*d) ∧
      C * (T.card : ℝ) ^ ε ≤ (d : ℝ) := by
  classical
  have hdir : (8*C) * ((univ : Finset V).card : ℝ) ^ (1+ε) < arcs G univ univ := by
    rw [card_univ, arcs_univ]
    linarith only [hdense]
  have hC' : 0 < 8*C := by positivity
  obtain ⟨S, ρ, hS, hρ, htotal, hcap⟩ := density_maximizer G hC' hdir
  have hρ0 := hC'.trans hρ
  obtain ⟨L, hLS, hL, hmax⟩ := trim_high G hε hε' hk hS hρ0 htotal hcap
  let p := ρ * (S.card : ℝ) ^ ε
  have hn : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr hS
  have hp : 0 < p := mul_pos hρ0 (Real.rpow_pos_of_pos hn _)
  have hsurplus : p/4 * L.card < arcs G L L := calc
    _ ≤ p/4 * S.card := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hLS)) (by positivity)
    _ < p*S.card/2 := by linarith only [mul_pos hp hn]
    _ ≤ _ := hL
  obtain ⟨T, hTL, hT, hmin⟩ := peel G L (p/4) hsurplus
  have hTS := hTL.trans hLS
  let d := ⌈p/8⌉₊
  have hd : p/8 ≤ (d : ℝ) := Nat.le_ceil _
  refine ⟨T, d, hT, ?_, ?_, ?_⟩
  · intro v
    apply Nat.ceil_le.mpr
    rw [← degTo_induce G T v]
    linarith only [hmin v v.property]
  · intro v
    have hh : ((G.induce (T : Set V)).degree v : ℝ) ≤ ((8*k*d : ℕ) : ℝ) := calc
      _ = degTo G T v := (degTo_induce G T v).symm
      _ ≤ degTo G S v := degTo_mono G hTS v
      _ ≤ (k : ℝ)*p := hmax v (hTL v.property)
      _ ≤ _ := by
        push_cast
        linarith only [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg k)]
    exact_mod_cast hh
  · calc
      _ ≤ C * (S.card : ℝ) ^ ε := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (card_le_card hTS)) hε.le) hC.le
      _ ≤ p/8 := by
        dsimp only [p]
        linarith only [mul_le_mul_of_nonneg_right hρ.le (Real.rpow_nonneg hn.le ε)]
      _ ≤ d := hd

end Regularization

/-- Transfer a forcing result on almost-regular hosts to arbitrary dense hosts. -/
theorem unregularize (F : Shape) (h : ℕ) (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1)
    (hreg : RegularForces F h ε) : Transfer F h ε := by
  classical
  obtain ⟨k, hk⟩ := exists_nat_ge ((16 : ℝ) ^ ε⁻¹)
  have hkε : 16 ≤ (k : ℝ) ^ ε := calc
    16 = ((16 : ℝ) ^ ε⁻¹) ^ ε := (Real.rpow_inv_rpow (by norm_num) hε.ne').symm
    _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) hk hε.le
  obtain ⟨C, hC, force⟩ := hreg (8*k)
  refine ⟨4*C, by positivity, ?_⟩
  intro V _ G _ hdense
  obtain ⟨T, d, hT, hmin, hmax, hd⟩ := Regularization.extract G hε hε' hkε hC hdense
  have hn : 0 < Fintype.card T := by simpa only [Fintype.card_coe] using Finset.card_pos.mpr hT
  obtain ⟨f, h₁, h₂⟩ := force T (G.induce (T : Set V)) d hn hmin hmax
    (by simpa only [Fintype.card_coe] using hd)
  exact ⟨f.trans (Function.Embedding.subtype (· ∈ T)), h₁, h₂⟩

end TuranReal
