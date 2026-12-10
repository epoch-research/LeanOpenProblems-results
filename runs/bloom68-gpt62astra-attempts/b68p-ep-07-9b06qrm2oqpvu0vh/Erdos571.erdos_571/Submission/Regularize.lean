import Submission.Framework

/-! # Almost regular induced subgraphs

We count ordered adjacent pairs, so that the mass of a vertex set is the sum
of its internal degrees. All maximizations below are over finite power sets.
-/

namespace Apex571
open Finset SimpleGraph
open scoped Classical

variable {W : Type}

private noncomputable def nbrs (G : SimpleGraph W) (S : Finset W) (v : W) : Finset W :=
  S.filter (G.Adj v)

private noncomputable def arcs (G : SimpleGraph W) (S : Finset W) : Finset (W × W) :=
  (S ×ˢ S).filter fun p => G.Adj p.1 p.2

private noncomputable abbrev mass (G : SimpleGraph W) (S : Finset W) := (arcs G S).card
private noncomputable abbrev degIn (G : SimpleGraph W) (S : Finset W) (v : W) := (nbrs G S v).card

private lemma mem_arcs {G : SimpleGraph W} {S : Finset W} {x y : W} :
    (x, y) ∈ arcs G S ↔ x ∈ S ∧ y ∈ S ∧ G.Adj x y := by
  simp [arcs, and_assoc]

private lemma mass_eq_sum (G : SimpleGraph W) (S : Finset W) :
    mass G S = ∑ v ∈ S, degIn G S v := by
  simp only [mass, degIn, arcs, nbrs, card_filter, sum_product]

private lemma mass_univ [Fintype W] (G : SimpleGraph W) :
    mass G univ = 2 * ec G := by
  rw [mass_eq_sum]
  simpa only [ec, ← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter,
    degIn, nbrs] using G.sum_degrees_eq_twice_card_edges

private lemma mass_empty (G : SimpleGraph W) : mass G ∅ = 0 := by simp [mass_eq_sum]

private lemma degIn_mono (G : SimpleGraph W) {S U : Finset W} (h : S ⊆ U) (v : W) :
    degIn G S v ≤ degIn G U v := card_le_card (filter_subset_filter _ h)

/-- Erasing a vertex loses at most its incoming and outgoing pairs. -/
private lemma mass_le_erase (G : SimpleGraph W) (S : Finset W) (v : W) :
    mass G S ≤ mass G (S.erase v) + 2 * degIn G S v := by
  let A := ({v} : Finset W) ×ˢ nbrs G S v
  let B := nbrs G S v ×ˢ ({v} : Finset W)
  have hsub : arcs G S ⊆ arcs G (S.erase v) ∪ (A ∪ B) := by
    rintro ⟨x, y⟩ h
    obtain ⟨hx, hy, hxy⟩ := mem_arcs.mp h
    by_cases hxv : x = v
    · subst x
      simp [A, nbrs, hy, hxy]
    by_cases hyv : y = v
    · subst y
      simp [B, nbrs, hx, hxy.symm]
    · exact mem_union_left _ (mem_arcs.mpr
        ⟨mem_erase.mpr ⟨hxv, hx⟩, mem_erase.mpr ⟨hyv, hy⟩, hxy⟩)
  calc mass G S ≤ _ := card_le_card hsub
    _ ≤ mass G (S.erase v) + (A ∪ B).card := card_union_le ..
    _ ≤ mass G (S.erase v) + (A.card + B.card) := Nat.add_le_add_left (card_union_le ..) _
    _ = _ := by simp [A, B, degIn, two_mul]

/-- Fit a set into `k` blocks of capacity `m`. We need only a cover. -/
private lemma blocks_of_card_le (S : Finset W) (k m : ℕ) (h : S.card ≤ k * m) :
    ∃ B : Fin k → Finset W, (∀ i, (B i).card ≤ m) ∧ ∀ x ∈ S, ∃ i, x ∈ B i := by
  induction k generalizing S with
  | zero =>
    have hS : S = ∅ := card_eq_zero.mp (by simpa using h)
    subst S
    exact ⟨Fin.elim0, fun i => i.elim0, by simp⟩
  | succ k ih =>
    obtain ⟨T, hTS, hc⟩ := exists_subset_card_eq (s := S) (min_le_right m S.card)
    have hr : (S \ T).card ≤ k * m := by
      rw [card_sdiff_of_subset hTS, hc]
      rw [Nat.succ_mul] at h
      omega
    obtain ⟨B, hB, hcover⟩ := ih (S \ T) hr
    refine ⟨Fin.cons T B, Fin.cases (by simp [hc])
      (fun i => by simpa using hB i), ?_⟩
    intro x hx
    by_cases hxT : x ∈ T
    · exact ⟨0, by simpa using hxT⟩
    obtain ⟨i, hi⟩ := hcover x (mem_sdiff.mpr ⟨hx, hxT⟩)
    exact ⟨i.succ, by simpa using hi⟩

/-- To count all pairs incident with `H`, it suffices to count the pairs
inside `H ∪ B i` for each block of a cover of `U`. -/
private lemma mass_le_cover (G : SimpleGraph W) (U H : Finset W) {k : ℕ}
    (B : Fin k → Finset W) (hc : ∀ x ∈ U, ∃ i, x ∈ B i) :
    mass G U ≤ mass G (U \ H) + ∑ i, mass G (H ∪ B i) := by
  let A := fun i => arcs G (H ∪ B i)
  have hs : arcs G U ⊆ arcs G (U \ H) ∪ univ.biUnion A := by
    rintro ⟨x, y⟩ h
    obtain ⟨hx, hy, hxy⟩ := mem_arcs.mp h
    by_cases hxH : x ∈ H
    · obtain ⟨i, hi⟩ := hc y hy
      exact mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ _, mem_arcs.mpr
        ⟨mem_union_left _ hxH, mem_union_right _ hi, hxy⟩⟩)
    by_cases hyH : y ∈ H
    · obtain ⟨i, hi⟩ := hc x hx
      exact mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ _, mem_arcs.mpr
        ⟨mem_union_right _ hi, mem_union_left _ hyH, hxy⟩⟩)
    · exact mem_union_left _ (mem_arcs.mpr
        ⟨mem_sdiff.mpr ⟨hx, hxH⟩, mem_sdiff.mpr ⟨hy, hyH⟩, hxy⟩)
  exact (card_le_card hs).trans ((card_union_le ..).trans (Nat.add_le_add_left card_biUnion_le _))

/-- The number of blocks, chosen before the desired density constant. -/
private lemma choose_blocks {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1) :
    ∃ k : ℕ, 0 < k ∧ (k : ℝ) * (3 / (k : ℝ)) ^ (1 + γ) ≤ 1 / 2 := by
  obtain ⟨k, hk⟩ := exists_nat_gt ((18 : ℝ) ^ γ⁻¹)
  have hkr : 0 < (k : ℝ) := lt_trans (by positivity) hk
  have hp : 18 ≤ (k : ℝ) ^ γ := calc
    (18 : ℝ) = ((18 : ℝ) ^ γ⁻¹) ^ γ := (Real.rpow_inv_rpow (by norm_num) h0.ne').symm
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hk.le h0.le
  have h3 : (3 : ℝ) ^ (1 + γ) ≤ 9 := calc
    _ ≤ (3 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = _ := by norm_num
  refine ⟨k, by exact_mod_cast hkr, ?_⟩
  calc
    _ = (3 : ℝ) ^ (1 + γ) / (k : ℝ) ^ γ := by
      rw [Real.div_rpow (by norm_num) hkr.le, Real.rpow_add hkr, Real.rpow_one]
      field_simp
    _ ≤ 1 / 2 := (div_le_iff₀ (Real.rpow_pos_of_pos hkr _)).mpr (by linarith)

/-- The best normalized density controls every induced set, including the empty set. -/
private lemma dense_maximizer [Fintype W] (G : SimpleGraph W) {e C : ℝ} (hC : 0 ≤ C)
    (hd : C * (Fintype.card W : ℝ) ^ e < (ec G : ℝ)) :
    ∃ (U : Finset W) (ρ : ℝ), 0 < U.card ∧ C < ρ ∧
      (mass G U : ℝ) = ρ * (U.card : ℝ) ^ e ∧
      ∀ S : Finset W, (mass G S : ℝ) ≤ ρ * (S.card : ℝ) ^ e := by
  let f (S : Finset W) : ℝ := (mass G S : ℝ) / (S.card : ℝ) ^ e
  obtain ⟨U, _, hmax⟩ := (univ : Finset (Finset W)).exists_max_image f univ_nonempty
  have hec : 0 < ec G := by
    have := lt_of_le_of_lt (mul_nonneg hC (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hd
    exact_mod_cast this
  have hnon : (univ : Finset W).Nonempty := nonempty_iff_ne_empty.mpr fun h => by
    have hv := mass_univ G
    rw [h, mass_empty] at hv
    omega
  have hW : 0 < (Fintype.card W : ℝ) := by
    exact_mod_cast (by simpa using card_pos.mpr hnon : 0 < Fintype.card W)
  have hbest : C < f U := calc
    C < f univ := by
      dsimp only [f]
      rw [card_univ, mass_univ, lt_div_iff₀ (Real.rpow_pos_of_pos hW _)]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) (ec G)]
    _ ≤ f U := hmax _ (mem_univ _)
  have hfac (S : Finset W) : f S * (S.card : ℝ) ^ e = (mass G S : ℝ) := by
    by_cases h : S = ∅
    · simp [h, f, mass_empty]
    have hp : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr (nonempty_of_ne_empty h)
    exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos hp e).ne'
  have hU : U.Nonempty := nonempty_iff_ne_empty.mpr fun h => by
    simp [h, f, mass_empty] at hbest
    linarith
  refine ⟨U, f U, card_pos.mpr hU, hbest, (hfac U).symm, ?_⟩
  intro S
  rw [← hfac S]
  exact mul_le_mul_of_nonneg_right (hmax S (mem_univ S)) (by positivity)

/-- Vertices above `k` times the mean degree account for at most half the
mass. If there is even one such vertex, the set is large enough to absorb
the rounding in the block sizes. -/
private lemma light_remainder (G : SimpleGraph W) (U : Finset W) {ρ γ a : ℝ}
    (hρ : 0 ≤ ρ) (he : 0 ≤ 1 + γ) (ha : 0 < a)
    (havg : (mass G U : ℝ) = a * U.card)
    (hm : (mass G U : ℝ) = ρ * (U.card : ℝ) ^ (1 + γ))
    (hmax : ∀ S : Finset W, (mass G S : ℝ) ≤ ρ * (S.card : ℝ) ^ (1 + γ))
    (k : ℕ) (hk0 : 0 < k) (hk : (k : ℝ) * (3 / (k : ℝ)) ^ (1 + γ) ≤ 1 / 2) :
    ∃ L ⊆ U, (mass G U : ℝ) / 2 ≤ mass G L ∧ ∀ v ∈ L, (degIn G U v : ℝ) ≤ k * a := by
  let H := U.filter fun v => (k : ℝ) * a < degIn G U v
  have hHU : H ⊆ U := filter_subset _ _
  have hs : (H.card : ℝ) * ((k : ℝ) * a) ≤ (mass G U : ℝ) := calc
    _ = ∑ _v ∈ H, (k : ℝ) * a := by simp
    _ ≤ ∑ v ∈ H, (degIn G U v : ℝ) := sum_le_sum fun v hv => (mem_filter.mp hv).2.le
    _ ≤ ∑ v ∈ U, (degIn G U v : ℝ) := sum_le_sum_of_subset_of_nonneg hHU (by intros; positivity)
    _ = _ := by rw [mass_eq_sum, Nat.cast_sum]
  have hkr : 0 < (k : ℝ) := by exact_mod_cast hk0
  have hsize : (H.card : ℝ) ≤ (U.card : ℝ) / k := by
    apply (le_div_iff₀ hkr).mpr
    apply le_of_mul_le_mul_right _ ha
    simpa [havg, mul_comm, mul_left_comm, mul_assoc] using hs
  refine ⟨U \ H, sdiff_subset, ?_, ?_⟩
  · by_cases hem : H = ∅
    · rw [hem, sdiff_empty]
      linarith [Nat.cast_nonneg (α := ℝ) (mass G U)]
    have hr1 : 1 ≤ (U.card : ℝ) / k := le_trans
      (by exact_mod_cast one_le_card.mpr (nonempty_of_ne_empty hem)) hsize
    obtain ⟨B, hB, hc⟩ := blocks_of_card_le U k (U.card / k + 1) (Nat.lt_mul_div_succ _ hk0).le
    have hcap (i : Fin k) : ((H ∪ B i).card : ℝ) ≤ (3 / (k : ℝ)) * U.card := by
      have hB' : ((B i).card : ℝ) ≤ (↑(U.card / k) : ℝ) + 1 := by exact_mod_cast hB i
      have hdiv : (↑(U.card / k) : ℝ) ≤ (U.card : ℝ) / k := Nat.cast_div_le
      have hu : ((H ∪ B i).card : ℝ) ≤ (H.card : ℝ) + (B i).card := by
        exact_mod_cast card_union_le H (B i)
      calc
        _ ≤ 3 * ((U.card : ℝ) / k) := by linarith
        _ = _ := by ring
    have hb (i : Fin k) : (mass G (H ∪ B i) : ℝ) ≤ (3 / (k : ℝ)) ^ (1 + γ) * mass G U := calc
      _ ≤ _ := hmax _
      _ ≤ ρ * (((3 / (k : ℝ)) * U.card) ^ (1 + γ)) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (hcap i) he) hρ
      _ = _ := by rw [Real.mul_rpow (by positivity) (by positivity), hm]; ring
    have ht : (∑ i : Fin k, (mass G (H ∪ B i) : ℝ)) ≤ (mass G U : ℝ) / 2 := calc
      _ ≤ ∑ _i : Fin k, (3 / (k : ℝ)) ^ (1 + γ) * mass G U := sum_le_sum fun i _ => hb i
      _ = ((k : ℝ) * (3 / (k : ℝ)) ^ (1 + γ)) * mass G U := by simp [mul_assoc]
      _ ≤ (1 / 2 : ℝ) * mass G U := mul_le_mul_of_nonneg_right hk (by positivity)
      _ = _ := by ring
    have hall : (mass G U : ℝ) ≤ (mass G (U \ H) : ℝ) + ∑ i, (mass G (H ∪ B i) : ℝ) := by
      exact_mod_cast mass_le_cover G U H B hc
    linarith
  · intro v hv
    exact le_of_not_gt fun h => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1, h⟩)

/-- Maximizing the surplus over `2 * t` per vertex implements low-degree
pruning: erasing a vertex of internal degree less than `t` improves it. -/
private lemma dense_core (G : SimpleGraph W) (L : Finset W) {t : ℝ}
    (hL : 2 * t * L.card < (mass G L : ℝ)) :
    ∃ S ⊆ L, S.Nonempty ∧ ∀ v ∈ S, t ≤ (degIn G S v : ℝ) := by
  let f (S : Finset W) : ℝ := (mass G S : ℝ) - 2 * t * S.card
  obtain ⟨S, hmem, hmax⟩ := L.powerset.exists_max_image f L.powerset_nonempty
  have hSL := mem_powerset.mp hmem
  have hp : 0 < f S := (sub_pos.mpr hL).trans_le (hmax L (mem_powerset.mpr Subset.rfl))
  refine ⟨S, hSL, nonempty_iff_ne_empty.mpr (fun h => ?_), ?_⟩
  · simp [h, f, mass_empty] at hp
  · intro v hv
    have herase := hmax (S.erase v) (mem_powerset.mpr ((erase_subset v S).trans hSL))
    have hcard : ((S.erase v).card : ℝ) + 1 = S.card := by exact_mod_cast card_erase_add_one hv
    have hmass : (mass G S : ℝ) ≤ (mass G (S.erase v) : ℝ) + 2 * (degIn G S v : ℝ) := by
      exact_mod_cast mass_le_erase G S v
    dsimp only [f] at herase
    rw [← hcard] at herase
    linarith only [herase, hmass]

/-- Index the induced graph by `Fin`, retaining the ambient vertex of each
index and the exact internal degree computed by filtering the finset. -/
private lemma relabel_set (G : SimpleGraph W) (S : Finset W) :
    ∃ J : SimpleGraph (Fin S.card), J ⊑ G ∧ ∀ i, ∃ v ∈ S, deg J i = degIn G S v := by
  let e := S.equivFin.symm
  let f : Fin S.card ↪ W := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ S))
  let J := G.comap f
  refine ⟨J, ⟨(SimpleGraph.Embedding.comap f G).toCopy⟩, ?_⟩
  intro i
  refine ⟨f i, (e i).property, ?_⟩
  rw [deg, ← J.card_neighborFinset_eq_degree]
  apply card_bij (fun j _ => f j)
  · intro j hj
    simp only [SimpleGraph.mem_neighborFinset] at hj
    exact mem_filter.mpr ⟨(e j).property, hj⟩
  · intro j _ j' _ h
    exact f.injective h
  · intro v hv
    obtain ⟨hvS, hadj⟩ := mem_filter.mp hv
    let j := e.symm ⟨v, hvS⟩
    have hfj : f j = v := congrArg Subtype.val (e.apply_symm_apply ⟨v, hvS⟩)
    refine ⟨j, ?_, hfj⟩
    rw [SimpleGraph.mem_neighborFinset]
    change G.Adj (f i) (f j)
    rwa [hfj]

theorem regularize (γ : ℝ) (h0 : 0 < γ) (h1 : γ < 1) : ∃ K : ℕ, 1 ≤ K ∧
    ∀ M : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ (W : Type) [Fintype W] (G : SimpleGraph W),
    C * (Fintype.card W : ℝ)^(1+γ) < (ec G : ℝ) →
    ∃ (n d : ℕ) (G' : SimpleGraph (Fin n)), G' ⊑ G ∧ 0 < n ∧ M ≤ d ∧
    (M : ℝ) * (n : ℝ)^γ ≤ d ∧ ∀ v, d ≤ deg G' v ∧ deg G' v ≤ K*d := by
  obtain ⟨k, hk0, hk⟩ := choose_blocks h0 h1
  refine ⟨8 * k, by omega, ?_⟩
  intro M
  let C : ℝ := 8 * ((M : ℝ) + 1)
  have hC : 1 ≤ C := by dsimp [C]; linarith [Nat.cast_nonneg (α := ℝ) M]
  refine ⟨C, hC, ?_⟩
  intro W _ G hd
  obtain ⟨U, ρ, hU, hρ, hm, hmax⟩ := dense_maximizer G (zero_le_one.trans hC) hd
  have hn0 : 0 < (U.card : ℝ) := by exact_mod_cast hU
  let a : ℝ := ρ * (U.card : ℝ) ^ γ
  have hρ0 := (zero_le_one.trans hC).trans_lt hρ
  have ha : 0 < a := mul_pos hρ0 (Real.rpow_pos_of_pos hn0 _)
  have havg : (mass G U : ℝ) = a * U.card := by
    rw [hm, Real.rpow_add hn0, Real.rpow_one]
    dsimp only [a]
    ring
  obtain ⟨L, hLU, hL, hlight⟩ := light_remainder G U hρ0.le (by linarith : 0 ≤ 1 + γ)
    ha havg hm hmax k hk0 hk
  have hsize : (L.card : ℝ) ≤ U.card := by exact_mod_cast card_le_card hLU
  have hL' : 2 * (a / 8) * L.card < (mass G L : ℝ) := calc
    _ ≤ 2 * (a / 8) * U.card := mul_le_mul_of_nonneg_left hsize (by positivity)
    _ < (mass G U : ℝ) / 2 := by rw [havg]; linarith only [mul_pos ha hn0]
    _ ≤ _ := hL
  obtain ⟨S, hSL, hS, hdeg⟩ := dense_core G L hL'
  obtain ⟨J, hcopy, hJ⟩ := relabel_set G S
  let d := ⌈a / 8⌉₊
  have hceil : a / 8 ≤ (d : ℝ) := Nat.le_ceil _
  have hSC : (S.card : ℝ) ≤ U.card := by exact_mod_cast card_le_card (hSL.trans hLU)
  have hγ := Real.rpow_le_rpow (Nat.cast_nonneg (α := ℝ) S.card) hSC h0.le
  have hM : 8 * (M : ℝ) ≤ ρ := by dsimp [C] at hρ; linarith
  have hMt : (M : ℝ) * (S.card : ℝ) ^ γ ≤ a / 8 := calc
    _ ≤ (M : ℝ) * (U.card : ℝ) ^ γ := mul_le_mul_of_nonneg_left hγ (Nat.cast_nonneg _)
    _ ≤ a / 8 := by
      dsimp only [a]
      linarith only [mul_le_mul_of_nonneg_right hM (Real.rpow_nonneg hn0.le γ)]
  have hone : 1 ≤ (S.card : ℝ) ^ γ := Real.one_le_rpow (by exact_mod_cast one_le_card.mpr hS) h0.le
  have hMd : (M : ℝ) ≤ d := calc
    _ = (M : ℝ) * 1 := by ring
    _ ≤ (M : ℝ) * (S.card : ℝ) ^ γ := mul_le_mul_of_nonneg_left hone (Nat.cast_nonneg _)
    _ ≤ _ := hMt.trans hceil
  refine ⟨S.card, d, J, hcopy, card_pos.mpr hS, by exact_mod_cast hMd, hMt.trans hceil, ?_⟩
  intro i
  obtain ⟨v, hv, hi⟩ := hJ i
  rw [hi]
  refine ⟨Nat.ceil_le.mpr (hdeg v hv), ?_⟩
  have hhigh : (degIn G S v : ℝ) ≤ (k : ℝ) * a :=
    le_trans (by exact_mod_cast degIn_mono G (hSL.trans hLU) v) (hlight v (hSL hv))
  have hlast : (degIn G S v : ℝ) ≤ (8 * (k : ℝ)) * (d : ℝ) := by
    linarith only [hhigh, mul_le_mul_of_nonneg_left hceil (Nat.cast_nonneg (α := ℝ) k)]
  exact_mod_cast hlast

end Apex571
