import Submission.Basic

/-! # Density regularization for hereditary graph properties -/

namespace Erdos571

open SimpleGraph Finset
open scoped Classical

namespace Regularization

variable {V : Type}

/-- Selecting the `k` heaviest vertices captures at least a `k/n` share of the weight. -/
private lemma heavy_subset [Fintype V] (w : V → ℕ) {k : ℕ} (hk : k ≤ Fintype.card V) :
    ∃ T : Finset V, #T = k ∧ k * (∑ x, w x) ≤ Fintype.card V * ∑ x ∈ T, w x := by
  obtain ⟨T, hT, hmax⟩ := exists_max_image ((univ : Finset V).powersetCard k)
    (fun S => ∑ x ∈ S, w x) (powersetCard_nonempty.mpr (by simpa using hk))
  have hcard := (mem_powersetCard.mp hT).2
  have hswap : ∀ x ∈ Tᶜ, ∀ y ∈ T, w x ≤ w y := by
    intro x hx y hy
    have hx' : x ∉ T.erase y := fun h => mem_compl.mp hx (mem_of_mem_erase h)
    have hm := hmax (insert x (T.erase y)) (mem_powersetCard.mpr ⟨subset_univ _, by
      rw [card_insert_of_notMem hx', card_erase_add_one hy, hcard]⟩)
    rw [sum_insert hx', ← add_sum_erase T w hy] at hm
    exact Nat.le_of_add_le_add_right hm
  have havg : #T * (∑ x ∈ Tᶜ, w x) ≤ #Tᶜ * ∑ y ∈ T, w y := by
    calc
      _ = ∑ x ∈ Tᶜ, #T * w x := mul_sum _ _ _
      _ ≤ ∑ _x ∈ Tᶜ, ∑ y ∈ T, w y := by
        refine sum_le_sum fun x hx => ?_
        simpa using sum_le_sum (s := T) (f := fun _ => w x) (g := w) (hswap x hx)
      _ = _ := by simp
  refine ⟨T, hcard, ?_⟩
  rw [← hcard, ← sum_add_sum_compl T w, ← card_add_card_compl T, mul_add, add_mul]
  exact Nat.add_le_add_left havg _

private abbrev restrictGraph (G : SimpleGraph V) (S : Finset V) : SimpleGraph S :=
  G.induce (S : Set V)

private lemma restrict_prop {P : {W : Type} → SimpleGraph W → Prop} (hp : Hered @P)
    {G : SimpleGraph V} (hG : P G) (S : Finset V) : P (restrictGraph G S) :=
  hp hG ⟨Subtype.val, Subtype.val_injective, fun _ _ h => h⟩

private lemma ng_restrict (G : SimpleGraph V) (S : Finset V) (x : S) :
    #(ng (restrictGraph G S) x) = #(S.filter (G.Adj x)) := by
  rw [ng, card_filter, card_filter]
  exact sum_coe_sort S (fun y => if G.Adj x y then 1 else 0)

/-- Count arcs from `S` to `T`; the sets need not be disjoint. -/
private noncomputable def arcs (G : SimpleGraph V) (S T : Finset V) : ℕ :=
  ∑ x ∈ S, #(T.filter (G.Adj x))

private lemma arcs_comm (G : SimpleGraph V) (S T : Finset V) :
    arcs G S T = arcs G T S := by
  unfold arcs
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  rw [G.adj_comm]

private lemma arcs_mono (G : SimpleGraph V) {S T S' T' : Finset V}
    (hS : S ⊆ S') (hT : T ⊆ T') : arcs G S T ≤ arcs G S' T' := by
  refine le_trans (show arcs G S T ≤ arcs G S T' from ?_) (sum_le_sum_of_subset hS)
  exact sum_le_sum fun x _ => card_le_card (filter_subset_filter _ hT)

private lemma ec_restrict (G : SimpleGraph V) (S : Finset V) :
    ec (restrictGraph G S) = arcs G S S := by
  unfold ec arcs
  simp_rw [ng_restrict]
  exact sum_coe_sort S (fun x => #(S.filter (G.Adj x)))

variable [Fintype V]

/-- Removing `S` loses at most twice the total degree of `S`. -/
private lemma ec_split (G : SimpleGraph V) (S : Finset V) :
    ec G ≤ 2 * arcs G univ S + ec (restrictGraph G Sᶜ) := by
  have hsplit (T : Finset V) : arcs G S T + arcs G Sᶜ T = arcs G univ T :=
    sum_add_sum_compl S _
  rw [ec_restrict, arcs_comm G univ S]
  change arcs G univ univ ≤ _
  rw [← hsplit univ, arcs_comm G Sᶜ univ, ← hsplit Sᶜ]
  have := arcs_mono G (Subset.refl S) (subset_univ Sᶜ)
  omega

private lemma ec_le_card_mul (G : SimpleGraph V) {D : ℕ} (hd : ∀ x, #(ng G x) ≤ D) :
    ec G ≤ Fintype.card V * D := by
  simpa [ec] using sum_le_sum (s := (univ : Finset V)) (f := fun x => #(ng G x))
    (g := fun _ => D) (fun x _ => hd x)

/-- A small set carrying a quarter of the degree sum produces a small dense graph:
add as many vertices as the set has, maximizing the number of arcs into it. -/
private lemma concentrate (G : SimpleGraph V) (he : 0 < ec G) (S : Finset V) {K : ℕ}
    (hsmall : 2 * K * #S ≤ Fintype.card V) (hdense : ec G ≤ 4 * arcs G univ S) :
    ∃ U : Finset V, 0 < #U ∧ K * #U ≤ Fintype.card V ∧
      #U * ec G ≤ 8 * Fintype.card V * ec (restrictGraph G U) := by
  obtain ⟨T, hT, hweight⟩ := heavy_subset (fun x => #(S.filter (G.Adj x))) S.card_le_univ
  have hpos : 0 < #S := by
    by_contra! h
    have hs := card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    simp [arcs, hs, he.ne'] at hdense
  have hcard : #(S ∪ T) ≤ 2 * #S := by
    simpa only [hT, two_mul] using card_union_le S T
  have harcs : arcs G T S ≤ ec (restrictGraph G (S ∪ T)) := by
    rw [ec_restrict]
    exact arcs_mono G subset_union_right subset_union_left
  refine ⟨S ∪ T, hpos.trans_le (card_le_card subset_union_left), ?_, ?_⟩
  · calc
      K * #(S ∪ T) ≤ K * (2 * #S) := Nat.mul_le_mul_left K hcard
      _ = 2 * K * #S := by ring
      _ ≤ _ := hsmall
  · calc
      #(S ∪ T) * ec G ≤ (2 * #S) * (4 * arcs G univ S) := Nat.mul_le_mul hcard hdense
      _ = 8 * (#S * arcs G univ S) := by ring
      _ ≤ 8 * (Fintype.card V * arcs G T S) := Nat.mul_le_mul_left _ hweight
      _ ≤ 8 * (Fintype.card V * ec (restrictGraph G (S ∪ T))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ harcs)
      _ = _ := by rw [mul_assoc]

/-- Using this cutoff, at most `q` degrees can exceed it. -/
private lemma high_card (G : SimpleGraph V) (q : ℕ) :
    #{x | ec G / (q + 1) < #(ng G x)} ≤ q := by
  let D := ec G / (q + 1)
  let S : Finset V := {x | D < #(ng G x)}
  change #S ≤ q
  have hsum : #S * (D + 1) ≤ ec G := by
    calc
      #S * (D + 1) = ∑ _x ∈ S, (D + 1) := by simp
      _ ≤ ∑ x ∈ S, #(ng G x) := sum_le_sum fun _ hx => (mem_filter.mp hx).2
      _ ≤ _ := sum_le_sum_of_subset (subset_univ S)
  by_contra! h
  exact (Nat.lt_mul_div_succ (ec G) (Nat.succ_pos q)).not_ge
    ((Nat.mul_le_mul_right (D + 1) h).trans hsum)

/-- Either the low-degree graph retains half the arcs and has controlled maximum
 degree, or we can reduce vertex count by a factor `K` at bounded cost in density. -/
private lemma degree_split (G : SimpleGraph V) (he : 0 < ec G) (K : ℕ) (hK : 0 < K) :
    (∃ (L : Finset V) (D : ℕ), 0 < #L ∧ (∀ x, #(ng (restrictGraph G L) x) ≤ D) ∧
      #L * D ≤ 4 * K * ec (restrictGraph G L) ∧ ec G ≤ 2 * ec (restrictGraph G L)) ∨
    (∃ U : Finset V, 0 < #U ∧ K * #U ≤ Fintype.card V ∧
      #U * ec G ≤ 8 * Fintype.card V * ec (restrictGraph G U)) := by
  let n := Fintype.card V
  let q := n / (2 * K)
  let D := ec G / (q + 1)
  let S : Finset V := {x | D < #(ng G x)}
  by_cases hgood : ec G ≤ 2 * ec (restrictGraph G Sᶜ)
  · left
    have hdeg : ∀ x, #(ng (restrictGraph G Sᶜ) x) ≤ D := by
      intro x
      rw [ng_restrict]
      have hx : #(ng G x) ≤ D := le_of_not_gt fun h =>
        mem_compl.mp x.property (mem_filter.mpr ⟨mem_univ _, h⟩)
      exact (card_le_card (filter_subset_filter _ (subset_univ Sᶜ))).trans hx
    refine ⟨Sᶜ, D, ?_, hdeg, ?_, hgood⟩
    · have hcap := ec_le_card_mul _ hdeg
      rw [Fintype.card_coe] at hcap
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h, zero_mul] at hcap
      omega
    · have hq : n ≤ 2 * K * (q + 1) := (Nat.lt_mul_div_succ n (by positivity)).le
      calc
        #Sᶜ * D ≤ n * D := Nat.mul_le_mul_right _ Sᶜ.card_le_univ
        _ ≤ 2 * K * (q + 1) * D := Nat.mul_le_mul_right D hq
        _ ≤ 2 * K * ec G := by
          rw [mul_assoc (2 * K)]
          exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
        _ ≤ 2 * K * (2 * ec (restrictGraph G Sᶜ)) := Nat.mul_le_mul_left _ hgood
        _ = _ := by ring
  · right
    have hs : #S ≤ q := high_card G q
    have hsmall : 2 * K * #S ≤ n :=
      (Nat.mul_le_mul_left (2 * K) hs).trans (Nat.mul_div_le _ _)
    apply concentrate G he S hsmall
    have := ec_split G S
    omega

private lemma regular_bound {δ C : ℝ} (hδ : 0 < δ) (hC : 0 < C)
    {m n e d : ℕ} (hm : m ≤ n) (he : e ≤ 2 * (m * d)) (hd : (d : ℝ) ≤ C * (m : ℝ) ^ δ) :
    (e : ℝ) ≤ (n : ℝ) * (2 * C * (n : ℝ) ^ δ) := by
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast hm
  have hd' : (d : ℝ) ≤ C * (n : ℝ) ^ δ :=
    hd.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hmn hδ.le) hC.le)
  calc
    (e : ℝ) ≤ 2 * ((m : ℝ) * d) := by exact_mod_cast he
    _ ≤ 2 * ((n : ℝ) * (C * (n : ℝ) ^ δ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hmn hd' (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (by norm_num)
    _ = _ := by ring

/-- The gain in the power of the vertex count covers the factor eight lost in density. -/
private lemma small_bound {δ C : ℝ} (hδ : 0 < δ) (hC : 0 < C) {K m n e b : ℕ}
    (hK : (8 : ℝ) ≤ (K : ℝ) ^ δ) (hm : 0 < m) (hsize : K * m ≤ n)
    (he : m * e ≤ 8 * n * b) (hb : (b : ℝ) ≤ (m : ℝ) * (C * (m : ℝ) ^ δ)) :
    (e : ℝ) ≤ (n : ℝ) * (C * (n : ℝ) ^ δ) := by
  have hpow : (8 : ℝ) * (m : ℝ) ^ δ ≤ (n : ℝ) ^ δ := by
    calc
      _ ≤ (K : ℝ) ^ δ * (m : ℝ) ^ δ := mul_le_mul_of_nonneg_right hK (by positivity)
      _ = ((K : ℝ) * m) ^ δ := (Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)).symm
      _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hsize) hδ.le
  refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < m by exact_mod_cast hm)
  calc
    (m : ℝ) * e ≤ (8 : ℝ) * n * b := by exact_mod_cast he
    _ ≤ (8 : ℝ) * n * ((m : ℝ) * (C * (m : ℝ) ^ δ)) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = ((m : ℝ) * n * C) * (8 * (m : ℝ) ^ δ) := by ring
    _ ≤ ((m : ℝ) * n * C) * (n : ℝ) ^ δ := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by ring

end Regularization

open Regularization

/-- A density bound for the bounded maximum-to-average degree case extends to
all finite graphs satisfying the hereditary property. -/
theorem regularize {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (P : {W : Type} → SimpleGraph W → Prop) (hp : Hered @P)
    (hb : ∀ M : ℕ, 0 < M → ∃ C : ℝ, 0 < C ∧ ∀ {V : Type} [Fintype V]
      (G : SimpleGraph V) (D : ℕ), P G → 0 < Fintype.card V → (∀ x, #(ng G x) ≤ D) →
      Fintype.card V * D ≤ M * ec G → (D : ℝ) ≤ C * (Fintype.card V : ℝ) ^ δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
      P G → (ec G : ℝ) ≤ C * (Fintype.card V : ℝ) ^ (1 + δ) := by
  obtain ⟨K, hK⟩ := exists_nat_ge ((8 : ℝ) ^ δ⁻¹)
  have hKpow : (8 : ℝ) ≤ (K : ℝ) ^ δ := by
    calc
      (8 : ℝ) = ((8 : ℝ) ^ δ⁻¹) ^ δ := (Real.rpow_inv_rpow (by norm_num) hδ.ne').symm
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hK hδ.le
  have hlarge : 1 < K := by
    have hK1 : (1 : ℝ) ≤ K := (Real.one_le_rpow (by norm_num) (inv_nonneg.mpr hδ.le)).trans hK
    have h8 := hKpow.trans (Real.rpow_le_self_of_one_le hK1 hδ'.le)
    exact_mod_cast lt_of_lt_of_le (by norm_num : (1 : ℝ) < 8) h8
  obtain ⟨C, hC, hreg⟩ := hb (4 * K) (by omega)
  have aux : ∀ n : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
      Fintype.card V = n → P G → (ec G : ℝ) ≤ (n : ℝ) * (2 * C * (n : ℝ) ^ δ) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro V _ G hn hG
      subst n
      by_cases he : ec G = 0
      · rw [he, Nat.cast_zero]
        positivity
      rcases degree_split G (Nat.pos_of_ne_zero he) K (by omega) with
        ⟨L, D, hL, hdeg, hdens, hhalf⟩ | ⟨U, hu, hsize, hcount⟩
      · have hd := hreg (restrictGraph G L) D (restrict_prop hp hG L)
          (by rwa [Fintype.card_coe]) hdeg (by rwa [Fintype.card_coe])
        have hc := ec_le_card_mul _ hdeg
        rw [Fintype.card_coe] at hd hc
        exact regular_bound hδ hC L.card_le_univ (hhalf.trans (Nat.mul_le_mul_left 2 hc)) hd
      · have hlt : #U < Fintype.card V := by
          have : 1 * #U < K * #U := Nat.mul_lt_mul_of_pos_right hlarge hu
          simpa only [one_mul] using this.trans_le hsize
        have hu' := ih #U hlt (restrictGraph G U) (Fintype.card_coe U) (restrict_prop hp hG U)
        exact small_bound hδ (by positivity) hKpow hu hsize hcount hu'
  refine ⟨2 * C, by positivity, ?_⟩
  intro V _ G hG
  rw [Real.rpow_add_of_nonneg (Nat.cast_nonneg _) zero_le_one hδ.le, Real.rpow_one]
  exact (aux _ G rfl hG).trans_eq (by ring)

end Erdos571
