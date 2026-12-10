import Submission.Wire713.ReadyCutTrim

/-! # Pruning and fresh forks for two specified shores -/

open Finset SimpleGraph
open scoped Classical
noncomputable section

namespace Wire713.Clean.ReadyCut

variable {V : Type*} [Fintype V]

private lemma cut_erase_left (G : SimpleGraph V) {A : Finset V} (B : Finset V)
    {x : V} (hx : x ∈ A) : cutCount G (A.erase x) B + (row G B x).card = cutCount G A B :=
  sum_erase_add A _ hx

private lemma pay_one {e small kept weight k k' c D : ℕ} (he : small + c = e)
    (hc : c ≤ D) (hk : k'+1 = k) (hi : small + weight ≤ kept + k'*D) :
    e + weight ≤ kept + k*D := by
  rw [← he, ← hk, Nat.add_mul, Nat.one_mul]
  omega

/-- Alternately prune either shore at vertices of degree below `D`. The estimate
records the sharper accounting that only *removed* vertices pay `D` each. -/
theorem prune (G : SimpleGraph V) (D : ℕ) (A B : Finset V) :
    ∃ A' ⊆ A, ∃ B' ⊆ B,
      (∀ x ∈ A', D ≤ (row G B' x).card) ∧ (∀ y ∈ B', D ≤ (row G A' y).card) ∧
      cutCount G A B + (A'.card + B'.card)*D ≤ cutCount G A' B' + (A.card + B.card)*D := by
  classical
  by_cases hA : ∀ x ∈ A, D ≤ (row G B x).card
  · by_cases hB : ∀ y ∈ B, D ≤ (row G A y).card
    · exact ⟨A, Subset.rfl, B, Subset.rfl, hA, hB, le_rfl⟩
    · push Not at hB
      obtain ⟨y, hy, hc⟩ := hB
      obtain ⟨A', hA', B', hB', ha, hb, he⟩ := prune G D A (B.erase y)
      refine ⟨A', hA', B', hB'.trans (erase_subset _ _), ha, hb, ?_⟩
      have hh := cut_erase_left G A hy
      rw [cut_comm G (B.erase y), cut_comm G B] at hh
      exact pay_one hh hc.le (by have := card_erase_add_one hy; omega) he
  · push Not at hA
    obtain ⟨x, hx, hc⟩ := hA
    obtain ⟨A', hA', B', hB', ha, hb, he⟩ := prune G D (A.erase x) B
    refine ⟨A', hA'.trans (erase_subset _ _), B', hB', ha, hb, ?_⟩
    exact pay_one (cut_erase_left G B hx) hc.le (by have := card_erase_add_one hx; omega) he
termination_by A.card + B.card
decreasing_by
  · exact Nat.add_lt_add_left (card_erase_lt_of_mem hy) _
  · exact Nat.add_lt_add_right (card_erase_lt_of_mem hx) _

/-- More than `Dn` cut edges on disjoint shores suffice for a nonempty core. -/
theorem prune_nonempty (G : SimpleGraph V) (D : ℕ) (A B : Finset V) (hd : Disjoint A B)
    (he : Fintype.card V * D < cutCount G A B) :
    ∃ A' ⊆ A, ∃ B' ⊆ B, A'.Nonempty ∧
      (∀ x ∈ A', D ≤ (row G B' x).card) ∧ (∀ y ∈ B', D ≤ (row G A' y).card) := by
  classical
  obtain ⟨A', hA', B', hB', ha, hb, hkeep⟩ := prune G D A B
  refine ⟨A', hA', B', hB', ?_, ha, hb⟩
  by_contra! hemp
  subst A'
  simp only [cutCount, sum_empty, card_empty, zero_add] at hkeep
  have hn : A.card + B.card ≤ Fintype.card V := by
    rw [← card_union_of_disjoint hd]; exact card_le_univ _
  have := Nat.mul_le_mul_right D hn
  unfold cutCount at he
  omega

/-- A root has at least `D²` two-walks in the restricted cut. Erasing `S` from
the middle shore and `insert x S` from the endpoint shore loses at most
`(2*b+1)*Δ` walks. A surviving endpoint with `k` distinct middles is a fork. -/
theorem fresh_forks (G : SimpleGraph V) (A B : Finset V) (k b D Δ : ℕ)
    (hA : ∀ x ∈ A, D ≤ (row G B x).card) (hB : ∀ y ∈ B, D ≤ (row G A y).card)
    (uA : ∀ x ∈ A, (row G B x).card ≤ Δ) (uB : ∀ y ∈ B, (row G A y).card ≤ Δ)
    (hbudget : Fintype.card V * k + (2*b+1)*Δ < D^2) : Forks G A B k b := by
  classical
  intro x hx S hs
  let R := row G B x
  let T := insert x S
  have hR : R ⊆ B := inter_subset_right
  have hwalk : D^2 ≤ cutCount G R A := by
    rw [pow_two]
    exact (Nat.mul_le_mul_right D (hA x hx)).trans (le_cut G R A D fun y hy => hB y (hR hy))
  have hdrop := drop_cut G R A S T Δ (fun y hy => uB y (hR hy))
    (fun z hz => (card_le_card (row_mono G hR z)).trans (uA z hz))
  have hST : S.card + T.card ≤ 2*b+1 := by
    have hT : T.card ≤ S.card+1 := card_insert_le _ _
    omega
  have hgood : ∃ z ∈ A \ T, k ≤ (row G (R \ S) z).card := by
    by_contra! hbad
    have he := (cut_le G (A \ T) (R \ S) k fun z hz => (hbad z hz).le).trans
      (Nat.mul_le_mul_right k (card_le_univ _))
    rw [cut_comm G (A \ T)] at he
    have := Nat.mul_le_mul_right Δ hST
    omega
  obtain ⟨z, hz, hw⟩ := hgood
  let W := row G (R \ S) z
  obtain ⟨f⟩ : Nonempty (Fin k ↪ W) := Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin, Fintype.card_coe] using hw)
  have hnot : z ∉ insert x S := (mem_sdiff.mp hz).2
  refine ⟨z, (mem_sdiff.mp hz).1, fun h => hnot (mem_insert_of_mem h),
    fun h => hnot (mem_insert.mpr (.inl h)), f.trans (Function.Embedding.subtype _), ?_⟩
  intro i
  have hf : (f i).val ∈ row G (R \ S) z := (f i).property
  have hmid := mem_sdiff.mp (mem_inter.mp hf).2
  exact ⟨hR hmid.1, hmid.2, (G.mem_neighborFinset x _).mp (mem_inter.mp hmid.1).1,
    (G.mem_neighborFinset z _).mp (mem_inter.mp hf).1⟩

/-- Both orientations of the fork lemma use exactly the same core as the stars. -/
theorem ready_of_degrees (G : SimpleGraph V) (A B : Finset V) (r b D Δ : ℕ)
    (hd : Disjoint A B) (hstars : Stars G A B r)
    (hA : ∀ x ∈ A, D ≤ (row G B x).card) (hB : ∀ y ∈ B, D ≤ (row G A y).card)
    (uA : ∀ x ∈ A, (row G B x).card ≤ Δ) (uB : ∀ y ∈ B, (row G A y).card ≤ Δ)
    (hbudget : Fintype.card V * (r+2) + (2*b+1)*Δ < D^2) : Ready G A B r b := by
  have budget (k : ℕ) (hk : k ≤ r+2) : Fintype.card V * k + (2*b+1)*Δ < D^2 :=
    lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left _ hk) _) hbudget
  exact ⟨hd, hstars, fresh_forks G A B 2 b D Δ hA hB uA uB (budget 2 (by omega)),
    fresh_forks G B A r b D Δ hB hA uB uA (budget r (by omega))⟩

end Wire713.Clean.ReadyCut
