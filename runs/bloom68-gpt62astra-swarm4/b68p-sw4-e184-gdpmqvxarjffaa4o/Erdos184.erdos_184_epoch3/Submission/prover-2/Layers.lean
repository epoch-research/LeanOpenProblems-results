import Submission.DenseAPI

/-! # Growing layers from the closed neighborhood of a root -/

namespace Erdos184.Dense

variable {V : Type*}

open scoped Classical in
/-- The vertices outside `B` that already have enough neighbors in it. -/
private noncomputable def additions (G : SimpleGraph V) (C B : Finset V) (p : ℕ) : Finset V :=
  (C \ B).filter (fun v => p ≤ (nb G B v).card)

open scoped Classical in
private theorem nb_card_le_add_outside (G : SimpleGraph V) (C B : Finset V) (v : V) :
    (nb G C v).card ≤ (nb G B v).card + (C \ B).card := by
  have hsub : nb G C v ⊆ nb G B v ∪ (C \ B) := by
    intro w hw
    obtain ⟨hwC, hvw⟩ := Finset.mem_filter.mp hw
    by_cases hwB : w ∈ B
    · exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨hwB, hvw⟩))
    · exact Finset.mem_union.mpr (.inr (Finset.mem_sdiff.mpr ⟨hwC, hwB⟩))
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

open scoped Classical in
/-- Charge up to `p` edges to every outside vertex and up to `B.card` extra edges
only to vertices that can enter the next layer. -/
private theorem cutCount_le_additions (G : SimpleGraph V) (C B : Finset V) (p : ℕ) :
    cutCount G C B ≤ (additions G C B p).card * B.card + (C \ B).card * p := by
  let f (v : V) := (nb G B v).card
  change (∑ v ∈ C \ B, f v) ≤ _
  calc
    _ ≤ ∑ v ∈ C \ B, ((if p ≤ f v then B.card else 0) + p) := by
      apply Finset.sum_le_sum
      intro v _
      by_cases hv : p ≤ f v
      · rw [if_pos hv]
        have h : f v ≤ B.card := Finset.card_filter_le _ _
        omega
      · rw [if_neg hv]
        omega
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter (fun v => p ≤ f v) (fun _ => B.card)]
      simp [additions, f]

open scoped Classical in
/-- Unless the next step fills the cluster, it gains at least `g` vertices. -/
private theorem additions_progress (G : SimpleGraph V) (C B : Finset V) (n d s p g : ℕ)
    (hBC : B ⊆ C) (hdz : d ≤ B.card) (hn : C.card ≤ n)
    (hd : ∀ v ∈ C, d ≤ (nb G C v).card)
    (hex : s * min B.card (C \ B).card ≤ cutCount G C B)
    (hs : 0 < s) (hsd : s ≤ d) (hpg : 4 * n * g ≤ s ^ 2)
    (hp : 2 * n * p ≤ d * s) (hp' : 2 * p ≤ d) :
    B ∪ additions G C B p = C ∨ g ≤ (additions G C B p).card := by
  let b := (C \ B).card
  by_cases hsmall : 2 * b < s
  · left
    have hall (v) (hv : v ∈ C \ B) : p ≤ (nb G B v).card := by
      have h₁ := hd v (Finset.mem_sdiff.mp hv).1
      have h₂ : (nb G C v).card ≤ (nb G B v).card + b := nb_card_le_add_outside G C B v
      omega
    have hfull : additions G C B p = C \ B := Finset.filter_true_of_mem hall
    rw [hfull, Finset.union_sdiff_of_subset hBC]
  · right
    let z := B.card
    let a := (additions G C B p).card
    change d ≤ z at hdz
    change g ≤ a
    have hzn : z ≤ n := (Finset.card_le_card hBC).trans hn
    have hbn : b ≤ n := (Finset.card_le_card (Finset.sdiff_subset : C \ B ⊆ C)).trans hn
    have hnpos : 0 < n := by omega
    have hps : 2 * p ≤ s := Nat.le_of_mul_le_mul_left (c := n) (calc
      n * (2 * p) = 2 * n * p := by ac_rfl
      _ ≤ d * s := hp
      _ ≤ n * s := Nat.mul_le_mul_right _ (hdz.trans hzn)) hnpos
    have hweak : 2 * (b * p) ≤ s * min z b := by
      rw [mul_min]
      apply le_min
      · calc
          _ = (2 * b) * p := by ac_rfl
          _ ≤ (2 * n) * p := Nat.mul_le_mul_right _ (by omega)
          _ ≤ d * s := hp
          _ ≤ z * s := Nat.mul_le_mul_right _ hdz
          _ = _ := Nat.mul_comm ..
      · calc
          _ = b * (2 * p) := by ac_rfl
          _ ≤ b * s := Nat.mul_le_mul_left _ hps
          _ = _ := Nat.mul_comm ..
    have hcut : s * min z b ≤ a * z + b * p := hex.trans (cutCount_le_additions G C B p)
    have hstrong : s * min z b ≤ 2 * (a * z) := by omega
    have hmin : s ≤ 2 * min z b := by omega
    have h4 : 4 * (g * n) ≤ 4 * (a * n) := calc
      _ = 4 * n * g := by ac_rfl
      _ ≤ s ^ 2 := hpg
      _ = s * s := pow_two s
      _ ≤ s * (2 * min z b) := Nat.mul_le_mul_left _ hmin
      _ = 2 * (s * min z b) := by ac_rfl
      _ ≤ 2 * (2 * (a * z)) := Nat.mul_le_mul_left _ hstrong
      _ = 4 * (a * z) := by omega
      _ ≤ 4 * (a * n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hzn)
    exact Nat.le_of_mul_le_mul_right (c := n) (by omega) hnpos

/-- Keep all previous ranks, and give the newly reached vertices the next rank. -/
private theorem extend_layer {G : SimpleGraph V} {B D : Finset V} {r : V} {i p : ℕ}
    {rank : V → ℕ} (hl : Layered G B r i p rank) (hBD : B ⊆ D)
    (hnew : ∀ v ∈ D, v ∉ B → p ≤ (nb G B v).card) :
    ∃ rank' : V → ℕ, Layered G D r (i + 1) p rank' := by
  classical
  let R (v : V) := if v ∈ B then rank v else i + 1
  have hold (v) (hv : v ∈ B) : R v = rank v := if_pos hv
  have hfresh (v) (hv : v ∉ B) : R v = i + 1 := if_neg hv
  refine ⟨R, ?_, ?_, ?_⟩
  · intro v _
    by_cases hvB : v ∈ B
    · rw [hold v hvB]
      exact Nat.le_succ_of_le (hl.bounded v hvB)
    · exact (hfresh v hvB).le
  · intro v _ hz
    by_cases hvB : v ∈ B
    · exact hl.near v hvB ((hold v hvB).symm.trans hz)
    · rw [hfresh v hvB] at hz
      omega
  · intro v hv hpos
    by_cases hvB : v ∈ B
    · rw [hold v hvB] at hpos
      apply (hl.many v hvB hpos).trans (Finset.card_le_card ?_)
      intro w hw
      obtain ⟨hwn, hlt⟩ := Finset.mem_filter.mp hw
      obtain ⟨hwB, hvw⟩ := Finset.mem_filter.mp hwn
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hBD hwB, hvw⟩, by
        rwa [hold w hwB, hold v hvB]⟩
    · apply (hnew v hv hvB).trans (Finset.card_le_card ?_)
      intro w hw
      obtain ⟨hwB, hvw⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hBD hwB, hvw⟩, by
        rw [hold w hwB, hfresh v hvB]
        exact Nat.lt_succ_of_le (hl.bounded w hwB)⟩

open scoped Classical in
/-- The closed neighborhood of `r` grows to cover `C` in at most `ℓ` steps,
with at least `p` choices to descend from every vertex of positive rank. -/
theorem exists_layers [Fintype V] (G : SimpleGraph V) (C : Finset V) (r : V) (hr : r ∈ C)
    (n d s p g ℓ : ℕ) (hn : C.card ≤ n) (hd : ∀ v ∈ C, d ≤ (nb G C v).card)
    (hex : ∀ B ⊆ C, s * min B.card (C \ B).card ≤ cutCount G C B)
    (hs : 0 < s) (hsd : s ≤ d) (hg : 0 < g) (hpg : 4 * n * g ≤ s ^ 2)
    (hp : 2 * n * p ≤ d * s) (hp' : 2 * p ≤ d) (hℓ : n ≤ ℓ * g) :
    ∃ rank : V → ℕ, Layered G C r ℓ p rank := by
  -- Until the cluster is full, each stage accounts for another block of `g` vertices.
  have stage (i : ℕ) : ∃ B : Finset V, B ⊆ C ∧ d ≤ B.card ∧ (B = C ∨ i ≤ B.card / g) ∧
      ∃ rank : V → ℕ, Layered G B r i p rank := by
    induction i with
    | zero =>
      let B := insert r (nb G C r)
      have hBC : B ⊆ C := Finset.insert_subset hr (Finset.filter_subset _ _)
      have hdB : d ≤ B.card := (hd r hr).trans (Finset.card_le_card (Finset.subset_insert _ _))
      refine ⟨B, hBC, hdB, Or.inr (by simp), fun _ => 0, ?_, ?_, ?_⟩
      · intro _ _
        exact le_rfl
      · intro v hv _
        rcases Finset.mem_insert.mp hv with h | h
        · exact Or.inl h
        · exact Or.inr (Finset.mem_filter.mp h).2.symm
      · intro _ _ hpos
        exact (Nat.lt_irrefl 0 hpos).elim
    | succ i ih =>
      obtain ⟨B, hBC, hdB, hcard, rank, hl⟩ := ih
      let A := additions G C B p
      let D := B ∪ A
      have hAout : A ⊆ C \ B := Finset.filter_subset _ _
      have hBD : B ⊆ D := Finset.subset_union_left
      have hDC : D ⊆ C := Finset.union_subset hBC (fun _ hw => (Finset.mem_sdiff.mp (hAout hw)).1)
      have hnew (v) (hv : v ∈ D) (hvB : v ∉ B) : p ≤ (nb G B v).card := by
        have hvA : v ∈ A := (Finset.mem_union.mp hv).resolve_left hvB
        exact (Finset.mem_filter.mp hvA).2
      obtain ⟨rank', hl'⟩ := extend_layer hl hBD hnew
      refine ⟨D, hDC, hdB.trans (Finset.card_le_card hBD), ?_, rank', hl'⟩
      rcases hcard with heq | hsize
      · left
        apply Finset.Subset.antisymm hDC
        rwa [← heq]
      · rcases additions_progress G C B n d s p g hBC hdB hn hd (hex B hBC)
            hs hsd hpg hp hp' with hfull | hA
        · exact Or.inl hfull
        · right
          have hdis : Disjoint B A := Finset.disjoint_left.mpr fun _ hwB hwA =>
            (Finset.mem_sdiff.mp (hAout hwA)).2 hwB
          apply (Nat.le_div_iff_mul_le hg).2
          change i.succ * g ≤ (B ∪ A).card
          rw [Nat.succ_mul, Finset.card_union_of_disjoint hdis]
          exact Nat.add_le_add ((Nat.le_div_iff_mul_le hg).1 hsize) hA
  obtain ⟨B, hBC, _, hcard, rank, hl⟩ := stage ℓ
  have heq : B = C := hcard.elim id fun hsize =>
    Finset.eq_of_subset_of_card_le hBC (hn.trans (hℓ.trans ((Nat.le_div_iff_mul_le hg).1 hsize)))
  exact ⟨rank, heq ▸ hl⟩

end Erdos184.Dense
