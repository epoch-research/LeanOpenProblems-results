import FormalConjecturesUtil
/-! # Simultaneously choosing an exceptional-sparse prime for every template label -/
open scoped BigOperators Classical
namespace Erdos138

/-- When a template fiber has at most `L` points, a bad set of labels occupies at most
`L * (number of bad labels occurring)` points of the template. -/
theorem badMass_le_labelCoverage {α : Type*} {k L : ℕ} (w : Fin k → α)
    (b : α → Prop) (hL : ∀ a, (Finset.univ.filter (fun i ↦ w i = a)).card ≤ L) :
    (Finset.univ.filter (fun i ↦ b (w i))).card ≤
      (((Finset.univ.image w).filter b).card) * L := by
  classical
  let S := (Finset.univ.image w).filter b
  have hsub : Finset.univ.filter (fun i ↦ b (w i)) ⊆
      S.biUnion (fun a ↦ Finset.univ.filter (fun i ↦ w i = a)) := by
    intro i hi
    refine Finset.mem_biUnion.mpr ⟨w i, Finset.mem_filter.mpr ⟨?_, (Finset.mem_filter.mp hi).2⟩, by simp⟩
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  exact (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans
    ((Finset.sum_le_sum (fun a (_ : a ∈ S) ↦ hL a)).trans_eq (by simp [S])))

/-- Abstract prime-assignment counting. For each parameter `c` at most `B` pool
entries are bad. If the elementary union-bound budget holds, a table `q` makes fewer
than `t` bad labels appear simultaneously on every word with every parameter. -/
theorem exists_low_bad_hash {α β σ γ : Type*} [Fintype α] [Fintype β]
    [Fintype σ] [Fintype γ] [Nonempty β] {k t : ℕ}
    (w : σ → Fin k → α) (Bad : γ → Finset β) (B : ℕ)
    (hB : ∀ c, (Bad c).card ≤ B)
    (hsize : Fintype.card σ * Fintype.card γ * k ^ t * B ^ t < Fintype.card β ^ t) :
    ∃ q : α → β, ∀ s c, (((Finset.univ.image (w s)).filter (fun a ↦ q a ∈ Bad c)).card) < t := by
  classical
  by_cases hsmall : Fintype.card α < t
  · refine ⟨fun _ ↦ Classical.choice ‹Nonempty β›, ?_⟩
    intro s c
    exact lt_of_le_of_lt (Finset.card_le_univ _) hsmall
  have hten : t ≤ Fintype.card α := Nat.le_of_not_gt hsmall
  let I := σ × γ × (Fin t → Fin k)
  let im (i : I) := Finset.univ.image (fun z ↦ w i.1 (i.2.2 z))
  let E (i : I) : Finset (α → β) :=
    if (im i).card = t then Fintype.piFinset (fun a ↦ if a ∈ im i then Bad i.2.1 else Finset.univ)
    else ∅
  have hcard (i : I) : (E i).card ≤ B ^ t * Fintype.card β ^ (Fintype.card α - t) := by
    dsimp only [E]
    split_ifs with hi
    · rw [Fintype.card_piFinset]
      simp only [apply_ite Finset.card, Finset.card_univ]
      rw [Finset.prod_ite]
      have hfil : Finset.univ.filter (fun a ↦ a ∈ im i) = im i := by ext; simp
      have hnfil : Finset.univ.filter (fun a ↦ a ∉ im i) = (im i)ᶜ := by ext; simp
      simp only [hfil, hnfil, Finset.prod_const, Finset.card_compl, hi]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (hB i.2.1) _)
    · simp
  have hunion : (Finset.univ.biUnion E).card < Fintype.card (α → β) := by
    refine Finset.card_biUnion_le.trans_lt ((Finset.sum_le_sum (fun i _ ↦ hcard i)).trans_lt ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, smul_eq_mul]
    change Fintype.card I * _ < _
    rw [show Fintype.card I = Fintype.card σ * Fintype.card γ * k ^ t by simp [I, mul_assoc]]
    rw [← mul_assoc]
    have hs := Nat.mul_lt_mul_of_pos_right hsize (pow_pos (Fintype.card_pos (α := β)) (Fintype.card α-t))
    simpa only [← pow_add, Nat.add_sub_of_le hten] using hs
  obtain ⟨q, _, hq⟩ := Finset.exists_mem_notMem_of_card_lt_card (t := Finset.univ) (by simpa only [Finset.card_univ] using hunion)
  refine ⟨q, ?_⟩
  intro s c
  by_contra! hb
  obtain ⟨T, hT, hcardT⟩ := Finset.exists_subset_card_eq hb
  have htc : Fintype.card T = t := (Fintype.card_coe T).trans hcardT
  let e := (Fintype.equivFinOfCardEq htc).symm
  have hhit (z : Fin t) : ∃ i : Fin k, w s i = (e z).val := by
    simpa only [Finset.mem_image, Finset.mem_univ, true_and] using
      (Finset.mem_filter.mp (hT (e z).property)).1
  choose g hg using hhit
  let i : I := (s,c,g)
  have him : im i = T := by
    ext a
    constructor
    · rintro ha
      obtain ⟨z,_,hz⟩ := Finset.mem_image.mp ha
      exact hz ▸ hg z ▸ (e z).property
    · intro ha
      obtain ⟨z,hz⟩ := e.surjective ⟨a,ha⟩
      exact Finset.mem_image.mpr ⟨z, Finset.mem_univ _, (hg z).trans (congrArg Subtype.val hz)⟩
  refine hq (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ?_⟩)
  simp only [E, him, hcardT, if_true]
  apply Fintype.mem_piFinset.mpr
  intro a
  split_ifs with ha
  · exact (Finset.mem_filter.mp (hT ha)).2
  · exact Finset.mem_univ _

/-- Direct version for a finite list of templates and a prescribed prime pool.
The pool can be e.g. `PrimePool.pool D k`, with `hBad` from `PrimePool.pool_bad_le_log2`.
For a template with all fibers of size at most `L`, the total time in exceptional cells
is at most `(t-1)*L`; all `1≤C≤Cmax` are controlled at once. -/
theorem assign_sparse_divisors {α : Type*} [Fintype α] {k t Cmax : ℕ}
    (W : Finset (Fin k → α)) (P : Finset ℕ) (hne : P.Nonempty) (B : ℕ)
    (hBad : ∀ c, 0 < c → c ≤ Cmax → (P.filter (fun p ↦ p ∣ c)).card ≤ B)
    (hsize : W.card * Cmax * k ^ t * B ^ t < P.card ^ t) :
    ∃ q : α → ℕ, (∀ a, q a ∈ P) ∧ ∀ w ∈ W, ∀ c, 0 < c → c ≤ Cmax →
      ∀ L, (∀ a, (Finset.univ.filter (fun i : Fin k ↦ w i = a)).card ≤ L) →
        (Finset.univ.filter (fun i : Fin k ↦ q (w i) ∣ c)).card ≤ (t-1) * L := by
  classical
  let Bad (j : Fin Cmax) : Finset P := Finset.univ.filter (fun p : P ↦ p.val ∣ j.val+1)
  have hB (j : Fin Cmax) : (Bad j).card ≤ B := by
    have h : (Bad j).image Subtype.val = P.filter (fun p ↦ p ∣ j.val+1) := by
      ext x
      simp [Bad, and_comm]
    have h' := congrArg Finset.card h
    rw [Finset.card_image_of_injective _ Subtype.val_injective] at h'
    exact h' ▸ hBad _ (by omega) (by omega)
  let : Nonempty P := hne.to_subtype
  obtain ⟨q,hq⟩ := exists_low_bad_hash (α := α) (β := P) (σ := W) (γ := Fin Cmax) (k := k)
    (t := t) (fun s ↦ s.val) Bad B hB (by simpa using hsize)
  refine ⟨fun a ↦ (q a).val, fun a ↦ (q a).property, ?_⟩
  intro w hw c hc hcm L hL
  let j : Fin Cmax := ⟨c-1, by omega⟩
  have hj : j.val + 1 = c := by dsimp [j]; omega
  have hf := hq ⟨w,hw⟩ j
  simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, hj] at hf
  have hbad : (((Finset.univ.image w).filter (fun a ↦ (q a).val ∣ c)).card) ≤ t-1 := Nat.le_sub_one_of_lt hf
  calc
    _ ≤ _ := by
      convert badMass_le_labelCoverage w (fun a ↦ (q a).val ∣ c) hL using 2
      · ext; simp
      · congr 1; ext; simp
    _ ≤ _ := Nat.mul_le_mul_right L hbad

end Erdos138
