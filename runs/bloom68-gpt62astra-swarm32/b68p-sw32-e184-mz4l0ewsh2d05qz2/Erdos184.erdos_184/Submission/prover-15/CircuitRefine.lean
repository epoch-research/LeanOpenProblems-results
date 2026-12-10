import FormalConjecturesUtil

/-! Finite circuit splittings with an upper bound on the increase of the number of descents. -/
noncomputable section
namespace Erdos184Aux
open Equiv Equiv.Perm Finset
open scoped Classical

abbrev Circuits {E : Type*} (σ : Perm E) := Quotient (SameCycle.setoid σ)

def circuitCount {E : Type*} (σ : Perm E) : ℕ := Nat.card (Circuits σ)

def windingCount {E V : Type*} [Fintype E] (a b : E → V) (rank : V → V → ℕ) (σ : Perm E) : ℕ :=
  (univ.filter (fun e => rank (b e) (b (σ e)) ≤ rank (b e) (a e))).card

private lemma swap_splits {E : Type*} [Fintype E] [DecidableEq E]
    (σ : Perm E) {x y : E} (hxy : x ≠ y) (hsc : σ.SameCycle x y) :
    circuitCount σ < circuitCount (σ * swap x y) := by
  classical
  let τ := σ * swap x y
  obtain hex := hsc.exists_nat_pow_eq
  let k := Nat.find hex
  have hk : (σ^k) x = y := Nat.find_spec hex
  have hkpos : 0 < k := by
    by_contra! h
    simp [show k = 0 by omega, hxy] at hk
  let S : Set E := {z | ∃ i : ℕ, 0 < i ∧ i ≤ k ∧ (σ ^ i) x = z}
  have hyS : y ∈ S := ⟨k, hkpos, le_rfl, hk⟩
  have hxS : x ∉ S := by
    rintro ⟨i, hi, hik, he⟩
    have he' : (σ ^ (k-i)) x = y := by
      rw [← he, ← mul_apply, ← pow_add, Nat.sub_add_cancel hik, hk]
    have h := Nat.find_min' hex he'
    change k ≤ k - i at h
    omega
  have hτS : ∀ z ∈ S, τ z ∈ S := by
    intro z hz
    have hx : z ≠ x := by rintro rfl; exact hxS hz
    by_cases hy : z = y
    · subst z
      refine ⟨1, by decide, by omega, ?_⟩
      simp [τ]
    · obtain ⟨i, hi, hik, rfl⟩ := hz
      refine ⟨i+1, by omega, ?_, ?_⟩
      · by_contra! h
        exact hy (by simpa [show i = k by omega] using hk)
      · simp [τ, Equiv.swap_apply_of_ne_of_ne hx hy, pow_succ']
  have hsep : ¬τ.SameCycle y x := by
    intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    apply hxS
    rw [← hn]
    clear hn
    induction n with
    | zero => simpa using hyS
    | succ n ihn => simpa only [pow_succ', mul_apply] using hτS _ ihn
  have hstep (z : E) : σ.SameCycle z (τ z) := by
    change σ.SameCycle z (σ ((swap x y) z))
    rw [sameCycle_apply_right]
    by_cases hx : z = x
    · simpa [hx] using hsc
    by_cases hy : z = y
    · simpa [hy] using hsc.symm
    · simpa [Equiv.swap_apply_of_ne_of_ne hx hy] using SameCycle.refl σ z
  have href (s t : E) (hst : τ.SameCycle s t) : σ.SameCycle s t := by
    obtain ⟨n, rfl⟩ := hst.exists_nat_pow_eq
    clear hst
    induction n with
    | zero => simpa using SameCycle.refl σ s
    | succ n ihn => simpa only [pow_succ', mul_apply] using ihn.trans (hstep _)
  let π : Circuits τ → Circuits σ := Quotient.map id href
  change Nat.card (Circuits σ) < Nat.card (Circuits τ)
  simp only [Nat.card_eq_fintype_card]
  apply Fintype.card_lt_of_surjective_not_injective π (Quotient.map_surjective href Function.surjective_id)
  intro h
  apply hsep
  apply Quotient.exact (s := SameCycle.setoid τ)
  apply h
  apply Quotient.sound (s := SameCycle.setoid σ)
  exact hsc.symm

private lemma winding_swap_le {E V : Type*} [Fintype E] [DecidableEq E]
    (a b : E → V) (rank : V → V → ℕ) (σ : Perm E) (x y : E)
    (hxy : x ≠ y) (he : b x = b y) :
    windingCount a b rank (σ * swap x y) ≤ windingCount a b rank σ + 1 := by
  classical
  let τ := σ * swap x y
  let w (p : Perm E) (z : E) : ℕ := if rank (b z) (b (p z)) ≤ rank (b z) (a z) then 1 else 0
  have hW (p : Perm E) : windingCount a b rank p = ∑ e, w p e := by
    simp [windingCount, w]
  let S := (univ.erase x).erase y
  have hsplit (p : Perm E) : windingCount a b rank p = (∑ e ∈ S, w p e) + w p y + w p x := by
    have hy : y ∈ (univ : Finset E).erase x := by simp [Ne.symm hxy]
    rw [hW, ← Finset.sum_erase_add univ (w p) (mem_univ x), ← Finset.sum_erase_add _ (w p) hy]
  have hS : (∑ e ∈ S, w τ e) = ∑ e ∈ S, w σ e := by
    refine Finset.sum_congr rfl (fun e h ↦ ?_)
    have hx : e ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1
    have hy : e ≠ y := (Finset.mem_erase.mp h).1
    simp [τ, w, swap_apply_of_ne_of_ne hx hy]
  have hw : w τ y + w τ x ≤ w σ y + w σ x + 1 := by
    simp only [w, τ, mul_apply, swap_apply_left, swap_apply_right, he]
    split_ifs <;> omega
  change windingCount a b rank τ ≤ _
  rw [hsplit, hsplit, hS]
  omega

/-- Split every circuit at repeated vertices. The excess of the winding count over
    the number of circuits cannot increase. -/
theorem refine_circuits {E V : Type*} [Fintype E]
    (a b : E → V) (rank : V → V → ℕ) (σ : Perm E) (hconn : ∀ e, b e = a (σ e)) :
    ∃ τ : Perm E, (∀ e, b e = a (τ e)) ∧ (∀ x y, τ.SameCycle x y → b x = b y → x = y) ∧
      windingCount a b rank τ + circuitCount σ ≤ windingCount a b rank σ + circuitCount τ := by
  classical
  let S := univ.filter (fun p : Perm E => (∀ e, b e = a (p e)) ∧
    windingCount a b rank p + circuitCount σ ≤ windingCount a b rank σ + circuitCount p)
  have hσ : σ ∈ S := Finset.mem_filter.mpr ⟨mem_univ _, hconn, le_rfl⟩
  obtain ⟨τ, hτ, hmax⟩ := Finset.exists_max_image S circuitCount ⟨σ, hσ⟩
  obtain ⟨hp, hw⟩ := (mem_filter.mp hτ).2
  refine ⟨τ, hp, ?_, hw⟩
  intro x y hsc he
  by_contra h
  have hsplit := swap_splits τ h hsc
  have hinc := winding_swap_le a b rank τ x y h he
  apply (not_le_of_gt hsplit) (hmax _ _)
  refine Finset.mem_filter.mpr ⟨mem_univ _, ?_, by omega⟩
  intro z
  rw [mul_apply, ← hp]
  by_cases hx : z = x
  · simpa [hx] using he
  by_cases hy : z = y
  · simpa [hy] using he.symm
  · simp [swap_apply_of_ne_of_ne hx hy]

end Erdos184Aux
