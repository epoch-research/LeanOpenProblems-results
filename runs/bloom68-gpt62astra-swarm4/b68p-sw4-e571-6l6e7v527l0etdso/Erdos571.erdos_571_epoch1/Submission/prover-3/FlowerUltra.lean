import Mathlib

namespace Erdos571.Flower

open Filter Function

/-- We use this diagonal argument both for the fields and for the families of petals. -/
lemma uncountable_limit {F : ℕ → Type} [∀ n, Fintype (F n)]
    (U : Ultrafilter ℕ) (hu : (U : Filter ℕ) ≤ atTop)
    (hc : ∀ n, n < Fintype.card (F n)) {K : Type} [Nonempty K]
    (mk : (∀ n, F n) → K) (hs : Surjective mk)
    (he : ∀ u v, mk u = mk v → ∀ᶠ n in U, u n = v n) : Uncountable K := by
  classical
  rw [uncountable_iff_forall_not_surjective]
  intro f hf
  choose z hz using fun j ↦ hs (f j)
  have hex (n : ℕ) : ∃ x : F n, ∀ i : Fin n, z i n ≠ x := by
    by_contra! h
    have h' : Surjective (fun i : Fin n ↦ z i n) := h
    have := Fintype.card_le_of_surjective _ h'
    simpa using (not_le_of_gt (hc n)) (by simpa using this)
  choose x hx using hex
  obtain ⟨i, hi⟩ := hf (mk x)
  have hi' := he (z i) x ((hz i).trans hi)
  obtain ⟨n, hn, heq⟩ := (Filter.Eventually.and ((eventually_gt_atTop i).filter_mono hu) hi').exists
  exact hx n ⟨i,hn⟩ heq

section Fields

variable (U : Ultrafilter ℕ) (F : ℕ → Type) [∀ n, Field (F n)]

def ultraIdeal : Ideal (∀ n, F n) where
  carrier := {f | ∀ᶠ n in U, f n = 0}
  zero_mem' := .of_forall fun _ ↦ rfl
  add_mem' {x y} hx hy := by
    change ∀ᶠ n in U, x n + y n = 0
    filter_upwards [hx, hy] with n h1 h2
    rw [h1, h2, add_zero]
  smul_mem' x y hy := by
    change ∀ᶠ n in U, x n * y n = 0
    filter_upwards [hy] with n h
    rw [h, mul_zero]

instance : (ultraIdeal U F).IsMaximal := by
  classical
  rw [Ideal.isMaximal_iff]
  constructor
  · change ¬ (∀ᶠ n in U, (1 : F n) = 0)
    exact fun h ↦ one_ne_zero h.exists.choose_spec
  · intro J x hx hnx hx'
    change ¬ (∀ᶠ n in U, x n = 0) at hnx
    let y : ∀ n, F n := fun n ↦ (x n)⁻¹
    have h : x * y - 1 ∈ ultraIdeal U F := by
      change ∀ᶠ n in U, x n * (x n)⁻¹ - 1 = 0
      filter_upwards [U.eventually_not.mpr hnx] with n hn
      rw [mul_inv_cancel₀ hn, sub_self]
    simpa using J.sub_mem (J.mul_mem_right y hx') (hx h)

/-- A concrete ultraproduct of fields, presented as a quotient ring. -/
def UltraField := (∀ n, F n) ⧸ ultraIdeal U F

noncomputable instance : Field (UltraField U F) := Ideal.Quotient.field (ultraIdeal U F)

def ultraMap : (∀ n, F n) →+* UltraField U F := Ideal.Quotient.mk _

lemma ultraMap_surj : Surjective (ultraMap U F) := Ideal.Quotient.mk_surjective

@[simp] lemma ultraMap_eq_iff (x y : ∀ n, F n) : ultraMap U F x = ultraMap U F y ↔ ∀ᶠ n in U, x n = y n := by
  refine Iff.trans (Ideal.Quotient.eq (I := ultraIdeal U F)) ?_
  change (∀ᶠ n in U, x n - y n = 0) ↔ _
  exact Filter.eventually_congr (.of_forall fun _ ↦ sub_eq_zero)

instance [∀ n, CharP (F n) 2] : CharP (UltraField U F) 2 :=
  (CharP.charP_iff_prime_eq_zero Nat.prime_two).2 (by
    rw [← map_natCast (ultraMap U F), ← map_zero (ultraMap U F), ultraMap_eq_iff]
    exact .of_forall fun n ↦ (CharP.cast_eq_zero (F n) 2))

lemma uncountable_ultraField (hu : (U : Filter ℕ) ≤ atTop) [∀ n, Fintype (F n)]
    (hc : ∀ n, n < Fintype.card (F n)) : Uncountable (UltraField U F) :=
  uncountable_limit U hu hc _ (ultraMap_surj U F) fun x y ↦ (ultraMap_eq_iff ..).mp

noncomputable def ultraRep (x : UltraField U F) : ∀ n, F n :=
  (ultraMap_surj U F x).choose

@[simp] lemma ultraMap_rep (x : UltraField U F) : ultraMap U F (ultraRep U F x) = x :=
  (ultraMap_surj U F x).choose_spec

end Fields
end Erdos571.Flower
