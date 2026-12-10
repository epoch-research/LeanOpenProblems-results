import Mathlib

/-! Varying-field ultraproduct over an ultrafilter finer than `atTop`, as
an ideal quotient, with a ring hom from the ring of dependent sequences. -/

open Filter Function Set

namespace Erdos571.Ultra

noncomputable section

def U : Ultrafilter ℕ := Ultrafilter.of atTop

lemma U_le_atTop : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _

variable (K : ℕ → Type*) [∀ i, Field (K i)]

def zeroIdeal : Ideal ((i : ℕ) → K i) where
  carrier := {f | ∀ᶠ i in (U : Filter ℕ), f i = 0}
  add_mem' := by
    intro f g hf hg
    exact (hf.and hg).mono fun i hi ↦ by simp [hi.1, hi.2]
  zero_mem' := Eventually.of_forall fun _ ↦ rfl
  smul_mem' := by
    intro f g hg
    exact hg.mono fun i h ↦ by simp [smul_eq_mul, h]

/-- The ultraproduct of a sequence of fields. -/
abbrev FieldProd := (∀ i : ℕ, K i) ⧸ zeroIdeal K


def mk : (∀ i : ℕ, K i) →+* FieldProd K := Ideal.Quotient.mk _

lemma mk_surjective : Surjective (mk K) := Ideal.Quotient.mk_surjective

@[simp]
lemma mk_eq_mk {x y : ∀ i : ℕ, K i} : mk K x = mk K y ↔ ∀ᶠ i in (U : Filter ℕ), x i = y i := by
  rw [mk, Ideal.Quotient.mk_eq_mk_iff_sub_mem]
  change (∀ᶠ i in (U : Filter ℕ), x i - y i = 0) ↔ _
  simp only [sub_eq_zero]

lemma mk_ne_mk {x y : ∀ i : ℕ, K i} : mk K x ≠ mk K y ↔ ∀ᶠ i in (U : Filter ℕ), x i ≠ y i := by
  exact (mk_eq_mk K).not.trans Ultrafilter.eventually_not.symm

instance : Field (FieldProd K) := IsField.toField {
  exists_pair_ne := ⟨mk K 0, mk K 1, (mk_ne_mk _).2 <| .of_forall fun _ ↦ zero_ne_one⟩
  mul_comm := mul_comm
  mul_inv_cancel := by
    intro x hx
    obtain ⟨a,rfl⟩ := mk_surjective K x
    have ha : ∀ᶠ i in (U : Filter ℕ), a i ≠ 0 := (mk_ne_mk _).1 (by simpa using hx : mk K a ≠ mk K 0)
    refine ⟨mk K (fun i ↦ (a i)⁻¹), ?_⟩
    rw [← map_mul, ← (mk K).map_one]
    apply (mk_eq_mk _).2
    exact ha.mono fun i hi ↦ mul_inv_cancel₀ hi
}

instance {p : ℕ} [∀ i, CharP (K i) p] : CharP (FieldProd K) p where
  cast_eq_zero_iff n := by
    rw [← map_natCast (mk K), ← (mk K).map_zero, mk_eq_mk]
    change (∀ᶠ i in (U : Filter ℕ), (n : K i) = 0) ↔ _
    simp only [CharP.cast_eq_zero_iff _ p, eventually_const]

abbrev Cantor := ℕ → Bool
abbrev Pref (i : ℕ) := Fin i → Bool

def pre (i : ℕ) (c : Cantor) : Pref i := fun j ↦ c j

lemma pre_ne {x y : Cantor} (h : x ≠ y) : ∀ᶠ i in (U : Filter ℕ), pre i x ≠ pre i y := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  exact U_le_atTop <| (eventually_gt_atTop j).mono fun i hi he ↦
    hj <| congr_fun he ⟨j,hi⟩

instance instUncountableCantor : Uncountable Cantor := by
  rw [uncountable_iff_forall_not_surjective]
  intro f hf
  obtain ⟨i, hi⟩ := hf (fun j ↦ !(f j j))
  simpa using congr_fun hi i

lemma uncountable_of_prefix (e : (i : ℕ) → Pref i ↪ K i) : Uncountable (FieldProd K) := by
  apply Function.Injective.uncountable (f := fun c : Cantor ↦ mk K (fun i ↦ e i (pre i c)))
  intro x y hxy
  by_contra! hne
  exact (mk_ne_mk _).2 ((pre_ne hne).mono fun i hi ↦ (e i).injective.ne hi) hxy

lemma uncountable_of_card [∀ i, Fintype (K i)] (h : ∀ i : ℕ, 2^i ≤ Fintype.card (K i)) :
    Uncountable (FieldProd K) := by
  apply uncountable_of_prefix
  intro i
  apply Classical.choice
  apply Function.Embedding.nonempty_of_card_le
  simpa [Pref, Fintype.card_fun] using h i

end

end Erdos571.Ultra
