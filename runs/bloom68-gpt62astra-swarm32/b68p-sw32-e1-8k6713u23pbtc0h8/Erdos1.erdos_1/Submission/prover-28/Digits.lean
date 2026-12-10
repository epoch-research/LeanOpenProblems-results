import FormalConjecturesUtil

/-! # Binary digit transfer

A bounded integral linear form that is injective against all coefficient differences
of magnitude less than `2^k` gives a sum-distinct set by taking binary multiples of
its coefficients.
-/

namespace ErdosOne

open Finset

/-- Quantitative conclusion needed from the construction of short-relation-free rows. -/
def SmallRows : Prop :=
  ∀ C > (0 : ℝ), ∃ (d k : ℕ) (a : Fin (d+1) → ℤ), 0 < k ∧
    (∀ i, ((a i).natAbs : ℝ) ≤ C * (2:ℝ)^(d*k)) ∧
    ∀ z : Fin (d+1) → ℤ, (∀ i, (z i).natAbs < 2^k) →
      (∑ i, z i * a i) = 0 → ∀ i, z i = 0

private def digitRow {n k : ℕ} (s : Finset (Fin n × Fin k)) (i : Fin n) : Finset (Fin k) :=
  univ.filter fun j => (i,j) ∈ s

private def rowNumber {n k : ℕ} (s : Finset (Fin n × Fin k)) (i : Fin n) : ℕ :=
  ∑ j ∈ digitRow s i, 2^j.val

private lemma rowNumber_lt {n k : ℕ} (s : Finset (Fin n × Fin k)) (i : Fin n) :
    rowNumber s i < 2^k := by
  let u := (digitRow s i).map Fin.valEmbedding
  have eq : rowNumber s i = ∑ j ∈ u, 2^j := by simp [u, rowNumber]
  rw [eq]
  apply Nat.geomSum_lt (by decide : 2 ≤ 2)
  intro j hj
  obtain ⟨x, _, rfl⟩ := mem_map.mp hj
  exact x.isLt

private lemma rowNumber_inj {n k : ℕ} {s t : Finset (Fin n × Fin k)}
    (h : ∀ i, rowNumber s i = rowNumber t i) : s = t := by
  ext ⟨i,j⟩
  have hi : (digitRow s i).map Fin.valEmbedding = (digitRow t i).map Fin.valEmbedding := by
    apply geomSum_injective (le_refl 2)
    simpa [rowNumber] using h i
  have hh := map_injective Fin.valEmbedding hi
  simpa [digitRow] using (show j ∈ digitRow s i ↔ j ∈ digitRow t i by rw [hh])

private lemma sum_weights_by_row {n k : ℕ} (s : Finset (Fin n × Fin k)) (b : Fin n → ℕ) :
    (∑ p ∈ s, 2^p.2.val * b p.1) = ∑ i, rowNumber s i * b i := by
  classical
  have hsum : (∑ p ∈ s, 2^p.2.val * b p.1) =
      ∑ p : Fin n × Fin k, if p ∈ s then 2^p.2.val * b p.1 else 0 := by
    rw [← sum_filter]
    simp
  rw [hsum, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  simp only [rowNumber, digitRow, sum_mul, sum_filter, ite_mul, zero_mul]

private lemma digits_injective {n k : ℕ} (a : Fin n → ℤ)
    (short : ∀ z : Fin n → ℤ, (∀ i, (z i).natAbs < 2^k) →
      (∑ i, z i * a i) = 0 → ∀ i, z i = 0) :
    Function.Injective fun s : Finset (Fin n × Fin k) => s.sum fun p => 2^p.2.val * (a p.1).natAbs := by
  classical
  intro s t eq
  change (∑ p ∈ s, 2^p.2.val * (a p.1).natAbs) = ∑ p ∈ t, 2^p.2.val * (a p.1).natAbs at eq
  rw [sum_weights_by_row s (fun i => (a i).natAbs), sum_weights_by_row t (fun i => (a i).natAbs)] at eq
  let b := fun i => (rowNumber s i : ℤ) - rowNumber t i
  let z := fun i => if 0 ≤ a i then b i else -(b i)
  have hs : ∀ i, (z i).natAbs < 2^k := by
    intro i
    have h1 := rowNumber_lt s i
    have h2 := rowNumber_lt t i
    have hb : (b i).natAbs < 2^k := by
      dsimp [b]
      omega
    by_cases hp : 0 ≤ a i <;> simp [z, hp, hb]
  have heq : (∑ i, z i * a i) = 0 := by
    have hz (i) : z i * a i = b i * ((a i).natAbs : ℤ) := by
      by_cases hp : 0 ≤ a i
      · simp [z, hp, Int.natAbs_of_nonneg hp]
      · simp [z, hp, abs_of_neg (lt_of_not_ge hp)]
    simp_rw [hz]
    simp only [b, sub_mul, sum_sub_distrib, sub_eq_zero]
    exact_mod_cast eq
  apply rowNumber_inj
  intro i
  have hz := short z hs heq i
  by_cases hp : 0 ≤ a i <;> simp [z, b, hp] at hz <;> omega

private lemma natural_image_sum {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → ℕ)
    (h : Function.Injective fun s : Finset ι => s.sum f) :
    (fun (⟨s,_⟩ : (univ.image f).powerset) => s.sum id).Injective := by
  classical
  have hf : Function.Injective f := by
    intro x y hxy
    have := @h {x} {y} (by simpa using hxy)
    simpa using this
  let pre := fun s : Finset ℕ => univ.filter (fun i => f i ∈ s)
  have im {s : Finset ℕ} (hs : s ⊆ univ.image f) : (pre s).image f = s := by
    ext a
    exact ⟨by simp [pre]; grind, fun ha => by
      obtain ⟨i, _, rfl⟩ := mem_image.mp (hs ha)
      exact mem_image.mpr ⟨i, by simpa [pre] using ha, rfl⟩⟩
  have sp {s : Finset ℕ} (hs : s ⊆ univ.image f) : s.sum id = (pre s).sum f := by
    nth_rw 1 [← im hs]
    exact sum_image hf.injOn
  rintro ⟨s,hs⟩ ⟨t,ht⟩ e
  replace hs := mem_powerset.mp hs
  replace ht := mem_powerset.mp ht
  change s.sum id = t.sum id at e
  rw [sp hs, sp ht] at e
  exact Subtype.ext <| (im hs).symm.trans <| (congrArg (fun u : Finset ι => u.image f) (h e)).trans (im ht)

/-- From arbitrarily light, short-relation-free rows, one obtains the negated conjecture. -/
theorem digits_disproof (h : SmallRows) :
    ¬ (∃ C > (0 : ℝ), ∀ (N : ℕ) (A : Finset ℕ)
      (_ : A ⊆ Finset.Icc 1 N ∧ (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective),
      N ≠ 0 → C * 2 ^ A.card < N) := by
  classical
  rintro ⟨C, hC, hall⟩
  obtain ⟨d,k,a,hk,ha,hr⟩ := h C hC
  let I := Fin (d+1) × Fin k
  let w : I → ℕ := fun p => 2^p.2.val * (a p.1).natAbs
  have hinj : Function.Injective fun s : Finset I => s.sum w := digits_injective a hr
  have hw : Function.Injective w := by
    intro x y hxy
    have := @hinj {x} {y} (by simpa using hxy)
    simpa using this
  have hp (p : I) : 0 < w p := by
    by_contra! hz
    have := @hinj {p} ∅ (by simpa using hz)
    simp at this
  let A := univ.image w
  have hmem (p : I) : w p ∈ A := mem_image.mpr ⟨p, mem_univ p, rfl⟩
  have hA : A.Nonempty := ⟨_, hmem (0, ⟨0,hk⟩)⟩
  let N := A.max' hA
  have hn : N ∈ A := max'_mem A hA
  have pos : ∀ x ∈ A, 0 < x := by
    intro x hx
    obtain ⟨p, _, rfl⟩ := mem_image.mp hx
    exact hp p
  have hsub : A ⊆ Icc 1 N := fun x hx => mem_Icc.mpr ⟨pos x hx, le_max' A x hx⟩
  have hc : A.card = (d+1)*k := by
    simp [A, card_image_of_injective _ hw, I]
  have hcontr := hall N A ⟨hsub, natural_image_sum w hinj⟩ (pos N hn).ne'
  rw [hc, Nat.add_mul, one_mul, pow_add] at hcontr
  obtain ⟨p, _, hpN⟩ := mem_image.mp hn
  have htwo : (2:ℝ)^p.2.val ≤ 2^k := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) p.2.isLt.le
  have hb : (w p : ℝ) ≤ (2:ℝ)^k * (C * 2^(d*k)) := by
    dsimp [w]
    push_cast
    exact mul_le_mul htwo (ha _) (by positivity) (by positivity)
  rw [hpN] at hb
  linarith

end ErdosOne
