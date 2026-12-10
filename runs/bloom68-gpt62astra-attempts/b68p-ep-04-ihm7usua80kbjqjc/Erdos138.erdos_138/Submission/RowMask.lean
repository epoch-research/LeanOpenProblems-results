import Mathlib
import Submission.RowMaskTools

/-!
# A row mask for simultaneous local and diffuse tests

Every row is sampled uniformly from its *own* good tables. For a diffuse set
`d`, the moment `m^(number of marked entries of d)` factors over rows. A row
containing `s` entries of `d` costs at most `4^s`, including the conditioning
on row success; if `s = 0`, the factor is exactly one. Thus the final bound is
independent of the total number of rows.
-/

namespace E138
open Finset

/-- Explicit sufficient row budget for the powers in the construction. -/
theorem rowMask_budget_of_ge {m n : ℕ} (hn : 1 ≤ n) (hmn : 704 * m ≤ n) :
    32 * m * (20 * n ^ 5 + 2) ≤ n ^ 6 := by
  have hp : 1 ≤ n ^ 5 := Nat.one_le_pow _ _ hn
  calc
    _ ≤ 32 * m * (22 * n ^ 5) := Nat.mul_le_mul_left _ (by omega)
    _ = (704 * m) * n ^ 5 := by ring
    _ ≤ n * n ^ 5 := Nat.mul_le_mul_right _ hmn
    _ = _ := by ring

/-- For each fixed denominator the required row budget holds eventually. -/
theorem eventually_rowMask_budget (m : ℕ) : ∀ᶠ n : ℕ in Filter.atTop,
    32 * m * (20 * n ^ 5 + 2) ≤ n ^ 6 := by
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ), Filter.eventually_ge_atTop (704 * m)] with n hn hmn
  exact rowMask_budget_of_ge hn hmn

open RowMaskTools

/-- Distinct keys of `d` in row `z`. -/
private noncomputable def rowSlice {Z U : Type*} [Fintype U] (d : Finset (Z × U)) (z : Z) : Finset U := by
  classical exact univ.filter fun u => (z, u) ∈ d

@[simp] private theorem mem_rowSlice {Z U : Type*} [Fintype U] {d : Finset (Z × U)} {z : Z} {u : U} :
    u ∈ rowSlice d z ↔ (z, u) ∈ d := by classical simp [rowSlice]

private theorem sum_rowSlice_card {Z U : Type*} [Fintype Z] [Fintype U] (d : Finset (Z × U)) :
    ∑ z, (rowSlice d z).card = d.card := by
  classical
  let w (p : Z × U) : ℕ := if p ∈ d then 1 else 0
  calc
    _ = ∑ z, ∑ u, w (z, u) := by apply sum_congr rfl; intro z _; simp [w, sum_boole, rowSlice]
    _ = ∑ p : Z × U, w p := (Fintype.sum_prod_type w).symm
    _ = _ := by simp [w]

private theorem sum_row_hits {m : ℕ} [NeZero m] {Z U : Type*} [Fintype Z] [Fintype U]
    (d : Finset (Z × U)) (t : Z → U → Fin m) (b : Bool) :
    ∑ z, hits (rowSlice d z) (t z) b = (d.filter fun p => mark (t p.1 p.2) = b).card := by
  classical
  let d' := d.filter fun p => mark (t p.1 p.2) = b
  have he (z : Z) : rowSlice d' z = (rowSlice d z).filter fun u => mark (t z u) = b := by
    ext u; simp [d']
  calc
    _ = ∑ z, (rowSlice d' z).card := sum_congr rfl fun z _ => by rw [he]; rfl
    _ = _ := sum_rowSlice_card d'

/-- Sum the positive moment over the product of the good-table sets; the
bound depends only on `d.card`, even when the row type is extremely large. -/
private theorem good_product_moment {m : ℕ} [NeZero m] {Z U : Type*}
    [Fintype Z] [Fintype U] [DecidableEq Z] [DecidableEq U] (G : Z → Finset (U → Fin m))
    (hG : ∀ z, Fintype.card (U → Fin m) ≤ 2 * (G z).card) (d : Finset (Z × U)) :
    ∑ t ∈ Fintype.piFinset G, m ^ (d.filter fun p => mark (t p.1 p.2) = true).card ≤
      (Fintype.piFinset G).card * 4 ^ d.card := by
  classical
  let f (z : Z) (t : U → Fin m) := m ^ hits (rowSlice d z) t true
  have hf (t : Z → U → Fin m) : (∏ z, f z (t z)) = m ^ (d.filter fun p => mark (t p.1 p.2) = true).card := by
    dsimp only [f]; rw [prod_pow_eq_pow_sum, sum_row_hits]
  calc
    _ = ∏ z, ∑ t ∈ G z, f z t := by rw [prod_univ_sum]; exact sum_congr rfl fun t _ => (hf t).symm
    _ ≤ ∏ z, (G z).card * 4 ^ (rowSlice d z).card :=
      prod_le_prod (by intros; positivity) (fun z _ => restricted_moment (G z) (hG z) (rowSlice d z))
    _ = _ := by rw [prod_mul_distrib, prod_pow_eq_pow_sum, sum_rowSlice_card, Fintype.card_piFinset]

private theorem two_le_rowMask_base (A : ℕ) : 2 ≤ 2 ^ (512 * (A + 2)) := by
  simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ 512 * (A + 2) by omega)

/-- Finite numeric row-mask lemma. `r` bounds the binary logarithm of the
number of local tests per row. `m` is fixed in terms of the diffuse entropy
constant `A`; it need not depend on the row or key type. -/
theorem exists_rowMask_of_le {A r k L m : ℕ} (hm : 2 ^ (512 * (A + 2)) ≤ m)
    (hbudget : 32 * m * (r + 2) ≤ L) {Z U : Type*} [Finite Z] [Finite U]
    (H : Z → Finset (Finset U)) (hH : ∀ z, (H z).card ≤ 2 ^ r)
    (hlen : ∀ z, ∀ h ∈ H z, L ≤ 2 * h.card ∧ h.card ≤ L)
    (D : Finset (Finset (Z × U))) (hD : D.card ≤ 2 ^ (A * k))
    (hdlen : ∀ d ∈ D, k ≤ 256 * d.card ∧ d.card ≤ k) :
    ∃ g : Z → U → Bool,
      (∀ z, ∀ h ∈ H z, ∀ b : Bool, L ≤ 32 * m * (h.filter fun u => g z u = b).card) ∧
      ∀ d ∈ D, d.card ≤ 2 * (d.filter fun p => g p.1 p.2 = false).card := by
  classical
  have hm₂ := (two_le_rowMask_base A).trans hm
  let : NeZero m := ⟨by omega⟩
  let := Fintype.ofFinite Z
  let := Fintype.ofFinite U
  let G (z : Z) := goodTables (m := m) L (H z)
  have hG (z : Z) : Fintype.card (U → Fin m) ≤ 2 * (G z).card :=
    half_goodTables hm₂ hbudget (H z) (hH z) (fun h hh => (hlen z h hh).1)
  let P := Fintype.piFinset G
  have hP : P.Nonempty := by
    apply Fintype.piFinset_nonempty.mpr; intro z; apply card_pos.mp
    have hpos : 0 < Fintype.card (U → Fin m) := Fintype.card_pos
    have hh := hG z; omega
  let weight (t : Z → U → Fin m) (d : Finset (Z × U)) := m ^ (d.filter fun p => mark (t p.1 p.2) = true).card
  have hav : ∑ t ∈ P, ∑ d ∈ D, weight t d ≤ ∑ _t ∈ P, 2 ^ ((A + 2) * k) := calc
    _ = ∑ d ∈ D, ∑ t ∈ P, weight t d := sum_comm
    _ ≤ ∑ _d ∈ D, P.card * 4 ^ k := sum_le_sum fun d hd =>
      (good_product_moment G hG d).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (hdlen d hd).2))
    _ = P.card * (D.card * 4 ^ k) := by simp; ring
    _ ≤ P.card * (2 ^ (A * k) * 4 ^ k) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hD)
    _ = _ := by simp only [sum_const, nsmul_eq_mul]; rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← pow_add, add_mul]; simp
  obtain ⟨t, ht, hweight⟩ := exists_le_of_sum_le hP hav
  let g (z : Z) (u : U) := mark (t z u)
  refine ⟨g, ?_, ?_⟩
  · intro z h hh b
    exact mem_goodTables.mp (Fintype.mem_piFinset.mp ht z) h hh b
  · intro d hd
    let T := (d.filter fun p => g p.1 p.2 = true).card
    let F := (d.filter fun p => g p.1 p.2 = false).card
    have hTF : T + F = d.card := by
      simpa [T, F] using (card_filter_add_card_filter_not (s := d) (fun p => g p.1 p.2 = true))
    have hw : m ^ T ≤ 2 ^ ((A + 2) * k) :=
      (single_le_sum (f := weight t) (by intros; omega) hd).trans hweight
    have hpow : 2 ^ ((512 * (A + 2)) * T) ≤ 2 ^ ((A + 2) * k) := by
      rw [pow_mul]; exact (Nat.pow_le_pow_left hm T).trans hw
    have he := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
    have hT : 512 * T ≤ k := by
      apply Nat.le_of_mul_le_mul_left (c := A + 2) _ (by omega)
      nlinarith only [he]
    have hk := (hdlen d hd).1
    change d.card ≤ 2 * F
    omega

universe u v

/-- For every fixed diffuse entropy `A`, choose a fixed denominator `m ≥ 2`.
For all sufficiently large `n`, every admissible family on any finite row and
key types has a mask satisfying the two tests. One may take
`m = 2^(512*(A+2))`, `n ≥ max 1 (704*m)`, and `C₀ = 32`. -/
theorem eventually_exists_rowMask (A : ℕ) :
    ∃ m : ℕ, 2 ≤ m ∧ ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (Z : Type u) (U : Type v) [Finite Z] [Finite U] (H : Z → Finset (Finset U)),
        (∀ z, (H z).card ≤ 2 ^ (20 * n ^ 5)) →
        (∀ z, ∀ h ∈ H z, n ^ 6 ≤ 2 * h.card ∧ h.card ≤ n ^ 6) →
        ∀ D : Finset (Finset (Z × U)), D.card ≤ 2 ^ (A * n ^ 20) →
        (∀ d ∈ D, n ^ 20 ≤ 256 * d.card ∧ d.card ≤ n ^ 20) →
        ∃ g : Z → U → Bool,
          (∀ z, ∀ h ∈ H z, ∀ b : Bool, n ^ 6 ≤ 32 * m * (h.filter fun u => g z u = b).card) ∧
          ∀ d ∈ D, d.card ≤ 2 * (d.filter fun p => g p.1 p.2 = false).card := by
  let m := 2 ^ (512 * (A + 2))
  refine ⟨m, two_le_rowMask_base A, ?_⟩
  filter_upwards [eventually_rowMask_budget m] with n hn
  intro Z U _ _ H hH hlen D hD hdlen
  exact exists_rowMask_of_le (A := A) (le_refl _) hn H hH hlen D hD hdlen

end E138
