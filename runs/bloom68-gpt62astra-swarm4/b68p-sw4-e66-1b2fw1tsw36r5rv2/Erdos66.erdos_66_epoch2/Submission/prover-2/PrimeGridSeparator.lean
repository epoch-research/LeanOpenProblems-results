import Submission.PrimeLineSeparator
import Submission.PrimeRadicals

/-!
# A prime-field separator for a fixed signed grid

The private-prime hypothesis concerns only the integer grid. The conclusion
contains no number field, integral order, basis, reduction map or auxiliary
prime. A single coloring works for all centers, nonzero directions, and
subsets of ordered pairs on which the root ratios are distinct. In particular
one can restrict to pairs with any given slope sum, without changing the
coloring or palette bound.
-/

open Filter
open scoped Classical

namespace PrimeColor

/-- Bound the bad *pairs*, not the cardinality of the image of the ratios.
The injectivity hypothesis is only on the particular test set `S`. -/
def SeparatesRatios {F κ : Type*} [Field F] [DecidableEq κ] {m : ℕ}
    (b : ℕ) (col : F → κ) (r : Fin m → F) : Prop :=
  ∀ (c z : F), z ≠ 0 → ∀ S : Finset (Fin m × Fin m),
    Set.InjOn (fun ij : Fin m × Fin m ↦ r ij.2 / r ij.1) S →
      (S.filter (fun ij ↦ col (c + (r ij.2 / r ij.1) * z) =
        col (c - (r ij.2 / r ij.1) * z))).card ≤ 2 * b - 1

/-- For all sufficiently large primes with the indicated Legendre signs,
one small coloring separates the signed-root ratios of the entire grid.
There is no restriction on `m` (in particular the empty grid works). -/
theorem exists_prime_grid_separator {m : ℕ} (a : Fin m → ℕ) (σ : Fin m → ℤ)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (hpriv : PrimeRadicals.PrivatePrimes (fun i ↦ σ i * (a i : ℤ))) (b : ℕ) (hb : 0 < b) :
    ∃ L : ℕ, ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], p % 4 = 3 →
      (∀ i, legendreSym p (a i) = σ i) →
      ∃ (k : ℕ) (col : ZMod p → Fin k) (r : Fin m → ZMod p),
        k^(b*b) ≤ L*p^2 ∧ (∀ i, r i ≠ 0 ∧ r i^2 = (σ i : ZMod p) * a i) ∧
          SeparatesRatios b col r := by
  classical
  let s (i : Fin m) : ℤ := σ i * a i
  let := PrimeRadicals.isDomain_of_private s hpriv
  let w := PrimeRadicals.root s
  let γ (ij : Fin m × Fin m) := w ij.2 * ∏ l ∈ Finset.univ.erase ij.1, w l
  let Γ := Finset.univ.image γ
  have hw (i) : w i ≠ 0 := PrimeRadicals.root_ne_zero s i (hpriv.ne_zero i)
  have hΓ : 0 ∉ Γ := by
    intro h
    obtain ⟨ij, _, he⟩ := Finset.mem_image.mp h
    exact mul_ne_zero (hw ij.2) (Finset.prod_ne_zero_iff.mpr fun l _ ↦ hw l) he
  obtain ⟨L, hL⟩ := exists_prime_line_separator (PrimeRadicals.basis s) (by positivity) Γ hΓ
    b hb (PrimeRadicals.primeBound s) (PrimeRadicals.exists_coeff_evals s hpriv.ne_zero)
  refine ⟨L, ?_⟩
  filter_upwards [hL] with p hp
  intro hp' hp4 hleg
  obtain ⟨f⟩ := PrimeRadicals.exists_zmod_hom_of_signs a σ hσ p hp4 hleg
  obtain ⟨k, col, hsize, hsep⟩ := hp hp'.out f
  let r (i : Fin m) := f (w i)
  have hrsq (i) : r i ^ 2 = ((s i : ℤ) : ZMod p) := PrimeRadicals.map_root_sq s f i
  have hr (i) : r i ≠ 0 := by
    intro h0
    exact (PrimeRadicals.signed_nonzero_square p hp4 _ _ (hσ i) (hleg i)).1
      (by simpa only [h0, zero_pow (by decide : 2 ≠ 0)] using (hrsq i).symm)
  refine ⟨k, col, r, hsize, fun i ↦ ⟨hr i, by simpa [s] using hrsq i⟩, ?_⟩
  -- One global denominator clears *all* the ratios before the prime is known.
  let D := ∏ i, r i
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ ↦ hr l
  have evalγ (ij : Fin m × Fin m) : f (γ ij) = (r ij.2 / r ij.1) * D := by
    rw [show D = r ij.1 * ∏ l ∈ Finset.univ.erase ij.1, r l from
      (Finset.mul_prod_erase Finset.univ r (Finset.mem_univ ij.1)).symm]
    simp [γ, r, map_prod, ← mul_assoc, show f (w ij.1) ≠ 0 from hr ij.1]
  intro c z hz S hinj
  have scale (ij : Fin m × Fin m) : f (γ ij) * (z / D) = (r ij.2 / r ij.1) * z := by
    rw [evalγ]; field_simp
  refine le_trans (Finset.card_le_card_of_injOn γ ?_ ?_) (hsep c (z / D) (div_ne_zero hz hD))
  · intro ij hij
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem γ (Finset.mem_univ ij),
      by simpa only [scale] using (Finset.mem_filter.mp hij).2⟩
  · intro ij hij ij' hij' he
    apply hinj (Finset.mem_filter.mp hij).1 (Finset.mem_filter.mp hij').1
    exact mul_right_cancel₀ hD (by simpa only [← evalγ] using congrArg f he)

/-- A fixed finite library of grids has one palette constant and one sufficiently-large
cutoff. The coloring and roots may depend on the grid used. -/
theorem exists_prime_grid_separators {ι : Type*} [Fintype ι] {m : ι → ℕ}
    (a : (t : ι) → Fin (m t) → ℕ) (σ : (t : ι) → Fin (m t) → ℤ)
    (hσ : ∀ t i, σ t i = 1 ∨ σ t i = -1)
    (hpriv : ∀ t, PrimeRadicals.PrivatePrimes (fun i ↦ σ t i * (a t i : ℤ)))
    (b : ℕ) (hb : 0 < b) :
    ∃ L : ℕ, ∀ᶠ p : ℕ in atTop, ∀ t : ι, ∀ [Fact p.Prime], p % 4 = 3 →
      (∀ i, legendreSym p (a t i) = σ t i) →
      ∃ (k : ℕ) (col : ZMod p → Fin k) (r : Fin (m t) → ZMod p),
        k^(b*b) ≤ L*p^2 ∧ (∀ i, r i ≠ 0 ∧ r i^2 = (σ t i : ZMod p) * a t i) ∧
          SeparatesRatios b col r := by
  classical
  choose L hL using fun t ↦ exists_prime_grid_separator (a t) (σ t) (hσ t) (hpriv t) b hb
  refine ⟨Finset.univ.sup L, ?_⟩
  filter_upwards [Filter.eventually_all.mpr hL] with p hp
  intro t _ hp4 hleg
  obtain ⟨k, col, r, hsize, hr, hsep⟩ := hp t hp4 hleg
  exact ⟨k, col, r, hsize.trans (Nat.mul_le_mul_right _ (Finset.le_sup (Finset.mem_univ t))),
    hr, hsep⟩

end PrimeColor

#print axioms PrimeColor.exists_prime_grid_separator
#print axioms PrimeColor.exists_prime_grid_separators
