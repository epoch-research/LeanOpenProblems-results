import Submission.SignalDef

/-! # Lifting sampled responses: the certificates

A certificate records all large responses at one fixed sample and one fixed
translation. The choice of sample will be allowed to depend on the translation
`u`, but the whole certificate will need only the residue of `u` modulo the
sample modulus `d`.
-/

set_option autoImplicit false
noncomputable section
namespace E970.Zip.Lift
open Finset

/-- The least nonnegative representative, including for negative `u`. -/
def res (u : ℤ) (d : ℕ) : ℕ := (u % (d:ℤ)).toNat

theorem res_cast (u : ℤ) {d : ℕ} (hd : 0 < d) : (res u d : ℤ) = u % (d:ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_pos.mpr hd).ne')

theorem res_lt (u : ℤ) {d : ℕ} (hd : 0 < d) : res u d < d := by
  have h := Int.emod_lt_of_pos u (Int.natCast_pos.mpr hd)
  rw [← res_cast u hd] at h
  exact_mod_cast h

/-- All classes passing the sampled test. Group by prime so that the count
can be compared directly with the double sum in `Moments`. -/
def cert (T P x : ℝ) (S : Finset ℕ) (w : ℕ → ℕ → ℝ) (v : ℕ → ℝ) (t : ℤ) :
    Finset (ℕ × ℕ) :=
  (block P).biUnion fun p ↦
    ((range p).filter fun b ↦ 1/T^3 ≤ |resp x t S w v p b|).image (Prod.mk p)

theorem mem_cert {T P x : ℝ} {S : Finset ℕ} {w : ℕ → ℕ → ℝ} {v : ℕ → ℝ}
    {t : ℤ} {p b : ℕ} : (p,b) ∈ cert T P x S w v t ↔
    p ∈ block P ∧ b < p ∧ 1/T^3 ≤ |resp x t S w v p b| := by
  simp [cert]

private theorem disc_emod (x : ℝ) (u : ℤ) {m d : ℕ} (h : m ∣ d) (p b : ℕ) :
    disc x (u % (d:ℤ)) m p b = disc x u m p b := by
  have hdvd (n : ℕ) : (m:ℤ) ∣ (n:ℤ) - (u % (d:ℤ)) ↔ (m:ℤ) ∣ (n:ℤ) - u := by
    rw [← Int.modEq_iff_dvd, ← Int.modEq_iff_dvd]
    unfold Int.ModEq
    rw [Int.emod_emod_of_dvd u (Int.natCast_dvd_natCast.mpr h)]
  simp only [disc, countMod, hdvd]

/-- On the support of the sample every progression modulus divides `d`.
Thus reduction mod `d` preserves the response for every input class `(p,b)`;
it need not preserve `u` modulo `p`. -/
theorem resp_res (x : ℝ) (u : ℤ) {d : ℕ} (hd : 0 < d) {S : Finset ℕ}
    (w : ℕ → ℕ → ℝ) {v : ℕ → ℝ} (hv : ∀ m ∈ S, v m ≠ 0 → m ∣ d) (p b : ℕ) :
    resp x (res u d) S w v p b = resp x u S w v p b := by
  rw [res_cast u hd]
  refine sum_congr rfl fun m hm ↦ ?_
  by_cases h : v m = 0
  · simp [h]
  · rw [disc_emod x u (hv m hm h)]

end E970.Zip.Lift
