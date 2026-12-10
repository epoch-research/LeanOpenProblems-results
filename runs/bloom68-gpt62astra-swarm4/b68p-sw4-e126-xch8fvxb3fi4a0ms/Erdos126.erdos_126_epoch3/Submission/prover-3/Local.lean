import Submission.Base

/-!
# Local valuation thresholds and separation

`le_ep_iff` and `le_ed_iff` identify strictly positive thresholds with congruences
of the prime-to-`p` parts. `close_sep` quantifies the separation of two neighbors
whose unit residues are both close to the negative of a common unit.
-/

namespace E126

private theorem dvd_add_iff_zmod {d a b : ℕ} :
    d ∣ a + b ↔ (a : ZMod d) = -(b : ZMod d) := by
  rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]

private theorem dvd_dist_iff_zmod {d a b : ℕ} :
    d ∣ Nat.dist a b ↔ (a : ZMod d) = (b : ZMod d) := by
  rw [ZMod.natCast_eq_natCast_iff]
  rcases le_total a b with h | h
  · rw [Nat.dist_eq_sub_of_le h, Nat.modEq_iff_dvd' h]
  · rw [Nat.dist_eq_sub_of_le_right h, Nat.ModEq.comm, Nat.modEq_iff_dvd' h]

/-- A common positive power above the minimum valuation forces the two valuations
    to agree. We can then cancel that common power to test divisibility on the units. -/
private theorem normalized_threshold_iff (F : ℕ → ℕ → ℕ)
    (hom : ∀ t i j, F (t * i) (t * j) = t * F i j)
    {p a b k : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0) (hk : 0 < k)
    (hn : F a b ≠ 0) (transfer : ∀ d, d ∣ F a b → (d ∣ a ↔ d ∣ b)) :
    k ≤ (F a b).factorization p - min (a.factorization p) (b.factorization p) ↔
      a.factorization p = b.factorization p ∧ p ^ k ∣ F (ordCompl[p] a) (ordCompl[p] b) := by
  let v := min (a.factorization p) (b.factorization p)
  change k ≤ (F a b).factorization p - v ↔ _
  rw [show k ≤ (F a b).factorization p - v ↔ v + k ≤ (F a b).factorization p by omega,
    ← hp.pow_dvd_iff_le_factorization hn]
  have cancel (hab : a.factorization p = b.factorization p) :
      p ^ (v + k) ∣ F a b ↔ p ^ k ∣ F (ordCompl[p] a) (ordCompl[p] b) := by
    have hA : p ^ v * (ordCompl[p] a) = a := by
      simpa [v, min_eq_left hab.le] using Nat.ordProj_mul_ordCompl_eq_self a p
    have hB : p ^ v * (ordCompl[p] b) = b := by
      simpa [v, min_eq_right hab.ge] using Nat.ordProj_mul_ordCompl_eq_self b p
    have hf : F a b = p ^ v * F (ordCompl[p] a) (ordCompl[p] b) := by
      rw [← hom, hA, hB]
    rw [hf, pow_add, Nat.mul_dvd_mul_iff_left (pow_pos hp.pos _)]
  constructor
  · intro hd
    have hd' : p ^ (v + 1) ∣ F a b := (pow_dvd_pow p (by omega : v + 1 ≤ v + k)).trans hd
    have h := transfer _ hd'
    rw [hp.pow_dvd_iff_le_factorization ha, hp.pow_dvd_iff_le_factorization hb] at h
    have hab : a.factorization p = b.factorization p := by dsimp [v] at h; omega
    exact ⟨hab, (cancel hab).mp hd⟩
  · rintro ⟨hab, hd⟩
    exact (cancel hab).mpr hd

theorem le_ep_iff {p a b k : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0) (hk : 0 < k) :
    k ≤ ep p a b ↔ a.factorization p = b.factorization p ∧
      ((ordCompl[p] a : ℕ) : ZMod (p^k)) = -((ordCompl[p] b : ℕ) : ZMod (p^k)) := by
  rw [ep, normalized_threshold_iff (· + ·) (fun t i j ↦ (Nat.mul_add t i j).symm) hp ha hb hk
    (by omega), dvd_add_iff_zmod]
  intro d hd
  simp only [← ZMod.natCast_eq_zero_iff, dvd_add_iff_zmod.mp hd, neg_eq_zero]

theorem le_ed_iff {p a b k : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0) (hk : 0 < k)
    (hab : a ≠ b) :
    k ≤ ed p a b ↔ a.factorization p = b.factorization p ∧
      ((ordCompl[p] a : ℕ) : ZMod (p^k)) = ((ordCompl[p] b : ℕ) : ZMod (p^k)) := by
  rw [ed, normalized_threshold_iff Nat.dist Nat.dist_mul_left hp ha hb hk
    (Nat.dist_pos_of_ne hab).ne', dvd_dist_iff_zmod]
  intro d hd
  simp only [← ZMod.natCast_eq_zero_iff, dvd_dist_iff_zmod.mp hd]

/-- The units cannot be both equal and opposite modulo a higher power than the
    one dividing `2`, since twice a unit would vanish modulo that power. -/
private theorem min_ep_ed_le_two {p y z : ℕ} (hp : p.Prime) (hy : y ≠ 0) (hz : z ≠ 0)
    (hyz : y ≠ z) : min (ep p y z) (ed p y z) ≤ (2 : ℕ).factorization p := by
  let t := min (ep p y z) (ed p y z)
  change t ≤ _
  by_cases ht : 0 < t
  · obtain ⟨_, hneg⟩ := (le_ep_iff hp hy hz ht).mp (min_le_left ..)
    obtain ⟨_, heq⟩ := (le_ed_iff hp hy hz ht hyz).mp (min_le_right ..)
    have hd : p ^ t ∣ 2 * (ordCompl[p] z) := by
      rw [two_mul, dvd_add_iff_zmod]
      exact heq.symm.trans hneg
    exact (hp.pow_dvd_iff_le_factorization (by decide : (2 : ℕ) ≠ 0)).mp
      (((Nat.coprime_ordCompl hp hz).pow_left t).dvd_of_dvd_mul_right hd)
  · omega

theorem close_sep {p x y z : ℕ} (hp : p.Prime) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hyz : y ≠ z) {u : ℝ} (hu : 0 < u)
    (hxy : u + (if p = 2 then Real.log 2 else 0) ≤ lam p x y)
    (hxz : u + (if p = 2 then Real.log 2 else 0) ≤ lam p x z) :
    u ≤ del p y z - lam p y z := by
  let k := min (ep p x y) (ep p x z)
  let q := (2 : ℕ).factorization p
  have hlog : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hcorr : (q : ℝ) * Real.log p = (if p = 2 then Real.log 2 else 0) := by
    by_cases hp2 : p = 2
    · subst p
      simp [q, Nat.prime_two.factorization_self]
    · simp [q, hp2, Nat.prime_two.factorization, Finsupp.single_eq_of_ne hp2]
  have hkw : u + (q : ℝ) * Real.log p ≤ (k : ℝ) * Real.log p := by
    simp only [hcorr, k, Nat.cast_min, min_mul_of_nonneg _ _ hlog.le]
    exact le_min hxy hxz
  have hqk : q < k := by
    have hlt : (q : ℝ) * Real.log p < (k : ℝ) * Real.log p := (lt_add_of_pos_left _ hu).trans_le hkw
    exact_mod_cast (mul_lt_mul_iff_left₀ hlog).mp hlt
  have hk := Nat.zero_lt_of_lt hqk
  obtain ⟨vxy, rxy⟩ := (le_ep_iff hp hx hy hk).mp (min_le_left ..)
  obtain ⟨vxz, rxz⟩ := (le_ep_iff hp hx hz hk).mp (min_le_right ..)
  have hd : k ≤ ed p y z := (le_ed_iff hp hy hz hk hyz).mpr
    ⟨vxy.symm.trans vxz, neg_injective (rxy.symm.trans rxz)⟩
  have hm : min (ep p y z) (ed p y z) ≤ q := min_ep_ed_le_two hp hy hz hyz
  have he : ep p y z ≤ q := by omega
  exact (le_sub_iff_add_le.mpr hkw).trans (sub_le_sub
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) hlog.le)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he) hlog.le))

end E126
