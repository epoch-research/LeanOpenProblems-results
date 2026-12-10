import Submission.Defs

/-!
# Valuations of reduced sums and distances

The valuation and unit-part residue in `code` detect prime powers dividing `ht` and `dt`.
-/

namespace Erdos126

/-- The common valuation calculation for the sum and the absolute difference. -/
private theorem reduced_factorization_iff (f : ℕ → ℕ → ℕ)
    (hscale : ∀ d x y, f (d * x) (d * y) = d * f x y)
    {p k a b : ℕ} (hp : p.Prime) (hk : 0 < k) (ha : 0 < a) (hb : 0 < b)
    (hf : f a b ≠ 0) (htransfer : ∀ d, d ∣ f a b → (d ∣ a ↔ d ∣ b)) :
    k ≤ (f a b / a.gcd b).factorization p ↔
      a.factorization p = b.factorization p ∧ p ^ k ∣ f (ordCompl[p] a) (ordCompl[p] b) := by
  have hsplit {d : ℕ} (hda : d ∣ a) (hdb : d ∣ b) :
      f a b = d * f (a / d) (b / d) := by
    rw [← hscale, Nat.mul_div_cancel' hda, Nat.mul_div_cancel' hdb]
  have hg : a.gcd b ∣ f a b :=
    ⟨_, hsplit (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)⟩
  let m := min (a.factorization p) (b.factorization p)
  rw [Nat.factorization_div hg, Finsupp.tsub_apply, Nat.factorization_gcd ha.ne' hb.ne']
  change k ≤ (f a b).factorization p - m ↔ _
  have hthreshold : k ≤ (f a b).factorization p - m ↔ p ^ (m + k) ∣ f a b := by
    rw [hp.pow_dvd_iff_le_factorization hf]
    omega
  rw [hthreshold]
  -- At level m + 1 the two inputs cannot differ in divisibility.
  have heq (hd : p ^ (m + k) ∣ f a b) : a.factorization p = b.factorization p := by
    have hd' := (Nat.pow_dvd_pow p (by omega : m + 1 ≤ m + k)).trans hd
    have ht := htransfer _ hd'
    rw [hp.pow_dvd_iff_le_factorization ha.ne', hp.pow_dvd_iff_le_factorization hb.ne'] at ht
    dsimp only [m] at ht
    omega
  -- With equal valuations, remove the same prime power from both inputs.
  have hremove (h : a.factorization p = b.factorization p) :
      p ^ (m + k) ∣ f a b ↔ p ^ k ∣ f (ordCompl[p] a) (ordCompl[p] b) := by
    have hm : m = a.factorization p := min_eq_left h.le
    have hpb : ordProj[p] a ∣ b := by rw [h]; exact Nat.ordProj_dvd b p
    rw [hm, pow_add, hsplit (Nat.ordProj_dvd a p) hpb,
      Nat.mul_dvd_mul_iff_left (pow_pos hp.pos _), h]
  exact ⟨fun hd ↦ ⟨heq hd, (hremove (heq hd)).mp hd⟩, fun ⟨h, hd⟩ ↦ (hremove h).mpr hd⟩

private theorem dvd_dist_iff_modEq {d a b : ℕ} : d ∣ Nat.dist a b ↔ a ≡ b [MOD d] := by
  rcases le_total a b with h | h
  · rw [Nat.dist_eq_sub_of_le h, Nat.modEq_iff_dvd' h]
  · rw [Nat.dist_eq_sub_of_le_right h, Nat.ModEq.comm, Nat.modEq_iff_dvd' h]

theorem le_E_iff {p k a b : ℕ} (hp : p.Prime) (hk : 0 < k) (ha : 0 < a) (hb : 0 < b) :
    k ≤ E p a b ↔ code p k a = flip (code p k b) := by
  have htransfer (d : ℕ) (hd : d ∣ a + b) : d ∣ a ↔ d ∣ b :=
    ⟨fun h ↦ (Nat.dvd_add_iff_right h).mpr hd, fun h ↦ (Nat.dvd_add_iff_left h).mpr hd⟩
  unfold E ht
  rw [reduced_factorization_iff (· + ·) (fun d x y ↦ (Nat.mul_add d x y).symm)
    hp hk ha hb (by omega) htransfer]
  simp only [code, flip, Prod.mk.injEq, ← ZMod.natCast_eq_zero_iff, Nat.cast_add,
    add_eq_zero_iff_eq_neg]

theorem le_D_iff {p k a b : ℕ} (hp : p.Prime) (hk : 0 < k) (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) : k ≤ D p a b ↔ code p k a = code p k b := by
  have htransfer (d : ℕ) (hd : d ∣ Nat.dist a b) : d ∣ a ↔ d ∣ b :=
    (dvd_dist_iff_modEq.mp hd).dvd_iff (dvd_refl d)
  unfold D dt
  rw [reduced_factorization_iff Nat.dist Nat.dist_mul_left hp hk ha hb
    (Nat.dist_pos_of_ne hab).ne' htransfer]
  simp only [code, Prod.mk.injEq, dvd_dist_iff_modEq, ZMod.natCast_eq_natCast_iff]

theorem three_val {p x b c : ℕ} (hp : p.Prime) (hx : 0 < x) (hb : 0 < b) (hc : 0 < c)
    (hbc : b ≠ c) (hm : (2 : ℕ).factorization p < min (E p x b) (E p x c)) :
    min (E p x b) (E p x c) ≤ D p b c ∧ E p b c ≤ (2 : ℕ).factorization p := by
  let m := min (E p x b) (E p x c)
  have same {k : ℕ} (hk : 0 < k) (hkm : k ≤ m) : code p k b = code p k c := by
    have hxb := (le_E_iff hp hk hx hb).mp (hkm.trans (min_le_left _ _))
    have hxc := (le_E_iff hp hk hx hc).mp (hkm.trans (min_le_right _ _))
    simpa only [flip, neg_neg] using congrArg (@flip p k) (hxb.symm.trans hxc)
  have hmpos : 0 < m := lt_of_le_of_lt (Nat.zero_le _) hm
  refine ⟨(le_D_iff hp hmpos hb hc hbc).mpr (same hmpos le_rfl), ?_⟩
  let k := (2 : ℕ).factorization p + 1
  have hk : 0 < k := Nat.succ_pos _
  have heq := same hk hm
  by_contra! hgt
  have hflip := (le_E_iff hp hk hb hc).mp hgt
  have hbb := (le_E_iff hp hk hb hb).mpr (hflip.trans (congrArg (@flip p k) heq.symm))
  rw [E, ht, Nat.gcd_self, ← two_mul, Nat.mul_div_cancel _ hb] at hbb
  exact (Nat.lt_irrefl _) hbb

end Erdos126
