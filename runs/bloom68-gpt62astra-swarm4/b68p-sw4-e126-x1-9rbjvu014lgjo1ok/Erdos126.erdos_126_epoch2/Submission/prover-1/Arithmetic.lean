import Submission.Keys
import Submission.Valuations

/-! Local expansions of the signed residue kernel. -/
namespace Erdos126

noncomputable def delta (P : Finset ℕ) (H : ℝ) (a b : ℕ) : ℝ :=
  ∑ p ∈ P, (∑ k ∈ Finset.range (depth p H), ker p (k+1) a b) * Real.log p

private lemma modeq_dist_iff (a b m : ℕ) : (a : ℤ) ≡ (b : ℤ) [ZMOD (m : ℤ)] ↔ m ∣ a.dist b := by
  wlog h : a ≤ b generalizing a b
  · rw [Int.modEq_comm, Nat.dist_comm]
    exact this b a (by omega)
  rw [Int.modEq_iff_dvd, Nat.dist_eq_sub_of_le h, ← Nat.cast_sub h]
  exact_mod_cast Iff.rfl

private lemma modeq_neg_iff (a b m : ℕ) : (a : ℤ) ≡ -(b : ℤ) [ZMOD (m : ℤ)] ↔ m ∣ a+b := by
  rw [Int.modEq_iff_dvd, show -(b:ℤ)-(a:ℤ) = -((a+b:ℕ):ℤ) by push_cast; ring, Int.dvd_neg]
  exact_mod_cast Iff.rfl

lemma key_eq_iff (p k a b : ℕ) : akey p k a = akey p k b ↔
    a.factorization p = b.factorization p ∧ p ^ (a.factorization p + k) ∣ a.dist b := by
  by_cases h : a.factorization p = b.factorization p
  · simp only [akey, h, Prod.mk.injEq, true_and]
    simpa only [Int.ModEq, Nat.cast_pow] using modeq_dist_iff a b (p^(b.factorization p+k))
  · simp [akey, h]

lemma key_neg_iff (p k a b : ℕ) : akey p k a = nkey p k b ↔
    a.factorization p = b.factorization p ∧ p ^ (a.factorization p + k) ∣ a+b := by
  by_cases h : a.factorization p = b.factorization p
  · simp only [akey, nkey, h, Prod.mk.injEq, true_and]
    simpa only [Int.ModEq, Nat.cast_pow] using modeq_neg_iff a b (p^(b.factorization p+k))
  · simp [akey, nkey, h]

private lemma base_bounds {p a b : ℕ} (ha : 0<a) (hb : 0<b) (hab : a≠b) :
    min (a.factorization p) (b.factorization p) ≤ (a+b).factorization p ∧
    min (a.factorization p) (b.factorization p) ≤ (a.dist b).factorization p := by
  have hg : a.gcd b ≠ 0 := (Nat.gcd_pos_of_pos_left b ha).ne'
  have hval : (a.gcd b).factorization p = min (a.factorization p) (b.factorization p) := by
    rw [Nat.factorization_gcd ha.ne' hb.ne', Finsupp.inf_apply]
  rw [← hval]
  have hs := gcd_dvd_gcd_sum_dist a b
  exact ⟨(Nat.factorization_le_iff_dvd hg (by omega : a+b ≠ 0)).mpr
      (hs.trans (Nat.gcd_dvd_left _ _)) p,
    (Nat.factorization_le_iff_dvd hg (Nat.dist_pos_of_ne hab).ne').mpr
      (hs.trans (Nat.gcd_dvd_right _ _)) p⟩

private lemma vals_of_lt {p a b : ℕ} (hp : p.Prime) (ha : 0<a) (hb : 0<b) (hab : a≠b)
    (hlt : a.factorization p < b.factorization p) :
    (a+b).factorization p = a.factorization p ∧ (a.dist b).factorization p = a.factorization p := by
  let k := p ^ (a.factorization p + 1)
  have hbo : k ∣ b := (hp.pow_dvd_iff_le_factorization hb.ne').mpr hlt
  have hano : ¬ k ∣ a := by
    rw [hp.pow_dvd_iff_le_factorization ha.ne']; omega
  have hs : ¬k ∣ a+b := fun h => hano ((Nat.dvd_add_iff_left hbo).mpr h)
  have hd : ¬k ∣ a.dist b := by
    intro hd
    have hzb : (k:ℤ) ∣ (b:ℤ) := by exact_mod_cast hbo
    have hza := Int.modEq_zero_iff_dvd.mp (((modeq_dist_iff a b k).mpr hd).trans
      (Int.modEq_zero_iff_dvd.mpr hzb))
    exact hano (by exact_mod_cast hza)
  rw [hp.pow_dvd_iff_le_factorization (by omega : a+b≠0)] at hs
  rw [hp.pow_dvd_iff_le_factorization (Nat.dist_pos_of_ne hab).ne'] at hd
  have hh := base_bounds (p:=p) ha hb hab
  rw [min_eq_left hlt.le] at hh
  omega

private lemma vals_of_ne {p a b : ℕ} (hp : p.Prime) (ha : 0<a) (hb : 0<b) (hab : a≠b)
    (hne : a.factorization p ≠ b.factorization p) :
    (a+b).factorization p = (a.dist b).factorization p := by
  rcases hne.lt_or_gt with h | h
  · obtain ⟨h1,h2⟩ := vals_of_lt hp ha hb hab h
    exact h1.trans h2.symm
  · obtain ⟨h1,h2⟩ := vals_of_lt hp hb ha hab.symm h
    simpa only [Nat.dist_comm b a, add_comm b a] using h1.trans h2.symm

private lemma sum_boole_depth (n base D : ℕ) (h : n-base ≤ D) :
    (∑ k ∈ Finset.range D, if base+(k+1) ≤ n then (1:ℝ) else 0) = ↑(n-base) := by
  rw [Finset.sum_boole]
  congr 1
  calc
    _ = (Finset.range (n-base)).card := by
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_range]; omega
    _ = _ := Finset.card_range _

lemma sum_ker_eq {p a b : ℕ} {H : ℝ} (hp : p.Prime) (ha:0<a) (hb:0<b) (hab:a≠b)
    (hh : ht a b ≤ H) :
    ∑ k ∈ Finset.range (depth p H), ker p (k+1) a b =
      ((a.dist b).factorization p : ℝ) - ((a+b).factorization p : ℝ) := by
  by_cases hv : a.factorization p = b.factorization p
  · have ⟨hs,hd⟩ := local_depths hp ha hb hab hh
    have ⟨hs0,hd0⟩ := base_bounds (p:=p) ha hb hab
    rw [← hv, min_self] at hs hd hs0 hd0
    simp only [ker, key_eq_iff, key_neg_iff, hv, true_and,
      hp.pow_dvd_iff_le_factorization (Nat.dist_pos_of_ne hab).ne',
      hp.pow_dvd_iff_le_factorization (by omega : a+b≠0), Finset.sum_sub_distrib]
    rw [← hv, sum_boole_depth _ _ _ hd, sum_boole_depth _ _ _ hs,
      Nat.cast_sub hd0, Nat.cast_sub hs0]
    ring
  · simp [ker, key_eq_iff, key_neg_iff, hv, vals_of_ne hp ha hb hab hv]

lemma delta_nonpos {P : Finset ℕ} {H : ℝ} {a b : ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    (ha:0<a) (hb:0<b) (hab:a≠b) (hh:ht a b ≤ H) (hs:(a+b).primeFactors ⊆ P) :
    delta P H a b ≤ 0 := by
  unfold delta
  calc
    _ = _ := Finset.sum_congr rfl (fun (p : ℕ) hp => congrArg (· * Real.log (p : ℝ)) (sum_ker_eq (hP p hp) ha hb hab hh))
    _ ≤ _ := weighted_delta_nonpos ha hb hab hs

/-- A large value of the excess at the anchor forces a common, non-self-opposite
residue cell at many depths.  We take the anchor neighbor with the smallest
sum valuation, so its interval of depths works for every other neighbor. -/
lemma common_levels {B : Finset ℕ} {p z : ℕ} {L H : ℝ} (hp:p.Prime) (hz:0<z)
    (hB:B.Nonempty) (hL:0<L)
    (hx:∀ x∈B, 0<x ∧ x≠z ∧ ht x z ≤ H ∧ L ≤ uLoc p x z) :
    ∃ T ⊆ Finset.range (depth p H), L ≤ (T.card:ℝ)*Real.log p ∧
      ∀ k∈T, ∀ a∈B, ∀ b∈B, ker p (k+1) a b = 1 := by
  have hg (x : ℕ) (h : x ∈ B) : (x.dist z).factorization p < (x+z).factorization p := by
    by_contra! hf
    have hm := (hx x h).2.2.2
    simp only [uLoc, Nat.sub_eq_zero_of_le hf, Nat.cast_zero, zero_mul] at hm
    linarith
  have hv (x : ℕ) (h : x ∈ B) : x.factorization p = z.factorization p := by
    by_contra hn
    have he := vals_of_ne hp (hx x h).1 hz (hx x h).2.1 hn
    exact (hg x h).ne he.symm
  obtain ⟨w,hw,hwmin⟩ := Finset.exists_min_image B (fun x => (x+z).factorization p) hB
  let e := z.factorization p
  let s := (w+z).factorization p
  let d := (w.dist z).factorization p
  have ⟨hwe,hwd⟩ := base_bounds (p:=p) (hx w hw).1 hz (hx w hw).2.1
  rw [hv w hw, min_self] at hwe hwd
  change e ≤ d at hwd
  change e ≤ s at hwe
  have hc := (local_depths hp (hx w hw).1 hz (hx w hw).2.1 (hx w hw).2.2.1).1
  rw [hv w hw, min_self] at hc
  change s-e ≤ depth p H at hc
  refine ⟨Finset.Ico (d-e) (s-e), ?_, ?_, ?_⟩
  · intro k hk
    exact Finset.mem_range.mpr ((Finset.mem_Ico.mp hk).2.trans_le hc)
  · rw [Nat.card_Ico, show (s-e)-(d-e) = s-d by omega]
    exact (hx w hw).2.2.2
  · intro k hk a ha b hb
    obtain ⟨hkd,hks⟩ := Finset.mem_Ico.mp hk
    have hkd' : d < e+(k+1) := by omega
    have hks' : e+(k+1) ≤ s := by omega
    have hanti (x : ℕ) (h : x ∈ B) : akey p (k+1) x = nkey p (k+1) z := by
      apply (key_neg_iff ..).mpr
      refine ⟨hv x h, ?_⟩
      rw [hv x h, hp.pow_dvd_iff_le_factorization (by omega : x+z≠0)]
      exact hks'.trans (hwmin x h)
    have hnot : akey p (k+1) w ≠ akey p (k+1) z := by
      intro hpos
      have hpow := ((key_eq_iff ..).mp hpos).2
      rw [hv w hw, hp.pow_dvd_iff_le_factorization (Nat.dist_pos_of_ne (hx w hw).2.1).ne'] at hpow
      exact (not_le_of_gt hkd') hpow
    have hrev : akey p (k+1) z = nkey p (k+1) b := by
      obtain ⟨hvb,hdvb⟩ := (key_neg_iff ..).mp (hanti b hb)
      apply (key_neg_iff ..).mpr
      exact ⟨hvb.symm, by rwa [← hvb, add_comm z b]⟩
    have hsame := (hanti a ha).trans (hanti b hb).symm
    have hdiff : akey p (k+1) a ≠ nkey p (k+1) b := by
      rw [hanti a ha, ← hrev, ← hanti w hw]; exact hnot
    rw [ker, if_pos hsame, if_neg hdiff, sub_zero]

end Erdos126
