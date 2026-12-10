import Submission.Keys
import Submission.Valuations

/-! Expanding the sum/difference valuations by congruence depth. -/

namespace Erdos126

private lemma modEq_dist {a b m : ℕ} : (a:ℤ) ≡ (b:ℤ) [ZMOD (m:ℤ)] ↔ m ∣ a.dist b := by
  rw [Int.natCast_modEq_iff]
  rcases le_total a b with h | h
  · rw [Nat.dist_eq_sub_of_le h, Nat.modEq_iff_dvd' h]
  · rw [Nat.dist_eq_sub_of_le_right h, ← Nat.modEq_iff_dvd' h]
    exact ⟨fun hh => hh.symm,fun hh => hh.symm⟩

private lemma modEq_sum {a b m : ℕ} : (a:ℤ) ≡ -(b:ℤ) [ZMOD (m:ℤ)] ↔ m ∣ a+b := by
  rw [Int.modEq_iff_dvd, show -(b:ℤ)-a = -↑(a+b : ℕ) by push_cast; ring, dvd_neg, Int.natCast_dvd_natCast]

private lemma same_iff {p k a b : ℕ} (hp : p.Prime) (hab : a ≠ b) (hv : a.factorization p=b.factorization p) :
    akey p k a = akey p k b ↔ a.factorization p + k ≤ (a.dist b).factorization p := by
  rw [← hp.pow_dvd_iff_le_factorization (Nat.dist_pos_of_ne hab).ne', ← modEq_dist]
  simp [akey, hv, Int.ModEq]

private lemma opp_iff {p k a b : ℕ} (hp : p.Prime) (ha : 0<a) (hv : a.factorization p=b.factorization p) :
    akey p k a = nkey p k b ↔ a.factorization p + k ≤ (a+b).factorization p := by
  rw [← hp.pow_dvd_iff_le_factorization (show a+b≠0 by omega), ← modEq_sum]
  simp [akey,nkey,hv,Int.ModEq]

private lemma same_iff_gcd_dist (a b : ℕ) : a.gcd (a.dist b) = a.gcd b := by
  rcases le_total a b with h| h
  · simp [Nat.dist_eq_sub_of_le h,h]
  · simp [Nat.dist_eq_sub_of_le_right h,h]

private lemma factor_minima (p : ℕ) {a b : ℕ} (ha : 0<a) (hb : 0<b) (hab : a≠b) :
    (min (a.factorization p) (b.factorization p) = min (a.factorization p) ((a.dist b).factorization p)) ∧
    (min (a.factorization p) (b.factorization p) = min (a.factorization p) ((a+b).factorization p)) := by
  have hdist := (Nat.dist_pos_of_ne hab).ne'
  have hsum : a+b≠0 := by omega
  have hfac (n) (h0 : n≠0) : min (a.factorization p) (n.factorization p) = (a.gcd n).factorization p := by
    rw [Nat.factorization_gcd ha.ne' h0]; rfl
  rw [hfac b hb.ne', hfac (a.dist b) hdist, hfac (a+b) hsum, same_iff_gcd_dist, Nat.gcd_self_add_right]
  exact ⟨rfl,rfl⟩

private lemma val_equal_of_large {p a b : ℕ} (ha:0<a) (hb:0<b) (hab:a≠b)
    (hlt:(a.dist b).factorization p < (a+b).factorization p) : a.factorization p = b.factorization p := by
  obtain ⟨h1,h2⟩ := factor_minima p ha hb hab
  obtain ⟨h3,h4⟩ := factor_minima p hb ha hab.symm
  rw [Nat.dist_comm b a] at h3
  rw [add_comm b a] at h4
  omega

private lemma sum_count_initial (e d n : ℕ) (h : d-e ≤ n) :
    (∑ k ∈ Finset.range n, if e+(k+1) ≤ d then (1:ℝ) else 0) = ↑(d-e) := by
  have hfil : (Finset.range n).filter (fun k => e+(k+1)≤d) = Finset.range (d-e) := by
    ext k; simp; omega
  rw [← Finset.sum_filter, hfil]; simp

private lemma sum_ker_levels {p a b : ℕ} {H : ℝ} (hp:p.Prime) (ha:0<a) (hb:0<b) (hab:a≠b) (hh:ht a b≤H) :
    (∑ k ∈ Finset.range (depth p H), ker p (k+1) a b) = ((a.dist b).factorization p:ℝ) - ((a+b).factorization p:ℝ) := by
  have ⟨h1,h2⟩ := factor_minima p ha hb hab
  have ⟨h3,h4⟩ := factor_minima p hb ha hab.symm
  rw [Nat.dist_comm b a] at h3
  rw [add_comm b a] at h4
  by_cases hv : a.factorization p=b.factorization p
  · obtain ⟨hdb,hdc⟩ := local_depths hp ha hb hab hh
    rw [← hv, min_self] at h1 h2 hdb hdc
    simp only [ker, same_iff hp hab hv, opp_iff hp ha hv, Finset.sum_sub_distrib,
      sum_count_initial _ _ _ hdb, sum_count_initial _ _ _ hdc, Nat.cast_sub (by omega : a.factorization p ≤ (a+b).factorization p),
      Nat.cast_sub (by omega : a.factorization p ≤ (a.dist b).factorization p)]
    ring
  · have hkl (k) : ker p k a b=0 := by simp [ker,akey,nkey,hv]
    have hs : (a.dist b).factorization p = (a+b).factorization p := by omega
    simp [hkl,hs]

noncomputable def delta (P : Finset ℕ) (H : ℝ) (a b : ℕ) : ℝ :=
  ∑ p ∈ P, (∑ k ∈ Finset.range (depth p H), ker p (k+1) a b)*Real.log p

lemma delta_nonpos {P : Finset ℕ} {H : ℝ} {a b : ℕ} (hP : ∀ p ∈ P, Nat.Prime p) (ha:0<a) (hb:0<b) (hab:a≠b) (hh:ht a b ≤ H) (hs:(a+b).primeFactors ⊆ P) : delta P H a b ≤ 0 := by
  unfold delta
  apply le_trans (b := ∑ p∈P, (((a.dist b).factorization p:ℝ) - ((a+b).factorization p:ℝ)) * Real.log p)
  · exact (Finset.sum_congr rfl (fun p hp => by rw [sum_ker_levels (hP p hp) ha hb hab hh])).le
  · exact weighted_delta_nonpos ha hb hab hs

lemma common_levels {B : Finset ℕ} {p z : ℕ} {L H : ℝ} (hp:p.Prime) (hz:0<z) (hB:B.Nonempty) (hL:0<L) (hx:∀ x∈B, 0<x ∧ x≠z ∧ ht x z ≤ H ∧ L ≤ uLoc p x z) :
    ∃ T ⊆ Finset.range (depth p H), L ≤ (T.card:ℝ)*Real.log p ∧ ∀ k∈T, ∀ a∈B, ∀ b∈B, ker p (k+1) a b = 1 := by
  obtain ⟨x₀,hx₀,hmin⟩ := Finset.exists_min_image B (fun x => (x+z).factorization p) hB
  let e := z.factorization p
  let s := (x₀+z).factorization p
  let d := (x₀.dist z).factorization p
  have heq {x} (hxB : x∈B) : x.factorization p = e := by
    obtain ⟨hx1,hx2,hx3,hx4⟩ := hx x hxB
    apply val_equal_of_large hx1 hz hx2
    by_contra! hle
    simp [uLoc, Nat.sub_eq_zero_of_le hle] at hx4
    linarith
  have h0 := hx x₀ hx₀
  have hv0 := heq hx₀
  have ⟨hd',hs'⟩ := factor_minima p h0.1 hz h0.2.1
  change x₀.factorization p = z.factorization p at hv0
  rw [hv0,min_self] at hd' hs'
  have hed : e ≤ d := by change z.factorization p ≤ (x₀.dist z).factorization p; omega
  have hes : e ≤ s := by change z.factorization p ≤ (x₀+z).factorization p; omega
  have hDepth := (local_depths hp h0.1 hz h0.2.1 h0.2.2.1).1
  rw [hv0,min_self] at hDepth
  change s-e ≤ _ at hDepth
  let T := Finset.Ico (d-e) (s-e)
  refine ⟨T, fun k hk => Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_Ico.mp hk).2 hDepth), ?_, ?_⟩
  · have hCard : T.card = s - d := by simp only [T, Nat.card_Ico]; omega
    rw [hCard]; exact h0.2.2.2
  · intro k hk a ha b hb
    have hl := (Finset.mem_Ico.mp hk).1
    have hr := (Finset.mem_Ico.mp hk).2
    have hopp {x} (hxB : x∈B) : akey p (k+1) x = nkey p (k+1) z := by
      apply (opp_iff hp (hx x hxB).1 (heq hxB)).2
      have hxe := heq hxB
      have hminx : s ≤ (x+z).factorization p := hmin x hxB
      omega
    have hsame0 : akey p (k+1) x₀ ≠ akey p (k+1) z := by
      intro h
      have hq := (same_iff hp h0.2.1 (heq hx₀)).mp h
      change x₀.factorization p + (k+1) ≤ d at hq
      have hxe : x₀.factorization p=e := heq hx₀
      omega
    have hne0 : nkey p (k+1) z ≠ akey p (k+1) z := by simpa only [hopp hx₀] using hsame0
    have hneg (x) (hxB : x∈B) : nkey p (k+1) x = akey p (k+1) z := by
      apply Prod.ext ?_ ?_
      · exact heq hxB
      · have h1 := hopp hxB
        have h2 : (x:ℤ) ≡ -(z:ℤ) [ZMOD (p:ℤ)^(z.factorization p+(k+1))] := by
          have hh := congrArg Prod.snd h1
          simpa only [Int.ModEq,akey,nkey,heq hxB,e] using hh
        have h3 := h2.neg.eq
        simpa only [nkey, akey, heq hxB, e, neg_neg] using h3
    simp [ker, hopp ha, hopp hb, hneg b hb, hne0]

end Erdos126
