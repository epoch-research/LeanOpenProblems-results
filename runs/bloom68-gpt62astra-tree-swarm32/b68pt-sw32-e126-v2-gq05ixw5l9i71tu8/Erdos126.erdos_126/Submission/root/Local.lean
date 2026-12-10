import Submission.Base

/-!
# Signed congruence counts

At the level `p^k` label `a` by its `p`-valuation and its unit part modulo
`p^k`. The kernel `ker` detects equal labels minus labels opposite in the
residue coordinate. Each sum of kernel entries over a set of vertices is
therefore nonnegative by pairing the populations of opposite labels.
-/

namespace Erdos126

theorem mod_same {p k a b u v c : ℕ} (hp : p.Prime) (hc : ¬ p ∣ c)
    (hu : u = c * rn a b) (hv : v = c * rn b a) :
    (p ^ k ∣ rd a b ↔ (u : ZMod (p ^ k)) = v) ∧
    (p ^ k ∣ rs a b ↔ (u : ZMod (p ^ k)) = -(v : ZMod (p ^ k))) := by
  have hc' : IsUnit (c : ZMod (p ^ k)) := (ZMod.isUnit_iff_coprime ..).mpr
    (Nat.Coprime.pow_right _ (hp.coprime_iff_not_dvd.mpr hc).symm)
  rw [hu, hv, Nat.cast_mul, Nat.cast_mul, ← mul_neg, hc'.mul_right_inj, hc'.mul_right_inj]
  constructor
  · rcases le_total (rn a b) (rn b a) with h | h
    · rw [rd, Nat.dist_eq_sub_of_le h, ZMod.natCast_eq_natCast_iff, Nat.modEq_iff_dvd' h]
    · rw [rd, Nat.dist_eq_sub_of_le_right h, eq_comm (a := (rn a b : ZMod (p ^ k))),
        ZMod.natCast_eq_natCast_iff, Nat.modEq_iff_dvd' h]
  · rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add, ZMod.natCast_eq_zero_iff, rs]

theorem tag_nontriv {p k u : ℕ} (hp : p.Prime) (hk : skip p < k) (hu : ¬p ∣ u) :
    (u : ZMod (p^k)) ≠ -(u : ZMod (p^k)) := by
  intro h
  have hz : ((2 * u : ℕ) : ZMod (p^k)) = 0 := by
    push_cast
    rw [two_mul, add_eq_zero_iff_eq_neg]
    exact h
  have hc := (hp.coprime_iff_not_dvd.mpr hu).pow_left k
  have hle := Nat.le_of_dvd (by decide : 0 < 2)
    (hc.dvd_of_dvd_mul_right ((ZMod.natCast_eq_zero_iff _ _).mp hz))
  by_cases he : p = 2
  · subst p
    simp [skip] at hk
    have h4 : (2 : ℕ)^2 ≤ 2^k := Nat.pow_le_pow_right (by decide) hk
    omega
  · simp [skip, he] at hk
    have hpk := le_self_pow₀ (a := p) hp.one_lt.le hk.ne'
    have hp2 := hp.two_le
    omega

private theorem rn_fac_td {a b p : ℕ} (ha : 0<a) (hb : 0<b) :
    (rn a b).factorization p = a.factorization p - min (a.factorization p) (b.factorization p) := by
  simp [rn, Nat.factorization_div (Nat.gcd_dvd_left a b), Nat.factorization_gcd ha.ne' hb.ne',
    Finsupp.tsub_apply, Finsupp.inf_apply]

private theorem rn_ndvd_dvd_td {a b p : ℕ} (hp : p.Prime) (ha : 0<a) (hb : 0<b)
    (h : a.factorization p < b.factorization p) : ¬ p ∣ rn a b ∧ p ∣ rn b a := by
  constructor
  · intro h₁
    have h₂ : 0 < rn a b := Nat.div_pos (Nat.le_of_dvd ha (a.gcd_dvd_left b))
      (Nat.gcd_pos_of_pos_left b ha)
    have h₃ := hp.factorization_pos_of_dvd h₂.ne' h₁
    simp [rn_fac_td ha hb, min_eq_left h.le] at h₃
  · apply Nat.dvd_of_factorization_pos
    rw [rn_fac_td hb ha, min_eq_right h.le]
    omega

private theorem ndvd_dist_td {a b p : ℕ} (ha : ¬ p ∣ a) (hb : p ∣ b) : ¬ p ∣ Nat.dist a b := by
  rcases le_total a b with hab | hba
  · rw [Nat.dist_eq_sub_of_le hab, Nat.dvd_sub_iff_right hab hb]
    exact ha
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hba, Nat.dvd_sub_iff_left hba hb]
    exact ha

theorem tag_unequal {a b p k : ℕ} (hp : p.Prime) (hk : 0<k) (ha : 0<a) (hb : 0<b)
    (hv : a.factorization p ≠ b.factorization p) : ¬p^k ∣ rd a b ∧ ¬p^k ∣ rs a b := by
  have hpk := dvd_pow_self p hk.ne'
  rcases lt_or_gt_of_ne hv with h | h
  · obtain ⟨h₁,h₂⟩ := rn_ndvd_dvd_td hp ha hb h
    exact ⟨fun hh => ndvd_dist_td h₁ h₂ (hpk.trans hh),
      fun hh => h₁ ((Nat.dvd_add_iff_left h₂).mpr (hpk.trans hh))⟩
  · obtain ⟨h₁,h₂⟩ := rn_ndvd_dvd_td hp hb ha h
    rw [rd, Nat.dist_comm]
    exact ⟨fun hh => ndvd_dist_td h₁ h₂ (hpk.trans hh),
      fun hh => h₁ ((Nat.dvd_add_iff_right h₂).mpr (hpk.trans hh))⟩

private theorem sum_delta_sub {α : Type*} [DecidableEq α] (C : Finset α)
    (x y : α) (hx : x ∈ C) (hy : y ∈ C) (h : α → ℝ) :
    ∑ u ∈ C, ((if x = u then (1:ℝ) else 0) - (if y = u then (1:ℝ) else 0))*h u = h x - h y := by
  simp_rw [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
  simp [hx, hy]

/-- Equal-label pairs outnumber opposite-label pairs for any involution:
 twice the signed count is the sum of the squared population imbalances. -/
theorem pair_psd {I α : Type*} [DecidableEq α] (B : Finset I) (tag : I → α) (neg : α → α)
    (hn : Function.Involutive neg) :
    0 ≤ ∑ a ∈ B, ∑ b ∈ B, ((if tag a = tag b then (1:ℝ) else 0) - (if tag a = neg (tag b) then (1:ℝ) else 0)) := by
  classical
  let C := B.image tag ∪ B.image (neg ∘ tag)
  let e (a : I) (u : α) : ℝ := (if tag a = u then 1 else 0) - (if neg (tag a) = u then 1 else 0)
  have h a (ha : a ∈ B) b : ∑ u ∈ C, e a u * e b u =
      2*((if tag a = tag b then (1:ℝ) else 0) - (if tag a = neg (tag b) then (1:ℝ) else 0)) := by
    rw [show ∑ u ∈ C, e a u * e b u = e b (tag a) - e b (neg (tag a)) from
      sum_delta_sub C _ _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha))
        (Finset.mem_union_right _ (Finset.mem_image_of_mem (neg ∘ tag) ha)) (e b)]
    have h₂ : tag b = neg (tag a) ↔ tag a = neg (tag b) := by
      constructor
      · intro h; rw [h, hn]
      · intro h; rw [h, hn]
    simp only [e, hn.injective.eq_iff, h₂, @eq_comm α (tag b) (tag a), @eq_comm α (neg (tag b)) (tag a)]
    ring
  have hn0 : 0 ≤ ∑ u ∈ C, (∑ a ∈ B, e a u)^2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum] at hn0
  rw [Finset.sum_comm] at hn0
  simp_rw [Finset.sum_comm (s := C) (t := B)] at hn0
  have heq : (∑ a ∈ B, ∑ b ∈ B, ∑ u ∈ C, e a u * e b u) =
      2*(∑ a ∈ B, ∑ b ∈ B, ((if tag a = tag b then (1:ℝ) else 0) - (if tag a = neg (tag b) then (1:ℝ) else 0))) := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b _ ↦ h a ha b
  rw [heq] at hn0
  linarith

def ordp (p a : ℕ) := a.factorization p
def up (p a : ℕ) := a / p ^ ordp p a

theorem tag_coprime {p a : ℕ} (hp : p.Prime) (ha : 0 < a) : ¬ p ∣ up p a :=
  Nat.not_dvd_ordCompl hp ha.ne'

private theorem tag_factor {p z g : ℕ} (hp : p.Prime) (hd : g ∣ z)
    (hord : ordp p g = ordp p z) : up p z = up p g * (z / g) := by
  apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos (ordp p g))
  calc p ^ ordp p g * up p z = z := by
         rw [hord]
         exact Nat.ordProj_mul_ordCompl_eq_self z p
       _ = g * (z / g) := (Nat.mul_div_cancel' hd).symm
       _ = p ^ ordp p g * (up p g * (z / g)) := by
         rw [← mul_assoc]
         exact congrArg (fun u : ℕ => u * (z / g)) (Nat.ordProj_mul_ordCompl_eq_self g p).symm

theorem tag_same {a b p : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b)
    (hv : ordp p a = ordp p b) :
    ∃ c : ℕ, ¬ p ∣ c ∧ up p a = c * rn a b ∧ up p b = c * rn b a := by
  have hg : ordp p (a.gcd b) = ordp p a := by
    simpa only [ordp, Nat.factorization_gcd ha.ne' hb.ne', Finsupp.inf_apply] using
      (show min (ordp p a) (ordp p b) = ordp p a by rw [hv, min_self])
  refine ⟨up p (a.gcd b), tag_coprime hp (Nat.gcd_pos_of_pos_left _ ha),
    tag_factor hp (a.gcd_dvd_left b) hg, ?_⟩
  simpa [rn, Nat.gcd_comm b a] using tag_factor hp (a.gcd_dvd_right b) (hg.trans hv)

private def redTag (p k a : ℕ) : ℕ × ZMod (p ^ k) :=
  (ordp p a, (up p a : ZMod (p ^ k)))

private def tagFlip {m : ℕ} (t : ℕ × ZMod m) : ℕ × ZMod m := (t.1, -t.2)

private theorem tagFlip_involutive (m : ℕ) : Function.Involutive (@tagFlip m) := by
  rintro ⟨a,b⟩
  simp [tagFlip]

private theorem redTag_iff {p k a b : ℕ} (hp : p.Prime) (hk : 0 < k)
    (ha : 0 < a) (hb : 0 < b) :
    (p ^ k ∣ rd a b ↔ redTag p k a = redTag p k b) ∧
      (p ^ k ∣ rs a b ↔ redTag p k a = tagFlip (redTag p k b)) := by
  by_cases h : ordp p a = ordp p b
  · obtain ⟨c, hc, hca, hcb⟩ := tag_same hp ha hb h
    have hh := mod_same (k := k) hp hc hca hcb
    simpa [redTag, tagFlip, h] using hh
  · obtain ⟨hd, hs⟩ := tag_unequal (a := a) (b := b) hp hk ha hb h
    simp [redTag, tagFlip, h, hd, hs]

theorem ker_psd (B : Finset ℕ) (hpos : ∀ a ∈ B, 0 < a) {p k : ℕ}
    (hp : p.Prime) (hk : 0 < k) : 0 ≤ ∑ a ∈ B, ∑ b ∈ B, ker p k a b := by
  have h := pair_psd B (redTag p k) tagFlip (tagFlip_involutive (p ^ k))
  convert h using 1
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  obtain ⟨hd,hs⟩ := redTag_iff hp hk (hpos _ ha) (hpos _ hb)
  simp only [ker, hd, hs]

theorem ker_cluster {p k x a b : ℕ} (hp : p.Prime) (hk : skip p < k)
    (hx : 0 < x) (ha : 0 < a) (hb : 0 < b)
    (hxa : p ^ k ∣ rs x a) (hxb : p ^ k ∣ rs x b) : ker p k a b = 1 := by
  have hk' : 0 < k := lt_of_le_of_lt (Nat.zero_le _) hk
  have hxat := (redTag_iff hp hk' hx ha).2.mp hxa
  have hxbt := (redTag_iff hp hk' hx hb).2.mp hxb
  have heq : redTag p k a = redTag p k b :=
    (tagFlip_involutive _).injective (hxat.symm.trans hxbt)
  have hne : redTag p k a ≠ tagFlip (redTag p k b) := by
    rw [heq]
    intro h
    exact tag_nontriv hp hk (tag_coprime hp hb) (congrArg Prod.snd h)
  have hiff := redTag_iff hp hk' ha hb
  rw [ker, if_pos (hiff.1.mpr heq), if_neg (fun h => hne (hiff.2.mp h)), sub_zero]

end Erdos126
