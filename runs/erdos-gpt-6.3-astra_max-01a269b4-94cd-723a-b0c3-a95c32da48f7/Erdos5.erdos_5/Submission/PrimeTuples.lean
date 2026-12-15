import Submission.Sieve

/-!
# Upper bounds for shifted prime tuples on a progression

For a triple with shifts at most `L`, each of the three pairs of shifts can
coincide modulo at most one prime above `√L`. Discarding those primes therefore
costs only an absolute constant in the upper sieve.
-/

open Finset Real

namespace Erdos5.Sift

private lemma hits {p W : ℕ} (hp : 0 < p) (hw : p.Coprime W) (u a : ℕ) :
    ∑ i ∈ range p, (if p ∣ u + W*i + a then (1 : ℝ) else 0) = 1 := by
  have he := affine_sum hp hw (u+a) (fun j => if p ∣ j then (1 : ℝ) else 0) (by
    intro x y h
    have hh : p ∣ x ↔ p ∣ y := by
      simp only [← Nat.modEq_zero_iff_dvd]
      exact ⟨fun h' => h.symm.trans h', h.trans⟩
    simp only [hh])
  simp_rw [add_right_comm u a] at he
  refine he.trans ?_
  rw [sum_eq_single_of_mem 0 (mem_range.mpr hp)]
  · simp
  · intro j hj hn
    exact if_neg fun hd => (mem_range.mp hj).not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd)

private lemma hit_count {T : Finset ℕ} {p W : ℕ} (hp : 0 < p) (hw : p.Coprime W) (u : ℕ)
    (hT : ∀ a ∈ T, ∀ b ∈ T, a ≡ b [MOD p] → a = b) :
    ((range p).filter (fun i => ∃ a ∈ T, p ∣ u + W*i + a)).card = T.card := by
  have ha (i : ℕ) :
      (if ∃ a ∈ T, p ∣ u + W*i + a then (1 : ℝ) else 0) =
        ∑ a ∈ T, if p ∣ u + W*i + a then (1 : ℝ) else 0 := by
    split
    · next h =>
      obtain ⟨a, ha, hd⟩ := h
      rw [sum_eq_single_of_mem a ha, if_pos hd]
      intro b hb hne
      refine if_neg fun h => hne (hT b hb a ha ?_)
      exact Nat.ModEq.add_left_cancel' (u + W*i)
        ((Nat.modEq_zero_iff_dvd.mpr h).trans (Nat.modEq_zero_iff_dvd.mpr hd).symm)
    · next h =>
      exact (sum_eq_zero (fun a ha => if_neg fun hd => h ⟨a, ha, hd⟩)).symm
  apply Nat.cast_injective (R := ℝ)
  rw [← sum_boole]
  simp_rw [ha]
  rw [sum_comm]
  simp only [hits hp hw u, sum_const, nsmul_eq_mul, mul_one]

/-- Upper sieve on `u + W*i` for tuples whose shifts are distinct modulo every
prime in `F`. The other primes are unrestricted. -/
theorem tuple_bound {T F : Finset ℕ} {u W M R : ℕ} (hR : 1 < R) (hu : R < u)
    (hM : R^48 ≤ M) (hT : T.card ≤ 3)
    (hF : ∀ p ∈ F, Nat.Prime p ∧ 6 < p ∧ p ≤ R)
    (hw : ∀ p ∈ F, p.Coprime W)
    (hd : ∀ p ∈ F, ∀ a ∈ T, ∀ b ∈ T, a ≡ b [MOD p] → a = b) :
    (((range M).filter (fun i => ∀ a ∈ T, (u + W*i + a).Prime)).card : ℝ) ≤
      4 * M * (∏ p ∈ F, (1 - 1 / (p : ℝ))) ^ T.card := by
  rw [← prod_pow]
  refine sift_bound hR hT hF hM (filter_subset _ _)
    (fun p i => ∃ a ∈ T, p ∣ u + W*i + a) ?_ ?_ ?_
  · intro p _ x y h
    have hxy (a : ℕ) : p ∣ u + W*x + a ↔ p ∣ u + W*y + a := by
      have h' := ((h.mul_left W).add_left u).add_right a
      simp only [← Nat.modEq_zero_iff_dvd]
      exact ⟨fun hh => h'.symm.trans hh, h'.trans⟩
    simp only [hxy]
  · exact fun p hp => hit_count (hF p hp).1.pos (hw p hp) u (hd p hp)
  · intro i hi p hp
    rintro ⟨a, ha, hd⟩
    obtain ⟨_, hp', hpR⟩ := hF p hp
    rcases ((mem_filter.mp hi).2 a ha).eq_one_or_self_of_dvd p hd with h|h <;> omega

/-- Small-prime compensation factor for the upper sieve. -/
noncomputable def scaleFactor (w R : ℕ) : ℝ :=
  (1 / log R) / ∏ p ∈ (range (w+1)).filter Nat.Prime, (1 - 1 / (p : ℝ))

private lemma euler_pos {p : ℕ} (h : p.Prime) : 0 < 1 - 1 / (p : ℝ) :=
  sub_pos.mpr ((div_lt_one (Nat.cast_pos.mpr h.pos)).mpr (by exact_mod_cast h.one_lt))

theorem scaleFactor_pos {w R : ℕ} (hR : 1 < R) : 0 < scaleFactor w R := by
  refine div_pos (one_div_pos.mpr (log_pos ?_)) (prod_pos fun p hp => ?_)
  · exact_mod_cast hR
  · exact euler_pos (mem_filter.mp hp).2

/-- Primes left for the upper sieve after imposing the small-prime conditions. -/
def band (w R : ℕ) : Finset ℕ := (Ioc w R).filter Nat.Prime

theorem band_prod_le {w R : ℕ} (hw : w ≤ R) (hR : 1 < R) :
    ∏ p ∈ band w R, (1 - 1 / (p : ℝ)) ≤ scaleFactor w R := by
  let S (u : ℕ) := (range (u+1)).filter Nat.Prime
  have hsub : S w ⊆ S R := filter_subset_filter _ (range_mono (Nat.succ_le_succ hw))
  have he : band w R = S R \ S w := by
    ext p
    simp only [band, S, mem_filter, mem_sdiff, mem_Ioc, mem_range]
    by_cases h : p.Prime
    · simp only [h, and_true]; omega
    · simp [h]
  rw [he, scaleFactor, le_div_iff₀ (prod_pos (fun p hp => euler_pos (mem_filter.mp hp).2)),
    prod_sdiff hsub, le_div_iff₀ (log_pos (by exact_mod_cast hR)), mul_comm]
  exact euler_bound hR

private lemma miss_prod {F S : Finset ℕ} (hp : ∀ p ∈ F, Nat.Prime p) (hs : S ⊆ F) :
    ∏ p ∈ F \ S, (1 - 1 / (p : ℝ)) ≤
      2^S.card * ∏ p ∈ F, (1 - 1 / (p : ℝ)) := by
  rw [← prod_sdiff hs, mul_left_comm]
  refine le_mul_of_one_le_right
    (prod_nonneg (fun p hm => (euler_pos (hp p (mem_sdiff.mp hm).1)).le)) ?_
  rw [← prod_const, ← prod_mul_distrib]
  apply one_le_prod
  intro p hm
  have h := hp p (hs hm)
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast h.two_le
  have := (div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 1 by norm_num) (by norm_num) h2)
  linarith

private def coll (w R a b : ℕ) := (band w R).filter fun p => a ≡ b [MOD p]

private lemma coll_card {w R L a b : ℕ} (hl : L ≤ w^2) (ha : a ≤ L) (hb : b ≤ L)
    (hab : a ≠ b) : (coll w R a b).card ≤ 1 := by
  rw [card_le_one]
  intro p hp q hq
  obtain ⟨hpF, hpab⟩ := mem_filter.mp hp
  obtain ⟨hqF, hqab⟩ := mem_filter.mp hq
  obtain ⟨hp', hp⟩ := mem_filter.mp hpF
  obtain ⟨hq', hq⟩ := mem_filter.mp hqF
  have hw := (mem_Ioc.mp hp').1
  have hw' := (mem_Ioc.mp hq').1
  have hlt : L < p*q := hl.trans_lt (by rw [sq]; exact Nat.mul_lt_mul_of_lt_of_lt hw hw')
  by_contra hpq
  have hc := (Nat.coprime_primes hp hq).mpr hpq
  rcases hab.lt_or_gt with h|h
  · have hd := hc.mul_dvd_of_dvd_of_dvd ((Nat.modEq_iff_dvd' h.le).mp hpab)
      ((Nat.modEq_iff_dvd' h.le).mp hqab)
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) hd
    omega
  · have hd := hc.mul_dvd_of_dvd_of_dvd ((Nat.modEq_iff_dvd' h.le).mp hpab.symm)
      ((Nat.modEq_iff_dvd' h.le).mp hqab.symm)
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) hd
    omega

/-- The third factorial moment for a prescribed triple, uniformly in its
position, provided the unsieved modulus has no prime factors in `(w,R]`. -/
theorem triple_bound {w R L a b c u M W : ℕ}
    (hw : 6 ≤ w) (hr : w ≤ R) (hu : R < u) (hM : R^48 ≤ M)
    (hW : ∀ p ∈ band w R, Nat.Coprime p W)
    (hl : L ≤ w^2) (ha : a ≤ L) (hb : b ≤ L) (hc : c ≤ L)
    (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) :
    (((range M).filter (fun i => (u + W*i + a).Prime ∧ (u + W*i + b).Prime ∧
      (u + W*i + c).Prime)).card : ℝ) ≤ 2048 * scaleFactor w R ^ 3 * M := by
  let S := coll w R a b ∪ coll w R c a ∪ coll w R c b
  let F := band w R \ S
  let T : Finset ℕ := {a,b,c}
  have hR : 1 < R := by omega
  have hcard : T.card = 3 := by
    rw [show T = insert a {b,c} from rfl, card_insert_of_notMem (by simp [hab, hca.symm]),
      card_pair hcb.symm]
  have hF (p) (hp : p ∈ F) : Nat.Prime p ∧ 6 < p ∧ p ≤ R := by
    obtain ⟨hp', hprime⟩ := mem_filter.mp (mem_sdiff.mp hp).1
    obtain ⟨hw', hr'⟩ := mem_Ioc.mp hp'
    exact ⟨hprime, hw.trans_lt hw', hr'⟩
  have hd (p) (hp : p ∈ F) : ∀ x ∈ T, ∀ y ∈ T, x ≡ y [MOD p] → x = y := by
    obtain ⟨hp', hn⟩ := mem_sdiff.mp hp
    simp only [S, coll, mem_union, mem_filter, hp', true_and, not_or] at hn
    obtain ⟨⟨h₁,h₂⟩,h₃⟩ := hn
    simp only [T, mem_insert, mem_singleton]
    rintro x (rfl|rfl|rfl) y (rfl|rfl|rfl) h
    all_goals
      first
      | rfl
      | exact (h₁ h).elim
      | exact (h₁ h.symm).elim
      | exact (h₂ h).elim
      | exact (h₂ h.symm).elim
      | exact (h₃ h).elim
      | exact (h₃ h.symm).elim
  have hs : S ⊆ band w R := union_subset (union_subset (filter_subset _ _) (filter_subset _ _))
    (filter_subset _ _)
  have hsize : S.card ≤ 3 := by
    have h1 : (coll w R a b).card ≤ 1 := coll_card hl ha hb hab
    have h2 : (coll w R c a).card ≤ 1 := coll_card hl hc ha hca
    have h3 : (coll w R c b).card ≤ 1 := coll_card hl hc hb hcb
    exact (card_union_le _ _).trans (by have := card_union_le (coll w R a b) (coll w R c a); omega)
  have hproj : ∏ p ∈ F, (1 - 1 / (p : ℝ)) ≤ 8 * scaleFactor w R := by
    apply (miss_prod (fun p hp => (mem_filter.mp hp).2) hs).trans
    refine mul_le_mul ?_ (band_prod_le hr hR)
      (prod_nonneg fun p hp => (euler_pos (mem_filter.mp hp).2).le) (by norm_num)
    exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hsize).trans (by norm_num)
  have h := tuple_bound hR hu hM hcard.le hF (fun p hp => hW p (mem_sdiff.mp hp).1) hd
  rw [hcard] at h
  simp only [T, forall_mem_insert, mem_singleton, forall_eq] at h
  refine h.trans ?_
  have hn : 0 ≤ ∏ p ∈ F, (1 - 1 / (p : ℝ)) :=
    prod_nonneg (fun p hp => (euler_pos (hF p hp).1).le)
  calc
    _ ≤ 4 * (M : ℝ) * (8 * scaleFactor w R)^3 := by gcongr
    _ = _ := by ring

end Erdos5.Sift
