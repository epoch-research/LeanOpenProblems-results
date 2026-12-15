import Submission.Three

/-!
# Passing to a minimal covering system

Minimizing the product of the moduli forces both irredundancy and closure
under taking divisors greater than one. The pair bound then forces the
actual modulus 3. At each prime the moduli carrying the largest power
must together cover a whole fibre of that prime.
-/

namespace Erdos7.Family
open Finset

attribute [local instance] finiteIndex

structure Minimal (F : Family) : Prop where
  covers : F.Covers
  least : ∀ G : Family, G.Covers → F.period ≤ G.period

lemma minimal_iff : (∃ F : Family, F.Covers) ↔ ∃ F : Family, F.Minimal := by
  classical
  constructor
  · rintro ⟨F, h⟩
    have he : ∃ n, ∃ G : Family, G.Covers ∧ G.period = n := ⟨_, F, h, rfl⟩
    obtain ⟨G, hG, hg⟩ := Nat.find_spec he
    refine ⟨G, hG, fun H hH ↦ ?_⟩
    rw [hg]
    exact Nat.find_min' he ⟨_, hH, rfl⟩
  · rintro ⟨F, hF⟩
    exact ⟨F, hF.covers⟩

variable {F : Family}

/-- Every nonunit positive divisor of a modulus occurs as a modulus. -/
theorem Minimal.divisor (h : F.Minimal) (i : F.ι) {d : ℕ} (hd : 1 < d)
    (hi : d ∣ F.m i) : ∃ j, F.m j = d := by
  classical
  by_contra! hn
  let m := fun j ↦ if j = i then d else F.m j
  have hm (j : F.ι) : m j ∣ F.m j := by
    unfold m
    split
    · next hji => exact hji.symm ▸ hi
    · exact dvd_refl _
  have hl (j : F.ι) : 1 < m j := by unfold m; split; exact hd; exact F.large _
  have hinj : Function.Injective m := by
    intro j k hjk
    unfold m at hjk
    split_ifs at hjk with h1 h2
    · exact h1.trans h2.symm
    · exact False.elim (hn _ hjk.symm)
    · exact False.elim (hn _ hjk)
    · exact F.inj hjk
  let G : Family := ⟨F.ι, m, F.a, hl, fun j ↦ (F.odd j).of_dvd_nat (hm j), hinj⟩
  have hg : G.Covers := by
    intro x
    obtain ⟨j, hj⟩ := h.covers x
    exact ⟨j, (Int.natCast_dvd_natCast.mpr (hm j)).trans hj⟩
  apply (h.least _ hg).not_gt
  change (∏ j, m j) < ∏ j, F.m j
  refine prod_lt_prod (fun j _ ↦ Nat.zero_lt_of_lt (hl j))
    (fun j _ ↦ Nat.le_of_dvd (Nat.zero_lt_of_lt (F.large j)) (hm j)) ⟨i, mem_univ _, ?_⟩
  have hl' := Nat.le_of_dvd (Nat.zero_lt_of_lt (F.large i)) hi
  simp only [m, ↓reduceIte]
  exact lt_of_le_of_ne hl' (hn i).symm

/-- In particular the smallest possible odd modulus must occur. -/
theorem Minimal.contains_three (h : F.Minimal) : ∃ i, F.m i = 3 := by
  obtain ⟨i, hi⟩ := F.three_divides h.covers
  exact h.divisor i (by decide : 1 < 3) hi

/-- The first and second smallest prime divisors occur as actual moduli;
this bounds the latter by 11. -/
theorem Minimal.contains_second (h : F.Minimal) :
    ∃ i, F.m i = 5 ∨ F.m i = 7 ∨ F.m i = 11 := by
  obtain ⟨i, hi | hi | hi⟩ := F.second_prime h.covers
  · obtain ⟨j, hj⟩ := h.divisor i (by decide : 1 < 5) hi
    exact ⟨j, Or.inl hj⟩
  · obtain ⟨j, hj⟩ := h.divisor i (by decide : 1 < 7) hi
    exact ⟨j, Or.inr (Or.inl hj)⟩
  · obtain ⟨j, hj⟩ := h.divisor i (by decide : 1 < 11) hi
    exact ⟨j, Or.inr (Or.inr hj)⟩

/-- Each congruence has a representative hit by no other congruence. -/
theorem Minimal.private_point (h : F.Minimal) (i : F.ι) :
    ∃ x : ℤ, ∀ j, (F.m j : ℤ) ∣ x - F.a j → j = i := by
  classical
  by_contra! hn
  let G : Family := ⟨{j // j ≠ i}, fun j ↦ F.m j, fun j ↦ F.a j,
    fun j ↦ F.large j, fun j ↦ F.odd j, F.inj.comp Subtype.val_injective⟩
  have hg : G.Covers := by
    intro x
    obtain ⟨j, hj, hji⟩ := hn x
    exact ⟨⟨j, hji⟩, hj⟩
  apply (h.least _ hg).not_gt
  have he : G.period = ∏ j ∈ univ.erase i, F.m j := by
    exact (prod_subtype (p := fun j ↦ j ≠ i) (univ.erase i) (by simp) F.m).symm
  have hprod : F.m i * G.period = F.period := by
    rw [he]
    exact mul_prod_erase _ _ (mem_univ i)
  rw [← hprod]
  exact lt_mul_of_one_lt_left G.period_pos (F.large i)

/-- Least common multiple of the moduli. -/
def lcm (F : Family) : ℕ := Finset.lcm univ F.m

lemma dvd_lcm (i : F.ι) : F.m i ∣ F.lcm := Finset.dvd_lcm (mem_univ i)

lemma lcm_pos (F : Family) : 0 < F.lcm :=
  Nat.pos_of_ne_zero <| lcm_ne_zero_iff.mpr fun i _ ↦ (Nat.zero_lt_of_lt (F.large i)).ne'

/-- All moduli carrying the highest power of `p`. -/
def top (F : Family) (p : ℕ) := univ.filter (fun i ↦ ¬F.m i ∣ F.lcm / p)

lemma top_nonempty (F : Family) {p : ℕ} (hp : Nat.Prime p) (hd : p ∣ F.lcm) :
    (F.top p).Nonempty := by
  by_contra hn
  have hs : F.lcm ∣ F.lcm / p := by
    apply Finset.lcm_dvd
    intro j hj
    by_contra h
    exact hn ⟨j, mem_filter.mpr ⟨hj, h⟩⟩
  have hq : 0 < F.lcm / p := Nat.div_pos (Nat.le_of_dvd F.lcm_pos hd) hp.pos
  exact (Nat.div_lt_self F.lcm_pos hp.one_lt).not_ge (Nat.le_of_dvd hq hs)

/-- Cardinality obstruction at each prime in a minimal family. -/
theorem Minimal.top_count (h : F.Minimal) {p : ℕ} (hp : Nat.Prime p) (hd : p ∣ F.lcm) :
    p ≤ (F.top p).card := by
  classical
  let L := F.lcm / p
  have he : p * L = F.lcm := Nat.mul_div_cancel' hd
  obtain ⟨i, hi⟩ := F.top_nonempty hp hd
  have hi' : ¬ F.m i ∣ L := (mem_filter.mp hi).2
  obtain ⟨x, hx⟩ := h.private_point i
  have hh (k : ℕ) := h.covers (x + k * (L : ℤ))
  choose f hf using hh
  have hnd (k : ℕ) : ¬F.m (f k) ∣ L := by
    intro hdv
    have hdiv := Int.natCast_dvd_natCast.mpr hdv
    have hx' : (F.m (f k) : ℤ) ∣ x - F.a (f k) := by
      convert Int.dvd_sub (hf k) (dvd_mul_of_dvd_right hdiv (k : ℤ)) using 1
      ring
    exact hi' ((hx _ hx') ▸ hdv)
  have hs (k l : ℕ) (hkl : k < l) (hl : l < p) (heq : f k = f l) : False := by
    have hk := hf k
    rw [heq] at hk
    have hd' : F.m (f l) ∣ (l-k)*L := by
      apply Int.natCast_dvd_natCast.mp
      convert Int.dvd_sub (hf l) hk using 1
      rw [Int.natCast_mul, Int.natCast_sub hkl.le]
      ring
    have hcop : p.Coprime (l-k) := hp.coprime_iff_not_dvd.mpr fun h' ↦ by
      have := Nat.le_of_dvd (show 0 < l-k by omega) h'
      omega
    have hml : F.m (f l) ∣ p * L := he.symm ▸ dvd_lcm _
    have hgcd := Nat.dvd_gcd hml hd'
    rw [Nat.gcd_mul_right, hcop.gcd_eq_one, one_mul] at hgcd
    exact hnd l hgcd
  apply le_trans (card_range p).symm.le
  apply card_le_card_of_injOn f
  · intro k _
    exact mem_filter.mpr ⟨mem_univ _, hnd k⟩
  · intro k hk l hl heq
    rcases lt_trichotomy k l with hkl|hkl|hkl
    · exact (hs _ _ hkl (mem_range.mp hl) heq).elim
    · exact hkl
    · exact (hs _ _ hkl (mem_range.mp hk) heq.symm).elim

/-- A normalized form of the odd covering problem, collecting the necessary
conditions on a hypothetical least example. -/
theorem canonical_iff :
    (∃ C : StrictCoveringSystem ℤ, ∀ i,
      ¬ C.moduli i ≤ Ideal.span {2} ∧ C.moduli i ≠ ⊤) ↔
    ∃ G : Family, G.Minimal ∧ (∃ i, G.m i = 3) ∧
      (∃ i, G.m i = 5 ∨ G.m i = 7 ∨ G.m i = 11) ∧ 5 ≤ G.primes.card ∧
      (∀ i d, 1 < d → d ∣ G.m i → ∃ j, G.m j = d) ∧
      (∀ p : ℕ, p.Prime → p ∣ G.lcm → p ≤ (G.top p).card) := by
  rw [family_iff, minimal_iff]
  constructor
  · rintro ⟨G, hG⟩
    exact ⟨G, hG, hG.contains_three, hG.contains_second, G.five_primes hG.covers,
      fun i _ ↦ hG.divisor i, fun _ ↦ hG.top_count⟩
  · rintro ⟨G, hG, _⟩
    exact ⟨G, hG⟩

end Erdos7.Family
