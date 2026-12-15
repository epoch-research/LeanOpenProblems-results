import Submission.PrimeBands

/-!
# Spreading divisors on the logarithmic scale

A prime `p ∣ m` can be used to double any subset of the divisors of `m` whose
logarithmic diameter is less than `log p`. For the logarithmic root weight we
can arrange to do this any fixed number of times with small exceptional mass.
-/

noncomputable section
open Filter Finset Real Polynomial
open scoped ArithmeticFunction.sigma

namespace Erdos975

def Narrow (α : ℝ) (N : ℕ) (S : Finset ℕ) : Prop :=
  ∀ d ∈ S, ∀ e ∈ S, log d - log e ≤ α * log N

def Spread (r N : ℕ) (α : ℝ) (d : ℕ) : Prop :=
  ∀ m : ℕ, d ∣ m → ∀ S ⊆ m.divisors, Narrow α N S → 2 ^ r * #S ≤ σ 0 m

variable {α β ε : ℝ} {N m p d r : ℕ} {S : Finset ℕ}

private def move (p d : ℕ) : ℕ := if p ∣ d then d / p else p * d

private lemma log_move (hp : p.Prime) (hd : 0 < d) :
    log (move p d) = log d - log p ∨ log (move p d) = log d + log p := by
  have hp' := hp.pos
  unfold move
  split_ifs with h
  · left
    rw [Nat.cast_div_charZero h, log_div (by positivity) (by positivity)]
  · right
    rw [Nat.cast_mul, log_mul (by positivity) (by positivity), add_comm]

private lemma move_dvd (hp : p.Prime) (hpm : p ∣ m) (hdm : d ∣ m) : move p d ∣ m := by
  unfold move
  split_ifs with h
  · exact (Nat.div_dvd_of_dvd h).trans hdm
  · exact (hp.coprime_iff_not_dvd.mpr h).mul_dvd_of_dvd_of_dvd hpm hdm

private lemma card_double (hp : p.Prime) (hS : S ⊆ m.divisors) (h : Narrow α N S)
    (hα : α * log N < log p) : #(S ∪ S.image (move p)) = 2 * #S := by
  have hd (d : ℕ) (hd : d ∈ S) := log_move hp (Nat.pos_of_mem_divisors (hS hd))
  have hdis : Disjoint S (S.image (move p)) := by
    apply disjoint_left.mpr
    rintro a ha he
    obtain ⟨b,hb,rfl⟩ := mem_image.mp he
    rcases hd b hb with h'|h' <;> linarith [h _ ha _ hb,h _ hb _ ha]
  have hinj : Set.InjOn (move p) ↑S := by
    intro a ha b hb he
    have he' := congrArg (fun k : ℕ => log k) he
    have hlog : log a = log b := by
      rcases hd a ha with ha'|ha' <;> rcases hd b hb with hb'|hb' <;>
        linarith [h a ha b hb, h b hb a ha, hp.log_pos]
    exact Nat.cast_injective (R := ℝ) (log_injOn_pos
      (Set.mem_Ioi.mpr (Nat.cast_pos.mpr (Nat.pos_of_mem_divisors (hS ha))))
      (Set.mem_Ioi.mpr (Nat.cast_pos.mpr (Nat.pos_of_mem_divisors (hS hb)))) hlog)
  rw [card_union_of_disjoint hdis,card_image_of_injOn hinj,two_mul]

private lemma narrow_double (hp : p.Prime) (hS : S ⊆ m.divisors) (h : Narrow α N S)
    (hα : α * log N < log p) (hβ : log p ≤ β / 3 * log N) :
    Narrow β N (S ∪ S.image (move p)) := by
  have aux (d : ℕ) (hd : d ∈ S ∪ S.image (move p)) :
      ∃ e ∈ S, log e - log p ≤ log d ∧ log d ≤ log e + log p := by
    rcases mem_union.mp hd with hd|hd
    · exact ⟨d,hd, sub_le_self _ hp.log_pos.le, le_add_of_nonneg_right hp.log_pos.le⟩
    · obtain ⟨e,he,rfl⟩ := mem_image.mp hd
      refine ⟨e,he,?_⟩
      rcases log_move hp (Nat.pos_of_mem_divisors (hS he)) with ht|ht <;>
        constructor <;> linarith [hp.log_pos]
  intro a ha b hb
  obtain ⟨a',ha',-,hl⟩ := aux a ha
  obtain ⟨b',hb',hr,-⟩ := aux b hb
  linarith [h _ ha' _ hb']

private lemma spread_succ (h : Spread r N β d) (hband : HasBand α (β/3) N d) :
    Spread (r+1) N α d := by
  obtain ⟨p,hp,hα,hβ⟩ := hband
  have hp' := Nat.prime_of_mem_primeFactors hp
  intro m hm S hS h₁
  rw [pow_succ, mul_assoc, ← card_double hp' hS h₁ hα]
  refine h m hm _ ?_ (narrow_double hp' hS h₁ hα hβ)
  intro a ha
  rcases mem_union.mp ha with ha|ha
  · exact hS ha
  obtain ⟨d',hd',rfl⟩ := mem_image.mp ha
  obtain ⟨hd'',hm'⟩ := Nat.mem_divisors.mp (hS hd')
  exact Nat.mem_divisors.mpr ⟨move_dvd hp' ((Nat.dvd_of_mem_primeFactors hp).trans hm) hd'', hm'⟩

theorem spread_mass {f : ℤ[X]} (hd : f.natDegree ≠ 0) (hi : Irreducible f)
    (r : ℕ) (hε : 0 < ε) :
    ∃ α > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      mass f N (fun d => ¬ Spread r N α d) ≤ ε * log N := by
  induction r generalizing ε with
  | zero =>
    refine ⟨1,one_pos,Eventually.of_forall fun N => ?_⟩
    have h (d : ℕ) : Spread 0 N 1 d := by
      intro m hm S hs hn
      rw [pow_zero,one_mul,ArithmeticFunction.sigma_zero_apply]
      exact card_le_card hs
    simpa [mass,h] using mul_nonneg hε.le (log_natCast_nonneg N)
  | succ r ih =>
    obtain ⟨β,hβ,h⟩ := ih (half_pos hε)
    obtain ⟨α,hα,-,h'⟩ := prime_band hd hi (show 0 < β/3 by positivity) (half_pos hε)
    refine ⟨α,hα,?_⟩
    filter_upwards [h,h'] with N hN hN'
    apply le_trans _ ((add_le_add hN hN').trans (by apply le_of_eq; ring))
    exact mass_le_add (fun d _ hd' => or_iff_not_imp_left.mpr (fun h₁ h₂ =>
      hd' (spread_succ (not_not.mp h₁) h₂)))

end Erdos975
