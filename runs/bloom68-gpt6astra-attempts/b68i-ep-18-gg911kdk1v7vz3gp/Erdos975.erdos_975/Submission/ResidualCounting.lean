import FormalConjecturesUtil

/-!
# Finite short-residual transfer

Suppose `f ∣ h.comp g`, `g` is nonconstant, and `h` has no integer zero.
A pair `(n,q)` with `q ∣ f(n)` and `|b*q - g(n)| ≤ H` determines a residual
`m = b*q - g(n)` in `[-H,H]` and a divisor `q` of `|h(-m)|`.
For each fixed `(m,q)`, its inputs are roots of `g - C (b*q - m)`, so there
are at most `g.natDegree` of them. This bounds any finite set of such pairs,
without choosing bounds on its input or divisor coordinates.

All divisibility is ordinary integer or natural-number divisibility. In
particular, the passage to `natAbs` does not assume positivity of `h(-m)`.
-/

namespace Erdos975

/-- Subtracting an integer multiple of the modulus from the input preserves
exact divisibility of a polynomial value. No nonzero-modulus hypothesis is
needed. -/
lemma polynomial_eval_sub_mul_dvd_iff (h : Polynomial ℤ) (x b q : ℤ) :
    q ∣ h.eval (x - b * q) ↔ q ∣ h.eval x := by
  apply dvd_iff_dvd_of_dvd_sub
  exact dvd_trans (show q ∣ (x - b * q) - x from ⟨-b, by ring⟩)
    (Polynomial.sub_dvd_eval_sub (x - b * q) x h)

/-- The exact residual divisibility transfer. If `q ∣ f(n)` and
`f ∣ h.comp g`, then `q ∣ h(-m)` for `m = b*q - g(n)`.
This lemma does not need positivity, degree, size, or nonvanishing assumptions. -/
lemma residual_dvd_of_dvd_comp {f g h : Polynomial ℤ}
    (hcomp : f ∣ h.comp g) {n b q : ℤ} (hq : q ∣ f.eval n) :
    q ∣ h.eval (-(b * q - g.eval n)) := by
  have heval : q ∣ h.eval (g.eval n) := by
    simpa only [Polynomial.eval_comp] using
      hq.trans (Polynomial.eval_dvd (x := n) hcomp)
  rw [neg_sub]
  exact (polynomial_eval_sub_mul_dvd_iff h (g.eval n) b q).mpr heval

/-- Natural-number divisibility of the absolute value in the exact transfer.
The value of `h` may have either sign. -/
lemma residual_natAbs_dvd_of_dvd_comp {f g h : Polynomial ℤ}
    (hcomp : f ∣ h.comp g) {n b : ℤ} {q : ℕ} (hq : (q : ℤ) ∣ f.eval n) :
    q ∣ (h.eval (-(b * (q : ℤ) - g.eval n))).natAbs := by
  exact Int.natCast_dvd.mp (residual_dvd_of_dvd_comp hcomp hq)

/-- A fiber of the residual-and-divisor map has at most `g.natDegree`
elements: projection onto the input injects it into the roots of
`g - C (b*q - m)`. -/
lemma card_residual_fiber_le (g : Polynomial ℤ) (hg : 0 < g.natDegree)
    (b m : ℤ) (q : ℕ) (s : Finset (ℤ × ℕ)) :
    (s.filter (fun p ↦ (b * (p.2 : ℤ) - g.eval p.1, p.2) = (m, q))).card ≤
      g.natDegree := by
  classical
  let P : Polynomial ℤ := g - Polynomial.C (b * (q : ℤ) - m)
  have hP : P ≠ 0 := Polynomial.ne_zero_of_natDegree_gt
    (show 0 < P.natDegree by simpa only [P, Polynomial.natDegree_sub_C] using hg)
  calc
    _ ≤ P.roots.toFinset.card := by
      apply Finset.card_le_card_of_injOn Prod.fst
      · intro p hp
        have hm := congrArg Prod.fst (Finset.mem_filter.mp hp).2
        have hq := congrArg Prod.snd (Finset.mem_filter.mp hp).2
        dsimp only at hm hq
        apply Multiset.mem_toFinset.mpr
        apply (Polynomial.mem_roots hP).mpr
        change (g - Polynomial.C (b * (q : ℤ) - m)).eval p.1 = 0
        rw [Polynomial.eval_sub, Polynomial.eval_C]
        rw [hq] at hm
        omega
      · intro x hx y hy hxy
        have hxq := congrArg Prod.snd (Finset.mem_filter.mp hx).2
        have hyq := congrArg Prod.snd (Finset.mem_filter.mp hy).2
        exact Prod.ext hxy (hxq.trans hyq.symm)
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots' _
    _ = g.natDegree := Polynomial.natDegree_sub_C

/-- Generic finite short-residual transfer. The finite source `s` is arbitrary;
there is no bound on `n` or `q`, and neither `f` nor `h` needs to be irreducible.
Nonvanishing of `h` makes every target divisor finset the set of all positive
divisors of the corresponding absolute value. -/
theorem card_short_residual_le (f g h : Polynomial ℤ)
    (hcomp : f ∣ h.comp g) (hg : 0 < g.natDegree)
    (hh : ∀ m : ℤ, h.eval m ≠ 0)
    (b : ℤ) (H : ℕ) (s : Finset (ℤ × ℕ))
    (hs : ∀ n q, (n, q) ∈ s →
      0 < q ∧ (q : ℤ) ∣ f.eval n ∧ |b * (q : ℤ) - g.eval n| ≤ (H : ℤ)) :
    s.card ≤ g.natDegree *
      ∑ m ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
        ArithmeticFunction.sigma 0 (h.eval (-m)).natAbs := by
  classical
  let R : Finset ℤ := Finset.Icc (-(H : ℤ)) (H : ℤ)
  let D : ℤ → Finset ℕ := fun m ↦ (h.eval (-m)).natAbs.divisors
  let t : Finset (ℤ × ℕ) :=
    (R.sigma D).map (Equiv.sigmaEquivProd ℤ ℕ).toEmbedding
  let φ : ℤ × ℕ → ℤ × ℕ := fun p ↦ (b * (p.2 : ℤ) - g.eval p.1, p.2)
  have hmap : (s : Set (ℤ × ℕ)).MapsTo φ t := by
    rintro ⟨n, q⟩ hp
    obtain ⟨_hq, hdiv, hres⟩ := hs n q hp
    apply Finset.mem_map.mpr
    refine ⟨⟨b * (q : ℤ) - g.eval n, q⟩, Finset.mem_sigma.mpr ⟨?_, ?_⟩, rfl⟩
    · exact Finset.mem_Icc.mpr (abs_le.mp hres)
    · exact Nat.mem_divisors.mpr
        ⟨residual_natAbs_dvd_of_dvd_comp hcomp hdiv,
          Int.natAbs_ne_zero.mpr (hh _)⟩
  calc
    s.card = ∑ p ∈ t, (s.filter (fun x ↦ φ x = p)).card :=
      Finset.card_eq_sum_card_fiberwise hmap
    _ ≤ ∑ _p ∈ t, g.natDegree := by
      apply Finset.sum_le_sum
      intro p _hp
      exact card_residual_fiber_le g hg b p.1 p.2 s
    _ = g.natDegree * t.card := by simp [Nat.mul_comm]
    _ = g.natDegree *
        ∑ m ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
          ArithmeticFunction.sigma 0 (h.eval (-m)).natAbs := by
      simp only [t, Finset.card_map, Finset.card_sigma, R, D,
        ArithmeticFunction.sigma_zero_apply]

/-- Nonvanishing of the transfer polynomial implies nonvanishing of the
source polynomial at every integer. -/
lemma eval_ne_zero_of_dvd_comp {f g h : Polynomial ℤ}
    (hcomp : f ∣ h.comp g) (hh : ∀ m : ℤ, h.eval m ≠ 0) (n : ℤ) :
    f.eval n ≠ 0 := by
  intro hn
  apply hh (g.eval n)
  simpa only [Polynomial.eval_comp] using
    Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hcomp hn

/-- An explicit finite source over any finite set of integer inputs.
Taking `inputs = Finset.Icc a c` gives the source on an integer interval.
The `natAbs` divisor convention permits polynomial values of either sign. -/
noncomputable def shortResidualPairs (f g : Polynomial ℤ) (b : ℤ) (H : ℕ)
    (inputs : Finset ℤ) : Finset (ℤ × ℕ) :=
  (inputs.sigma (fun n ↦ (f.eval n).natAbs.divisors.filter
    (fun q : ℕ ↦ |b * (q : ℤ) - g.eval n| ≤ (H : ℤ)))).map
      (Equiv.sigmaEquivProd ℤ ℕ).toEmbedding

/-- Under the transfer assumptions, the explicit source consists of exactly
the positive divisors satisfying the short-residual condition. Nonvanishing
of `f(n)` is derived, not assumed separately. -/
lemma mem_shortResidualPairs_iff (f g h : Polynomial ℤ)
    (hcomp : f ∣ h.comp g) (hh : ∀ m : ℤ, h.eval m ≠ 0)
    (b : ℤ) (H : ℕ) (inputs : Finset ℤ) (n : ℤ) (q : ℕ) :
    (n, q) ∈ shortResidualPairs f g b H inputs ↔
      n ∈ inputs ∧ 0 < q ∧ (q : ℤ) ∣ f.eval n ∧
        |b * (q : ℤ) - g.eval n| ≤ (H : ℤ) := by
  simp only [shortResidualPairs, Finset.mem_map_equiv,
    Equiv.sigmaEquivProd_symm_apply, Finset.mem_sigma, Finset.mem_filter]
  constructor
  · rintro ⟨hn, hq, hres⟩
    exact ⟨hn, Nat.pos_of_mem_divisors hq,
      Int.natCast_dvd.mpr (Nat.dvd_of_mem_divisors hq), hres⟩
  · rintro ⟨hn, _hq, hdiv, hres⟩
    exact ⟨hn, Nat.mem_divisors.mpr
      ⟨Int.natCast_dvd.mp hdiv,
        Int.natAbs_ne_zero.mpr (eval_ne_zero_of_dvd_comp hcomp hh n)⟩, hres⟩

/-- The explicit finite-input source satisfies the same uniform bound,
independently of the size or location of the input set. In particular this
applies to every finite integer input interval. -/
theorem card_shortResidualPairs_le (f g h : Polynomial ℤ)
    (hcomp : f ∣ h.comp g) (hg : 0 < g.natDegree)
    (hh : ∀ m : ℤ, h.eval m ≠ 0)
    (b : ℤ) (H : ℕ) (inputs : Finset ℤ) :
    (shortResidualPairs f g b H inputs).card ≤ g.natDegree *
      ∑ m ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
        ArithmeticFunction.sigma 0 (h.eval (-m)).natAbs := by
  apply card_short_residual_le f g h hcomp hg hh b H
  intro n q hnq
  exact ((mem_shortResidualPairs_iff f g h hcomp hh b H inputs n q).mp hnq).2

end Erdos975
