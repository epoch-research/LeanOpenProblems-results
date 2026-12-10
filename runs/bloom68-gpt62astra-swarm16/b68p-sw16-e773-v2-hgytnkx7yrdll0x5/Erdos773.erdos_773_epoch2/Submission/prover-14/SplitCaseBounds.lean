import Submission.SplitSelect773
import Submission.BilinLift773
import Submission.SplitGram

/-! # The four outgoing cases on the native split boxes

The selected lift is total and contains no retention mask. In the major pair case
only the *difference* of carriers must be major; the lifted first side uses `n`
and the conjugated side uses `m`, including when `m = n`. The minor cases concern
only the lifted tests. No true forbidden-tuple estimate is assumed here.
-/
namespace Erdos773.SplitCaseBounds
open Filter Finset SplitPhase SplitSelect SplitPSD
open scoped BigOperators
set_option exponentiation.threshold 2048
noncomputable section

abbrev N (M : ℕ) : ℕ := M^1000
abbrev L (M : ℕ) : ℕ := M^999
abbrev S (M : ℕ) : ℕ := 2*M*N M
abbrev H (N : ℕ) (a : ℝ) (c : Coeff) : LiftSide := (SplitSelect.lift N a c).evalAtom c
abbrev MajorD (N : ℕ) (b D : ℝ) : Prop := Weyl.Major N 2 b D
abbrev PrimePool (M : ℕ) (P : Finset ℕ) : Prop := ∀ p ∈ P, p.Prime ∧ M < p ∧ p ≤ 2*M

private theorem width_hi (M : ℕ) : M*L M ≤ 2*N M := calc
  M*L M = N M := (pow_succ' M 999).symm
  _ ≤ 2*N M := by omega

/-- On every finite dyadic pool the selected pair comparison costs at most `N^(-1/2)`. -/
theorem finite_major_pair {M : ℕ} {P : Finset ℕ} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hroom : 1000*(b+6*a) ≤ 1)
    (hM : 2 ≤ M) (hP : P.Nonempty) (hp : PrimePool M P) {c d : Coeff}
    (hc : Ret (N M) a c) (hd : Ret (N M) a d) (hD : MajorD (N M) b (c.D-d.D)) :
    ‖poolPair P (S M) (L M) c.atom d.atom - relPair P (S M) (L M) (H (N M) a c) (H (N M) a d)‖ ≤
      (N M : ℝ)^(-(1:ℝ)/2) := by
  unfold poolPair relPair
  apply norm_expect_sub_le P hP; intro m hm
  apply norm_expect_sub_le P hP; intro n hn
  rw [norm_sub_rev]
  obtain ⟨hm₁,hm₂,hm₃⟩ := hp m hm
  obtain ⟨hn₁,hn₂,hn₃⟩ := hp n hn
  exact selected_pair (k := 1000) hc hd hD hM rfl (by decide) ha hb hroom rfl (width_hi M)
    hm₁ hn₁ hm₂ hn₂ hm₃ hn₃

/-- The same total choice as in `finite_major_pair`, with the subtraction in `AtomComparison` order. -/
theorem finite_major_single {M p : ℕ} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hroom : 1000*(b+6*a) ≤ 1)
    (hM : 2 ≤ M) (hp : p.Prime) (hlo : M < p) (hhi : p ≤ 2*M) {c : Coeff}
    (hc : Ret (N M) a c) (hD : MajorD (N M) b c.D) :
    ‖rect (S M) (L M) (H (N M) a c p) - trueOne (S M) (L M) p c.atom‖ ≤ (N M : ℝ)^(-(1:ℝ)/2) :=
  selected_single (k := 1000) hc hD hM rfl (by decide) ha hb hroom rfl
    (pow_succ' M 999).le (width_hi M) hp hlo hhi

/-- The four estimates in consumer order: pair major, pair minor, single major, single minor. -/
abbrev Mixed (M : ℕ) (P : Finset ℕ) (a b σ : ℝ) : Prop :=
  let n := N M; let s := S M; let v := L M; let h := H n a; let e := (n:ℝ)^(-σ)
  (∀ c d : Coeff, Ret n a c → Ret n a d → MajorD n b (c.D-d.D) →
    ‖poolPair P s v c.atom d.atom - relPair P s v (h c) (h d)‖ ≤ e) ∧
  (∀ c d : Coeff, Ret n a c → Ret n a d → ¬ MajorD n b (c.D-d.D) →
    ‖relPair P s v (h c) (h d)‖ ≤ e) ∧
  (∀ p ∈ P, ∀ c : Coeff, Ret n a c → MajorD n b c.D →
    ‖rect s v (h c p) - trueOne s v p c.atom‖ ≤ e) ∧
  (∀ p ∈ P, ∀ c : Coeff, Ret n a c → ¬ MajorD n b c.D → ‖rect s v (h c p)‖ ≤ e)

private theorem norm_mean_le {P : Finset ℕ} (hP : P.Nonempty) {f : ℕ → ℂ} {e : ℝ}
    (hf : ∀ p ∈ P, ‖f p‖ ≤ e) : ‖𝔼 p ∈ P, f p‖ ≤ e :=
  (RCLike.norm_expect_le (K := ℝ)).trans (expect_le hP hf)

/-- One cutoff on `M` works for all pools, coefficients and primes, with the explicit bilinear gain. -/
theorem eventually_mixed_gain {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hroom : 1000*(b+6*a) ≤ 1) :
    ∀ᶠ M : ℕ in atTop, ∀ P : Finset ℕ, P.Nonempty → PrimePool M P → Mixed M P a b (Bilin.gain b) := by
  filter_upwards [Bilin.flat_eventually b hb, eventually_ge_atTop (2 : ℕ)] with M h hM
  obtain ⟨hone,hpair,_⟩ := h
  have hN : (1:ℝ) ≤ N M := by exact_mod_cast Nat.one_le_pow 1000 M (by omega)
  have weaken : (N M : ℝ)^(-(1:ℝ)/2) ≤ (N M : ℝ)^(-Bilin.gain b) :=
    Real.rpow_le_rpow_of_exponent_le hN (by linarith only [show Bilin.gain b ≤ 1/32 from min_le_right _ _])
  intro P hP hp
  refine ⟨fun c d hc hd hD ↦ (finite_major_pair ha hb.le hroom hM hP hp hc hd hD).trans weaken, ?_, ?_, ?_⟩
  · intro c d _ _ hD
    unfold relPair
    apply norm_mean_le hP; intro m _
    apply norm_mean_le hP; intro n _
    exact (hpair (SplitSelect.lift (N M) a c) (SplitSelect.lift (N M) a d) c d n m hD).le
  · intro p hmem c hc hD
    obtain ⟨hp₁,hp₂,hp₃⟩ := hp p hmem
    exact (finite_major_single ha hb.le hroom hM hp₁ hp₂ hp₃ hc hD).trans weaken
  · intro p _ c _ hD
    exact (hone (SplitSelect.lift (N M) a c) c p hD).le

theorem eventually_mixed_of_room {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hroom : 1000*(b+6*a) ≤ 1) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ M : ℕ in atTop, ∀ P : Finset ℕ, P.Nonempty → PrimePool M P →
      Mixed M P a b σ :=
  ⟨Bilin.gain b, Bilin.gain_pos hb, eventually_mixed_gain ha hb hroom⟩

/-- The two screening exponents are both `1/100000`; the common saving is `1/1600000`. -/
theorem eventually_mixed :
    ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ M : ℕ in atTop, ∀ P : Finset ℕ, P.Nonempty → PrimePool M P →
      Mixed M P (1/100000) (1/100000) σ :=
  eventually_mixed_of_room (by norm_num) (by norm_num) (by norm_num)

end
end Erdos773.SplitCaseBounds
