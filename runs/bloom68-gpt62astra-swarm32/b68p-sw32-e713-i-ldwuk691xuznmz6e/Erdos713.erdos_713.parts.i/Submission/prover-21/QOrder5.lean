import Submission.W3Closed5
import Submission.W6Scale

/-! Consumer test for the 39-coefficient trajectory bound and the dyadic certificate. -/

open Finset
open scoped Classical
namespace Erdos713.ClosedLatin

theorem dyadic_of_few_holes {d : ℕ} (T : ClosedLatin d)
    (hH : ((∑ a, (T.A a)ᶜ.card : ℕ) : ℝ) ≤ (1 / (2^35*39:ℝ)) * (d:ℝ)^2)
    (hd : 2^35*39 ≤ d) :
    ∃ b j : ℕ, 100*b ≤ d ∧ d-b ≤ 2^j ∧ 2^j*(d-2*b) ≤ d^2 := by
  let S : Rigidity.W6Data (Fin d) (Fin d) := ⟨rfl, T.f, T.A, fun h h' he ↦ T.latin h h' he⟩
  have hn : S.n = d := Fintype.card_fin _
  have hholes : S.holes = ∑ a, (T.A a)ᶜ.card := by
    unfold Rigidity.W6Data.holes
    refine sum_congr rfl fun a _ ↦ congrArg Finset.card ?_
    ext x
    simp only [mem_compl, S]
  have he : S.errCount ≤ 39 * S.holes * S.n^2 + 39 * S.n^3 := by
    rw [hholes, hn]
    convert T.w3_trajectory_bound using 1
    unfold Rigidity.W6Data.errCount
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun e _ ↦ sum_congr rfl fun x _ ↦ ?_
    apply congrArg Finset.card
    ext a
    simp only [mem_filter_univ, S]
  simpa only [hn] using S.exists_dyadic_of_trajectory_bound (C := 39) (by decide)
    (by simpa only [hholes, hn, Nat.cast_ofNat] using hH) (hn.symm ▸ hd) he
end Erdos713.ClosedLatin

namespace Erdos713

/-- The uniform tolerance in the quotient order extraction is absolute. Only the order
cutoff has to be taken after the fixed number `M` of forbidden patches is chosen. -/
theorem quotient_order5 : ∃ η : ℝ, 0 < η ∧ ∀ M : ℕ, ∃ N₀ : ℕ,
    ∀ {U : Type} [Fintype U] (R : U → U → Prop) (N : ℕ), Fintype.card U = N →
    N₀ ≤ N → 0 < N → (1-η)*N*Real.sqrt N ≤ QuotTail.edgeMass R univ univ →
    (QuotTail.tailMass R 1:ℝ) ≤ η*N^2 → (QuotTail.tailMass (Function.swap R) 1:ℝ) ≤ η*N^2 →
    (¬∃ (p:WPattern.Point M ↪ U) (l:WPattern.Line M ↪ U), ∀i j, WPattern.Inc i j → R (p i) (l j)) →
    ∃ d : ℕ, (95/100:ℝ)*Real.sqrt N ≤ d ∧ (d:ℝ) ≤ (105/100:ℝ)*Real.sqrt N ∧
      ∃ b j : ℕ, 100*b ≤ d ∧ d-b ≤ 2^j ∧ 2^j*(d-2*b) ≤ d^2 := by
  classical
  let L : ℕ := 2^35*39
  let κ : ℝ := 1 / (36*(L:ℝ))
  let η := QuotTrim.tol κ
  have hk : 0 < κ := by norm_num [κ,L]
  have hk' : κ ≤ 1/36 := by norm_num [κ,L]
  have hη : 0 < η := by dsimp [η, QuotTrim.tol]; positivity
  refine ⟨η,hη,fun M ↦ ?_⟩
  let b0 : ℝ := max (2/η) (L*(60*M+1):ℕ)
  refine ⟨⌈b0^2⌉₊, ?_⟩
  intro U inst R N hN hbig hn he hm hm' hno
  let _ : Nonempty U := Fintype.card_pos_iff.mp (hN ▸ hn)
  have hq : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hqn := Real.sq_sqrt (Nat.cast_nonneg N)
  have hb : b0 ≤ Real.sqrt N := (Real.le_sqrt (by dsimp [b0]; positivity) (Nat.cast_nonneg N)).2 <|
    (Nat.le_ceil _).trans (by exact_mod_cast hbig)
  obtain ⟨d,T,hqd,hdq,hH⟩ := quotient_closed_latin hk hk' hN hN hq hqn ((le_max_left ..).trans hb) he hm hm' hno
  have hbigd : L*(60*M+1) ≤ d := by exact_mod_cast ((le_max_right ..).trans hb).trans hqd
  have hbig' : 60*(M:ℝ)*L ≤ (d:ℝ) := by
    have h := (Nat.cast_le (α:=ℝ)).mpr hbigd
    push_cast at h
    nlinarith only [h, Nat.cast_nonneg (α:=ℝ) L]
  refine ⟨d,by linarith only [hqd,hq], hdq.trans (mul_le_mul_of_nonneg_right (by linarith only [hk']) hq.le),
    T.dyadic_of_few_holes (hH.trans ?_) ?_⟩
  · dsimp [κ,L] at hbig' ⊢
    norm_num at hbig' ⊢
    nlinarith only [mul_le_mul_of_nonneg_right hbig' (Nat.cast_nonneg (α:=ℝ) d)]
  · change L ≤ d
    nlinarith only [hbigd, Nat.zero_le (L*M)]

end Erdos713
#print axioms Erdos713.quotient_order5
