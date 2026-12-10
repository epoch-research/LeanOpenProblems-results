import Submission.Proof.Work8.GridSelect
import Submission.Proof.Grid15Combined
import Submission.Proof.Grid15BoxAsymptotics

/-! # Rank-word selection on the genuine extended Rosser forest

Only the existence of the successful box, samples, and integer tag depends on the
origin. `wordOfNames` itself takes the numerical name set, sign rule, and stored data,
not the origin. The last alphabet is the full dyad, even if a mask is supported on a
proper subset.
-/

namespace Actual15
open Finset Filter Real Grid15 Grid15.Box Box8 Pass31

/-- Numerical decoder at one tag, before the successful occurrence and mask are chosen. -/
noncomputable def wordOfNames (F : Finset (List ℕ × ℕ)) (c : List ℕ → ℕ → ℝ)
    (M : ℕ) (g : Tuple) (j : ℕ) (b : Bool) (u rank : ℕ)
    (D : Fin g.n → Finset (ℕ × ℕ)) : (s : ℕ) → ZMod s :=
  gridWord j M u rank (weight (packNames F) (atTuple c) g j b) D

/-- Entire integer-root mask needed by `wordOfNames`, deterministically defined even
outside the admitted Archimedean range. -/
noncomputable def names (M w k : ℕ) (L T : ℝ) : Finset (List ℕ × ℕ) :=
  extensionNames ⟨(M:ℝ), w, false⟩ (T * Real.log L) (L^k)

/-- Real discrepancy per tuple left after dividing by box/cofactor costs and changing
the main to the actual AP centered at its own empirical length. -/
noncomputable def bias (M H k : ℕ) (L Q : ℝ) (e : ℕ) : ℝ :=
  Q / ((M : ℝ)*L^k*(2*(1+Real.log M))^H) - 1/(2:ℝ)^e

/-- The alphabet size given to the rank selector must track the *selected dyad*.
Uniformly replacing this by the largest micro prime would lose a full power of `L`. -/
def alphabet (g : Tuple) : ℕ := 2^(g.last+1)

lemma alphabet_pos (g : Tuple) : 0 < alphabet g := pow_pos (by decide) _

lemma alphabet_le_two_M {g : Tuple} {L T : ℝ} {Hmin H M : ℕ}
    (h : BoxShape L T Hmin H M g) (hv : 0 < g.volume) : alphabet g ≤ 2*M := by
  obtain ⟨p,hp⟩ := Finset.card_pos.mp ((Nat.pos_of_mul_pos_right (by simpa only [Tuple.volume] using hv)) : 0 < g.target.card)
  have hlo := (mem_Ico.mp (mem_filter.mp hp).1).1
  exact (by rw [alphabet, pow_succ']; exact Nat.mul_le_mul_left _ (hlo.trans (h.last_cap p hp)))

/-- Actual finite selector: no independent estimates or norm-bounded floor arrays are
postulated. `v` may be ANY nonnegative lower bound for the achieved centered bias. -/
theorem rankOfBox {F : Finset (List ℕ × ℕ)} {c : List ℕ → ℕ → ℝ}
    {M Hmin H k j K N : ℕ} {L T Q v : ℝ} {x : ℤ} {g : Tuple} {b : Bool}
    (h : HasBox F c M Hmin H k L T Q x g j b) (hK : 0 < K)
    (hAx : ∀ i, K ≤ (g.axes i).card) (hS : g.target.card ≤ K^g.n)
    (hN : ∀ t∈Fintype.piFinset g.axes, shiftStep j t ≤ N)
    (hv₀ : 0 ≤ v) (hv : v ≤ bias M H k L Q g.last) :
    ∃ G : Fin g.n → Finset ℕ, (∀ i, G i ⊆ g.axes i) ∧ (∀ i, (G i).card = K) ∧
      ∃ rank ∈ Icc 1 (alphabet g),
        let W := wordOfNames F c M g j b (x : ZMod j).val rank (honestGraph G x)
        let J : ℝ := Nat.log 2 (2*N)
        (v * g.target.card)^2 ≤
          ↑(g.target.filter fun s => W s = -(x : ZMod s)).card *
          (alphabet g * (1+Real.log (alphabet g))^3 * (J + J^g.n)) := by
  have hsig := (mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (α := ℝ) g.volume)).trans h.centered
  obtain ⟨G,hG,hc,rank,hr,hf⟩ :=
    (select_word g.target g.axes j M K (alphabet g) N x
      (fun s hs => (Grid15.Box.mem_primeDyad.mp hs).1) (fun s hs => (mem_Ico.mp (mem_filter.mp hs).1).2.le)
      (alphabet_pos g) h.cofactor_pos
      (fun i p hp => (Grid15.Box.mem_primeDyad.mp hp).1) hN _ (fun s _ t _ => h.weight_le_one s t)
      (fun s _ t _ hn => (h.weight_valid s t hn).2) hK hAx (by simpa only [Fintype.card_fin] using hS) hv₀
      (by simpa only [Tuple.volume,Nat.cast_mul,Nat.cast_prod,mul_assoc] using hsig))
  refine ⟨G,hG,hc,rank,hr,?_⟩
  simp only [Fintype.card_fin] at hf
  exact hf.trans_eq (by dsimp only [wordOfNames]; congr 3)

/-- Asymptotic scalar loss of centering, uniform in the signed forcing magnitude
and full dyad. This does not use square-root-sized samples or any rank statistics. -/
theorem eventually_bias_ge (k a H : ℕ) {B ε u : ℝ} (hB : 0 ≤ B) (he : 0 < ε)
    (hu : (k : ℝ) + ε ≤ u) : ∀ᶠ L : ℝ in atTop, ∀ M : ℕ, 0 < M →
      (M : ℝ) ≤ 2*L^(2*B) → ∀ Q : ℝ, (M : ℝ)/(2*(1+Real.log M))^a ≤ Q →
      ∀ e : ℕ, L^u ≤ (2:ℝ)^e → L^(-(k:ℝ)-ε) ≤ bias M H k L Q e := by
  have he2 : 0 < ε/2 := half_pos he
  filter_upwards [eventually_ge_atTop (1:ℝ), Grid15.Box.eventually_bias_of_gain k a H hB he2,
    (tendsto_rpow_atTop he2).eventually_ge_atTop 2] with L h1 hmain h2 M hM hMc Q hQ e he'
  have hL : 0 < L := zero_lt_one.trans_le h1
  have hweak : 1/(2:ℝ)^e ≤ L^(-(k:ℝ)-ε) := by
    rw [show -(k:ℝ)-ε = -((k:ℝ)+ε) by ring, rpow_neg hL.le, ← one_div]
    exact one_div_le_one_div_of_le (rpow_pos_of_pos hL _) ((rpow_le_rpow_of_exponent_le h1 hu).trans he')
  have htwo : 2*L^(-(k:ℝ)-ε) ≤ L^(-(k:ℝ)-ε/2) := calc
    _ ≤ (L^(ε/2))*L^(-(k:ℝ)-ε) := mul_le_mul_of_nonneg_right h2 (rpow_nonneg hL.le _)
    _ = _ := by rw [← rpow_add hL]; congr 1; ring
  unfold bias
  linarith only [htwo,hweak,hmain M hM hMc Q hQ]

/-- Bias convention of the primary `T=100k` proof. The selector accepts either
`M/log²M` or `M/(2(1+log M))²` sized forcing; the latter suffices. -/
theorem eventually_bias_micro (k H : ℕ) (hk : 0 < k) {B : ℝ} (hB : 0 ≤ B) :
    ∀ᶠ L : ℝ in atTop, ∀ M : ℕ, 0 < M → (M : ℝ) ≤ 2*L^(1.1*B) → ∀ Q : ℝ,
      (M : ℝ)/(2*(1+Real.log M))^2 ≤ Q → ∀ e : ℕ, L^(40*(k:ℝ)) ≤ (2:ℝ)^e →
      L^(-1.1*(k:ℝ)) ≤ bias M H k L Q e := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have he : 0 < (k:ℝ)/10 := by positivity
  have hu : (k:ℝ) + (k:ℝ)/10 ≤ 40*(k:ℝ) := by linarith
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_bias_ge k 2 H hB he hu]
      with L h1 h M hm hM Q hQ e he'
  have hM' := hM.trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le h1 (show 1.1*B ≤ 2*B by linarith)) (by norm_num))
  convert h M hm hM' Q hQ e he' using 2; ring

end Actual15
