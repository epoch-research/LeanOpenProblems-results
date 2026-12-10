import Submission.HeavyStep
import Submission.HeavyLift
import Submission.CleanPack
import Submission.PackedFit
import Submission.Regular

/-!
# The capped-subdivision upper bound

Clean path packing supplies roughly `d^(k+3)/n` auxiliary edges on at most
`2Kd` vertices. Above the degree threshold `C n^(1/(k+1+β))`, this exceeds
the forcing bound for the original pattern. In the exceptional (heavy)
case the cap is embedded directly using rich path pairs and two brushes.
-/

namespace E571

/-- Replace each edge with a path of `k+1` edges and attach a hub to
all vertices of each of the original two colors. -/
theorem cap_transform (P : Pat) (k : ℕ) (β : ℝ) (hb : P.Bip) (he : Nonempty P.E)
    (hsimp : P.Simple) (hβ : 0 < β) (hβ' : β ≤ 1) (hu : P.Upper (2-β)) :
    (P.cap k).Upper (1 + 1 / (((k+1 : ℕ) : ℝ) + β)) := by
  classical
  let γ : ℝ := ((k+1 : ℕ) : ℝ) + β
  let ε : ℝ := 1 / γ
  let a : ℝ := 2 - β
  have hg : 1 < γ := by dsimp [γ]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hg0 : 0 < γ := zero_lt_one.trans hg
  have hε : 0 < ε := one_div_pos.mpr hg0
  have hε' : ε < 1 := (div_lt_one hg0).mpr hg
  have ha : 0 ≤ a := by dsimp [a]; linarith
  obtain ⟨c, hc, hforce⟩ := hu
  apply (P.cap k).upper_of_regular_nonempty (ε := ε) hε hε'
  intro K hK
  obtain ⟨B, d₀, L, hL, hclean⟩ := P.many_clean_paths_of_heavy k K hK
    (P.heavyStep_of_brush_rule k K hK (fun l hl hle => P.brush_rule k l hb he hl hle))
  obtain ⟨J, hJ, hpack⟩ := pack_clean_paths k B
  let A : ℝ := c * (2 * (K : ℝ)) ^ a * (L*J : ℕ)
  have hK' : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨max (d₀ : ℝ) (A ^ ε), lt_of_lt_of_le (Real.rpow_pos_of_pos hA _) (le_max_right ..), ?_⟩
  intro X _ _ G s d hcol hdeg hdensity
  let n := Fintype.card X
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Fintype.card_pos (α := X)
  have hnε : (1 : ℝ) ≤ (n : ℝ) ^ ε := Real.one_le_rpow hn1 hε.le
  change max (d₀ : ℝ) (A ^ ε) * (n : ℝ) ^ ε < (d : ℝ) at hdensity
  have hdlarge : d₀ ≤ d := by
    have h := calc
      (d₀ : ℝ) ≤ d₀ * (n : ℝ) ^ ε := le_mul_of_one_le_right (Nat.cast_nonneg _) hnε
      _ ≤ max (d₀ : ℝ) (A ^ ε) * (n : ℝ) ^ ε := by gcongr; exact le_max_left ..
      _ < d := hdensity
    exact_mod_cast h.le
  have hsmall : (A * n) ^ ε < (d : ℝ) := by
    rw [Real.mul_rpow hA.le hn.le]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg hn.le _)) hdensity
  have hd : (0 : ℝ) < d := (Real.rpow_pos_of_pos (mul_pos hA hn) _).trans hsmall
  have hlarge := Real.rpow_lt_rpow (Real.rpow_nonneg (mul_pos hA hn).le ε) hsmall hg0
  rw [← Real.rpow_mul (mul_pos hA hn).le, show ε * γ = 1 by dsimp [ε]; field_simp, Real.rpow_one] at hlarge
  rcases hclean X G s d hcol hdeg hdlarge with fit | ⟨T,hT,ht,hm⟩
  · exact fit
  obtain ⟨u,v,S,hS,hm'⟩ := hpack X G T hT ht
  have hbound : (d : ℝ) ^ (k+3) ≤ (n : ℝ) * ((L*J : ℕ) : ℝ) * S.card := by
    have hbnd : n * d^(k+3) ≤ L * (n^2 * J * S.card) := hm.trans (Nat.mul_le_mul_left L hm')
    have heq : L * (n^2 * J * S.card) = n * (n * (L * J) * S.card) := by ring
    rw [heq] at hbnd
    exact_mod_cast Nat.le_of_mul_le_mul_left hbnd Fintype.card_pos
  have hγa : γ + a = ((k+3 : ℕ) : ℝ) := by dsimp only [γ,a]; push_cast; ring
  have hmaux : c * (2 * (K : ℝ) * d) ^ a < (S.card : ℝ) := by
    have hz := mul_lt_mul_of_pos_right hlarge (Real.rpow_pos_of_pos hd a)
    rw [← Real.rpow_add hd, hγa, Real.rpow_natCast] at hz
    have h := hz.trans_le hbound
    have hp : 0 < (n : ℝ) * ((L*J : ℕ) : ℝ) := by positivity
    apply (mul_lt_mul_iff_right₀ hp).mp
    rw [Real.mul_rpow (by positivity) hd.le]
    dsimp only [A] at h
    linarith only [h]
  have hSn : S.Nonempty := Finset.card_pos.mp (by
    have hpos : 0 < (S.card : ℝ) := (mul_pos hc (Real.rpow_pos_of_pos (by positivity) a)).trans hmaux
    exact_mod_cast hpos)
  apply P.cap_fits_of_packed k hb he hsimp G s hcol u v S hS hSn (K*d) (fun x => (hdeg x).2)
  intro W _ H t ht hcard hedges
  apply hforce W H t ht
  have hmW : (Fintype.card W : ℝ) ≤ 2 * (K : ℝ) * d := by exact_mod_cast (show Fintype.card W ≤ 2*K*d by simpa only [Nat.mul_assoc] using hcard)
  calc
    c * (Fintype.card W : ℝ) ^ (2-β) ≤ c * (2 * (K : ℝ) * d) ^ a :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hmW ha) hc.le
    _ < S.card := hmaux
    _ ≤ H.edgeFinset.card := by exact_mod_cast hedges

end E571
