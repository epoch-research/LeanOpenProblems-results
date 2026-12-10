import Submission.NonFano.GroupWireMass
import Submission.NonFano.Record

/-! # The unrestricted three-halves bound for uniform group wirings

Specialize the record argument of `Record` and `Extremal` to `NoGroupWire`.
Only the squared-edge estimate and the copy/deletion closure change: the
spanning trim, its loss bound, and the three-halves scale are reused verbatim.
-/

namespace NonFano
open Finset SimpleGraph Asymptotics Filter
universe u

/-- Bound positive record densities by trimming at `512*c*√n` and using the
squared-edge bound on that trim, which is still group-wire-free. -/
theorem exists_record_bound_groupwire (r b T₀ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], NoGroupWire r b T₀ G → 0 < Fintype.card V → ∀ c : ℝ, 0 < c →
      (G.edgeFinset.card : ℝ) = c * scale32 (Fintype.card V) → InducedBound G c → c ≤ C := by
  -- `a = 2*512²` leaves a factor two for absorbing the degree term.
  obtain ⟨B,hB⟩ := exists_edge_sq_bound_groupwire.{u} r b T₀ 524288 (by decide)
  let C := Real.sqrt (2*((B : ℝ)+1))
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro V _ _ G _ hG hn c hc he hprofile
  let n := Fintype.card V
  let D := 512*c*Real.sqrt n
  let H := trimmed G D
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hH : NoGroupWire r b T₀ H := hG.of_le (trimmed_le G D)
  have htr := trim_loss_le G (K := 512*c) hc.le (by positivity) hprofile
  have hcoeff : 8*c*Real.sqrt (2*c) / Real.sqrt (512*c) = c/2 := by
    rw [show 512*c = (16 : ℝ)^2*(2*c) by ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by norm_num : 0 ≤ (16 : ℝ))]
    field_simp [ne_of_gt (Real.sqrt_pos_of_pos (show 0 < 2*c by positivity))]
    ring
  rw [hcoeff] at htr
  change (G.edgeFinset.card : ℝ) ≤ H.edgeFinset.card + c / 2 * scale32 n at htr
  change (G.edgeFinset.card : ℝ) = c * scale32 n at he
  have hhalf : c * scale32 n ≤ 2 * (H.edgeFinset.card : ℝ) := by linarith only [he,htr]
  have he2 := pow_le_pow_left₀ (mul_nonneg hc.le (scale32_nonneg n)) hhalf 2
  rw [mul_pow c, scale32_sq] at he2
  have hd2 := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) H.maxDegree) (trimmed_maxDegree_le G hD) 2
  change (H.maxDegree : ℝ)^2 ≤ (512*c*Real.sqrt n)^2 at hd2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at hd2
  have hsq : (524288 : ℝ) * (2 * (H.edgeFinset.card : ℝ))^2 ≤
      524288 * ((B : ℝ)+1) * (n : ℝ)^3 + (n : ℝ)^2 * (H.maxDegree : ℝ)^2 := by
    exact_mod_cast hB H hH
  have hh : 524288 * (c^2 * (n : ℝ)^3) ≤
      524288 * ((B : ℝ)+1) * (n : ℝ)^3 + (n : ℝ)^2 * ((512*c)^2*n) := calc
    _ ≤ 524288 * (2 * (H.edgeFinset.card : ℝ))^2 := by gcongr 524288 * ?_
    _ ≤ _ := hsq
    _ ≤ _ := by gcongr _ + (_ * ?_)
  have hpos : 0 < (n : ℝ)^3 := by have : 0 < n := hn; positivity
  have hc2 : c^2 ≤ 2*((B : ℝ)+1) := (mul_le_mul_iff_left₀ hpos).mp <| by nlinarith only [hh]
  exact Real.le_sqrt_of_sq_le hc2

/-- No maximum-degree hypothesis. In fact the no-wiring class itself has at
most `C*n^(3/2)` edges, with the same `C` for all its subclasses. -/
theorem exists_noGroupWire_bound (r b T₀ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], NoGroupWire r b T₀ G →
      (G.edgeFinset.card : ℝ) ≤ C * (Fintype.card V : ℝ)^(3/2 : ℝ) := by
  obtain ⟨C,hC,hrecord⟩ := exists_record_bound_groupwire.{u} r b T₀
  refine ⟨C,hC,?_⟩
  suffices hall : ∀ n : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], Fintype.card V = n → NoGroupWire r b T₀ G →
      (G.edgeFinset.card : ℝ) ≤ C * scale32 n by
    intro V _ _ G _ hG; rw [← scale32_eq_rpow]; exact hall _ G rfl hG
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ G _ hv hG
    by_cases hn : 0 < n
    · by_contra! hbig
      let c := (G.edgeFinset.card : ℝ) / scale32 n
      have hs := scale32_pos hn
      have hCc : C < c := (lt_div_iff₀ hs).mpr hbig
      have hc := hC.trans hCc
      have he : (G.edgeFinset.card : ℝ) = c * scale32 n := (div_mul_cancel₀ _ hs.ne').symm
      have hprof : InducedBound G c := by
        intro S
        by_cases hlt : S.card < n
        · rw [card_edges_onSet]
          have hsub := hG.of_copy (Copy.induce G (S : Set V))
          have hcard : Fintype.card (S : Set V) = S.card := Fintype.card_coe S
          exact (ih _ hlt _ hcard hsub).trans <| mul_le_mul_of_nonneg_right hCc.le (scale32_nonneg _)
        · have heq : S.card = n := le_antisymm (hv ▸ S.card_le_univ) (le_of_not_gt hlt)
          rw [heq, ← he]
          exact Nat.cast_le.mpr (card_le_card (edgeFinset_subset_edgeFinset.mpr (onSet_le G S)))
      exact (not_le_of_gt hCc) <| hrecord G hG (hv ▸ hn) c hc (hv ▸ he) hprof
    · have hn0 : n = 0 := by omega
      have he := card_edgeFinset_le_card_choose_two (G := G)
      simp [hv,hn0] at he; simp [he,hn0]

variable {W : Type*} (F : SimpleGraph W) (r b T₀ : ℕ)

/-- For the extremal-number application the forbidden-copy implication need only
be supplied on the standard `Fin n` hosts. No assumption on `F` other than that
implication is needed (even finiteness is unnecessary for this transfer). -/
theorem extremalNumber_bound_of_noGroupWire
    (hF : ∀ n (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], F.Free G → NoGroupWire r b T₀ G) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (extremalNumber n F : ℝ) ≤ C * (n : ℝ)^(3/2 : ℝ) := by
  obtain ⟨C,hC,h⟩ := exists_noGroupWire_bound.{0} r b T₀
  refine ⟨C,hC,?_⟩; intro n
  have hnon : 0 ≤ C * (n : ℝ)^(3/2 : ℝ) := by positivity
  have h' := (extremalNumber_le_iff_of_nonneg (V := Fin n) F hnon).mpr <| by
    intro G _ hf; simpa using h G (hF n G hf)
  simpa using h'

/-- Filter notation for the bound, directly usable by the quantitative trimming
and unbounded-order extraction lemmas in `Capped`. -/
theorem extremalNumber_isBigO_of_noGroupWire
    (hF : ∀ n (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], F.Free G → NoGroupWire r b T₀ G) :
    (fun n : ℕ => (extremalNumber n F : ℝ)) =O[atTop] (fun n => (n : ℝ)^(3/2 : ℝ)) := by
  obtain ⟨C,-,h⟩ := extremalNumber_bound_of_noGroupWire F r b T₀ hF
  exact isBigO_iff.mpr ⟨C,.of_forall fun n => by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (extremalNumber n F)),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] using h n⟩

end NonFano
