import Submission.Classify
import Submission.Parameters
import Submission.Probes
import Submission.Repair

/-!
# Two-color words avoiding progressions at an arbitrary exponential scale

The coarse word is balanced on all short blocks with distinct rotation tags.
By `affine_of_unbalanced`, a long progression which is not balanced in that
word has an affine lift in *every* final coordinate. `word_of_classification`
uses a single sparse correction table: on balanced progressions constant output
requires many flips, and on the remaining progressions the squared norm used in
the correction key is a quadratic, giving a small family of traces to repair.
-/

namespace E138
open Filter

private theorem tagBound_mono_cuts {J J' : ℕ} (h : J ≤ J') (G D H l : ℕ) :
    tagBound G D H J l ≤ tagBound G D H J' l := by
  unfold tagBound scalarBound
  gcongr

private theorem repairBound_mono_cuts {J J' : ℕ} (h : J ≤ J') (M D G H k : ℕ) :
    repairBound M D G H J k ≤ repairBound M D G H J' k := by
  unfold repairBound
  gcongr
  exact tagBound_mono_cuts h ..

/-- For any fixed base, every sufficiently large length admits a two-coloring
of the integers up to that exponential threshold with no positive-step AP. -/
theorem eventually_avoiding_word (B : ℕ) : ∀ᶠ k : ℕ in atTop,
    ∃ f : ℕ → Bool, ∀ a d : ℕ, 0 < d → a + (k - 1)*d ≤ B^k →
      ∀ c : Bool, ¬ ∀ i : Fin k, f (a + i.val*d) = c := by
  filter_upwards [eventually_parameters B] with k hk
  obtain ⟨t, m, D, q, ht, hm, _hD, hq, hs, hsk, hU, hHU, hcap, htag, hprob⟩ := hk
  let s := t^4
  let G := t^3+1
  let H := 16*s^3
  let M : ℕ := 2^m
  let C := collarCuts k (m*D)
  let J := 100*(k+1)^2*(m*D+1)^2
  have hC : C.card ≤ J := collarCuts_card_le k _
  obtain ⟨P, hP0, hP⟩ := exists_probes ht hU
  have htag' : tagBound G D H C.card s ≤ 2^(s/128) :=
    (tagBound_mono_cuts hC ..).trans htag
  obtain ⟨b, hshort⟩ := short_table (M := M) P C hs htag'
  have hcost : repairBound M D G H C.card k ≤ repairBound M D G H J k :=
    repairBound_mono_cuts hC ..
  have hbudget : 2 * ((M ^ D : ℕ) : ℝ) ^ 2 * (1 / (q : ℝ)) ^ (k / 128) +
      2 * (repairBound M D G H C.card k : ℝ) * (1 - 1 / (q : ℝ)) ^ (k / 2) < 1 := by
    apply lt_of_le_of_lt _ hprob
    have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have hp : 0 ≤ 1 - 1 / (q : ℝ) :=
      sub_nonneg.mpr ((one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hq').trans (by norm_num))
    gcongr
  have hM : 2 ≤ M := Nat.pow_le_pow_right (n := 2) (by decide) hm
  have hk2 : 2 ≤ k := by omega
  obtain ⟨f, hf⟩ := word_of_classification (s := s) P C hM hk2 hq b
    (fun a d _ _ => affine_of_unbalanced P b hs hsk (le_refl _) hHU hP0 hP hshort) hbudget
  refine ⟨f, fun a d hd hend => hf a d hd ?_⟩
  have hn : 0 < M^D := pow_pos (by omega) _
  change B^k ≤ M^D - 1 at hcap
  omega

end E138
