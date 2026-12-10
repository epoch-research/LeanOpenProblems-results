import Submission.Compression
import Submission.Steps
import Submission.Orbit

/-!
# Counterexample from compressed tree labels

The step on bit configurations advances the canonical score by `q` modulo `M`.
On good steps the same exact increment `q` works for any harmonic lift with the
specified root label. Congruence modulo `q` then rules out a collision even for
the compressed labels. Finally, taking absolute values merely complements some
bits and translates all scores by the same constant.
-/

namespace Erdos1Tree

/-- The score of a harmonic lift is injective, regardless of which congruence
representatives were used, provided the root is unchanged. -/
theorem lift_injective {h : ℕ} {f : V h → ℤ} (hf : Harmonic h f)
    (hr : f (root h) = q h) (hc : ∀ i, f i ≡ w h i [ZMOD q h]) :
    Function.Injective (score f) := by
  refine cycle_injective (M h) (q h) (card_bits h) (M_pos h) (q_bounds h).1
    (coprime_q_M h) (step h) (good h) (score (w h)) (score f) (step_w h) ?_ ?_
  · exact fun x hx => (step_harmonic hf x hx).trans hr
  · intro x
    apply Int.ModEq.sum
    intro i _
    cases x i <;> simp [hc i]

/-- Complement the bit at each negatively labeled vertex. This transforms a
score with absolute labels into one with the original labels plus a constant. -/
private theorem abs_injective {h : ℕ} {f : V h → ℤ} (hf : Function.Injective (score f)) :
    Function.Injective (score fun i => |f i|) := by
  let flip (x : Bits h) : Bits h := fun i => if f i < 0 then !(x i) else x i
  have hflip (x : Bits h) : score f (flip x) = score (fun i => |f i|) x +
      ∑ i, if f i < 0 then f i else 0 := by
    unfold score
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : f i < 0
    · cases hx : x i <;> simp [flip, hi, hx, abs_of_neg hi]
    · simp [flip, hi, abs_of_nonneg (le_of_not_gt hi)]
  intro x y hxy
  have he : flip x = flip y := hf (by rw [hflip, hflip, hxy])
  funext i
  have hi := congrFun he i
  by_cases hs : f i < 0 <;> simpa [flip, hs] using hi

/-- Single-bit configurations distinguish the labels from one another and from zero. -/
private theorem labels_distinct {h : ℕ} {g : V h → ℕ}
    (hg : Function.Injective (score fun i => (g i : ℤ))) :
    Function.Injective g ∧ ∀ i, 0 < g i := by
  let single (i : V h) : Bits h := fun j => decide (j = i)
  have hs (i : V h) : score (fun j => (g j : ℤ)) (single i) = g i := by
    simp [score, single]
  constructor
  · intro i j hij
    have hsing : single i = single j := hg (by rw [hs, hs, hij])
    simpa [single] using congrFun hsing i
  · intro i
    by_contra! hle
    have hi : g i = 0 := Nat.eq_zero_of_le_zero hle
    have hsing : single i = (fun _ => false) := hg (by rw [hs, hi]; simp [score])
    simpa [single] using congrFun hsing i

/-- Injectivity of scores is precisely what is needed on subsets of the image finset. -/
private theorem image_powerset {h : ℕ} {g : V h → ℕ} (hginj : Function.Injective g)
    (hg : Function.Injective (score fun i => (g i : ℤ))) :
    (fun (⟨S, _⟩ : (Finset.univ.image g).powerset) => S.sum id).Injective := by
  let A := Finset.univ.image g
  let χ (S : Finset ℕ) : Bits h := fun i => decide (g i ∈ S)
  have hscore (S : Finset ℕ) (hS : S ⊆ A) :
      score (fun i => (g i : ℤ)) (χ S) = (S.sum id : ℕ) := by
    simp only [score, χ, decide_eq_true_eq]
    rw [← Finset.sum_image (f := fun a => if a ∈ S then (a : ℤ) else 0) hginj.injOn,
      ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hS, Nat.cast_sum]
    rfl
  rintro ⟨S, hS⟩ ⟨T, hT⟩ he
  change S.sum id = T.sum id at he
  have hSA : S ⊆ A := Finset.mem_powerset.mp hS
  have hTA : T ⊆ A := Finset.mem_powerset.mp hT
  have hst : χ S = χ T := hg (by rw [hscore S hSA, hscore T hTA, he])
  apply Subtype.ext
  ext a
  change a ∈ S ↔ a ∈ T
  by_cases ha : a ∈ A
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    simpa [χ] using congrFun hst i
  · exact iff_of_false (fun hs => ha (hSA hs)) (fun ht => ha (hTA ht))

/-- For every proposed constant, there is a nonempty sum-distinct set of positive
natural numbers whose maximum is at most that constant times its number of subsets. -/
theorem counterexample (C : ℝ) (hC : 0 < C) :
    ∃ (N : ℕ) (A : Finset ℕ), N ≠ 0 ∧ A ⊆ Finset.Icc 1 N ∧
      (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective ∧ (N : ℝ) ≤ C * 2 ^ A.card := by
  obtain ⟨h, f, hf, hr, hc, hb⟩ := small_lift C hC
  let g : V h → ℕ := fun i => (f i).natAbs
  have hg : Function.Injective (score fun i => (g i : ℤ)) := by
    simpa only [g, Int.natCast_natAbs] using abs_injective (lift_injective hf hr hc)
  obtain ⟨hgi, hpos⟩ := labels_distinct hg
  let A := Finset.univ.image g
  have hmem (i : V h) : g i ∈ A := Finset.mem_image_of_mem g (Finset.mem_univ i)
  have hA : A.Nonempty := ⟨_, hmem (root h)⟩
  let N := A.max' hA
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (A.max'_mem hA)
  change g i = N at hi
  refine ⟨N, A, hi ▸ (hpos i).ne', ?_, image_powerset hgi hg, ?_⟩
  · intro a ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_Icc.mpr ⟨hpos j, A.le_max' _ (hmem j)⟩
  · have hcard : A.card = Fintype.card (V h) := by
      change (Finset.univ.image g).card = _
      rw [Finset.card_image_of_injective _ hgi, Finset.card_univ]
    have hz : (g i : ℤ) = |f i| := Int.natCast_natAbs _
    have hmax := hb i
    rw [← hz] at hmax
    rw [← hi, hcard]
    simpa [M] using hmax

end Erdos1Tree
