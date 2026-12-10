import Submission.Seq
import Submission.SeqCount

/-!
# From heavy-slice estimates to many clean paths

For a fixed length we test all positions against the **old** family of paths,
then delete the union of the failing families. Thus every heavy estimate is
applied to a slice image with the same inherited bounds on its shorter cuts.
The density denominator need only double at each length.

The main theorem is `E571.Pat.many_clean_paths_of_heavy`; its input is
`E571.Pat.HeavyStep`. The host-wise counting step is `E571.Seq.refine_thinCuts`.
-/

namespace E571
namespace Seq

variable {X : Type} {n l m A B : ℕ}

/-- Composing two cuts adds their starting positions. -/
theorem cut_cut [DecidableEq X] (T : Finset (Seq X n)) (i : ℕ) (hi : i + l ≤ n)
    (j : ℕ) (hj : j + m ≤ l) :
    cut (cut T i hi) j hj = cut T (i + j) (m := m) (by omega) := by
  unfold cut
  rw [Finset.image_image]
  congr 1
  funext p a
  exact congrArg p (Fin.ext (Nat.add_assoc i j a.val).symm)

open scoped Classical in
/-- Every slice image inherits thinness of the same range of cuts. -/
theorem ThinCuts.cut {T : Finset (Seq X n)} {r : ℕ} (hT : ThinCuts T r A)
    (i l : ℕ) (hi : i + l ≤ n) : ThinCuts (Seq.cut T i hi) r A := by
  intro j m hj hm hmr
  rw [cut_cut]
  exact hT _ _ _ hm hmr

/-- Shrinking a family or raising its bound preserves thinness. -/
theorem Thin.mono {T U : Finset (Seq X n)} (hT : Thin T A) (hU : U ⊆ T) (hAB : A ≤ B) :
    Thin U B := by
  classical
  intro x y
  have hf : fiber U x y ⊆ fiber T x y := Finset.filter_subset_filter _ hU
  exact (Finset.card_le_card hf).trans ((hT x y).trans hAB)

/-- A length-one sequence is determined by its endpoints. -/
theorem thinCuts_one (T : Finset (Seq X n)) : ThinCuts T 1 1 := by
  intro j m hj hm hm'
  obtain rfl : m = 1 := by omega
  intro x y
  apply Finset.card_le_one.mpr
  intro p hp q hq
  obtain ⟨_, hpx, hpy⟩ := mem_fiber.mp hp
  obtain ⟨_, hqx, hqy⟩ := mem_fiber.mp hq
  funext a
  fin_cases a
  · exact hpx.trans hqx.symm
  · exact hpy.trans hqy.symm

open scoped Classical in
/-- Any family of nonheavy members of `T`, measured in `T`, is thin. -/
theorem thin_of_subset_sdiff_heavy {T U : Finset (Seq X n)} (hU : U ⊆ T \ heavy T B) :
    Thin U B := by
  intro x y
  obtain hempty | ⟨p, hp⟩ := (fiber U x y).eq_empty_or_nonempty
  · simp [hempty]
  obtain ⟨hpU, hx, hy⟩ := mem_fiber.mp hp
  obtain ⟨hpT, hn⟩ := Finset.mem_sdiff.mp (hU hpU)
  have hf : fiber U x y ⊆ fiber T x y :=
    Finset.filter_subset_filter _ (hU.trans Finset.sdiff_subset)
  apply (Finset.card_le_card hf).trans
  simpa [heavy, hpT, hx, hy] using hn

open scoped Classical in
/-- Simultaneously remove paths whose length-`l` slice is heavy at *any*
position. With a heavy bound of denominator `2 * C * (n+1) * K^n`, this
raises the density denominator from `C` to `2*C`. -/
theorem refine_thinCuts [Fintype X] {G : SimpleGraph X} {K d C : ℕ}
    (hK : 1 ≤ K) (hD : ∀ x, G.degree x ≤ K * d) (hl : l ≤ n)
    {T : Finset (Seq X n)} (hT : T ⊆ paths G n) (hthin : ThinCuts T (l - 1) A)
    (hmany : Fintype.card X * d ^ n ≤ C * T.card)
    (hheavy : ∀ j (hj : j + l ≤ n),
      (heavy (cut T j hj) B).card * (2 * C * (n + 1) * K ^ n) ≤ Fintype.card X * d ^ l) :
    ∃ U ⊆ T, ThinCuts U l (max A B) ∧ Fintype.card X * d ^ n ≤ (2 * C) * U.card := by
  classical
  let J := Fin (n - l + 1)
  have pos (j : J) : j.val + l ≤ n := by have := j.isLt; omega
  let H (j : J) := heavy (cut T j (pos j)) B
  let bad (j : J) := T.filter (fun p => slice p j l (pos j) ∈ H j)
  let rejected := Finset.univ.biUnion bad
  refine ⟨T \ rejected, Finset.sdiff_subset, ?_, ?_⟩
  · intro j m hj hm hml
    by_cases heq : m = l
    · subst m
      let t : J := ⟨j, by omega⟩
      have hgood : cut (T \ rejected) j hj ⊆ cut T j hj \ H t := by
        intro q hq
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
        obtain ⟨hpT, hn⟩ := Finset.mem_sdiff.mp hp
        refine Finset.mem_sdiff.mpr ⟨slice_mem_cut hpT _ _ _, fun h => hn ?_⟩
        exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hpT, h⟩⟩
      exact (thin_of_subset_sdiff_heavy hgood).mono Finset.Subset.rfl (Nat.le_max_right _ _)
    · exact (hthin j m hj hm (by omega)).mono
        (Finset.image_mono _ Finset.sdiff_subset) (Nat.le_max_left _ _)
  · -- For the union bound, take a position with the most failing extensions.
    obtain ⟨t, _, ht⟩ := (Finset.univ : Finset J).exists_max_image
      (fun j => (bad j).card) ⟨0, Finset.mem_univ _⟩
    have hpositions : rejected.card ≤ (n + 1) * (bad t).card := calc
      rejected.card ≤ ∑ j : J, (bad j).card := Finset.card_biUnion_le
      _ ≤ ∑ _ : J, (bad t).card := Finset.sum_le_sum ht
      _ = (n - l + 1) * (bad t).card := by simp [J]
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    have hcut : cut (bad t) t (pos t) ⊆ H t := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      exact (Finset.mem_filter.mp hp).2
    have hext : (bad t).card ≤ (H t).card * (K * d) ^ (n - l) :=
      (card_le_card_cut_mul hD ((Finset.filter_subset _ T).trans hT) t l (pos t)).trans
        (Nat.mul_le_mul_right _ (Finset.card_le_card hcut))
    have hloss : 2 * C * rejected.card ≤ Fintype.card X * d ^ n := calc
      2 * C * rejected.card ≤ 2 * C * ((n + 1) * ((H t).card * (K * d) ^ (n - l))) :=
        Nat.mul_le_mul_left _ (hpositions.trans (Nat.mul_le_mul_left _ hext))
      _ = ((H t).card * (2 * C * (n + 1) * K ^ (n - l))) * d ^ (n - l) := by rw [mul_pow]; ac_rfl
      _ ≤ ((H t).card * (2 * C * (n + 1) * K ^ n)) * d ^ (n - l) := by
        gcongr
        exact Nat.sub_le _ _
      _ ≤ (Fintype.card X * d ^ l) * d ^ (n - l) := Nat.mul_le_mul_right _ (hheavy t (pos t))
      _ = Fintype.card X * d ^ n := by rw [Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le hl]
    have hcover := Nat.mul_le_mul_left C (Finset.card_le_card_sdiff_add_card (s := T) (t := rejected))
    rw [Nat.mul_add] at hcover
    rw [Nat.mul_assoc, two_mul] at hloss ⊢
    omega

open scoped Classical in
/-- The initial density estimate, in the same denominator convention as the refinement. -/
theorem le_two_pow_mul_card_paths [Fintype X] {G : SimpleGraph X} {d : ℕ}
    (hmin : ∀ x, d ≤ G.degree x) (hn : 2 * n ≤ d) :
    Fintype.card X * d ^ n ≤ 2 ^ n * (paths G n).card := calc
  Fintype.card X * d ^ n ≤ Fintype.card X * (2 * (d - n)) ^ n :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  _ = 2 ^ n * (Fintype.card X * (d - n) ^ n) := by rw [mul_pow]; ac_rfl
  _ ≤ _ := Nat.mul_le_mul_left _ (card_paths_lower_bound hmin n)

end Seq

namespace Pat

/-- Uniform heavy-path input. The bound `B` and degree threshold may depend
on the length, inherited thinness bound and desired loss denominator, but not
on the host or its path family. -/
abbrev HeavyStep (P : Pat) (k K : ℕ) : Prop :=
  ∀ l : ℕ, 2 ≤ l → l ≤ k + 1 → ∀ A L : ℕ, ∃ B d₀ : ℕ,
    ∀ (X : Type) [Fintype X] (G : SimpleGraph X) (s : X → Bool) (d : ℕ),
      (∀ ⦃x y⦄, G.Adj x y → s x ≠ s y) → Degrees G d (K * d) → d₀ ≤ d →
      ∀ T : Finset (Seq X l), T ⊆ Seq.paths G l → Seq.ThinCuts T (l - 1) A →
        (P.cap k).Fits G s ∨ (Seq.heavy T B).card * L ≤ Fintype.card X * d ^ l

/-- After `i` refinements, cuts of lengths through `i+1` are thin. All
constants are chosen outside the host quantifier; the density denominator is
explicit, independent even of the thresholds returned by the heavy step. -/
theorem many_clean_paths_upto_of_heavy (P : Pat) (k K : ℕ) (hK : 1 ≤ K)
    (step : P.HeavyStep k K) (i : ℕ) (hi : i ≤ k) :
    ∃ B d₀ : ℕ, ∀ (X : Type) [Fintype X] (G : SimpleGraph X) (s : X → Bool) (d : ℕ),
      (∀ ⦃x y⦄, G.Adj x y → s x ≠ s y) → Degrees G d (K * d) → d₀ ≤ d →
      (P.cap k).Fits G s ∨ ∃ T : Finset (Seq X (k + 3)), T ⊆ Seq.paths G (k + 3) ∧
        Seq.ThinCuts T (i + 1) B ∧ Fintype.card X * d ^ (k + 3) ≤ 2 ^ (k + 3 + i) * T.card := by
  classical
  induction i with
  | zero =>
    refine ⟨1, 2 * (k + 3), ?_⟩
    intro X _ G s d _ hdeg hd
    exact Or.inr ⟨Seq.paths G _, Finset.Subset.rfl, Seq.thinCuts_one _,
      Seq.le_two_pow_mul_card_paths (fun x => (hdeg x).1) hd⟩
  | succ i ih =>
    let n := k + 3
    let C := 2 ^ (n + i)
    obtain ⟨A, d₁, hold⟩ := ih (by omega)
    obtain ⟨B, d₂, hstep⟩ := step (i + 2) (by omega) (by omega) A (2 * C * (n + 1) * K ^ n)
    refine ⟨max A B, max d₁ d₂, ?_⟩
    intro X _ G s d hcol hdeg hd
    by_cases hfit : (P.cap k).Fits G s
    · exact Or.inl hfit
    right
    obtain ⟨T, hT, hthin, hmany⟩ :=
      (hold X G s d hcol hdeg ((Nat.le_max_left _ _).trans hd)).resolve_left hfit
    have hproper : Seq.ThinCuts T (i + 2 - 1) A := hthin
    obtain ⟨U, hU, hthinU, hcardU⟩ := Seq.refine_thinCuts (n := n) (l := i + 2) (C := C) hK
      (fun x => (hdeg x).2) (by dsimp [n]; omega) hT hproper hmany (fun j hj =>
        (hstep X G s d hcol hdeg ((Nat.le_max_right _ _).trans hd) (Seq.cut T j hj)
          (Seq.cut_subset_paths hT _ _ hj) (hproper.cut j _ hj)).resolve_left hfit)
    refine ⟨U, hU.trans hT, hthinU, ?_⟩
    change _ ≤ 2 ^ (n + i + 1) * U.card
    rw [pow_succ' 2 (n + i)]
    exact hcardU

/-- Uniform passage from per-length heavy bounds to many clean `(k+3)`-paths
(paths of length `h+2` for `h = k+1`). For `k = 0` no heavy step is used. -/
theorem many_clean_paths_of_heavy (P : Pat) (k K : ℕ) (hK : 1 ≤ K) (step : P.HeavyStep k K) :
    ∃ B d₀ L : ℕ, 0 < L ∧
      ∀ (X : Type) [Fintype X] (G : SimpleGraph X) (s : X → Bool) (d : ℕ),
        (∀ ⦃x y⦄, G.Adj x y → s x ≠ s y) → Degrees G d (K * d) → d₀ ≤ d →
        (P.cap k).Fits G s ∨ ∃ T : Finset (Seq X (k + 3)), T ⊆ Seq.paths G (k + 3) ∧
          Seq.ThinCuts T (k + 1) B ∧ Fintype.card X * d ^ (k + 3) ≤ L * T.card := by
  obtain ⟨B, d₀, h⟩ := P.many_clean_paths_upto_of_heavy k K hK step k le_rfl
  exact ⟨B, d₀, 2 ^ (k + 3 + k), by positivity, h⟩

end Pat
end E571
