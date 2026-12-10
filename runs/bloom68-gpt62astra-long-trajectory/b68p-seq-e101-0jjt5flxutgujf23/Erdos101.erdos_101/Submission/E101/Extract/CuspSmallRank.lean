import Mathlib
import Submission.E101.Extract.CuspSmallBasic

/-! # Counting signed rank displacements of fresh receiver pairs

Break ties at the cut by physical name. On a fixed side and at a fixed first
name all partner displacements are *distinct positive integers*. Their sum
is at least half the square of the fiber size. Sum over first names and use
Cauchy--Schwarz. Using the common physical candidate list and counting on
both sides gives a slightly stronger constant than (4).
-/
namespace E101.CuspSmall

noncomputable section
open Finset E101.CuspInfo
open scoped Classical

variable {ρ K : Type*} {N : ℕ}

private lemma distinct_gaps (s : Finset ℕ) (hp : ∀ i ∈ s, 0 < i) :
    s.card^2 ≤ 2*∑ i ∈ s, i := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    have ha := hp a (mem_insert_self a s)
    have hs (i) (hi : i ∈ s) := hp i (mem_insert_of_mem hi)
    have hz : 0 ∉ s := fun h => (hs 0 h).false
    have hh : a ∉ s := fun h => (hlt a h).false
    have hc : (insert 0 s).card ≤ (range a).card := by
      apply card_le_card; intro x hx; rw [mem_range]; rcases mem_insert.mp hx with rfl | hx
      · exact ha
      · exact hlt x hx
    rw [card_insert_of_notMem hz, card_range] at hc
    rw [card_insert_of_notMem hh, sum_insert hh]; nlinarith only [ih hs, hc]

private lemma positive_side {s : Finset ρ} (hne : s.Nonempty) {X Y : ρ → Fin N}
    (inj : Set.InjOn (joint X Y) s) {A : Finset (Fin N)}
    (hx : ∀ r ∈ s, X r ∈ A) (hy : ∀ r ∈ s, Y r ∈ A) {k : Fin N → ℕ}
    (hk : Set.InjOn k A) (hsign : ∀ r ∈ s, k (X r) < k (Y r)) :
    (s.card : ℝ) ≤ 2*(A.card : ℝ)^2 *
      rowMean s (fun r => (k (Y r) : ℝ)/A.card - (k (X r) : ℝ)/A.card) := by
  let g (r : ρ) := k (Y r) - k (X r)
  have one (a : Fin N) : (fiber s X a).card^2 ≤ 2*∑ r ∈ fiber s X a, g r := by
    have hi : Set.InjOn g (fiber s X a) := by
      intro r hr t ht he
      obtain ⟨hr,er⟩ := mem_fiber.mp hr
      obtain ⟨ht,et⟩ := mem_fiber.mp ht
      apply inj hr ht; apply Prod.ext (er.trans et.symm)
      apply hk (hy r hr) (hy t ht)
      have h₁ := hsign r hr; have h₂ := hsign t ht
      dsimp only [g] at he; simp only [er, et] at he h₁ h₂; omega
    have h := distinct_gaps ((fiber s X a).image g) (by
      intro n hn; obtain ⟨r,hr,rfl⟩ := mem_image.mp hn
      exact Nat.sub_pos_of_lt (hsign r (mem_fiber.mp hr).1))
    rwa [card_image_of_injOn hi, sum_image hi] at h
  have hc : ∑ a ∈ A, (fiber s X a).card = s.card := by
    simpa using sum_fibers s X A hx (fun _ => (1:ℕ))
  have hsq : s.card^2 ≤ 2*A.card*∑ r ∈ s, g r := calc
    _ = (∑ a ∈ A, (fiber s X a).card)^2 := by rw [hc]
    _ ≤ A.card*∑ a ∈ A, (fiber s X a).card^2 := sq_sum_le_card_mul_sum_sq
    _ ≤ A.card*∑ a ∈ A, 2*∑ r ∈ fiber s X a, g r := Nat.mul_le_mul_left _ (sum_le_sum (fun a _ => one a))
    _ = _ := by rw [← mul_sum, sum_fibers s X A hx]; ring
  have hsq' : (s.card:ℝ)^2 ≤ 2*A.card*∑ r ∈ s, (g r : ℝ) := by exact_mod_cast hsq
  have hA : (0:ℝ) < A.card := by
    obtain ⟨r,hr⟩ := hne; exact Nat.cast_pos.mpr (card_pos.mpr ⟨X r,hx r hr⟩)
  have hs : (0:ℝ) < s.card := Nat.cast_pos.mpr hne.card_pos
  have eqn : (∑ r ∈ s, ((k (Y r):ℝ)/A.card - (k (X r):ℝ)/A.card)) =
      (∑ r ∈ s, (g r : ℝ)) / A.card := by
    rw [sum_div]; apply sum_congr rfl; intro r hr
    rw [← sub_div, Nat.cast_sub (hsign r hr).le]
  rw [rowMean, eqn]; field_simp; nlinarith only [hsq']

/-- Sort a candidate list by height, with a deterministic name tie-break. -/
private lemma ranks [LinearOrder K] (A : Finset (Fin N)) (z : Fin N → K) :
    ∃ k : Fin N → ℕ, Set.InjOn k A ∧ (∀ i, k i ≤ A.card) ∧
      ∀ i ∈ A, ∀ j, z i < z j → k i < k j := by
  let key (i : Fin N) : K ×ₗ Fin N := toLex (z i,i)
  let k (i : Fin N) := (A.filter (fun j => key j < key i)).card
  have strict {i j} (hi : i ∈ A) (h : key i < key j) : k i < k j := by
    apply card_lt_card; apply (ssubset_iff_of_subset ?_).mpr
    · exact ⟨i, mem_filter.mpr ⟨hi,h⟩, by simp⟩
    · intro a ha; obtain ⟨ha,hh⟩ := mem_filter.mp ha; exact mem_filter.mpr ⟨ha,hh.trans h⟩
  refine ⟨k, ?_, fun _ => card_le_card (filter_subset ..), fun i hi j h =>
    strict hi (Prod.Lex.toLex_lt_toLex.mpr (Or.inl h))⟩
  intro i hi j hj he
  rcases lt_trichotomy (key i) (key j) with hl | eqn | hr
  · exact False.elim ((strict hi hl).ne he)
  · exact congrArg (fun p : K ×ₗ Fin N => (ofLex p).2) eqn
  · exact False.elim ((strict hj hr).ne he.symm)

/-- Pure finite version of the rank drift. The score is fixed on the whole
node; neither row law has been conditioned on future successful cuts. -/
theorem Ordered.rank_gap [LinearOrder K] {s : Finset ρ} {W S : Names ρ N} {T : ρ → Bool}
    (h : Ordered K s W S T) {A : Finset (Fin N)} (covers : ∀ i r, r ∈ s → W i r ∈ A)
    (inj : Set.InjOn (joint (W false) (W true)) s) :
    ∃ z : Fin N → ℝ, (∀ i r, r ∈ s → z (W i r) ∈ Set.Icc 0 1) ∧
      (s.card : ℝ) ≤ 2*(A.card:ℝ)^2 * branchGap s T (fun r => z (W true r) - z (W false r)) := by
  obtain ⟨height,hl,hr⟩ := h.order
  obtain ⟨k,hk,hbound,hs⟩ := ranks A height
  let z (i : Fin N) := (k i : ℝ) / A.card
  have cov (b i) (r) (hr : r ∈ fiber s T b) := covers i r (mem_fiber.mp hr).1
  have hL := positive_side (h.nonempty false) (inj.mono (fiber_subset s T false))
    (cov false false) (cov false true) hk (fun r hm => hs _ (cov false false r hm) _ (hl r hm))
  have inj' : Set.InjOn (joint (W true) (W false)) s := fun _ hi _ hj he =>
    inj hi hj (Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he))
  have hR := positive_side (h.nonempty true) (inj'.mono (fiber_subset s T true))
    (cov true true) (cov true false) hk (fun r hm => hs _ (cov true true r hm) _ (hr r hm))
  refine ⟨z, ?_, ?_⟩
  · intro i r hm
    have ha : (0:ℝ) < A.card := Nat.cast_pos.mpr (card_pos.mpr ⟨_, covers i r hm⟩)
    exact ⟨div_nonneg (by positivity) ha.le, (div_le_one ha).mpr (Nat.cast_le.mpr (hbound _))⟩
  · have eqn : rowMean (fiber s T true) (fun r => z (W false r) - z (W true r)) =
        -rowMean (fiber s T true) (fun r => z (W true r) - z (W false r)) := by
      simp only [rowMean, sum_sub_distrib]; ring
    change _ ≤ _ * rowMean _ (fun r => z (W false r) - z (W true r)) at hR
    rw [eqn] at hR
    have hm : ((fiber s T false).card:ℝ) + (fiber s T true).card = s.card := by
      exact_mod_cast card_branches s T
    dsimp only [branchGap]; dsimp only [z] at *; linarith only [hL, hR, hm]

/-- Fresh-pair count followed by the checked Pinsker/minority lemma. -/
theorem Ordered.charge [LinearOrder K] {s : Finset ρ} {W S : Names ρ N} {T : ρ → Bool}
    (h : Ordered K s W S T) {A : Finset (Fin N)} (covers : ∀ i r, r ∈ s → W i r ∈ A)
    (inj : Set.InjOn (joint (W false) (W true)) s) {a : ℝ} (good : a^2*(A.card:ℝ)^2 ≤ s.card) :
    a^4 * min (law s T false) (law s T true) / 512 ≤ mutualInfo s (W false) T + mutualInfo s (W true) T := by
  obtain ⟨z,hz,hg⟩ := h.rank_gap covers inj
  apply minority_charge _ _ z z (hz false) (hz true) (h.nonempty false) (h.nonempty true)
  obtain ⟨r,hr⟩ := h.nonempty false
  have ha : (0:ℝ) < A.card := Nat.cast_pos.mpr (card_pos.mpr ⟨_, covers false r (mem_fiber.mp hr).1⟩)
  apply le_of_mul_le_mul_right (a := (A.card:ℝ)^2) _ (sq_pos_of_pos ha)
  nlinarith only [good, hg, mul_nonneg (sq_nonneg a) (sq_nonneg (A.card:ℝ))]

end
end E101.CuspSmall
