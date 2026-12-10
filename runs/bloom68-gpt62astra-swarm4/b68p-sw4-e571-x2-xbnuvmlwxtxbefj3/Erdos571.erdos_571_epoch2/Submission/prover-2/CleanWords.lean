import Submission.PathCounts
import Submission.HeavyInterface

/-! # Extracting a large family of clean path words from light layers

Discard every valid word containing a bad segment of any positive length up to the
layer cutoff. The layer closure then makes every segment in that range light.
-/

namespace Erdos571.Routing
open Finset SimpleGraph

private abbrev hasBadSegment {W : Type*} {r : ℕ} (s : ℕ) (B : (j : ℕ) → Finset (Word W j))
    (p : Word W r) : Prop :=
  ∃ j ∈ Icc 1 s, ∃ i, ∃ hi : i + j ≤ r, Word.seg p i j hi ∈ B j

private theorem light_of_no_bad {n r s d z F : ℕ} {G : SimpleGraph (Fin n)}
    {T B : (j : ℕ) → Finset (Word (Fin n) j)} (h : LightLayers G d s z F T B)
    {p : Word (Fin n) r} (hp : Word.Valid G p) (hno : ¬ hasBadSegment s B p) :
    ∀ j, 0 < j → j ≤ s → ∀ i, ∀ hi : i + j ≤ r, Word.seg p i j hi ∈ T j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj hjs i hi
    refine (h.2.2 j hj hjs _ (hp.seg i j hi) ?_).resolve_right ?_
    · intro a m ham hm hmj
      have hsub : Word.seg (Word.seg p i j hi) a m ham = Word.seg p (i + a) m (by omega) := by
        funext t
        simp [Word.seg, Nat.add_assoc]
      rw [hsub]
      exact ih m hmj hm (hmj.le.trans hjs) _ _
    · exact fun hb ↦ hno ⟨j, mem_Icc.mpr ⟨hj, hjs⟩, i, hi, hb⟩

open Classical in
/-- Scaled union bound: a bad segment at a fixed position has at most `K*d`
choices for each of the remaining edges. Keep `z` on the left to avoid division. -/
private theorem bad_count_le {n r s d z K : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hK : 0 < K) (hs : s ≤ r) (hD : ∀ w, G.degree w ≤ K * d)
    (B : (j : ℕ) → Finset (Word (Fin n) j)) (hB : ∀ j, 0 < j → j ≤ s → z * (B j).card ≤ n * d ^ j) :
    z * ((validWords G r).filter (hasBadSegment s B)).card ≤ (s * (r + 1) * K ^ r) * (n * d ^ r) := by
  let J := Icc 1 s
  let f (j : ℕ) := (r - j + 1) * ((B j).card * (K * d) ^ (r - j))
  have hterm (j : ℕ) (hj : j ∈ J) : z * f j ≤ (r + 1) * K ^ r * (n * d ^ r) := by
    obtain ⟨hj₁, hjs⟩ := mem_Icc.mp hj
    have hjr := hjs.trans hs
    have hpow : K ^ (r - j) ≤ K ^ r := Nat.pow_le_pow_right hK (Nat.sub_le _ _)
    calc
      z * f j = (r - j + 1) * ((z * (B j).card) * K ^ (r - j) * d ^ (r - j)) := by
        dsimp only [f]
        rw [mul_pow]; ac_rfl
      _ ≤ (r + 1) * ((n * d ^ j) * K ^ r * d ^ (r - j)) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (Nat.mul_le_mul (hB j hj₁ hjs) hpow))
      _ = (r + 1) * K ^ r * (n * (d ^ j * d ^ (r - j))) := by ac_rfl
      _ = _ := by rw [← pow_add, show j + (r - j) = r by omega]
  calc
    z * ((validWords G r).filter (hasBadSegment s B)).card ≤ z * ∑ j ∈ J, f j :=
      Nat.mul_le_mul_left z (card_validWords_any_seg_le hD r J B)
    _ = ∑ j ∈ J, z * f j := mul_sum ..
    _ ≤ ∑ _j ∈ J, (r + 1) * K ^ r * (n * d ^ r) := sum_le_sum hterm
    _ = _ := by simp [J, Nat.mul_assoc]

/-- When `d ≥ 2*r`, greedy extensions give the usual scale `n*d^r` up to `2^r`. -/
private theorem total_count_ge {n r d : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hd : ∀ w, d ≤ G.degree w) (hr : 2 * r ≤ d) :
    n * d ^ r ≤ 2 ^ r * (validWords G r).card := by
  have h := le_card_validWords hd r
  rw [Fintype.card_fin] at h
  calc
    n * d ^ r ≤ n * (2 * (d - r)) ^ r :=
      Nat.mul_le_mul_left n (Nat.pow_le_pow_left (by omega) r)
    _ = 2 ^ r * (n * (d - r) ^ r) := by rw [mul_pow]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ h

/-- Light layers with arbitrarily small bad densities furnish the clean path data. -/
theorem cleanData_of_layers {V E : Type*} (L : Apex.Pattern V E) (k : ℕ)
    (hl : HasLightLayers L k) : CleanData L k := by
  classical
  intro K hK
  let r := k + 3
  let A := (k + 1) * (r + 1) * K ^ r
  let C := 2 * 2 ^ r
  have hA : 0 < A := by dsimp only [A]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  obtain ⟨F, d₀, layers⟩ := hl K (A * C) hK (Nat.mul_pos hA hC)
  refine ⟨C, F, max d₀ (2 * r), ?_⟩
  intro n _ G _ d h₀ hfree hdeg
  have hD := fun w ↦ (hdeg w).2
  obtain ⟨T, B, hTB⟩ := layers n G d ((le_max_left ..).trans h₀) hfree hD
  let bad := hasBadSegment (r := r) (k + 1) B
  let P := (validWords G r).filter bad
  let S := (validWords G r).filter (fun p ↦ ¬ bad p)
  refine ⟨S, T, ?_, ?_, ?_, hTB.1⟩
  · have hcount : (A * C) * P.card ≤ A * (n * d ^ r) :=
      bad_count_le hK (show k + 1 ≤ r by dsimp [r]; omega) hD B hTB.2.1
    have hP : C * P.card ≤ n * d ^ r := Nat.le_of_mul_le_mul_left
      (by simpa only [Nat.mul_assoc] using hcount) hA
    have hV := total_count_ge (fun w ↦ (hdeg w).1) ((le_max_right ..).trans h₀)
    have hsum : P.card + S.card = (validWords G r).card := card_filter_add_card_filter_not bad
    rw [← hsum, Nat.mul_add] at hV
    change (2 * 2 ^ r) * P.card ≤ n * d ^ r at hP
    change n * d ^ r ≤ (2 * 2 ^ r) * S.card
    rw [Nat.mul_assoc] at hP ⊢
    omega
  · exact fun p hp ↦ mem_validWords.mp (mem_filter.mp hp).1
  · intro p hp i j hi hj hjs
    obtain ⟨hv, hno⟩ := mem_filter.mp hp
    exact light_of_no_bad hTB (mem_validWords.mp hv) hno j hj hjs i hi

end Erdos571.Routing
