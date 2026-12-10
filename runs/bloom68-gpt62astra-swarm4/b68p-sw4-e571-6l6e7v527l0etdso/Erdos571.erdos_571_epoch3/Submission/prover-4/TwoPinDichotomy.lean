import Submission.TwoPinInterface
import Submission.TwoPinFibers
import Submission.TwoPinPivot

/-!
# Progressive thinning of path families

At length `j`, count the segments whose ordered endpoint fiber in the current family is
large. If there are many such segments, `pivot` gives rich data. Otherwise removing all
paths containing such a segment costs at most half the density guaranteed so far. This
extends the segment bounds to length `j` while preserving the bounds at shorter lengths.
-/

open Finset Erdos571.UpperPathCount

namespace Erdos571.TwoPin

universe u

variable {V : Type u} [Fintype V]

/-- Restricting the family of parent paths can only remove segments. -/
theorem segments_mono {m j : ℕ} {R P : Finset (Fin (m + 1) → V)} (hRP : R ⊆ P) :
    segments R j ⊆ segments P j := by
  intro q hq
  obtain ⟨p, hp, s, hs, he⟩ := mem_segments.mp hq
  exact mem_segments.mpr ⟨p, hRP hp, s, hs, he⟩

/-- Ordered-endpoint fibers are monotone in the family. -/
theorem ends_mono {j : ℕ} {A B : Finset (Fin (j + 1) → V)} (hAB : A ⊆ B) (x y : V) :
    ends A x y ⊆ ends B x y := by
  intro q hq
  obtain ⟨hq, hx, hy⟩ := mem_ends.mp hq
  exact mem_ends.mpr ⟨hAB hq, hx, hy⟩

/-- A segment bound persists after thinning and after increasing the threshold. -/
theorem SegBound.mono {m j L H : ℕ} {R P : Finset (Fin (m + 1) → V)}
    (h : SegBound P j L) (hRP : R ⊆ P) (hLH : L ≤ H) : SegBound R j H :=
  fun x y => (card_le_card (ends_mono (segments_mono hRP) x y)).trans ((h x y).trans hLH)

/-- A length-one segment is determined by its ordered endpoints. -/
theorem segBound_one {m : ℕ} (P : Finset (Fin (m + 1) → V)) : SegBound P 1 1 := by
  intro x y
  apply card_le_one.mpr
  intro p hp q hq
  obtain ⟨_, hp₀, hp₁⟩ := mem_ends.mp hp
  obtain ⟨_, hq₀, hq₁⟩ := mem_ends.mp hq
  funext i
  fin_cases i
  · exact hp₀.trans hq₀.symm
  · exact hp₁.trans hq₁.symm

private noncomputable def highSegments {m : ℕ} (P : Finset (Fin (m + 1) → V)) (j H : ℕ) :
    Finset (Fin (j + 1) → V) :=
  (segments P j).filter fun q => H < (ends (segments P j) (q 0) (q (Fin.last j))).card

/-- If no segment of `R` was in a large fiber of `P`, the new fibers have size at most `H`. -/
private theorem segBound_of_avoiding {m j H : ℕ} {R P : Finset (Fin (m + 1) → V)}
    (hRP : R ⊆ P) (havoid : Disjoint (segments R j) (highSegments P j H)) : SegBound R j H := by
  intro x y
  by_contra! hlarge
  have hlarge' := hlarge.trans_le (card_le_card (ends_mono (segments_mono hRP) x y))
  obtain ⟨q, hq⟩ := card_pos.mp (Nat.zero_lt_of_lt hlarge)
  obtain ⟨hqR, hx, hy⟩ := mem_ends.mp hq
  exact disjoint_left.mp havoid hqR (mem_filter.mpr ⟨segments_mono hRP hqR,
    by simpa only [hx, hy] using hlarge'⟩)

/-- Remove every path containing a member of `Q`. There are at most `m+1` slots and at
most `(K*d)^(m-j)` extensions per slot. The scaled scarcity assumption on `Q` thus
bounds the lost mass by half of `|V|*d^m/C`, without divisions or rounding. -/
private theorem thin_sparse (G : SimpleGraph V) [DecidableRel G.Adj] {m j K C d : ℕ}
    (hj : j ≤ m) (hK : 0 < K) (hΔ : G.maxDegree ≤ K * d)
    {P : Finset (Fin (m + 1) → V)} (hP : P ⊆ pathSet G m)
    (hdense : Fintype.card V * d ^ m ≤ C * P.card) (Q : Finset (Fin (j + 1) → V))
    (hfew : 2 * C * (m + 1) * K ^ m * Q.card ≤ Fintype.card V * d ^ j) :
    ∃ R ⊆ P, Fintype.card V * d ^ m ≤ 2 * C * R.card ∧ Disjoint (segments R j) Q := by
  classical
  let D := (pathSet G m).filter fun p => ∃ s, sliceAt p hj s ∈ Q
  let R := P \ D
  refine ⟨R, sdiff_subset, ?_, ?_⟩
  · have hloss : 2 * C * D.card ≤ Fintype.card V * d ^ m := calc
      _ ≤ 2 * C * ((m - j + 1) * (Q.card * G.maxDegree ^ (m - j))) :=
        Nat.mul_le_mul_left _ (card_contains_slice_le G hj Q)
      _ ≤ 2 * C * ((m + 1) * (Q.card * (K * d) ^ (m - j))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_left hΔ _)))
      _ = 2 * C * (m + 1) * K ^ (m - j) * Q.card * d ^ (m - j) := by rw [mul_pow]; ring
      _ ≤ 2 * C * (m + 1) * K ^ m * Q.card * d ^ (m - j) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right hK (Nat.sub_le ..))))
      _ ≤ (Fintype.card V * d ^ j) * d ^ (m - j) := Nat.mul_le_mul_right _ hfew
      _ = _ := by rw [Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le hj]
    have hsum : Fintype.card V * d ^ m ≤ C * R.card + C * D.card := calc
      _ ≤ C * P.card := hdense
      _ ≤ C * (R.card + D.card) := Nat.mul_le_mul_left _ card_le_card_sdiff_add_card
      _ = _ := Nat.mul_add ..
    rw [Nat.mul_assoc 2 C] at hloss ⊢
    omega
  · apply disjoint_left.mpr
    intro q hq hqQ
    obtain ⟨p, hp, s, hs, rfl⟩ := mem_segments.mp hq
    obtain ⟨hpP, hpD⟩ := mem_sdiff.mp hp
    exact hpD (mem_filter.mpr ⟨hP hpP, ⟨⟨s, by omega⟩, hqQ⟩⟩)

/-- Progressive thinning for parent length `m` and segment bounds through `s ≤ m`.
All constants are chosen before the host. At a successor stage even the reciprocal
richness coefficient `c` is chosen before asking for the multiplicity `M (s+1) c`. -/
private theorem progressive_thinning (m K : ℕ) (hK : 0 < K) (M req : ℕ → ℕ → ℕ)
    {s : ℕ} (hs : 1 ≤ s) (hsm : s ≤ m) :
    ∃ L C d₀ : ℕ, 0 < L ∧ 0 < C ∧ 0 < d₀ ∧
      ∀ {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (d : ℕ), d₀ ≤ d → G.maxDegree ≤ K * d → d ≤ G.minDegree →
        (∃ j, 2 ≤ j ∧ j ≤ s ∧ ∃ c > 0, req j c ≤ d ∧ Rich G j d c (M j c)) ∨
          (∃ P ⊆ pathSet G m, Fintype.card V * d ^ m ≤ C * P.card ∧
            ∀ i : ℕ, 1 ≤ i → i ≤ s → SegBound P i L) := by
  classical
  revert hsm
  induction s, hs using Nat.le_induction with
  | base =>
    intro hm
    refine ⟨1, 2 ^ m, 2 * m, by decide, by positivity, by omega, ?_⟩
    intro W _ _ G _ d hd _ hmin
    refine Or.inr ⟨pathSet G m, Subset.rfl, ?_, ?_⟩
    · calc
        _ ≤ Fintype.card W * (2 * (d - m)) ^ m :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
        _ = 2 ^ m * (Fintype.card W * (d - m) ^ m) := by rw [mul_pow]; ring
        _ ≤ _ := Nat.mul_le_mul_left _ (le_card_pathSet_of_le_minDegree G m hmin)
    · intro i hi hi₁
      obtain rfl := le_antisymm hi₁ hi
      exact segBound_one _
  | succ s hs ih =>
    intro hsm
    obtain ⟨L, C, d₀, hL, hC, hd₀, hold⟩ := ih (by omega)
    let B := 2 * C * (m + 1) * K ^ m
    have hB : 0 < B := by dsimp [B]; positivity
    have hj : 2 ≤ s + 1 := by omega
    obtain ⟨c, hc, hpiv⟩ := pivot.{u} (s + 1) K B L hj hK hB
    obtain ⟨H, hH⟩ := exists_high_threshold.{u} (s + 1) L (M (s + 1) c) hj
    refine ⟨max L H, 2 * C, max d₀ (req (s + 1) c), hL.trans_le (le_max_left ..),
      by positivity, hd₀.trans_le (le_max_left ..), ?_⟩
    intro W _ _ G _ d hd hΔ hmin
    have hdold : d₀ ≤ d := (le_max_left ..).trans hd
    rcases hold G d hdold hΔ hmin with ⟨i, hi₂, his, b, hb, hreq, hrich⟩ | ⟨P, hP, hden, hseg⟩
    · exact Or.inl ⟨i, hi₂, his.trans (Nat.le_succ s), b, hb, hreq, hrich⟩
    let Q := highSegments P (s + 1) H
    by_cases hmany : Fintype.card W * d ^ (s + 1) < B * Q.card
    · refine Or.inl ⟨s + 1, hj, le_rfl, c, hc, (le_max_right ..).trans hd, ?_⟩
      have hsmall (i) (hi : 1 ≤ i) (hij : i < s + 1) := hseg i hi (by omega)
      exact hpiv G P Q (hd₀.trans_le hdold) hΔ hP (filter_subset ..) (by simpa using hseg s hs le_rfl)
        (fun q hq => hH G P hP hsmall _ _ (mem_filter.mp hq).2) hmany
    · obtain ⟨R, hRP, hdenR, havoid⟩ := thin_sparse G hsm hK hΔ hP hden Q (le_of_not_gt hmany)
      refine Or.inr ⟨R, hRP.trans hP, hdenR, ?_⟩
      intro i hi hij
      by_cases his : i ≤ s
      · exact (hseg i hi his).mono hRP (le_max_left ..)
      · obtain rfl : i = s + 1 := by omega
        exact (segBound_of_avoiding hRP havoid).mono Subset.rfl (le_max_right ..)

/-- At any prescribed multiplicities `M j c` and degree thresholds `req j c`, either
there is a rich pivot at a length `2 ≤ j ≤ k` meeting those demands, or a positive
density of `(k+2)`-paths has bounded segment fibers simultaneously through length `k`. -/
theorem path_dichotomy (k K : ℕ) (hk : 0 < k) (hK : 0 < K) (M req : ℕ → ℕ → ℕ) :
    ∃ L C d₀ : ℕ, 0 < L ∧ 0 < C ∧ 0 < d₀ ∧
      ∀ {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (d : ℕ), d₀ ≤ d → G.maxDegree ≤ K * d → d ≤ G.minDegree →
        (∃ j, 2 ≤ j ∧ j ≤ k ∧ ∃ c > 0, req j c ≤ d ∧ Rich G j d c (M j c)) ∨
          Light G k d C L :=
  progressive_thinning (k + 2) K hK M req hk (by omega)

end Erdos571.TwoPin
