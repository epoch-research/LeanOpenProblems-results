import Submission.TagFiber
import Submission.TagNorm
import Submission.TagFineDefs

/-! For ordinary integer arithmetic progressions inside `[0,B^m)`, the radix tag and true squared
digit norm yield a `TagFine.QuadPath` certificate with one common positive leading coefficient. -/

namespace Erdos138.Tag

open Finset

/-- A point tag, depending only on the integer `n` and not on the edge containing it. -/
noncomputable def pointTag (m M B n : ℕ) : Fin m → ℤ :=
  fun r => ⌊(M : ℝ)*radixCoord B n r⌋ % (M : ℤ)

lemma pointTag_bounds {m M B n : ℕ} (hM : 0 < M) (r : Fin m) :
    0 ≤ pointTag m M B n r ∧ pointTag m M B n r < M :=
  ⟨Int.emod_nonneg _ (by exact_mod_cast hM.ne'), Int.emod_lt_of_pos _ (by exact_mod_cast hM)⟩

/-- Agreement between the real rotation word and the actual tags on an AP. -/
lemma tag_eq_point {m M B a d : ℕ} (j : ℕ) :
    tag M (fun i : Fin m => radixCoord B a i) (fun i => radixCoord B d i) j =
      pointTag m M B (a+j*d) := by
  funext r
  simp only [tag, pointTag, radixCoord, Nat.cast_add, Nat.cast_mul]
  congr 3
  ring

private lemma norm_abs_le (m B n : ℕ) (hB : 0 < B) :
    |digitNorm m B n| ≤ (m * B^2 : ℕ) := by
  unfold digitNorm
  rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  calc
    _ ≤ ∑ _r ∈ range m, (B:ℤ)^2 := sum_le_sum fun r _ =>
      let hb := digitI_bounds hB n r
      (sq_le_sq₀ hb.1 (by positivity)).mpr hb.2.le
    _ = _ := by simp

/-- The actual point tags and digit norms of an ordinary edge form a quadratic path. -/
theorem exists_quadPath {m M B a d k : ℕ} (hm : 0 < m) (hM : 2*k < M) (hB : 0 < B)
    (hd : 0 < d) (hfit : ∀ j < k, a+j*d < B^m) :
    Nonempty (TagFine.QuadPath k (fun j => pointTag m M B (a+j*d))
      (fun j => digitNorm m B (a+j*d)) (m*B^2)) := by
  classical
  let x : Fin m → ℝ := fun i => radixCoord B a i
  let y : Fin m → ℝ := fun i => radixCoord B d i
  have hw : (fun j => pointTag m M B (a+j*d)) = tag M x y :=
    funext (fun j => (tag_eq_point j).symm)
  rw [hw]
  let S := fiber k M x y
  have heq (c) : TagFine.fiber k (tag M x y) c = S c := by
    ext i
    simp [TagFine.fiber, S]
  obtain ⟨F⟩ := exists_frame k M x y hM
  by_cases rep : ∃ c, 2 ≤ (S c).card
  · obtain ⟨c,hc⟩ := rep
    obtain ⟨s, hs, hst, hsg⟩ := F.exists_adjacent_of_card c hc
    have hinc (r) : ⌊x r+((s+F.g:ℕ):ℝ)*y r⌋ = ⌊x r+(s:ℝ)*y r⌋+F.v r := by
      have h := F.floor_inc (s := s) (l := 1) (by simpa using hs)
        (by simpa using hst.trans hsg.symm) r
      simpa using h
    obtain ⟨hpos,hbound,hD,hE⟩ := quadLead_bounds hB hd F.pos (hfit _ hs) F.v hinc
    let A := (quadLead B d F.g F.v).toNat
    have hA : (A:ℤ) = quadLead B d F.g F.v := Int.toNat_of_nonneg hpos.le
    refine ⟨⟨A, by omega, ?_, fun c => ?_⟩⟩
    · exact_mod_cast (show (A : ℤ) ≤ (m:ℤ)*B^2 from hA ▸ hbound)
    · rw [heq c]
      by_cases hn : (S c).Nonempty
      · let s := (S c).min' hn
        refine ⟨s, F.g, quadLinear B d F.g F.v (a+s*d), digitNorm m B (a+s*d),
          ?_, norm_abs_le _ _ _ hB, F.pos, (F.fiber_eq_min c hn).2, ?_⟩
        · simpa only [Nat.cast_mul, Nat.cast_pow, mul_assoc] using hD (a+s*d)
        · intro j hj
          rw [hA, Nat.mul_comm F.g j]
          apply digitNorm_affine F.v
          intro i
          simpa only [s, Nat.mul_comm F.g j] using F.fiber_floor_inc c hn hj i
      · have he := Finset.not_nonempty_iff_eq_empty.mp hn
        exact ⟨0, 1, 0, 0, by positivity, by positivity, by decide, by simp [he], by simp [he]⟩
  · refine ⟨⟨1, by decide, Nat.mul_pos hm (pow_pos hB _), fun c => ?_⟩⟩
    rw [heq c]
    by_cases hn : (S c).Nonempty
    · let s := (S c).min' hn
      have h1 : (S c).card = 1 := by
        have hlt : (S c).card < 2 := lt_of_not_ge (fun hp => rep ⟨c,hp⟩)
        have hp := Finset.card_pos.mpr hn
        omega
      refine ⟨s, F.g, 0, digitNorm m B (a+s*d), by positivity,
        norm_abs_le _ _ _ hB, F.pos, (F.fiber_eq_min c hn).2, ?_⟩
      intro j hj
      have he : j = 0 := by omega
      simp [he]
    · have he := Finset.not_nonempty_iff_eq_empty.mp hn
      exact ⟨0, 1, 0, 0, by positivity, by positivity, by decide, by simp [he], by simp [he]⟩

end Erdos138.Tag
