import Submission.KernelEnergy
import Submission.KernelArithmetic
import Submission.PairHeight
import Submission.PrimeWeights

/-!
# Bounding the number of elements by the number of primes

Use the maximum gcd-reduced sum `H` as a common height scale. Each off-diagonal
score is nonpositive: its positive terms count valuations of the reduced
difference, while *all* prime factors of the larger reduced sum are counted
with negative sign. The energy bound thus limits how many points can share
the same tags across a long run of layers.
-/

namespace Erdos126Aux
noncomputable section

private lemma score_nonpos {S : Finset ℕ} {H a b : ℕ} (hprime : ∀ p ∈ S, Nat.Prime p)
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (hH : rs a b ≤ H)
    (hs : (rs a b).primeFactors ⊆ S) : score S H a b ≤ 0 := by
  obtain ⟨hd, hdr⟩ := rd_bounds ha hb hab
  unfold score
  calc
    _ = ∑ p ∈ S, (((rd a b).factorization p : ℝ) - ((rs a b).factorization p : ℝ)) *
        Real.log p := Finset.sum_congr rfl fun p hp => by
          rw [layer_eq (hprime p hp) ha hb hab hH]
    _ ≤ 0 := weight_sum_le hprime hd hdr hs

/-- Points whose sum with a given anchor has a large contribution from `p`. -/
private def heavyClass (A S : Finset ℕ) (H z p : ℕ) : Finset ℕ := by
  classical
  exact A.filter fun x => x ≠ z ∧ Real.log H ≤ 8 * (S.card : ℝ) *
    (((rs x z).factorization p - skip p : ℕ) : ℝ) * Real.log p

private lemma mem_heavyClass {A S : Finset ℕ} {H z p x : ℕ} : x ∈ heavyClass A S H z p ↔
    x ∈ A ∧ x ≠ z ∧ Real.log H ≤ 8 * (S.card : ℝ) *
    (((rs x z).factorization p - skip p : ℕ) : ℝ) * Real.log p := Finset.mem_filter

private lemma heavyClass_bound {A S : Finset ℕ} {H z p : ℕ}
    (hpos : ∀ a ∈ A, 0 < a) (hprime : ∀ q ∈ S, Nat.Prime q)
    (hH : 1 < H) (hmax : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → rs a b ≤ H)
    (hoff : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → score S H a b ≤ 0) (hz : z ∈ A) (hp : p ∈ S) :
    (heavyClass A S H z p).card ≤ 8 * S.card ^ 2 := by
  classical
  let B := heavyClass A S H z p
  change B.card ≤ _
  by_cases hB : B.Nonempty
  · -- Use the smallest exponent in this class: it works for every member.
    obtain ⟨y, hy, hmin⟩ := B.exists_min_image (fun x => (rs x z).factorization p) hB
    obtain ⟨hyA, hyz, hlarge⟩ := mem_heavyClass.mp hy
    let k := (rs y z).factorization p
    have hprim := hprime p hp
    have h3 := rs_three (hpos y hyA) (hpos z hz) hyz
    have hk : k ≤ Nat.log p H := Nat.le_log_of_pow_le hprim.one_lt
      ((Nat.ordProj_le p (by omega : rs y z ≠ 0)).trans (hmax y hyA z hz hyz))
    have hsub {x : ℕ} (hx : x ∈ B) : x ∈ A := (mem_heavyClass.mp hx).1
    have hcommon (i : ℕ) (hi : i < k) (x : ℕ) (hx : x ∈ B) :
        tag p (i+1) x = flip (tag p (i+1) z) :=
      tag_flip_of_le hprim (hpos x (hsub hx)) (hpos z hz) (Nat.succ_pos i)
        ((Nat.succ_le_of_lt hi).trans (hmin x hx))
    have hclass (i : ℕ) (hs : skip p ≤ i) (hi : i < k) (a : ℕ) (ha : a ∈ B)
        (b : ℕ) (hb : b ∈ B) : entry p (i+1) a b = 1 := by
      have heq := (hcommon i hi a ha).trans (hcommon i hi b hb).symm
      have hne : tag p (i+1) a ≠ flip (tag p (i+1) b) := by
        rw [heq]
        exact tag_ne_flip_self hprim (hpos b (hsub hb)) (by omega)
      unfold entry
      rw [if_pos heq, if_neg hne, sub_zero]
    have henergy := cluster_estimate hprime (by omega : 0 < H) hp hk
      (fun a ha b hb hab => hoff a (hsub ha) b (hsub hb) hab) hclass
    have hbound : (B.card : ℝ) * Real.log H ≤ (8 * (S.card : ℝ)^2) * Real.log H := calc
      _ ≤ B.card * (8 * (S.card : ℝ) * ((k - skip p : ℕ) : ℝ) * Real.log p) :=
        mul_le_mul_of_nonneg_left hlarge (Nat.cast_nonneg _)
      _ = (8 * (S.card : ℝ)) * (B.card * ((k - skip p : ℕ) : ℝ) * Real.log p) := by ring
      _ ≤ (8 * (S.card : ℝ)) * (S.card * Real.log H) :=
        mul_le_mul_of_nonneg_left henergy (by positivity)
      _ = _ := by ring
    exact_mod_cast le_of_mul_le_mul_right hbound (Real.log_pos (by exact_mod_cast hH))
  · simp [Finset.not_nonempty_iff_eq_empty.mp hB]

/-- For a positive set whose reduced off-diagonal sums are supported on `S`,
two diameter endpoints and at most `2 * S.card` heavy classes cover the set. -/
lemma positive_bound {A S : Finset ℕ} (hpos : ∀ a ∈ A, 0 < a)
    (hprime : ∀ p ∈ S, Nat.Prime p)
    (hs : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (rs a b).primeFactors ⊆ S) :
    A.card ≤ 2 + 16 * S.card ^ 3 := by
  classical
  by_cases hsmall : A.card ≤ 1
  · omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
  have hn : A.offDiag.Nonempty := ⟨(a,b), Finset.mem_offDiag.mpr ⟨ha,hb,hab⟩⟩
  obtain ⟨⟨l,r⟩, hlr, hmax'⟩ := A.offDiag.exists_max_image (fun t => rs t.1 t.2) hn
  obtain ⟨hl,hr,hlr⟩ := Finset.mem_offDiag.mp hlr
  let H := rs l r
  have hH : 1 < H := lt_of_lt_of_le (by decide : 1 < 3) (rs_three (hpos l hl) (hpos r hr) hlr)
  have hmax (u : ℕ) (hu : u ∈ A) (v : ℕ) (hv : v ∈ A) (huv : u ≠ v) : rs u v ≤ H :=
    hmax' (u,v) (Finset.mem_offDiag.mpr ⟨hu,hv,huv⟩)
  have hoff (u : ℕ) (hu : u ∈ A) (v : ℕ) (hv : v ∈ A) (huv : u ≠ v) : score S H u v ≤ 0 :=
    score_nonpos hprime (hpos u hu) (hpos v hv) huv (hmax u hu v hv huv) (hs u hu v hv huv)
  let C (z : ℕ) := S.biUnion (heavyClass A S H z)
  have hC (z : ℕ) (hz : z ∈ A) : (C z).card ≤ S.card * (8 * S.card ^ 2) :=
    S.card_biUnion_le_card_mul _ _ fun p hp => heavyClass_bound hpos hprime hH hmax hoff hz hp
  have hcover : A ⊆ insert l (insert r (C l ∪ C r)) := by
    intro x hx
    by_cases hxl : x = l
    · simp [hxl]
    by_cases hxr : x = r
    · simp [hxr]
    apply Finset.mem_insert_of_mem
    apply Finset.mem_insert_of_mem
    have h3l := rs_three (hpos x hx) (hpos l hl) hxl
    have h3r := rs_three (hpos x hx) (hpos r hr) hxr
    have hlog : Real.log H ≤ Real.log (rs x l) + Real.log (rs x r) := calc
      _ ≤ Real.log ((rs x l : ℝ) * (rs x r : ℝ)) := by
        apply Real.log_le_log (by exact_mod_cast (by omega : 0 < H))
        exact_mod_cast rs_triangle (hpos l hl) (hpos r hr) (hpos x hx)
      _ = _ := Real.log_mul (by exact_mod_cast (by omega : rs x l ≠ 0))
        (by exact_mod_cast (by omega : rs x r ≠ 0))
    have hmem (z : ℕ) (hz : z ∈ A) (hxz : x ≠ z) (hfar : Real.log H ≤ 2 * Real.log (rs x z)) :
        x ∈ C z := by
      obtain ⟨p, hp, _, hheavy⟩ := exists_heavy hprime (rs_three (hpos x hx) (hpos z hz) hxz)
        (hs x hx z hz hxz)
      apply Finset.mem_biUnion.mpr
      refine ⟨p, hp, mem_heavyClass.mpr ⟨hx, hxz, ?_⟩⟩
      linarith only [hheavy, hfar]
    by_cases hleft : Real.log H ≤ 2 * Real.log (rs x l)
    · exact Finset.mem_union_left _ (hmem l hl hxl hleft)
    · exact Finset.mem_union_right _ (hmem r hr hxr (by linarith only [hleft, hlog]))
  calc
    A.card ≤ (insert l (insert r (C l ∪ C r))).card := Finset.card_le_card hcover
    _ ≤ ((C l).card + (C r).card) + 2 := by
      have h1 := Finset.card_insert_le l (insert r (C l ∪ C r))
      have h2 := Finset.card_insert_le r (C l ∪ C r)
      have h3 := Finset.card_union_le (C l) (C r)
      omega
    _ ≤ (S.card * (8 * S.card ^ 2) + S.card * (8 * S.card ^ 2)) + 2 := by
      gcongr <;> apply hC <;> assumption
    _ = _ := by ring

end
end Erdos126Aux
