import Submission.Interval
import Submission.Defaults
import Submission.PrimeSelect
import Submission.RowMask
import Submission.Repair
import Submission.Heavy
import Submission.Diffuse

/-!
# Combining the masks

An actual progression is represented by a word `w` of digit-residue rows and a
word `q` of squared radii. We first split the light part when it contains half
the progression. Otherwise, provided there is no very long row, blocks in the
remaining good-prime rows provide many occurrences of both colors. Finally the
repair on exact (rather than modular) radii handles the very long rows while
preserving at least one occurrence of each color in all other tests.
-/

namespace E138
open Filter Finset

/-- Candidate tests, retaining those whose image has the required size. -/
private noncomputable def bigTests {I X : Type*} [Fintype I] (s : I → Bool → Finset X)
    (k b : ℕ) : Finset (Finset X) := by
  classical exact (univ.image (fun p : I × Bool => s p.1 p.2)).filter (fun d => k ≤ b*d.card)

private theorem mem_bigTests {I X : Type*} [Fintype I] (s : I → Bool → Finset X)
    (k b : ℕ) (d : Finset X) : d ∈ bigTests s k b ↔ (∃ i j, s i j = d) ∧ k ≤ b*d.card := by
  classical
  simp [bigTests, Prod.exists]

private theorem card_bigTests {I X : Type*} [Fintype I] (s : I → Bool → Finset X)
    (k b : ℕ) : (bigTests s k b).card ≤ 2 * Fintype.card I := by
  classical
  exact ((card_filter_le ..).trans (card_image_le)).trans_eq
    (by simp [Nat.mul_comm] : (univ : Finset (I × Bool)).card = _)

/-- The universal finite splitting lemma. -/
theorem abstract_splitter : AbstractSplitter := by
  classical
  intro A
  obtain ⟨m, hm, hmask⟩ := eventually_exists_rowMask.{0,0} A
  have hm' : 1 ≤ 1024*m := by omega
  filter_upwards [eventually_ge_atTop (64 : ℕ), eventually_exists_defaults.{0}, hmask,
    eventually_exists_repair.{0} A (1024*m) hm'] with n hn hdefault hmask_n hrepair
  intro Z I _ _ _ R W w q H hW hR hI hZ hdata
  let k := n^20
  let L := n^6
  let T := n^12
  let E := 2^(4*n^5)
  have hL : 2 ≤ L := (by omega : 2 ≤ n).trans (Nat.le_self_pow (by decide : 6 ≠ 0) n)
  have hLT : L ≤ T := Nat.pow_le_pow_right (by omega : 1 ≤ n) (by decide : 6 ≤ 12)
  obtain ⟨c, hc⟩ := hdefault Z W hW
  obtain ⟨ell, hell, hprime⟩ := exists_prime_select_of_ge hn W hW hR
  have hbad (i : I) := hprime (w i) (hdata i).1 (H i) (mem_Icc.mpr ⟨(hdata i).2.1, (hdata i).2.2.1⟩)
  let lights (i : I) (j : Bool) := lightKeys L E ell c (w i) (q i) (H i) j
  let D := bigTests lights k 256
  have hmod (z : Z) : (modLib E (ell z) L).card ≤ 2 ^ (20*n^5) := calc
    _ ≤ (ell z)^3 := modLib_card_le ..
    _ ≤ (2^(4*n^5))^3 := Nat.pow_le_pow_left (hell z).2.2 3
    _ = 2^(4*n^5*3) := (pow_mul ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨g,hpoly,hkeeps⟩ := hmask_n Z (Fin (E+1)) (fun z => modLib E (ell z) L)
    hmod (fun _ _ hs => modLib_lengths hs) D ((card_bigTests ..).trans hI) (by
      intro d hd
      obtain ⟨⟨i,j,rfl⟩, hlen⟩ := (mem_bigTests lights k 256 d).mp hd
      exact ⟨hlen, lightKeys_card_le ..⟩)
  let old : Z × Fin (R+1) → Bool := pre E ell c g
  -- Every test without a very long row is now robust.
  have robust (i : I) (hshort : ∀ z, freq (w i) z < T) (j : Bool) :
      k ≤ 512*m*ct (fun t => old (fullKey (w i) (q i) t) = j) := by
    by_cases hlight : k ≤ 2*ct (fun t => freq (w i) (w i t) < L)
    · have hsize : k ≤ 256*(lights i j).card := le_mul_lightKeys_card
        (hdata i).2.2.2 hell hLT (hc _ (hdata i).1 hlight j) (hbad i)
      have hd := (mem_bigTests lights k 256 _).mpr ⟨⟨i,j,rfl⟩,hsize⟩
      have hcount := pre_count_of_lightKeys hsize (hkeeps _ hd)
      exact hcount.trans (Nat.mul_le_mul_right _ (by omega : 512 ≤ 512*m))
    · apply heavy_xor_count (w i) (q i) ell c g (by omega : 0 < L) (by omega) hshort
          (lt_of_not_ge hlight) (hbad i) _ j
      intro z hz hnot j0 hj bit
      apply hpoly z _ _ bit
      exact blockKeys_mem_modLib (hdata i).2.2.2 z hj hL (hell z).1 (hell z).2.1 (hell z).2.2 hnot
  let olds (i : I) (j : Bool) := oldKeys (w i) (q i) old j
  let D' := bigTests olds k (1024*m)
  -- Change colors sparsely on exact keys. All length-T exact quadratics are split.
  obtain ⟨col, hsame, hlong⟩ := hrepair (Z × Fin (R+1)) old D' (longLib Z R T)
    ((card_bigTests ..).trans hI) (fun d hd => ((mem_bigTests olds k (1024*m) d).mp hd).2)
    ((longLib_card_le ..).trans hZ) (fun s hs => (longLib_lengths hs).1)
  refine ⟨col, fun i j => ?_⟩
  by_cases hshort : ∀ z, freq (w i) z < T
  · have hsize := le_mul_oldKeys_card (hdata i).2.2.2 (hdata i).2.1 (robust i hshort j)
    have hd := (mem_bigTests olds k (1024*m) _).mpr ⟨⟨i,j,rfl⟩,hsize⟩
    obtain ⟨x,hx,hs⟩ := hsame _ hd
    obtain ⟨t, ht, rfl⟩ := mem_oldKeys.mp hx
    exact ⟨t, hs.trans ht⟩
  · push Not at hshort
    obtain ⟨z,hz⟩ := hshort
    have hh := longKeys_mem_longLib (hdata i).2.2.2 z hz (hL.trans hLT)
      (hdata i).2.1 (hdata i).2.2.1
    obtain ⟨x,hx,hc'⟩ := hlong _ hh j
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    let u' : Fin (freq (w i) z) := ⟨(u : ℕ), u.isLt.trans_le hz⟩
    refine ⟨idx (w i) z u', ?_⟩
    simpa only [fullKey, idx_mem] using hc'

end E138
