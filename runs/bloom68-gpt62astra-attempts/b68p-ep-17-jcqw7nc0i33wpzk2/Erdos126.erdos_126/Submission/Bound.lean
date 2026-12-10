import Submission.Energy
import Submission.Height
import Submission.Local
import Submission.Weight

/-!
# A polynomial bound for sets with smooth pair sums

The weighted congruence kernels have nonpositive off-diagonal entries when every
reduced sum is supported on the chosen primes. At either of two diameter anchors,
we collect the points whose reduced sum contains a sufficiently deep power of a
particular prime. Each such cluster is small by the energy bound; together these
clusters cover the set.
-/

namespace Erdos126.Smooth

private theorem rsum_pos {x y : ℕ} (hx : 0 < x) : 0 < rsum x y :=
  Nat.add_pos_left (num_pos hx) _

private theorem rsum_le {x y H : ℕ} (h : ht x y ≤ H) : rsum x y ≤ 2 * H := by
  unfold ht at h
  unfold rsum
  omega

private theorem rdiff_le_rsum (x y : ℕ) : rdiff x y ≤ rsum x y := by
  unfold rsum rdiff
  omega

private theorem offdiag_nonpos {x y H : ℕ} {P : Finset ℕ}
    (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y) (h : ht x y ≤ H)
    (hprime : ∀ p ∈ P, p.Prime) (hsupp : (rsum x y).primeFactors ⊆ P) :
    (∑ p ∈ P, (∑ i ∈ Finset.Icc 1 (Nat.log p (2*H)), ker p i x y) * Real.log (p : ℝ)) ≤ 0 := by
  have hs := rsum_le h
  have hd := (rdiff_le_rsum x y).trans hs
  calc
    _ = ∑ p ∈ P, (((rdiff x y).factorization p : ℝ) - ((rsum x y).factorization p : ℝ)) *
          Real.log (p : ℝ) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [sum_ker_eq (hprime p hp) hx hy hne (depth_le (hprime p hp) (rsum_pos hx) hs)
        (depth_le (hprime p hp) (rdiff_pos hx hy hne) hd)]
    _ ≤ 0 := weighted_sub_le (rdiff_pos hx hy hne) (rsum_pos hx) (rdiff_le_rsum x y) hsupp

/-- Points whose reduced sum with `c` is deep at `p`, relative to the diameter. -/
private noncomputable def groupAt (X : Finset ℕ) (H k c p : ℕ) : Finset ℕ := by
  classical
  exact X.filter (fun z => Real.log (H : ℝ) / 4 ≤
    (k : ℝ) * (((((rsum c z).factorization p - eps p) : ℕ) : ℝ) * Real.log (p : ℝ)))

private theorem groupAt_card_le {X P : Finset ℕ} {H c p : ℕ}
    (hpos : ∀ z ∈ X, 0 < z) (hprime : ∀ q ∈ P, q.Prime)
    (hsupp : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → (rsum x y).primeFactors ⊆ P)
    (hH : 2 ≤ H) (hdiam : ∀ x ∈ X, ∀ y ∈ X, ht x y ≤ H)
    (hc : c ∈ X) (hp : p ∈ P) : (groupAt X H P.card c p).card ≤ 8 * P.card ^ 2 := by
  classical
  let B := groupAt X H P.card c p
  change B.card ≤ _
  rcases B.eq_empty_or_nonempty with h | hB
  · simp [h]
  have hsub : B ⊆ X := Finset.filter_subset _ _
  obtain ⟨z, hz, hmin⟩ := B.exists_min_image (fun z => (rsum c z).factorization p) hB
  let j := (rsum c z).factorization p
  have hj : j ≤ Nat.log p (2*H) :=
    depth_le (hprime p hp) (rsum_pos (hpos c hc)) (rsum_le (hdiam c hc z (hsub hz)))
  have hker (i : ℕ) (hi : i ∈ Finset.Icc (eps p + 1) j) (x : ℕ) (hx : x ∈ B)
      (y : ℕ) (hy : y ∈ B) : ker p i x y = 1 := by
    obtain ⟨hi₁, hi₂⟩ := Finset.mem_Icc.mp hi
    have hop (u : ℕ) (hu : u ∈ B) : lab p i u = opp (lab p i c) :=
      lab_opp_of_le (hprime p hp) (hpos c hc) (hpos u (hsub hu)) (by omega)
        (hi₂.trans (hmin u hu))
    have hsame := (hop x hx).trans (hop y hy).symm
    simp [ker, hsame, lab_ne_opp_self (hprime p hp) (hpos y (hsub hy)) (by omega : eps p < i)]
  have hE := cluster_bound (w := fun q => Real.log (q : ℝ)) hB
    (fun q _ => Real.log_natCast_nonneg q) (fun q hq => depth_weight_le (hprime q hq) hH)
    (fun x hx y hy hne => offdiag_nonpos (hpos x (hsub hx)) (hpos y (hsub hy)) hne
      (hdiam x (hsub hx) y (hsub hy)) hprime (hsupp x (hsub hx) y (hsub hy) hne)) hp hj hker
  have hdeep : Real.log (H : ℝ) / 4 ≤ (P.card : ℝ) *
      (((j - eps p : ℕ) : ℝ) * Real.log (p : ℝ)) := (Finset.mem_filter.mp hz).2
  have hD := Real.log_pos (by exact_mod_cast (show 1 < H from hH) : (1 : ℝ) < H)
  have hR : (B.card : ℝ) ≤ 8 * (P.card : ℝ)^2 := by
    apply le_of_mul_le_mul_right (a := Real.log (H : ℝ)) _ hD
    nlinarith only [mul_le_mul_of_nonneg_left hdeep (Nat.cast_nonneg (α := ℝ) B.card),
      mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg (α := ℝ) P.card)]
  exact_mod_cast hR

/-- If all reduced pair sums of distinct members of `X` are supported on `P`,
then two anchors and the `P.card` primes cover `X` by clusters of size at most
`8 * P.card ^ 2`. -/
theorem card_le_cubic {X P : Finset ℕ} (hn : 2 ≤ X.card) (hpos : ∀ z ∈ X, 0 < z)
    (hprime : ∀ p ∈ P, p.Prime)
    (hsupp : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → (rsum x y).primeFactors ⊆ P) :
    X.card ≤ 16 * P.card ^ 3 := by
  classical
  obtain ⟨H, a, b, hH, ha, hb, hdiam, hfar⟩ := height_anchors hpos hn
  let T := ({a,b} : Finset ℕ) ×ˢ P
  let B (t : ℕ × ℕ) := groupAt X H P.card t.1 t.2
  have hsub : X ⊆ T.biUnion B := by
    intro z hz
    have hchoose {c : ℕ} (hc : c ∈ X) (htc : c ∈ ({a,b} : Finset ℕ)) (hne : c ≠ z)
        (hl : Real.log (H : ℝ) / 2 ≤ Real.log (ht c z : ℝ)) : z ∈ T.biUnion B := by
      have ht : 0 < Real.log (H : ℝ) / 4 :=
        div_pos (Real.log_pos (by exact_mod_cast (show 1 < H from hH))) (by norm_num)
      have hlog := log_ht_le (hpos c hc) (hpos z hz)
      obtain ⟨p, hp, hdeep⟩ := deep_prime (rsum_pos (hpos c hc)) (hsupp c hc z hz hne) ht
        (by linarith only [hl,hlog])
      exact Finset.mem_biUnion.mpr ⟨(c,p), Finset.mem_product.mpr ⟨htc, hp⟩,
        Finset.mem_filter.mpr ⟨hz, hdeep⟩⟩
    rcases hfar z hz with ⟨hne,hl⟩ | ⟨hne,hl⟩
    · exact hchoose ha (by simp) hne hl
    · exact hchoose hb (by simp) hne hl
  have hac : ({a,b} : Finset ℕ) ⊆ X := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact ha
    · exact hb
  calc
    X.card ≤ (T.biUnion B).card := Finset.card_le_card hsub
    _ ≤ ∑ t ∈ T, (B t).card := Finset.card_biUnion_le
    _ ≤ ∑ _t ∈ T, 8 * P.card ^ 2 := by
      refine Finset.sum_le_sum fun t ht => ?_
      obtain ⟨hc, hp⟩ := Finset.mem_product.mp ht
      exact groupAt_card_le hpos hprime hsupp hH hdiam (hac hc) hp
    _ = ({a,b} : Finset ℕ).card * P.card * (8 * P.card^2) := by
      simp [T]
    _ ≤ 2 * P.card * (8 * P.card ^ 2) := by gcongr; exact Finset.card_le_two
    _ = _ := by ring

/-- Product of the off-diagonal pair sums (the factors are positive even if `0 ∈ A`). -/
def pairProduct (A : Finset ℕ) : ℕ := ∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)

theorem pairProduct_bound (A : Finset ℕ) (hn : 3 ≤ A.card) :
    A.card ≤ 1 + 16 * (pairProduct A).primeFactors.card ^ 3 := by
  have hne : pairProduct A ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    rintro ⟨x,y⟩ hxy
    have h : x ≠ y := (Finset.mem_offDiag.mp hxy).2.2
    change x + y ≠ 0
    omega
  have hcard : A.card ≤ 1 + (A.erase 0).card := by
    by_cases h : 0 ∈ A
    · have := Finset.card_erase_add_one h
      omega
    · simp [Finset.erase_eq_of_notMem h]
  have hsupp (x : ℕ) (hx : x ∈ A.erase 0) (y : ℕ) (hy : y ∈ A.erase 0) (hxy : x ≠ y) :
      (rsum x y).primeFactors ⊆ (pairProduct A).primeFactors := by
    have hpair : (x, y) ∈ A.offDiag := Finset.mem_offDiag.mpr
      ⟨Finset.mem_of_mem_erase hx, Finset.mem_of_mem_erase hy, hxy⟩
    apply Nat.primeFactors_mono _ hne
    exact (rsum_dvd_add (x := x) (y := y)).trans
      (Finset.dvd_prod_of_mem (fun ⟨a,b⟩ => a+b) hpair)
  have hbound := card_le_cubic (by omega : 2 ≤ (A.erase 0).card)
    (fun z hz => Nat.pos_of_ne_zero (Finset.mem_erase.mp hz).1)
    (fun _ h => Nat.prime_of_mem_primeFactors h) hsupp
  omega

end Erdos126.Smooth
