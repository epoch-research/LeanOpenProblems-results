import Submission.ECluster
import Submission.EClass
import Submission.EPSD
import Submission.EHeight
import Submission.EWitness
import Submission.ELog

/-!
# A polynomial bound for sets with restricted prime support of pairwise sums

Measure the height of a pair by the larger numerator or denominator of its ratio in lowest
terms. This scale-invariant height bounds the size of all reduced sums and differences,
and its logarithm satisfies a triangle inequality. We use it to truncate every local
valuation kernel, uniformly, at a level that does not change its off-diagonal entries.
-/

namespace E126

/-- The loss in deleting the diagonal of the truncated positive-semidefinite kernel at
one prime is at most `H` per point. -/
private theorem energy_floor (B : Finset ℕ) {q : ℕ} {H : ℝ} (hq : q.Prime)
    (hB : ∀ b ∈ B, 0 < b) (hH : 0 ≤ H)
    (hb : ∀ a∈B, ∀ b∈B, a≠b →
        (wp q a b:ℝ) * L q ≤ H ∧ (wm q a b:ℝ) * L q ≤ H) :
    - (B.card:ℝ) * H ≤ ∑ z ∈ B.offDiag, W q z.1 z.2 := by
  have hL : 0 < L q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hm := sum_W_ge B (M := ⌊H / L q⌋₊) hq hB (by
    intro a ha b hb' hab
    obtain ⟨h₁, h₂⟩ := hb a ha b hb' hab
    exact ⟨Nat.le_floor ((le_div_iff₀ hL).2 h₁), Nat.le_floor ((le_div_iff₀ hL).2 h₂)⟩)
  have hle := (le_div_iff₀ hL).1 (Nat.floor_le (div_nonneg hH hL.le))
  calc
    - (B.card:ℝ) * H ≤ - (B.card:ℝ) * ((⌊H / L q⌋₊:ℝ) * L q) := by
      exact mul_le_mul_of_nonpos_left hle (neg_nonpos.mpr (Nat.cast_nonneg _))
    _ = - (B.card:ℝ) * (⌊H / L q⌋₊:ℝ) * L q := (mul_assoc ..).symm
    _ ≤ _ := hm

/-- A single prime cannot account for many high-valuation sums with a fixed endpoint:
all these neighbors are close to one another at that prime. -/
private theorem near_card (A S : Finset ℕ) {D : ℝ} (hD : 0 < D) (c p : ℕ) (hc : c∈A)
    (hp : p∈S) (hS : ∀ q∈S, q.Prime) (hA : ∀ b∈A, 0<b)
    (hSm : ∀ a∈A, ∀ b∈A, a≠b → (plus a b).primeFactors ⊆ S)
    (hcap : ∀ a ∈ A, ∀ b ∈ A, a≠b → Real.log (plus a b:ℝ) ≤ 2*D) :
    (A.filter (fun a => D / (4 * (S.card:ℝ)) ≤
        ((wp p a c:ℝ) - (if p=2 then 1 else 0)) * L p)).card ≤ 1 + 8 * S.card^2 := by
  classical
  let k : ℝ := S.card
  let t := D / (4*k)
  have hk : 0 < k := by dsimp [k]; exact_mod_cast (Finset.card_pos.mpr ⟨p,hp⟩)
  have ht : 0 < t := by dsimp [t]; positivity
  let B := A.filter (fun a => t ≤ ((wp p a c:ℝ) - (if p=2 then 1 else 0))*L p)
  change B.card ≤ 1 + 8 * S.card^2
  have hB : B ⊆ A := Finset.filter_subset _ _
  have hcluster : ((B.card:ℝ)-1)*t ≤ k*(2*D) := by
    apply cluster_card hp ht
    · intro z hz
      obtain ⟨ha,hb,hab⟩ := Finset.mem_offDiag.mp hz
      exact W_ge_of_near (hS p hp) (hA _ (hB ha)) (hA _ (hB hb)) (hA _ hc) hab ht
        (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
    · intro z hz
      obtain ⟨ha,hb,hab⟩ := Finset.mem_offDiag.mp hz
      exact (sum_W_neg A S hSm (hB ha) (hB hb) (hA _ (hB ha)) (hA _ (hB hb)) hab).le
    · intro q hq
      apply energy_floor B (hS q hq) (fun b hb => hA b (hB hb)) (by positivity)
      intro a ha b hb hab
      have ha' := hA _ (hB ha)
      have hb' := hA _ (hB hb)
      have hH := hcap a (hB ha) b (hB hb) hab
      refine ⟨(wp_log_le (hS q hq) ha' hb').trans hH, (wm_log_le (hS q hq) ha' hb' hab).trans ?_⟩
      exact (Real.log_le_log (by exact_mod_cast minus_pos ha' hb' hab)
        (by exact_mod_cast (minus_lt_plus ha' hb').le)).trans hH
    · positivity
  change ((B.card:ℝ)-1)*(D/(4*k)) ≤ k*(2*D) at hcluster
  rw [← mul_div_assoc, div_le_iff₀ (by positivity : (0:ℝ)<4*k)] at hcluster
  have he : ((B.card:ℝ)-1)*D ≤ (8*k^2)*D := by linear_combination hcluster
  have he' := (mul_le_mul_iff_left₀ hD).mp he
  have : (B.card:ℝ) ≤ 1+8*(S.card:ℝ)^2 := by dsimp [k] at he'; linarith
  exact_mod_cast this

/-- `ht(a,a) = 1` for a positive integer. -/
private theorem height_self (a : ℕ) (ha : 0<a) : ht a a = 1 := by
  simp [ht, Nat.div_self ha]

/-- A set of positive integers whose restricted sumset is supported on `S`.
Every point has high height-distance from at least one of a pair of diameter endpoints.
From that endpoint we detect its high height by one of the primes in `S`. -/
private theorem positive_poly (A S : Finset ℕ) (hA : ∀ b∈A, 0<b) (hS : ∀ p∈S, p.Prime)
    (hSm : ∀ a∈A, ∀ b∈A, a≠b → (plus a b).primeFactors ⊆ S) :
    A.card ≤ 289 + 2 * S.card * (1 + 8 * S.card^2) := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hneA
  · simp
  obtain ⟨⟨c,d⟩,hcd,hmax⟩ := Finset.exists_max_image (A ×ˢ A) (fun z => ht z.1 z.2)
    (hneA.product hneA)
  obtain ⟨hc,hd⟩ := Finset.mem_product.mp hcd
  have hmax' (a b : ℕ) (ha : a ∈ A) (hb : b ∈ A) : ht a b ≤ ht c d :=
    hmax (a,b) (Finset.mk_mem_product ha hb)
  by_cases hsmall : ht c d ≤ 16
  · have := card_small_ht A c (hA c hc) hA (fun b hb => (hmax' c b hc hb).trans hsmall)
    omega
  have hbig : 16 < ht c d := lt_of_not_ge hsmall
  have hcdne : c ≠ d := by
    rintro rfl; rw [height_self _ (hA c hc)] at hbig; omega
  have hplus1 : 1 < plus c d := (by omega : 1 < ht c d).trans_le (ht_le_plus (hA c hc) (hA d hd))
  have hneS : S.Nonempty := (Nat.nonempty_primeFactors.mpr hplus1).mono (hSm c hc d hd hcdne)
  let D := Real.log (ht c d:ℝ)
  have hD : 0 < D := Real.log_pos (by exact_mod_cast (by omega : 1 < ht c d))
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlg : 4 * Real.log 2 ≤ D := by
    calc 4 * Real.log 2 = Real.log ((2:ℝ)^4) := by rw [Real.log_pow]; norm_num
         _ ≤ D := Real.log_le_log (by positivity) (by norm_num; exact_mod_cast hbig.le)
  have hcap (a : ℕ) (ha : a∈A) (b : ℕ) (hb : b∈A) (_ : a≠b) : Real.log (plus a b:ℝ) ≤ 2*D := by
    have hm := (plus_le (hA a ha) (hA b hb)).trans (Nat.mul_le_mul_left 2 (hmax' a b ha hb))
    calc Real.log (plus a b:ℝ) ≤ Real.log (2*(ht c d:ℝ)) := Real.log_le_log
            (by exact_mod_cast plus_pos (hA a ha) (hA b hb)) (by exact_mod_cast hm)
         _ = Real.log 2 + D := Real.log_mul (by norm_num) (by exact_mod_cast (ht_pos (hA _ hc) (hA _ hd)).ne')
         _ ≤ 2*D := by linarith
  let cell (y p : ℕ) := A.filter (fun a => D / (4 * (S.card:ℝ)) ≤
    ((wp p a y:ℝ) - (if p=2 then 1 else 0))*L p)
  let near (y : ℕ) := S.biUnion (cell y)
  have bound (y : ℕ) (hy : y∈A) : (near y).card ≤ S.card * (1 + 8 * S.card^2) := by
    calc
      _ ≤ ∑ p∈S, (cell y p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p∈S, (1+8*S.card^2) := Finset.sum_le_sum (fun p hp =>
        near_card A S hD y p hy hp hS hA hSm hcap)
      _ = _ := by simp
  have detects (x y : ℕ) (hx : x∈A) (hy : y∈A) (hfar : D/2 ≤ Real.log (ht x y:ℝ)) :
      x∈near y := by
    have hxy : x≠y := by
      rintro rfl; rw [height_self _ (hA x hx)] at hfar; norm_num at hfar; linarith
    have hwp := sum_wp_log S (hA _ hx) (hA _ hy) (hSm x hx y hy hxy)
    have hle : D/2 ≤ ∑ p∈S, (wp p x y:ℝ)*L p := by
      rw [hwp]; exact hfar.trans (Real.log_le_log (by exact_mod_cast ht_pos (hA x hx) (hA y hy))
        (by exact_mod_cast ht_le_plus (hA x hx) (hA y hy)))
    obtain ⟨p,hp,hxp⟩ := exists_excess hneS hlg hle
    exact Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_filter.mpr ⟨hx,hxp⟩⟩
  have hsub : A ⊆ near c ∪ near d := by
    intro x hx
    have htriangle := ht_tri (hA c hc) (hA x hx) (hA d hd)
    rw [ht_comm c x] at htriangle
    have htriangle' : D ≤ Real.log (ht x c:ℝ) + Real.log (ht x d:ℝ) := by
      rw [← Real.log_mul (by exact_mod_cast (ht_pos (hA x hx) (hA c hc)).ne')
        (by exact_mod_cast (ht_pos (hA x hx) (hA d hd)).ne')]
      exact Real.log_le_log (by exact_mod_cast (ht_pos (hA c hc) (hA d hd))) (by exact_mod_cast htriangle)
    by_cases H : D/2 ≤ Real.log (ht x c:ℝ)
    · exact Finset.mem_union_left _ (detects x c hx hc H)
    · exact Finset.mem_union_right _ (detects x d hx hd (by linarith))
  have hA' := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hc' := bound c hc
  have hd' := bound d hd
  rw [Nat.mul_assoc]
  omega

/-- Uniform polynomial bound, allowing zero in the original set. -/
theorem poly_all (A : Finset ℕ) : A.card ≤ 300 * ((supp A).card+1)^3 := by
  let B := A.erase 0
  have hB : ∀ b∈B, 0<b := fun b hb => Nat.pos_of_ne_zero (Finset.ne_of_mem_erase hb)
  have hb := positive_poly B (supp A) hB (fun _ => supp_prime)
    (fun _ hx _ hy hxy => plus_support (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hy) hxy)
  have ha : A.card ≤ B.card+1 := by
    by_cases h : 0∈A
    · exact (Finset.card_erase_add_one h).symm.le
    · simp [B,Finset.erase_eq_of_notMem h]
  have he : 289 + 2*(supp A).card*(1+8*(supp A).card^2) + 1 ≤ 300*((supp A).card+1)^3 := by
    nlinarith [sq_nonneg ((supp A).card:ℤ)]
  omega

end E126
