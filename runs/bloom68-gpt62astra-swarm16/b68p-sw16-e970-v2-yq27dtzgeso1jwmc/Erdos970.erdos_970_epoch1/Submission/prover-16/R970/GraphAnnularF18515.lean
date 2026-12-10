import Submission.R970.GraphAnnularRow15
import Submission.R970.AnnularCaps10

/-! # Concrete large-graph branch of f185

The only band analysis here is *imported*: `Annulus.eventually_brackets`
(f375) for the f185 core and annular marks. We feed those very f299 brackets
to `eventually_few_of_brackets`. `annular_prime_mean` has no Euler, polynomial,
physical domination, SW, or per-prime discrepancy premise.
-/
noncomputable section
namespace Erdos970.GraphAnnular
open Finset Filter GraphSlope GraphPoly
open scoped GraphSlope

abbrev annularCount (Q : ℝ) (a b : ℤ) (r : Labels) : ℕ → ℕ :=
  markCount (lengthQ Q) (Annulus.inner Q) (Annulus.marks Q) a b r

/-- A single absolute level exponent and positive payoff. The threshold in
`R` is uniform even in `Q` subject only to `(log R)^2 ≤ ⌊Q⌋₊-2`. The set `Ps`
can be the entire `[1.1R,1.8R]` prime population. The `c` assumption is on
its ordinary cardinality, *not* on primes in any progression. -/
theorem annular_prime_mean : ∃ J : ℕ, ∃ g > (0:ℝ), ∀ η c : ℝ, 0 < η → 0 < c →
    ∀ᶠ R : ℝ in atTop, ∀ Q : ℝ, (Real.log R)^2 ≤ (lengthQ Q : ℝ) →
    ∀ a b : ℤ, 0 < b → IsCoprime a b → (lengthQ Q : ℝ)^(2*J+2) ≤ height R a b →
    (height R a b)^2 ≤ R → ∀ (r : Labels) (Ps : Finset ℕ),
    PrimeBand R (Annulus.inner Q ∪ Annulus.marks Q) Ps →
    let n := annularCount Q a b r
    ((below Ps n ((2*g)*(Q/Real.log Q))).card : ℝ) ≤ η*R/Real.log R ∧
    (c*R/Real.log R ≤ (Ps.card:ℝ) →
      g*(Q/Real.log Q)*Ps.card ≤ ((∑ P ∈ Ps, n P : ℕ) : ℝ) ∧ 0 < ∑ P ∈ Ps, n P) := by
  obtain ⟨κ,hκ,L,br⟩ := Annulus.eventually_brackets
  obtain ⟨Q₀,hQ₀⟩ := eventually_atTop.mp br
  let J := 2*L
  let g := κ/16
  refine ⟨J,g,by dsimp [g]; positivity,?_⟩
  intro η c hη hc
  let e := min η (c/2)
  filter_upwards [eventually_few_of_brackets J κ e hκ (lt_min hη (by positivity)),
    Real.tendsto_log_atTop.eventually_ge_atTop (max 6 Q₀),eventually_gt_atTop (1:ℝ)] with R rare hr hR
  intro Q hN a b hb hab hmin hmax r Ps band
  let N := lengthQ Q
  have hl : 6 ≤ Real.log R := (le_max_left ..).trans hr
  have hlN : Real.log R ≤ (N : ℝ) := by
    change _ ≤ (N : ℝ) at hN; nlinarith only [hl,hN,sq_nonneg (Real.log R - 1)]
  have hnf : N ≤ ⌊Q⌋₊ := Nat.sub_le ..
  have hn : 0 < N := Nat.cast_pos.mp (lt_of_lt_of_le (by linarith only [hl]) hlN)
  have hQpos := Nat.floor_pos.mp (hn.trans_le hnf)
  have hNQ : (N : ℝ) ≤ Q := (Nat.cast_le.mpr hnf).trans (Nat.floor_le (by linarith))
  have hQ := hl.trans (hlN.trans hNQ)
  obtain ⟨B,U,hgap⟩ := hQ₀ Q ((le_max_right ..).trans (hr.trans (hlN.trans hNQ)))
  obtain ⟨h2,hlog,hscale⟩ := lengthQ_scales hQ
  have fl : ⌊Q⌋₊ = N+2 := (Nat.sub_add_cancel (Nat.le_floor (by linarith : (2:ℝ) ≤ Q))).symm
  have hD : ⌊Q⌋₊^L ≤ N^J := by
    dsimp only [J]; rw [pow_mul]; apply Nat.pow_le_pow_left
    rw [fl, pow_two]; change 2 ≤ N at h2
    have := Nat.mul_le_mul_right N h2
    omega
  have hg := (div_le_div_of_nonneg_left hκ.le (Real.log_pos (by linarith only [hQ])) hlog).trans
    (hgap.trans (gap_le_delta B U))
  let n := annularCount Q a b r
  have hbad := rare N _ hN hD _ _ B U hg a b hb hab hmin hmax r Ps band
  have ht : (2*g)*(Q/Real.log Q) ≤ (κ/2)*rowScale N := by
    dsimp only [g,N]; linarith only [mul_le_mul_of_nonneg_left hscale hκ.le]
  have sub : below Ps n ((2*g)*(Q/Real.log Q)) ⊆ below Ps n ((κ/2)*rowScale N) :=
    fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,((mem_filter.mp h).2).trans_le ht⟩
  have h := (Nat.cast_le.mpr (card_le_card sub) : (_:ℝ) ≤ _).trans hbad
  have hlpos := Real.log_pos hR
  have hrpos := zero_lt_one.trans hR
  have weaken (v : ℝ) (hv : e ≤ v) : e*R/Real.log R ≤ v*R/Real.log R := by gcongr
  refine ⟨h.trans (weaken _ (min_le_left ..)),?_⟩
  intro hdense
  have hgpos : 0 < g := by dsimp [g]; positivity
  have hlogQ := Real.log_pos (by linarith only [hQ] : 1 < Q)
  obtain ⟨hs,hp⟩ := sum_of_dense_band Ps n hR hc
    (show 0 < (2*g)*(Q/Real.log Q) by positivity) (h.trans (weaken _ (min_le_right ..))) hdense
  exact ⟨by linarith only [hs],hp⟩

/-- Natural local bin for each slope, to use the checked f375 pointwise cap. -/
def indexLabel (T : Finset ℕ) (a b : ℤ) (P : ℕ) (r : Labels) (p : ℕ) : ℕ :=
  if h : p.Prime ∧ p ∈ T then
    (primeWord (coords T) a b P r ⟨⟨p,h.1⟩,mem_coords.mpr h.2⟩).val else 0

theorem hits_iff_indexModEq {T : Finset ℕ} {p P : ℕ} (a b : ℤ) (r : Labels) (j : ℕ)
    (hp : p.Prime) (hm : p ∈ T) (hP : P.Prime) (hlt : p < P) :
    Hits r (site a b P j) p ↔ j ≡ indexLabel T a b P r p [MOD p] := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  rw [indexLabel, dif_pos ⟨hp,hm⟩, ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
  exact (primeWord_hit_iff a b P j r ⟨⟨p,hp⟩,mem_coords.mpr hm⟩ hP hlt).symm

/-- Equality of *index sets*, in the natural-congruence API of f375. -/
theorem markedIndices_eq_markedSites (N : ℕ) (F E : Finset ℕ) (a b : ℤ) (P : ℕ) (r : Labels)
    (hP : P.Prime) (hs : ∀ p ∈ F ∪ E, p.Prime ∧ p < P) :
    markedIndices N F E a b P r = Annulus.markedSites 1 N 1 0 (indexLabel (F∪E) a b P r) F E := by
  classical
  ext j
  rw [mem_markedIndices]
  simp only [Annulus.markedSites, Annulus.lane, mem_filter, Nat.add_comm 1 N,
    Ico_add_one_right_eq_Icc, mem_Icc, Nat.modEq_one, and_true]
  apply and_congr_right; intro _
  have hh {p} (h : p ∈ F ∪ E) := hits_iff_indexModEq a b r j (hs p h).1 h hP (hs p h).2
  constructor
  · rintro ⟨m,p,hp,h⟩; exact ⟨fun q hq h' => m q hq ((hh (mem_union_left E hq)).mpr h'),
      p,hp,(hh (mem_union_right F hp)).mp h⟩
  · rintro ⟨m,p,hp,h⟩; exact ⟨fun q hq h' => m q hq ((hh (mem_union_left E hq)).mp h'),
      p,hp,(hh (mem_union_right F hp)).mpr h⟩

/-- Optional `cap` for the artificial counts. This just applies the existing
f375 upper sieve on the index interval, with `d=1`, not a new sieve estimate. -/
theorem annular_count_cap : ∃ C > (0:ℝ), ∀ᶠ Q : ℝ in atTop, ∀ (a b : ℤ) (P : ℕ) (r : Labels),
    P.Prime → (∀ p ∈ Annulus.inner Q ∪ Annulus.marks Q, p < P) →
      (annularCount Q a b r P : ℝ) ≤ C*(Q/Real.log Q) := by
  obtain ⟨C,hC,cap⟩ := Annulus.uniform_cap
  refine ⟨C,hC,?_⟩
  filter_upwards [cap,Annulus.eventually_inner_sub,eventually_ge_atTop (1:ℝ)] with Q hcap hsub hQ
  intro a b P r hP hs
  let N := lengthQ Q
  let z := indexLabel (Annulus.inner Q ∪ Annulus.marks Q) a b P r
  have hNQ : (N : ℝ) ≤ Q := (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le (by linarith))
  have h := hcap 1 N 1 0 z (by decide) (by push_cast; linarith) (by simp)
  change ((markedIndices ..).card : ℝ) ≤ _
  rw [markedIndices_eq_markedSites _ _ _ _ _ _ _ hP (fun p hp => ⟨Nat.prime_of_mem_primesLE (hsub hp),hs _ hp⟩)]
  exact (Nat.cast_le.mpr (card_le_card (Annulus.markedSites_sub_sifted ..))).trans h

/-- Natural representatives for the global labels are accepted without any range condition. -/
def natLabels (res : ℕ → ℕ) : Labels := fun p => res p

theorem hits_natLabels {p : ℕ} (hp : p.Prime) (res : ℕ → ℕ) (n : ℕ) :
    Hits (natLabels res) n p ↔ n ≡ res p [MOD p] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  exact ⟨fun ⟨_,h⟩ => by simpa only [Int.cast_natCast, natLabels] using h,
    fun h => ⟨hp,by simpa only [Int.cast_natCast, natLabels] using h⟩⟩

/-- Same count on the integer lane and the f375 natural lane, including both endpoints. -/
theorem markedLane_card_eq (H base d : ℕ) (F E : Finset ℕ) (res : ℕ → ℕ)
    (hp : ∀ p ∈ F ∪ E, p.Prime) :
    (markedLane H base d F E (natLabels res)).card = (Annulus.markedSites 1 H d base res F E).card := by
  classical
  have hm (n : ℕ) : MarkedAt F E (natLabels res) n ↔
      (∀ p ∈ F, ¬ n ≡ res p [MOD p]) ∧ ∃ p ∈ E, n ≡ res p [MOD p] := by
    have hh {p} (h : p ∈ F ∪ E) := hits_natLabels (hp p h) res n
    constructor
    · rintro ⟨m,p,h,h'⟩; exact ⟨fun q hq hv => m q hq ((hh (mem_union_left E hq)).mpr hv),
        p,h,(hh (mem_union_right F h)).mp h'⟩
    · rintro ⟨m,p,h,h'⟩; exact ⟨fun q hq hv => m q hq ((hh (mem_union_left E hq)).mp hv),
        p,h,(hh (mem_union_right F h)).mpr h'⟩
  have he (n : ℕ) : (n:ℤ) ∈ markedLane H base d F E (natLabels res) ↔ n ∈ Annulus.markedSites 1 H d base res F E := by
    unfold markedLane Annulus.markedSites Annulus.lane
    rw [Nat.add_comm 1 H, Ico_add_one_right_eq_Icc, mem_filter, mem_filter, mem_filter, mem_Icc, mem_Icc,
      hm, Int.natCast_modEq_iff]
    norm_cast
    tauto
  have hz {z : ℤ} (h : z ∈ markedLane H base d F E (natLabels res)) : 0 ≤ z :=
    le_trans zero_le_one (mem_Icc.mp (mem_filter.mp h).1).1
  apply card_bij' (α:=ℤ) (β:=ℕ) (fun z _ => z.toNat) (fun n _ => (n:ℤ))
  · intro z h; apply (he _).mp; rwa [Int.toNat_of_nonneg (hz h)]
  · exact fun n => (he n).mpr
  · exact fun z h => Int.toNat_of_nonneg (hz h)
  · exact fun n _ => Int.toNat_natCast n

/-- `fit` with the **exact natural counts** used on the off-column branch (f375/f293). -/
theorem markCount_le_fitted_markedSites (N H u t P base : ℕ) (F E : Finset ℕ) (a b : ℤ)
    (res : ℕ → ℕ) (hP : P.Prime) (hbP : IsCoprime b (P : ℤ)) (hut : u < t)
    (hp : ∀ p ∈ F ∪ E, p.Prime) (hunit : ∀ p ∈ F ∪ E, ¬ p ∣ t)
    (hfit : (u:ℤ) + t*graphX a b P ≡ base [ZMOD (t:ℤ)*P]) (hH : t*P*(N+2) ≤ H) :
    markCount N F E a b (localLabels u t (natLabels res)) P ≤
      (Annulus.markedSites 1 H (t*P) base res F E).card := by
  rw [← markedLane_card_eq _ _ _ _ _ _ hp, Nat.cast_mul]
  exact markCount_le_fitted_lane N F E a b u t base H P (natLabels res) hP hbP (by positivity)
    (by exact_mod_cast hut) (fun p h hd => hunit p h (Int.natCast_dvd_natCast.mp hd)) hfit (by exact_mod_cast hH)

end Erdos970.GraphAnnular
