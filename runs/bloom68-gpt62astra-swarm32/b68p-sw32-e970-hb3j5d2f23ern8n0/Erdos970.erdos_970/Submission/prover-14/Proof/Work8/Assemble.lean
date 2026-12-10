import Submission.Proof.Work8.Secant
import Submission.Proof.Work8.Catalog
import Submission.Proof.Work8.MacroColor
import Submission.Proof.Work8.Room

/-! # From sparse quotient profiles to one nearly monochromatic macro band

This is the end-to-end finite secant interface. The real parameters in `Room.Bounds`
can be discharged for sufficiently large `X` with `Room.eventually_bounds`. The inputs
from the sieve are: a word certificate for fitted nodes, the small total weight of
unfitted nodes, and a lower weight **for each** ordered pair of macro prefixes.
-/

namespace Sec8

/-- Actual local row labels are `-⌊A/d⌋`. Testing an integer lift of a symbol modulo
`p` gives a modular line of intercept `A` through the point `(d,A mod d)`. -/
theorem modFit_of_quotient {A : ℤ} {v : ℕ → ℤ} {d p : ℕ}
    (h : v p ≡ -(A / (d : ℤ)) [ZMOD (p : ℤ)]) :
    ModFit A (fun e : ℕ => A % (e : ℤ)) v d p := by
  have he := Int.emod_add_ediv_mul A (d : ℤ)
  calc
    (p : ℤ) ∣ (-(A / (d : ℤ)) - v p) * d := dvd_mul_of_dvd_left h.dvd _
    _ = A % (d : ℤ) - A - v p * d := by linarith only [he]

/-- Fit to a catalog word in the coordinates actually seen by the inner sieve. -/
def QuotFit (A : ℤ) (v : ℕ → ℤ) (d p : ℕ) : Prop := v p ≡ -(A / (d : ℤ)) [ZMOD (p : ℤ)]

/-- **Secant extraction for an entire catalog.** The upper bound on `S`-divisor
mass is the only arithmetical assumption here. In particular no independence, large
cardinality, or pairwise-disjoint hypothesis on the fitted cells is needed. -/
theorem quotient_centers {ι : Type*} (J : Finset ι) (v : ι → ℕ → ℤ) (S D : Finset ℕ)
    (w : ℕ → ℝ) (A : ℤ) {X M : ℕ} {δ : ℝ} (hd : 0 < δ) (hM : 2 ≤ M)
    (hw : ∀ p ∈ S, 0 ≤ w p) (hprob : ∑ p ∈ S, w p ≤ 1)
    (hdiv : ∀ z : ℤ, z ≠ 0 → z.natAbs ≤ 2 * X ^ 2 →
      mass S w (fun p => (p : ℤ) ∣ z) ≤ (δ ^ 2 / 2) ^ 2 / 2)
    (hx : ∀ d ∈ D, 0 < d ∧ d ≤ X)
    (hfit : ∀ d ∈ D, ∃ j ∈ J, δ ≤ mass S w (QuotFit A (v j) d)) :
    ∃ (C : Finset ℚ) (G : Finset ℕ), G ⊆ D ∧ C.card ≤ J.card * Room.lineCap δ ∧
      (D \ G).card ≤ J.card * (Room.pointCap δ + Room.lineCap δ * M) ∧
      (∀ c ∈ C, Catalog.Height X M c) ∧
      ∀ d ∈ G, ∃ c ∈ C, ∀ p : ℕ, p.Prime → X / (M - 1) < p → p ∣ d → Catalog.Matches A c p := by
  classical
  let T (j : ι) := D.filter fun d => δ ≤ mass S w (QuotFit A (v j) d)
  let y (d : ℕ) := A % (d : ℤ)
  have hy (d : ℕ) (h : d ∈ D) : 0 ≤ y d ∧ y d ≤ (X : ℤ) := by
    have hd₀ : 0 < (d : ℤ) := by exact_mod_cast (hx d h).1
    exact ⟨Int.emod_nonneg _ hd₀.ne', (Int.emod_lt_of_pos _ hd₀).le.trans
      (by exact_mod_cast (hx d h).2)⟩
  have cols (j : ι) := secant_lists S (T j) w y (v j) A hw hprob hd hdiv
    (fun d hdT => (hx d (Finset.mem_filter.mp hdT).1).2)
    (fun d hdT => hy d (Finset.mem_filter.mp hdT).1) (fun d hdT =>
      (Finset.mem_filter.mp hdT).2.trans <| mass_mono S w hw fun _ _ hk => modFit_of_quotient hk)
  choose U E hU hE hsub hcover using cols
  exact catalog_centers J U E D (fun d hdD => by
    obtain ⟨j,hj,hf⟩ := hfit d hdD
    exact ⟨j,hj,hcover j d (Finset.mem_filter.mpr ⟨hdD,hf⟩)⟩)
    (fun j _ => Nat.le_floor (hU j)) (fun j _ => Nat.le_floor (hE j)) hM
    (fun d h => (hx d h).2) hy (fun d _ => (Int.mod_modEq A (d : ℤ)).dvd)

/-- Positive harmonic weight, unnormalized. -/
noncomputable abbrev pw (p : ℕ) : ℝ := 1 / (p : ℝ)

/-- A modular degree of freedom in the choice of CRT origin is irrelevant. Converting
from `p ∣ A+n` to the original forbidden residue `R` changes the center's sign. -/
theorem matches_neg_iff {A R : ℤ} {c : ℚ} {p : ℕ} (h : (p : ℤ) ∣ A + R) :
    Catalog.Matches R (-c) p ↔ Catalog.Matches A c p := by
  have htot : (p : ℤ) ∣ (c.den : ℤ) * (A + R) := dvd_mul_of_dvd_right h _
  simp only [Catalog.Matches, Rat.neg_den, Rat.neg_num, sub_neg_eq_add]
  constructor
  · intro h'
    calc (p : ℤ) ∣ (c.den : ℤ) * (A + R) - ((c.den : ℤ) * R + c.num) := dvd_sub htot h'
         _ = (c.den : ℤ) * A - c.num := by ring
  · intro h'
    calc (p : ℤ) ∣ (c.den : ℤ) * (A + R) - ((c.den : ℤ) * A - c.num) := dvd_sub htot h'
         _ = (c.den : ℤ) * R + c.num := by ring

theorem mass_unaligned_neg {A : ℤ} {r : ℕ → ℤ} (c : ℚ) (P : Finset ℕ) (w : ℕ → ℝ)
    (hctr : ∀ p ∈ P, (p : ℤ) ∣ A + r p) :
    mass P w (fun p => ¬ Catalog.Matches (r p) (-c) p) = mass P w (fun p => ¬ Catalog.Matches A c p) := by
  classical
  apply Finset.sum_congr rfl
  intro p hp
  by_cases h : Catalog.Matches A c p <;> simp [matches_neg_iff (hctr p hp), h]

private theorem rejected_weight {D G T : Finset ℕ} (ht : T ⊆ D) (hg : G ⊆ T) (W : ℕ → ℝ) :
    (∑ d ∈ D \ G, W d) = (∑ d ∈ D \ T, W d) + (∑ d ∈ T \ G, W d) := by
  simp only [Finset.sum_sdiff_eq_sub ht, Finset.sum_sdiff_eq_sub hg, Finset.sum_sdiff_eq_sub (hg.trans ht)]
  ring

/-- **The alignment endpoint.** `D` is a finite set of distinct global endpoint products,
`T` the subset with good local counts admitting the decoder. `P,Q` are the two macro
prime bands. Their minimal prime can be `X^a` for *any* fixed positive `a`; the output
applies as stated even for stretched-exponential denominator/numerator cutoffs.

Inputs to discharge outside the secant step: (1) scalar `Room.Bounds`, (2) local fit
certificates and their word-count bound, (3) rejection and per-pair lower count with
common normalization `X / (log X)^2`. There is no sieve assumption on a nonpositive
weight and no need for a classification of rows outside the tested prefix rectangle. -/
theorem dominant_center {ι : Type*} (J : Finset ι) (v : ι → ℕ → ℤ) (S T D P Q : Finset ℕ)
    (w W : ℕ → ℝ) (preP preQ : ℕ → ℕ) (A : ℤ) {X M : ℕ} {b u a q₀ c₀ z ε s t r main : ℝ}
    (hr : Room.Bounds b u a q₀ c₀ z ε s t r X M) (hX : 0 < X) (hq₀ : 0 < q₀)
    (hc₀ : 0 ≤ c₀) (hmain : 0 < main) (hJ : (J.card : ℝ) ≤ Room.scale s X)
    (hs : ∀ p ∈ S, p.Prime ∧ Room.microMin u X ≤ (p : ℝ) ∧ 0 ≤ w p ∧ w p ≤ c₀ / (p : ℝ))
    (hprob : ∑ p ∈ S, w p ≤ 1) (hT : T ⊆ D) (hx : ∀ d ∈ T, 0 < d ∧ d ≤ X)
    (hfit : ∀ d ∈ T, ∃ j ∈ J, Room.delta b X ≤ mass S w (QuotFit A (v j) d))
    (hW₀ : ∀ d ∈ D, 0 ≤ W d) (hW : ∀ d ∈ T, W d ≤ Room.L X ^ z)
    (hbad : (∑ d ∈ D \ T, W d) ≤ ε * (X : ℝ) / Room.L X ^ 2)
    (hP : ∀ p ∈ P, p.Prime ∧ Room.macroMin a X ≤ (p : ℝ))
    (hQ : ∀ p ∈ Q, p.Prime ∧ Room.macroMin a X ≤ (p : ℝ))
    (hQmass : q₀ ≤ ∑ q ∈ Q, pw q)
    (hpair : ∀ p ∈ P, ∀ q ∈ Q,
      main * ((X : ℝ) / Room.L X ^ 2) * pw p * pw q ≤ mass D W (fun d => preP d = p ∧ preQ d = q))
    (hfactor : ∀ d ∈ T, preP d ∈ P → preQ d ∈ Q → preP d ∣ d ∧ preQ d ∣ d)
    (hsmall : 4 * ε < (∑ p ∈ P, pw p) * (main * q₀)) :
    ∃ c : ℚ, (c.den : ℝ) ≤ Room.scale r X ∧
      (c.num.natAbs : ℝ) ≤ X * Room.scale r X ∧
      mass P pw (fun p => ¬ Catalog.Matches A c p) ≤ 4 * ε / (main * q₀) := by
  classical
  let θ := (X : ℝ) / Room.L X ^ 2
  have hθ : 0 < θ := div_pos (Nat.cast_pos.mpr hX) (sq_pos_of_pos (zero_lt_one.trans hr.log_one_lt))
  have hdiv (z : ℤ) (hn : z ≠ 0) (hA : z.natAbs ≤ 2 * X ^ 2) :
      mass S w (fun p => (p : ℤ) ∣ z) ≤ (Room.delta b X ^ 2 / 2) ^ 2 / 2 := by
    exact (divisor_mass_le S w hr.microMin_gt_one hc₀ hn (H := 2*(X:ℝ)^2) (by
      rw [← Int.cast_abs, ← Nat.cast_natAbs]
      exact_mod_cast hA) (fun p h => (hs p h).1) (fun p h => (hs p h).2.1)
        (fun p h => (hs p h).2.2.2)).trans hr.micro
  obtain ⟨C, G, hGT, hC, hdrop, hHt, hfactors⟩ := quotient_centers J v S T w A hr.delta_pos
    hr.threshold_ge_two (fun p h => (hs p h).2.2.1) hprob hdiv hx hfit
  have hcard : ((T \ G).card : ℝ) ≤ (J.card * (Room.pointCap (Room.delta b X) +
      Room.lineCap (Room.delta b X) * M) : ℕ) := by exact_mod_cast hdrop
  have hdropW : ∑ d ∈ T \ G, W d ≤ ε * θ := calc
    _ ≤ ∑ _d ∈ T \ G, Room.L X ^ z := Finset.sum_le_sum fun d h => hW d (Finset.mem_sdiff.mp h).1
    _ = ((T \ G).card : ℝ) * Room.L X ^ z := by simp
    _ ≤ _ := ((mul_le_mul_of_nonneg_right hcard (zero_le_one.trans hr.nodeMax_one_le)).trans
      (hr.discard J.card hJ)).trans_eq (mul_div_assoc ..)
  have hbad' : (∑ d ∈ D \ G, W d) ≤ 2 * ε * θ := by
    rw [rejected_weight hT hGT]
    have hh := hbad.trans_eq (mul_div_assoc ..)
    linarith only [hh, hdropW]
  let δQ := (1 / Room.macroMin a X) *
    (Real.log (2 * (X : ℝ) ^ 3) / Real.log (Room.macroMin a X))
  have hδQ : 0 ≤ δQ := by
    have h1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
    exact mul_nonneg (by positivity) (div_nonneg (Real.log_nonneg (by nlinarith [(one_le_pow₀ h1 : (1:ℝ) ≤ (X:ℝ)^3)]))
      (Real.log_nonneg hr.macroMin_gt_one.le))
  have hcov : (C.card : ℝ) ^ 2 * δQ ≤ (∑ q ∈ Q, pw q) / 2 := by
    apply le_trans _ (div_le_div_of_nonneg_right hQmass (by norm_num : (0:ℝ)≤2))
    exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hC) 2) hδQ).trans (hr.macro J.card hJ)
  have hQpos := hq₀.trans_le hQmass
  have hsum : 0 ≤ ∑ p ∈ P, pw p := Finset.sum_nonneg fun _ _ => by positivity
  have hroom : 2 * ε * θ < (∑ p ∈ P, pw p) * ((main * θ) * ((∑ q ∈ Q, pw q) / 2)) := by
    have hbig := hsmall.trans_le (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hQmass hmain.le) hsum)
    linarith only [mul_lt_mul_of_pos_right hbig hθ]
  have hreturn (d : ℕ) (_ : d ∈ D) (hg : d ∈ G) (hp : preP d ∈ P) (hq : preQ d ∈ Q) :
      ∃ c ∈ C, Catalog.Matches A c (preP d) ∧ Catalog.Matches A c (preQ d) := by
    obtain ⟨c,hc,hf⟩ := hfactors d hg
    obtain ⟨hp',hq'⟩ := hfactor d (hGT hg) hp hq
    exact ⟨c,hc,hf _ (hP _ hp).1 (hr.macro_pass (hP _ hp).2) hp',
      hf _ (hQ _ hq).1 (hr.macro_pass (hQ _ hq).2) hq'⟩
  obtain ⟨c,hc,hoff⟩ := macro_dominant_of_pairwise
    (P := P) (wP := pw) (fun _ _ => by positivity) (Q := Q) (wQ := pw) (fun _ _ => by positivity)
    hW₀ (mul_pos hmain hθ) hpair hreturn hbad' hδQ
    (fun c hc e he hne => Catalog.overlap_mass_le Q pw hne hr.threshold_ge_two
      (hHt c hc) (hHt e he) hr.macroMin_gt_one zero_le_one (fun q h => (hQ q h).1)
      (fun q h => (hQ q h).2) (fun _ _ => le_refl _)) hQpos hcov hroom
  obtain ⟨hden,hnum⟩ := hr.center_height (hHt c hc)
  refine ⟨c,hden,hnum,hoff.trans ?_⟩
  have hε : 0 ≤ 4 * ε := by
    have hzero : 0 ≤ ∑ d ∈ D \ T, W d := Finset.sum_nonneg fun d h => hW₀ d (Finset.mem_sdiff.mp h).1
    have hpos : 0 ≤ ε * θ := hzero.trans (hbad.trans_eq (mul_div_assoc ..))
    exact mul_nonneg (by norm_num) (nonneg_of_mul_nonneg_left hpos hθ)
  rw [show 2 * (2 * ε * θ) / (main * θ * ∑ q ∈ Q, pw q) = (4*ε)/(main * ∑ q ∈ Q, pw q) by
    field_simp; ring]
  exact div_le_div_of_nonneg_left hε (mul_pos hmain hq₀) (mul_le_mul_of_nonneg_left hQmass hmain.le)

/-- Reading a residue-valued decoder output through its canonical integer lift. -/
theorem quotFit_val_iff {A : ℤ} (v : ∀ p, ZMod p) {p d : ℕ} (hp : p.Prime) :
    QuotFit A (fun q => ((v q).val : ℤ)) d p ↔ v p = ((-(A / (d : ℤ)) : ℤ) : ZMod p) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  rw [QuotFit, ← ZMod.intCast_eq_intCast_iff]
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val]

/-- Unnormalized harmonic sum at the actual off-center primes in the original interval
label coordinates. Useful to pass directly to rational-marker or probe estimates. -/
theorem original_markers {A : ℤ} {r : ℕ → ℤ} {P : Finset ℕ} {V U err : ℝ}
    (hc : ∃ c : ℚ, (c.den : ℝ) ≤ V ∧ (c.num.natAbs : ℝ) ≤ U ∧
      mass P pw (fun p => ¬ Catalog.Matches A c p) ≤ err)
    (hlab : ∀ p ∈ P, (p : ℤ) ∣ A + r p) :
    ∃ (u : ℤ) (v : ℕ), 0 < v ∧ IsCoprime u (v : ℤ) ∧ (v : ℝ) ≤ V ∧
      (u.natAbs : ℝ) ≤ U ∧ (∑ p ∈ P.filter (fun p : ℕ => ¬ (p : ℤ) ∣ (v : ℤ) * r p - u), pw p) ≤ err := by
  obtain ⟨c,hden,hnum,hoff⟩ := hc
  refine ⟨(-c).num,(-c).den,(-c).den_pos,(-c).isCoprime_num_den, ?_, ?_, ?_⟩
  · simpa only [Rat.neg_den] using hden
  · simpa only [Rat.neg_num, Int.natAbs_neg] using hnum
  · rw [← mass_eq_sum_filter P pw (fun p => ¬ Catalog.Matches (r p) (-c) p),
        mass_unaligned_neg c P pw hlab]
    exact hoff

end Sec8
