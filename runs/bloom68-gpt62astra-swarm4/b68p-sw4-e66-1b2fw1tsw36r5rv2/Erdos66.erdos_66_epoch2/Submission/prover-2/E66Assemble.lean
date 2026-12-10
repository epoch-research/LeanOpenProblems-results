import Submission.E66FarGlobal
import Submission.E66NativeReceive

/-! The actual two-layer construction endgame: deterministic classes on the physical antidiagonal,
eventually valid matching (with unconditional finite fallback), scalar means and uniform tails. -/
noncomputable section
open E66Layout E66Layout.SitePlan E66Near E66Certificate E66BiGate E66NearCaps
open Finset Filter MeasureTheory Real
open scoped Topology Asymptotics Classical
namespace E66Assemble
variable (P : SitePlan) (test : ℕ → ℕ → Prop) (few : ℕ → ℕ → Prop)

abbrev near (n : ℕ) := leftnear P n n.log2 nearStart
abbrev mainSites (n : ℕ) := (near P n).filter (test n)
abbrev badSites (n : ℕ) := (near P n).filter (fun a ↦ ¬test n a)
abbrev H (x : P.Master) := P.host (P.shift x)
abbrev realised (S : ℕ → Finset ℕ) (x : P.Master) (n : ℕ) := S n ∩ (H P x).pool n

def Eligible (n : ℕ) : Prop := ∀ x : P.Master,
  (realised P (mainSites P test) x n : Set ℕ).PairwiseDisjoint ((H P x).support n)

abbrev good (x : P.Master) (n : ℕ) :=
  if Eligible P test n then realised P (mainSites P test) x n else ∅
abbrev rare (x : P.Master) (n : ℕ) :=
  if Eligible P test n then E66FarGlobal.R P few x n else (H P x).pool n

def parts (hm : Monotone P.era) (x : P.Master) : Parts (H P x) where
  good := good P test x
  bad := ![realised P (badSites P test) x,E66Medium.bad1 P few x]
  rare := rare P test few x
  good_sub n := by by_cases h : Eligible P test n <;> simp [good,h,realised]
  cover := by
    intro n a ha
    by_cases h : Eligible P test n
    · simp only [good,rare,if_pos h]
      change a ∈ ((realised P (mainSites P test) x n ∪ realised P (badSites P test) x n) ∪ E66Medium.bad1 P few x n) ∪ E66FarGlobal.R P few x n
      simp only [mem_union, realised, E66Medium.bad1, mem_inter, mem_filter, E66FarGlobal.R]
      by_cases hn : a ∈ near P n
      · by_cases ht : test n a <;> tauto
      · by_cases hb : a ∈ E66Medium.medium P n n.log2 few
        · exact .inl (.inr ⟨hb,ha⟩)
        · exact .inr (mem_sdiff.mpr ⟨ha,fun h ↦ ((mem_union.mp h).elim hn hb)⟩)
    · exact mem_union_right _ (by simpa [rare,h] using ha)
  good_noLoop := by
    intro n a ha
    by_cases h : Eligible P test n
    · have hs : a ∈ near P n := (mem_filter.mp (mem_inter.mp (show a ∈ realised P (mainSites P test) x n by simpa [good,h] using ha)).1).1
      exact E66Medium.keys_separated (leftnear_sites hm n n.log2 nearStart) a hs a hs
    · simp [good,h] at ha
  match_good n := by by_cases h : Eligible P test n <;> simp only [good, h, if_true, if_false]; exacts [h x,by simp]
  bad_noLoop := by
    intro i n a ha
    fin_cases i
    · have hs : a ∈ near P n := (mem_filter.mp (mem_inter.mp (show a ∈ realised P (badSites P test) x n from ha)).1).1
      exact E66Medium.keys_separated (leftnear_sites hm n n.log2 nearStart) a hs a hs
    · exact E66Medium.bad1_noLoop hm few x n a ha

@[simp] theorem parts_bad₀ (hm : Monotone P.era) (x : P.Master) (n : ℕ) :
    (parts P test few hm x).bad 0 n = realised P (badSites P test) x n := rfl
@[simp] theorem parts_bad₁ (hm : Monotone P.era) (x : P.Master) (n : ℕ) :
    (parts P test few hm x).bad 1 n = E66Medium.bad1 P few x n := rfl

theorem parts_good {n : ℕ} (h : Eligible P test n) (hm : Monotone P.era) (x : P.Master) :
    (parts P test few hm x).good n = realised P (mainSites P test) x n := if_pos h

theorem parts_rare {n : ℕ} (h : Eligible P test n) (hm : Monotone P.era) (x : P.Master) :
    (parts P test few hm x).rare n = E66FarGlobal.R P few x n := if_pos h

abbrev ProfileCount (x : P.Master) (k : ℕ) :=
  ((band k).image fun n ↦ (realised P (mainSites P test) x n).image ((H P x).edge n)).card

theorem profiles_eq (hm : Monotone P.era) (x : P.Master) {k : ℕ} (h : ∀ n ∈ band k, Eligible P test n) :
    (profiles (H P x) (parts P test few hm x) k).card = ProfileCount P test x k := by
  apply congrArg card
  exact image_congr fun n hn ↦ by rw [parts_good P test few (h n hn) hm x]

theorem mass_split (n : ℕ) (x : P.Master) :
    mass P n (mainSites P test n) x + mass P n (badSites P test n) x = mass P n (near P n) x := by
  let s := near P n
  have ho : ∀ a ∈ s, a < n-a := fun _ ha ↦ leftnear_ordered ha
  unfold E66BiGate.mass
  rw [P.poolMass_inter_eq n (mainSites P test n) (fun a ha ↦ ho a (filter_subset _ _ ha)),
      P.poolMass_inter_eq n (badSites P test n) (fun a ha ↦ ho a (filter_subset _ _ ha)), P.poolMass_inter_eq n (near P n) ho]
  exact sum_filter_add_sum_filter_not ..

lemma mean_nonneg (n : ℕ) (S : Finset ℕ) : 0 ≤ mean P n S :=
  integral_nonneg fun x ↦ sum_nonneg fun _ _ ↦ mul_nonneg ((H P x).bias _).2.1 ((H P x).bias _).2.1

theorem mean_split (n : ℕ) : mean P n (mainSites P test n) + mean P n (badSites P test n) = mean P n (near P n) := by
  change (∫ x, _ ∂_) + (∫ x, _ ∂_) = _
  rw [← integral_add (E66BiGate.integrable_mass (P := P) (S := mainSites P test n) (fun _ ha ↦ leftnear_ordered (filter_subset _ _ ha)))
    (E66BiGate.integrable_mass (P := P) (S := badSites P test n) (fun _ ha ↦ leftnear_ordered (filter_subset _ _ ha)))]
  exact integral_congr_ae (.of_forall (mass_split P test n))

/-- Input to the near-table probability bound. A single geometric cell cap on the *entire*
near family is enough. Its restrictions, not fresh geometric estimates, are used on the
smooth and nonsmooth families. -/
structure NearGates (P : SitePlan) (D : ℕ → ℕ) where
  m : ℕ → ℕ
  b : ℕ → ℕ
  loss : ℕ → ℝ
  del : ℕ → ℕ → Address → Address → Finset Link
  cells : ∀ᶠ k : ℕ in atTop, ∀ n ∈ band k,
    E66Medium.Cells P n (near P n) (del k n) (m k) (b k) (loss k)
  cost : SubexpBudget (fun k ↦ (m k:ℝ)*b k*loss k)
  degree_scale : (fun k ↦ (D k:ℝ)) =O[atTop] quadScale

def TinyMean (D : ℕ → ℕ) := ∀ K : ℕ, ∀ᶠ k : ℕ in atTop, ∀ n ∈ band k,
  mean P n (badSites P test n) ≤ exp (-(K:ℝ)*D k)*k/2

private lemma bounded_near_mean (hc : Tendsto (fun n : ℕ ↦ mean P n (near P n) / log n) atTop (𝓝 (π/2))) :
    ∀ᶠ k : ℕ in atTop, ∀ n ∈ band k, mean P n (near P n) ≤ (3*(π/2+1))*k := by
  have h₁ : ∀ᶠ n : ℕ in atTop, mean P n (near P n) ≤ (π/2+1)*log n := by
    filter_upwards [hc.eventually_lt_const (by linarith : π/2 < π/2+1), eventually_log_nat_pos] with n h h₀
    exact ((div_lt_iff₀ h₀).1 h).le
  filter_upwards [eventually_bands_iff.mpr h₁, eventually_ge_atTop 1] with k hk h₁ n hn
  have h₀ : 0 < n := (pow_pos (by decide : 0 < (2:ℕ)) _).trans_le (mem_Ico.mp hn).1
  have h₂ : log (n:ℝ) ≤ E66Weight.logShift n := log_le_log (by exact_mod_cast h₀) (by linarith)
  have h₃ := h₂.trans (logShift_le_dyad (mem_Ico.mp hn).2)
  have h₄ : log (n:ℝ) ≤ 3*k := by linarith [show (1:ℝ) ≤ k by exact_mod_cast h₁]
  exact (hk n hn).trans ((mul_le_mul_of_nonneg_left h₄ (by positivity : (0:ℝ) ≤ π/2+1)).trans_eq (by ring))

private lemma mass_farther {n : ℕ} (x : P.Master) :
    |mass P n (mainSites P test n) x - mean P n (near P n)| ≤
    |mass P n (mainSites P test n) x - mean P n (mainSites P test n)| + mean P n (badSites P test n) := by
  have H := abs_sub_le (mass P n (mainSites P test n) x) (mean P n (mainSites P test n)) (mean P n (near P n))
  have E : mean P n (mainSites P test n) - mean P n (near P n) = -mean P n (badSites P test n) := by
    rw [←mean_split P test]; ring
  simpa only [E,abs_neg,abs_of_nonneg (mean_nonneg P n _)] using H

variable {P test} {D : ℕ → ℕ}

/-- The trusted local inputs are the *mean* loss on the deterministic bad window and a
physical degree envelope. The output uses the realized host mass and is centered at the
full unpartitioned near expectation. -/
theorem NearGates.tails (g : NearGates P D) (hm : Monotone P.era) (hq : Monotone (fun t ↦ (P.layout t).period))
    (hcal : ∀ᶠ k : ℕ in atTop, NearDyad P k) (hpos : ∀ k, 0 < D k)
    (hfull : Tendsto (fun n : ℕ ↦ mean P n (near P n) / log n) atTop (𝓝 (π/2))) (hbad : TinyMean P test D) :
    (∀ ε > (0:ℝ), ∀ᶠ k : ℕ in atTop, ∀ n ∈ band k,
      P.tableLaw.real {x | ε*k ≤ |mass P n (mainSites P test n) x - mean P n (near P n)|} ≤ exp (-(2:ℝ)*k)) ∧
    (∀ K : ℕ, ∀ᶠ k : ℕ in atTop, ∀ n ∈ band k,
      P.tableLaw.real {x | (k:ℝ)*exp (-(K:ℝ)*D k) < mass P n (badSites P test n) x} ≤ exp (-(2:ℝ)*k)) := by
  let C := 3*(π/2+1)
  have hC : 0 < C := by dsimp only [C]; positivity
  have pred (K : ℕ) := eventually_concentration hm hq hcal g.cost g.degree_scale (K:ℝ) hC
  constructor
  · intro ε hε
    have hh : Tendsto (fun k : ℕ ↦ exp (-(k:ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    obtain ⟨K,hK⟩ := (hh.eventually_lt_const (half_pos hε)).exists
    filter_upwards [pred K, g.cells, hbad K, bounded_near_mean P hfull,eventually_ge_atTop 1] with k hp hg hb hF hk n hn
    have hh := hg n hn
    have hsub : mainSites P test n ⊆ near P n := filter_subset ..
    have hsub' : mainSites P test n ⊆ leftnear P n k nearStart := by simpa only [near,E66Medium.band_log2 hn] using hsub
    have hM : mean P n (mainSites P test n) ≤ C*k := by
      dsimp only [C]; linarith only [mean_nonneg P n (badSites P test n),mean_split P test n,hF n hn]
    have hTail := (hp (mem_Ico.mp hn).2 hsub' (hh.inputs.mono hsub) (cap_sparse_mono hh.cap hsub)
      (hh.units.mono hsub) k (Nat.cast_nonneg _)).1 hM
    have hη : exp (-(K:ℝ)*D k) ≤ ε/2 := by
      apply (le_trans (exp_le_exp.mpr ?_) hK.le)
      nlinarith only [show (1:ℝ) ≤ D k by exact_mod_cast hpos k,Nat.cast_nonneg (α:=ℝ) K]
    refine (measureReal_mono ?_).trans (hTail.trans (E66Hub.two_exp_neg_three_le (by exact_mod_cast hk)))
    intro x hx
    have hy := (show ε*k ≤ _ from hx).trans (mass_farther P test x)
    change exp (-(K:ℝ)*D k)*k ≤ _
    nlinarith only [hy, hb n hn,mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg k),mul_nonneg (exp_pos (-(K:ℝ)*D k)).le (Nat.cast_nonneg k)]
  · intro K
    filter_upwards [pred K, g.cells,hbad K] with k hp hg hb n hn
    have hh := hg n hn
    have hwhole : near P n ⊆ leftnear P n k nearStart := by simp only [near,E66Medium.band_log2 hn,Subset.rfl]
    have h := (hp (mem_Ico.mp hn).2 hwhole hh.inputs hh.cap hh.units k (Nat.cast_nonneg _)).2 _ (filter_subset ..) (hb n hn)
    refine (measureReal_mono ?_).trans (h.trans (exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) k])))
    intro x hx
    change exp (-(K:ℝ)*D k)*k ≤ mass P n (badSites P test n) x
    simpa only [mul_comm] using (show (k:ℝ)*exp (-(K:ℝ)*D k) < mass P n (badSites P test n) x from hx).le

/-- Final assembly for one physical plan and its deterministic pre-gate classification.
The first-stage law and the second-stage coins are both constructed, not premises. -/
theorem settle (g : NearGates P D) {D₁ : ℕ → ℕ} (hm : Monotone P.era) (hq : Monotone (fun t ↦ (P.layout t).period))
    (hcal : ∀ᶠ k in atTop, NearDyad P k) (hpos : ∀ k, 0 < D k)
    (hfull : Tendsto (fun n : ℕ ↦ mean P n (near P n)/log n) atTop (𝓝 (π/2)))
    (hbad : TinyMean P test D)
    (hel : ∀ᶠ n in atTop, Eligible P test n)
    (hdeg : ∀ x, ∀ᶠ k in atTop, ∀ n ∈ band k, ∀ a ∈ realised P (badSites P test) x n,
       overlap (H P x) n (realised P (badSites P test) x n) a ≤ D k)
    (hprof : ∀ x, ∀ δ > (0:ℝ), ∀ᶠ k in atTop, (ProfileCount P test x k : ℝ) ≤ exp (δ*k))
    (h₁ : E66Medium.Bad1Certificate P few D₁) (hR : E66FarGlobal.RawTail P (E66FarGlobal.R P few)) :
    ∃ A : Set ℕ, Tendsto (fun n ↦ (AdditiveCombinatorics.sumRep A n : ℝ) / Real.log n) atTop (𝓝 Real.pi) := by
  let A := parts P test few hm
  have hab := eventually_bands_iff.mpr hel
  have tails := g.tails hm hq hcal hpos hfull hbad
  have hD := g.degree_scale.trans_isLittleO quadScale_isLittleO_depth
  have hsmall : ∀ᶠ k in atTop, D k ≤ k := by
    filter_upwards [hD.bound (by norm_num : (0:ℝ)<1), eventually_depth_le] with k hk hle
    simpa only [Real.norm_eq_abs,Nat.abs_cast,one_mul,Nat.cast_le] using hk.trans (by simpa using hle : (1:ℝ)*‖(depth k:ℝ)‖ ≤ k)
  have marg : Marginal P.tableLaw (H P) A (fun n ↦ mean P n (near P n)) (π/2) := by
    refine ⟨hfull, ?_, ?_, ?_, ![D,D₁], ?_, ?_, ?_, ?_⟩
    · intro ε hε
      filter_upwards [hab,tails.1 ε hε] with k he ht n hn
      change P.tableLaw.real {x | _ ≤ |(H P x).mass n ((parts P test few hm x).good n) - _|} ≤ _
      simp_rw [parts_good P test few (he n hn) hm]
      exact ht n hn
    · apply hR.for_parts
      filter_upwards [hab] with k he n hn x
      exact (parts_rare P test few (he n hn) hm x).le
    · intro x δ hδ
      filter_upwards [hab,hprof x δ hδ] with k he hp
      rwa [profiles_eq P test few hm x he]
    · intro i; fin_cases i; exacts [hpos,h₁.pos]
    · intro i; fin_cases i; exacts [hsmall,h₁.small]
    · intro x i; fin_cases i; exacts [hdeg x,h₁.degree_bound x]
    · intro i; fin_cases i; exacts [tails.2,h₁.tail]
  obtain ⟨x, ⟨hb⟩⟩ := marg.exists_bounds
  simpa only [two_mul,add_halves] using certificate_suffices (H P x) (A x) (by positivity) hb

end E66Assemble
