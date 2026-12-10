import Submission.FarSlices
import Submission.FarActivity

/-! # Post-slab mean and star bounds for the physical fringe

`Inputs` isolates the three estimates on a single dyadic slab or whole
fixed-key segment. These are required on supported points only. The
conclusions, in contrast, hold for *arbitrary* `S ⊆ range (P_(k−1))`,
including zeros and holes. Thus all three estimates apply directly to
the same fringe graph and its incident stars. The only use of the key's
prior at a conditioned endpoint is to omit an unsupported point there.
-/

namespace Erdos66.Roll.FarBounds

open Finset Real Filter FarSlices
open scoped Topology

/-- The marginal probability of a represented integer, including clipping. -/
noncomputable abbrev w (c : Chart) := Activity.pointWeight c Kernel.model

structure Domain (c : Chart) (k n : ℕ) (S : Finset ℕ) : Prop where
  small : S ⊆ Ico 1 (c.place (k-1))
  live₁ : ∀ a ∈ S, c.support a
  live₂ : ∀ a ∈ S, c.support (n-a)

/-- `Z₀` and `Z₁` include respectively one whole target logarithm and
one square root of it. The old-star hypothesis is on *segments*, not
on dyadic pieces. The segment bound may discard a reserve saving. -/
structure Inputs (c : Chart) (k n : ℕ) (Z₀ Z₁ : ℝ) : Prop where
  mean : ∀ (S : Finset ℕ), Domain c k n S → ∀ i ∈ range (k-1), ∀ h ∈ admissible c n i,
    ∀ j ∈ recent k, ∑ a ∈ piece c S n i h j, w c a * w c (n-a) ≤
      Z₀*√((max (start c i h) (c.place (c.hi j)) : ℕ) / (n:ℝ))
  old : ∀ (S : Finset ℕ), Domain c k n S → ∀ (u : Key), (∀ a ∈ S, c.inFiber u a) →
    ∀ i ∈ range (k-1), ∀ j ∈ recent k, ∑ a ∈ segment c S n i j, w c (n-a) ≤ Z₁
  new : ∀ (S : Finset ℕ), Domain c k n S → ∀ (v : Key), (∀ a ∈ S, c.inFiber v (n-a)) →
    ∀ i ∈ range (k-1), ∀ h ∈ admissible c n i, ∀ j ∈ recent k,
    ∑ a ∈ piece c S n i h j, w c a ≤ Z₁*Slab7.bracket (c.place i) (c.place (i+1)) h

/-- A common power-scale bound on the two types of conditional stars. -/
structure Moments (c : Chart) (k n : ℕ) (Z₀ Z₁ : ℝ) : Prop where
  mean : ∀ (S : Finset ℕ), S ⊆ range (c.place (k-1)) → ∑ a ∈ S, w c a*w c (n-a) ≤ Z₀
  old : ∀ (S : Finset ℕ), S ⊆ range (c.place (k-1)) → ∀ u : Key,
    ∑ a ∈ S with c.key a = some u, w c (n-a) ≤ Z₁
  new : ∀ (S : Finset ℕ), S ⊆ range (c.place (k-1)) → ∀ v : Key,
    ∑ a ∈ S with c.key (n-a) = some v, w c a ≤ Z₁

open Classical in
/-- Restrict to genuinely eligible vertices on both sides. -/
noncomputable def supported (c : Chart) (n : ℕ) (S : Finset ℕ) :=
  S.filter fun a => c.support a ∧ c.support (n-a)

theorem supported_domain (c : Chart) {k n : ℕ} {S : Finset ℕ} (hS : S ⊆ range (c.place (k-1))) :
    Domain c k n (supported c n S) := by
  classical
  constructor
  · intro a ha
    obtain ⟨h,ha',_⟩ := mem_filter.mp ha
    exact mem_Ico.mpr ⟨ha'.1, mem_range.mp (hS h)⟩
  · exact fun _ ha => (mem_filter.mp ha).2.1
  · exact fun _ ha => (mem_filter.mp ha).2.2

private theorem zero_of_not_support {c : Chart} {a : ℕ} (hs : ¬ c.support a) : w c a = 0 := by
  simp [w, Activity.pointWeight, Chart.key, hs]

private theorem restrict_supported (c : Chart) (n : ℕ) (S : Finset ℕ) (f : ℕ → ℝ)
    (h : ∀ a ∈ S, ¬ (c.support a ∧ c.support (n-a)) → f a = 0) :
    ∑ a ∈ S, f a = ∑ a ∈ supported c n S, f a := by
  classical
  rw [supported, sum_filter]
  apply sum_congr rfl; intro a ha
  split_ifs with hs
  · rfl
  · exact h a ha hs

/-- Fully deterministic finite aggregation for any cutoff `S`, using the
actual clipped probabilities and filters on the actual opposing keys. -/
theorem moments_of_inputs {c : Chart} {k n : ℕ} (hk : 0 < k) (hn : c.stage n = k)
    (hn' : 0 < n) {Z₀ Z₁ R : ℝ} (h₀ : 0 ≤ Z₀) (h₁ : 0 ≤ Z₁) (H : Inputs c k n Z₀ Z₁)
    (hm : (c.place (k-1) : ℝ) ≤ n*Real.exp (-R))
    (hH : ∀ j ∈ recent k, (c.place (c.hi j) : ℝ) ≤ n*Real.exp (-R)) :
    Moments c k n ((2*(k:ℝ)*(n.log2+1)*Z₀)*Real.exp (-R/2)) (16*(k:ℝ)*Z₁) := by
  classical
  constructor
  · intro S hS
    have hs := supported_domain (n := n) c hS
    rw [restrict_supported c n S _ ?_]
    · exact aggregateMean c hk hn hn' hs.small h₀ hm hH (H.mean _ hs)
    · intro a _ h
      by_cases h' : c.support a
      · simp [zero_of_not_support (show ¬c.support (n-a) from fun hh => h ⟨h',hh⟩)]
      · simp [zero_of_not_support h']
  · intro S hS u
    set S' := S.filter (fun a => c.key a = some u)
    have hD := supported_domain (n := n) c ((filter_subset ..).trans hS : S' ⊆ _)
    have hu : ∀ a ∈ supported c n S', c.inFiber u a := fun a ha => (mem_filter.mp (mem_filter.mp ha).1).2
    rw [restrict_supported c n S' _ ?_]
    · refine (aggregateOld c hk hn hn' hD.small h₁ (H.old _ hD u hu)).trans ?_
      gcongr; norm_num
    · intro a ha h
      apply zero_of_not_support
      intro h2
      exact h ⟨(c.key_eq_some.mp (mem_filter.mp ha).2).1,h2⟩
  · intro S hS v
    set S' := S.filter (fun a => c.key (n-a) = some v)
    have hD := supported_domain (n := n) c ((filter_subset ..).trans hS : S' ⊆ _)
    have hv : ∀ a ∈ supported c n S', c.inFiber v (n-a) := fun a ha => (mem_filter.mp (mem_filter.mp ha).1).2
    rw [restrict_supported c n S' _ ?_]
    · exact aggregateNew c hk hn hn' hD.small h₁ (H.new _ hD v hv)
    · intro a ha h
      apply zero_of_not_support
      intro h1
      exact h ⟨h1,(c.key_eq_some.mp (mem_filter.mp ha).2).1⟩

theorem Moments.mono {c : Chart} {k n : ℕ} {z t Z T : ℝ} (h : Moments c k n z t)
    (hz : z ≤ Z) (ht : t ≤ T) : Moments c k n Z T :=
  ⟨fun S hS => (h.mean S hS).trans hz, fun S hS u => (h.old S hS u).trans ht,
    fun S hS v => (h.new S hS v).trans ht⟩

/-- Normalize the number of possible heights on a target window. -/
theorem height_cost {n : ℕ} {L : ℝ} (hL : 1 ≤ L) (hn : Real.log n ≤ 2*L) :
    (n.log2:ℝ)+1 ≤ (2/Real.log 2 + 1)*L := by
  have hh := Real.log2_le_logb n
  change (n.log2 : ℝ) ≤ Real.log n / Real.log 2 at hh
  have hv : Real.log n / Real.log 2 ≤ (2*L) / Real.log 2 :=
    div_le_div_of_nonneg_right hn (Real.log_natCast_nonneg 2)
  calc
    _ ≤ 2*L/Real.log 2 + L := add_le_add (hh.trans hv) hL
    _ = _ := by ring

/-- A fixed factor is absorbed by any positive power as `L → ∞`. -/
theorem const_slack {X : Type*} {l : Filter X} {L : X → ℝ} (hL : Tendsto L l atTop)
    {a : ℝ} (ha : 0 < a) (C : ℝ) : ∀ᶠ x in l, C ≤ L x ^ a :=
  ((tendsto_rpow_atTop ha).comp hL).eventually_ge_atTop C

/-- The only schedule facts the sparse endpoint estimate needs about
its overhead (structural cost and past stage count). The inequalities
are deliberately much weaker than a true subpower estimate. -/
structure Budget (L g X : ℕ → ℝ) : Prop where
  Ltop : Tendsto L atTop atTop
  gpos : ∀ᶠ k in atTop, 0 < g k
  g_le : ∀ᶠ k in atTop, g k ≤ √(L k)
  stage : ∀ᶠ k : ℕ in atTop, (k : ℝ) ≤ L k ^ (1/40 : ℝ)
  cost : ∀ᶠ k in atTop, X k ≤ L k ^ (1/40 : ℝ)

private theorem product_bound {L S K : ℝ} (hL : 0 < L) (hs0 : 0 ≤ S) (hk0 : 0 ≤ K)
    (hs : S ≤ L ^ (1/40 : ℝ)) (hk : K ≤ L ^ (1/40 : ℝ)) :
    S*K ≤ L ^ (1/20 : ℝ) := by
  calc
    _ ≤ L^(1/40:ℝ)*L^(1/40:ℝ) := mul_le_mul hs hk hk0 (hs0.trans hs)
    _ = L^((1/40:ℝ)+1/40) := (Real.rpow_add hL ..).symm
    _ = _ := by norm_num

/-- Absolute constants cause no difficulty even after all stage and
slab unions. The target numbers are uniform throughout their window. -/
theorem Budget.eventually_coeff_le {L g X : ℕ → ℝ} (H : Budget L g X)
    (C : ℝ) (hC : 0 ≤ C) (hX : ∀ᶠ k in atTop, 0 ≤ X k) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, Real.log n ≤ 2*L k →
      2*(k:ℝ)*(n.log2+1)*(C*L k*X k) ≤ (L k)^3 ∧
      16*(k:ℝ)*(C*√(L k)*X k) ≤ L k ^ (3/5:ℝ) := by
  let M := 2/Real.log 2 + 1
  have hM : 0 ≤ M := by dsimp [M]; positivity
  filter_upwards [H.Ltop.eventually_ge_atTop 1, H.stage, H.cost, hX,
    const_slack H.Ltop (by norm_num : 0 < (1/20 : ℝ)) (16*C),
    const_slack H.Ltop (by norm_num : 0 < (1/20 : ℝ)) (2*M*C)] with k hL hS hK hX ha hb n hn
  have hp := product_bound (zero_lt_one.trans_le hL) (Nat.cast_nonneg k) hX hS hK
  have hsup (c : ℝ) (hc : c ≤ L k ^ (1/20:ℝ)) : c*((k:ℝ)*X k) ≤ L k ^ (1/10:ℝ) := by
    calc
      _ ≤ L k ^ (1/20:ℝ) * L k ^ (1/20:ℝ) :=
        mul_le_mul hc hp (by positivity) (by positivity)
      _ = L k ^ ((1/20:ℝ)+1/20) := (Real.rpow_add (zero_lt_one.trans_le hL) ..).symm
      _ = _ := by norm_num
  constructor
  · have hl := height_cost hL hn
    calc
      _ ≤ 2*(k:ℝ)*(M*L k)*(C*L k*X k) := by gcongr
      _ = (2*M*C*((k:ℝ)*X k))*(L k)^2 := by ring
      _ ≤ L k^(1/10:ℝ)*(L k)^2 := by gcongr; exact hsup _ hb
      _ ≤ L k*(L k)^2 := by gcongr; exact (Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (1/10:ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
      _ = (L k)^3 := by ring
  · apply le_trans _ (FarNorm.absorb_star (L := L k) (zero_lt_one.trans_le hL) (hsup _ ha))
    ring_nf; exact le_rfl

/-- The final scalar reduction for the far probability theorem: a polynomial
reserve loss in the exponent and a fixed `3/5` power star bound, uniform
over every number of a stage. `c₀`, `C` are fixed constants independent
of that stage and of the target. -/
theorem budget_moments {c : Chart} {L g X : ℕ → ℝ} (H : Budget L g X) {C c₀ : ℝ}
    (hC : 0 ≤ C) (hc₀ : 0 < c₀) (hX : ∀ᶠ k in atTop, 0 ≤ X k)
    (hwin : ∀ᶠ k in atTop, ∀ n ∈ Ico (c.place k) (c.place (k+1)), Real.log n ≤ 2*L k)
    (hgap : ∀ᶠ k in atTop, ∀ n ∈ Ico (c.place k) (c.place (k+1)),
      (c.place (k-1):ℝ) ≤ n*Real.exp (-(c₀ * (L k/g k))) ∧
        ∀ j ∈ recent k, (c.place (c.hi j):ℝ) ≤ n*Real.exp (-(c₀ * (L k/g k))))
    (hrows : ∀ᶠ k in atTop, ∀ n ∈ Ico (c.place k) (c.place (k+1)),
      Inputs c k n (C*L k*X k) (C*√(L k)*X k)) :
    ∀ᶠ k in atTop, ∀ n ∈ Ico (c.place k) (c.place (k+1)),
      Moments c k n (Real.exp (-((c₀/4) * (L k/g k)))) (L k ^ (3/5:ℝ)) := by
  have hp : ∀ᶠ k in atTop, 0 < g k ∧ g k ≤ √(L k) := H.gpos.and H.g_le
  have hab := FarNorm.eventually_mean (R := fun k => c₀*(L k/g k))
    (S := fun k => (L k)^3) H.Ltop (b := 3) (by norm_num) hc₀ hp
    (Eventually.of_forall fun _ => le_rfl) (Eventually.of_forall fun _ => by norm_cast)
  filter_upwards [eventually_gt_atTop (0:ℕ), H.Ltop.eventually_gt_atTop 0, hX,
    H.eventually_coeff_le C hC hX, hab, hwin, hgap, hrows] with k hk hL hX hb hA hw hg hr n hn
  have hn' : 0 < n := (c.place_pos k).trans_le (mem_Ico.mp hn).1
  have hnk := (c.stage_eq_iff hn').mpr (mem_Ico.mp hn)
  obtain ⟨H₀,H₁⟩ := hb n (hw n hn)
  have h := moments_of_inputs hk hnk hn' (by positivity) (by positivity) (hr n hn) (hg n hn).1 (hg n hn).2
  refine h.mono ((mul_le_mul_of_nonneg_right H₀ (Real.exp_pos _).le).trans (hA.trans_eq ?_)) H₁
  congr 1
  ring

end Erdos66.Roll.FarBounds
