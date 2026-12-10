import Submission.ClippedNear

/-! # Uniform concentration on compressed dyadic slabs

A single clipping failure is charged per slab. Tail probabilities for nonoverflowing
slabs need only be summed over the representative targets. No independence across
slabs or across targets in a slab is needed.
-/
namespace Erdos66.NearTailGate
open MeasureTheory Filter Finset Real Erdos66.NearMass
open scoped BigOperators ENNReal Topology

section BC
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

lemma ae_notMem_of_summable_real {S : ℕ → Set Ω} (h : Summable (fun j ↦ μ.real (S j))) :
    ∀ᵐ ω ∂μ, ∀ᶠ j in atTop, ω ∉ S j := by
  apply ae_eventually_notMem
  have he (j : ℕ) : μ (S j) = ENNReal.ofReal (μ.real (S j)) :=
    (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
  simp_rw [he]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) h]; exact ENNReal.ofReal_ne_top

/-- The logarithm of the number of targets has smaller order than the slab index. -/
def NoEntropy (P : ℕ → Finset ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ j : ℕ in atTop, Real.log ((P j).card : ℝ) ≤ δ*j

/-- Escape all events in a subexponential net if each probability is exponentially small. -/
lemma ae_net {P : ℕ → Finset ℕ} (entropy : NoEntropy P) {S : ℕ → ℕ → Set Ω}
    {A a : ℝ} (hA : 0 ≤ A) (ha : 0 < a)
    (hf : ∀ᶠ j : ℕ in atTop, ∀ r ∈ P j, μ.real (S j r) ≤ A*exp (-(a*j))) :
    ∀ᵐ ω ∂μ, ∀ᶠ j in atTop, ∀ r ∈ P j, ω ∉ S j r := by
  classical
  let B (j : ℕ) := ⋃ r ∈ P j, S j r
  have hh : Summable (fun j : ℕ ↦ A*exp (j*(-(a/2)))) :=
    (summable_exp_nat_mul_iff.mpr (by linarith : -(a/2) < 0)).mul_left A
  have hb : Summable (fun j : ℕ ↦ μ.real (B j)) := by
    apply hh.of_norm_bounded_eventually_nat
    filter_upwards [entropy (a/2) (half_pos ha), hf] with j hj hfj
    rw [Real.norm_of_nonneg measureReal_nonneg]
    calc
      _ ≤ ∑ r ∈ P j, μ.real (S j r) := measureReal_biUnion_finset_le ..
      _ ≤ ∑ _r ∈ P j, A*exp (-(a*j)) := sum_le_sum (fun r hr ↦ hfj r hr)
      _ = ((P j).card:ℝ) * (A*exp (-(a*j))) := by simp
      _ ≤ exp (a/2*j) * (A*exp (-(a*j))) :=
        mul_le_mul_of_nonneg_right ((le_exp_log _).trans (exp_le_exp.mpr hj)) (by positivity)
      _ = _ := by rw [mul_left_comm, ←exp_add]; congr 2; ring
  filter_upwards [ae_notMem_of_summable_real hb] with ω hω
  filter_upwards [hω] with j hj r hr h
  exact hj (Set.mem_iUnion₂.mpr ⟨r,hr,h⟩)

omit [IsFiniteMeasure μ] in
lemma ae_all_pos {F : ℝ → Ω → Prop} (monoF : ∀ a b, 0 < a → a ≤ b → ∀ ω, F a ω → F b ω)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᵐ ω ∂μ, F ε ω) : ∀ᵐ ω ∂μ, ∀ ε, 0 < ε → F ε ω := by
  have hN : ∀ k : ℕ, ∀ᵐ ω ∂μ, F (1/((k:ℝ)+1)) ω := fun k ↦ h _ (by positivity)
  filter_upwards [ae_all_iff.mpr hN] with ω hω ε hε
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε
  exact monoF _ _ (by positivity) hk.le _ (hω k)
end BC

variable {U : Type*} {K : U → Type*}

abbrev Edge (K : U → Type*) := (u v : U) → K u → K v → ℝ
abbrev Born (K : U → Type*) := (u : U) → K u → Prop
abbrev State (K : U → Type*) := (u : U) → K u

/-- Per-target edges may be arbitrary outside the finite sets of relevant pairs and colours. -/
noncomputable def gate (s : Finset U) (born : Born K) (E : Edge K) : Edge K :=
  open Classical in fun u v x y ↦ if u ∈ s ∧ v ∈ s ∧ born u x ∧ born v y then E u v x y else 0

@[simp] theorem raw_gate (s : Finset U) (born : Born K) (E : Edge K) :
    raw s born (gate s born E) = raw s born E := by
  classical
  funext ω
  unfold raw Clip.edges
  refine sum_congr rfl fun u hu ↦ sum_congr rfl fun v hv ↦ ?_
  obtain ⟨hus,hb⟩ := mem_filter.mp hu
  obtain ⟨hvs,hb'⟩ := mem_filter.mp hv
  simp [gate,hus,hvs,hb,hb']

/-- A slab of near contexts and its compressed target net. The common residue map
is fixed across this slab, while the complementary involution varies with the target. -/
structure Frame (U : Type*) (K : U → Type*) where
  vertices : Finset U
  modulus : ℕ
  residue : U → Fin modulus
  prof : Finset ℕ
  turn : ℕ → Fin modulus → Fin modulus
  light : ℕ → Edge K
  heavy : ℕ → Edge K
  W : ℝ

namespace Frame
variable (Z : Frame U K) (born : Born K)

noncomputable abbrev lraw (n : ℕ) := raw Z.vertices born (Z.light n)
noncomputable abbrev hraw (n : ℕ) := raw Z.vertices born (Z.heavy n)
noncomputable abbrev fail (C : ℕ) := bad C Z.vertices Z.residue born

/-- Only actual edges are constrained in the tail argument. In particular the
pointwise cap and complementary-residue relation need not hold outside the slab. -/
def Valid (n : ℕ) (bound : ℝ) (E : Edge K) : Prop :=
  ∀ u ∈ Z.vertices, ∀ v ∈ Z.vertices, ∀ x y, born u x → born v y →
    (0 ≤ E u v x y ∧ E u v x y ≤ bound ∧ (E u v x y ≠ 0 → Z.residue v = Z.turn n (Z.residue u)))

structure Regular : Prop where
  W_pos : 0 < Z.W
  invol : ∀ n ∈ Z.prof, Function.Involutive (Z.turn n)
  lv : ∀ n ∈ Z.prof, Z.Valid born n 1 (Z.light n)
  hv : ∀ n ∈ Z.prof, Z.Valid born n Z.W (Z.heavy n)

lemma Valid.gated {n : ℕ} {b : ℝ} (hb : 0 ≤ b) {E : Edge K} (h : Z.Valid born n b E) :
    let F := gate Z.vertices born E
    (∀ u v x y, 0 ≤ F u v x y) ∧ (∀ u v x y, F u v x y ≤ b) ∧
      (∀ u v x y, F u v x y ≠ 0 → Z.residue v = Z.turn n (Z.residue u)) := by
  dsimp only
  refine ⟨?_,?_,?_⟩ <;> intro u v x y <;> unfold gate <;> split_ifs with hg
  all_goals first | exact le_rfl | exact hb | exact fun hn ↦ False.elim (hn rfl) | skip
  all_goals obtain ⟨s,t,a,c⟩ := hg
  · exact (h u s v t x y a c).1
  · exact (h u s v t x y a c).2.1
  · exact (h u s v t x y a c).2.2

section Prob
variable [∀ u, MeasurableSpace (K u)] [∀ u, MeasurableSingletonClass (K u)] [∀ u, Finite (K u)]
    (p : (u : U) → Measure (K u)) [∀ u, IsProbabilityMeasure (p u)]
local notation "P" => Measure.infinitePi p

noncomputable abbrev lmean (n : ℕ) := ∫ ω, Z.lraw born n ω ∂P
noncomputable abbrev hmean (n : ℕ) := ∫ ω, Z.hraw born n ω ∂P
noncomputable abbrev loss (C : ℕ) := (Z.vertices.card:ℝ)^2 * (Measure.infinitePi p).real (Z.fail born C)

lemma light_prob (reg : Z.Regular born) {C n : ℕ} (hC : 0 < C) (hn : n ∈ Z.prof)
    {D η : ℝ} (hD : 0 ≤ D) (hη : 0 ≤ η) (hη1 : η ≤ 1) (hm : Z.lmean born p n ≤ D) :
    (Measure.infinitePi p).real {ω | ω ∉ Z.fail born C ∧
      η*D + Z.loss born p C ≤ |Z.lraw born n ω - Z.lmean born p n|} ≤
      2*exp (-(η^2*D)/(16*(C:ℝ)^2)) := by
  let E := gate Z.vertices born (Z.light n)
  obtain ⟨h0,h1,hc⟩ := Valid.gated Z born zero_le_one (reg.lv n hn)
  have h := ClippedNear.light_tail p C Z.vertices Z.residue born (Z.turn n) (reg.invol n hn)
    E hC zero_lt_one h0 h1 hc hD hη hη1 (by simpa only [E,raw_gate] using hm)
  simpa only [E, raw_gate, mul_one, show (4:ℝ)*(4*(C:ℝ)^2) = 16*(C:ℝ)^2 by ring] using h

/-- A raw heavy mean `m ≤ exp(-1 - W)*V` gives exponent `-V/(4 C²)`;
the multiplicity bound `W` need not be bounded uniformly in the slab index. -/
lemma heavy_prob (reg : Z.Regular born) {C n : ℕ} (hC : 0 < C) (hn : n ∈ Z.prof)
    {V : ℝ} (hV : 0 < V) (hm : exp Z.W * Z.hmean born p n ≤ V*exp (-1)) :
    (Measure.infinitePi p).real {ω | ω ∉ Z.fail born C ∧ V ≤ Z.hraw born n ω} ≤
      exp (-V/(4*(C:ℝ)^2)) := by
  let E := gate Z.vertices born (Z.heavy n)
  let m := V/exp (Z.W+1)
  have hW := reg.W_pos
  have hEm : 1 ≤ exp (Z.W+1) := one_le_exp (by linarith)
  have hmean : Z.hmean born p n ≤ m := by
    rw [le_div_iff₀ (exp_pos _), exp_add, ←mul_assoc, mul_right_comm (Z.hmean born p n)]
    rw [exp_neg, ←div_eq_mul_inv, le_div_iff₀ (exp_pos 1)] at hm
    linarith only [show Z.hmean born p n * exp 1 * exp Z.W = exp Z.W * Z.hmean born p n * exp 1 by ring, hm]
  have hmpos : 0 < m := div_pos hV (exp_pos _)
  have hmV : m ≤ V := div_le_self hV.le hEm
  obtain ⟨h0,h1,hc⟩ := Valid.gated Z born hW.le (reg.hv n hn)
  have h := ClippedNear.heavy_tail p C Z.vertices Z.residue born (Z.turn n) (reg.invol n hn)
    E hC hW h0 h1 hc hmpos hmV (by simpa only [E,raw_gate] using hmean)
  rw [show V/m = exp (Z.W+1) by dsimp [m]; field_simp, log_exp, add_sub_cancel_right] at h
  convert h using 2
  · simp only [E,raw_gate]
  · field_simp

end Prob

lemma hraw_nonneg (reg : Z.Regular born) {n : ℕ} (hn : n ∈ Z.prof) (ω : State K) :
    0 ≤ Z.hraw born n ω := by
  obtain ⟨h,_,_⟩ := Valid.gated Z born reg.W_pos.le (reg.hv n hn)
  change 0 ≤ raw Z.vertices born (Z.heavy n) ω
  rw [←raw_gate Z.vertices born (Z.heavy n)]
  apply Clip.edges_nonneg h

end Frame

def band (j n : ℕ) : Prop := 2^j ≤ n ∧ n < 2^(j+1)

variable {Ω : Type*} [MeasurableSpace Ω]
variable (Z : ℕ → Frame U K) (born : Born K)
variable [∀ u, MeasurableSpace (K u)] [∀ u, MeasurableSingletonClass (K u)] [∀ u, Finite (K u)]
    (p : (u : U) → Measure (K u)) [∀ u, IsProbabilityMeasure (p u)]

local notation "P" => Measure.infinitePi p

/-- The profiles need agree only on the two fully summed random variables.
The low-residue involutions at a target and its representative may differ. -/
def Covers (j : ℕ) : Prop := ∀ n, band j n → ∃ r ∈ (Z j).prof,
  (Z j).lraw born n = (Z j).lraw born r ∧ (Z j).hraw born n = (Z j).hraw born r

/-- At every accuracy, both estimates eventually hold simultaneously in all dyadic slabs.
Clipping is removed by summability of its actual probability, not by a union over targets. -/
theorem ae_uniform {C : ℕ} (hC : 0 < C)
    (reg : ∀ᶠ j in atTop, (Z j).Regular born)
    (cover : ∀ᶠ j in atTop, Covers Z born j)
    (entropy : NoEntropy (fun j ↦ (Z j).prof))
    (clip : Summable (fun j ↦ (Measure.infinitePi p).real ((Z j).fail born C)))
    (loss : ∀ d : ℝ, 0 < d → ∀ᶠ j in atTop, (Z j).loss born p C ≤ d*j)
    {D : ℝ} (hD : 0 < D)
    (light_mean : ∀ᶠ j in atTop, ∀ r ∈ (Z j).prof, (Z j).lmean born p r ≤ D*j)
    (heavy_mean : ∀ d : ℝ, 0 < d → ∀ᶠ j in atTop, ∀ r ∈ (Z j).prof,
      exp (Z j).W * (Z j).hmean born p r ≤ d*j) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ n, band j n →
      |(Z j).lraw born n ω - (Z j).lmean born p n| ≤ ε*j ∧
      |(Z j).hraw born n ω| ≤ ε*j := by
  classical
  apply ae_all_pos
  · intro a b _ hab ω ha
    filter_upwards [ha] with j hj n hn
    have h : a*j ≤ b*j := mul_le_mul_of_nonneg_right hab (Nat.cast_nonneg j)
    exact ⟨((hj n hn).1.trans h),((hj n hn).2.trans h)⟩
  intro ε hε
  let η := min 1 (ε/(2*D))
  have hη : 0 < η := lt_min zero_lt_one (by positivity)
  have hη1 : η ≤ 1 := min_le_left ..
  have hηD : η*D ≤ ε/2 := by
    apply (le_div_iff₀ hD).mp
    change min _ _ ≤ _
    exact (min_le_right ..).trans_eq (by ring)
  let a := η^2 * D /(16*(C:ℝ)^2)
  have ha : 0 < a := by dsimp [a]; positivity
  let F (j r : ℕ) : Set (State K) := {ω | ω ∉ (Z j).fail born C ∧
    ε*j ≤ |(Z j).lraw born r ω - (Z j).lmean born p r|}
  let H (j r : ℕ) : Set (State K) := {ω | ω ∉ (Z j).fail born C ∧ ε*j ≤ (Z j).hraw born r ω}
  have hl : ∀ᵐ ω ∂P, ∀ᶠ j in atTop, ∀ r ∈ (Z j).prof, ω ∉ F j r := by
    apply ae_net entropy (A := 2) (by norm_num) ha
    filter_upwards [reg, light_mean, loss (ε/2) (half_pos hε)] with j hreg hj hloss r hr
    have hjn : 0 ≤ (j:ℝ) := Nat.cast_nonneg _
    have he := (Z j).light_prob born p hreg hC hr (mul_nonneg hD.le hjn) hη.le hη1 (hj r hr)
    refine (measureReal_mono (s₂ := {ω | ω ∉ (Z j).fail born C ∧
      η*(D*j) + (Z j).loss born p C ≤ |(Z j).lraw born r ω - (Z j).lmean born p r|}) ?_).trans (he.trans_eq ?_)
    · rintro ω ⟨hw,hd⟩
      have hk := mul_le_mul_of_nonneg_right hηD hjn
      exact ⟨hw,by linarith only [show η*D*j = η*(D*j) by ring, hk, hloss, hd]⟩
    · dsimp [a]; congr 2; ring
  have hc : 0 < ε/(4*(C:ℝ)^2) := by positivity
  have hh : ∀ᵐ ω ∂P, ∀ᶠ j in atTop, ∀ r ∈ (Z j).prof, ω ∉ H j r := by
    apply ae_net entropy (A := 1) zero_le_one hc
    filter_upwards [reg, heavy_mean (ε*exp (-1)) (by positivity), eventually_gt_atTop 0] with j hreg hm hj r hr
    have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
    have he := (Z j).heavy_prob born p hreg hC hr (mul_pos hε hj') (by linarith only [hm r hr, show ε*exp (-1)*j = ε*j*exp (-1) by ring])
    refine he.trans_eq ?_; rw [one_mul]; congr 1; ring
  filter_upwards [ae_notMem_of_summable_real clip,hl,hh] with ω hg hl' hh'
  filter_upwards [cover,reg,hg,hl',hh'] with j hcov hreg hgood hFL hHL n hn
  obtain ⟨r,hr,el,eh⟩ := hcov n hn
  have em : (Z j).lmean born p n = (Z j).lmean born p r := by dsimp only [Frame.lmean]; rw [el]
  rw [el,eh,em,abs_of_nonneg ((Z j).hraw_nonneg born hreg hr ω)]
  exact ⟨le_of_lt (lt_of_not_ge (fun h ↦ hFL r hr ⟨hgood,h⟩)),le_of_lt (lt_of_not_ge (fun h ↦ hHL r hr ⟨hgood,h⟩))⟩

/-- Uniform little-o on dyadic slabs, in the additive normalization `j`. -/
def SmallBand (f : ℕ → ℕ → ℝ) : Prop :=
  ∀ d : ℝ, 0 < d → ∀ᶠ j in atTop, ∀ n, band j n → |f j n| ≤ d*j

lemma SmallBand.tendsto_ratio {R : ℕ → ℝ} {c : ℝ}
    (h : SmallBand (fun _ n ↦ R n - c*log n)) :
    Tendsto (fun n ↦ R n / log n) atTop (𝓝 c) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp : 0 < log 2 := log_pos (by norm_num)
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (h (ε/2*log 2) (by positivity))
  filter_upwards [eventually_ge_atTop (max 2 (2^J))] with n hn
  have h2 : 2 ≤ n := le_trans (le_max_left ..) hn
  have hn' : n ≠ 0 := by omega
  have hpow : 2^J ≤ n := le_trans (le_max_right ..) hn
  have hlog : 0 < log (n:ℝ) := log_pos (by exact_mod_cast (show 1 < n by omega))
  have hj := hJ n.log2 ((Nat.le_log2 hn').2 hpow) n ⟨Nat.log2_self_le hn',Nat.lt_log2_self⟩
  have hnat := Nat.log2_self_le hn'
  have hb : (2:ℝ)^n.log2 ≤ n := by exact_mod_cast hnat
  have hb' := log_le_log (by positivity) hb
  rw [log_pow] at hb'
  rw [Real.dist_eq, show R n/log n-c = (R n - c*log n)/log n by field_simp, abs_div, abs_of_pos hlog]
  apply lt_of_le_of_lt ((div_le_iff₀ hlog).mpr (le_trans hj ?_)) (half_lt_self hε)
  simpa only [mul_assoc, mul_comm (log 2)] using mul_le_mul_of_nonneg_left hb' (half_pos hε).le

/-- End-to-end additive-to-multiplicative transfer: a negligible omitted contribution
(e.g. far or fixed classes) together with the light mean profile identifies the limit. -/
lemma ae_finish {μ : Measure Ω} (A : Ω → Set ℕ) (l h : ℕ → ℕ → Ω → ℝ) (m : ℕ → ℕ → ℝ)
    {c : ℝ} (hm : SmallBand (fun j n ↦ m j n - c*log n))
    (near : ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ n, band j n →
      |l j n ω - m j n| ≤ ε*j ∧ |h j n ω| ≤ ε*j)
    (rest : ∀ᵐ ω ∂μ, SmallBand (fun j n ↦ (AdditiveCombinatorics.sumRep (A ω) n : ℝ) - l j n ω - h j n ω)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ (AdditiveCombinatorics.sumRep (A ω) n : ℝ)/log n) atTop (𝓝 c) := by
  filter_upwards [near,rest] with ω hnear hrest
  apply SmallBand.tendsto_ratio
  intro ε hε
  have he : 0 < ε/4 := by linarith
  filter_upwards [hm _ he, hnear _ he, hrest _ he] with j ht hnear' hrest' n hn
  have hs := hrest' n hn
  have hh := (hnear' n hn).2
  have hl := (hnear' n hn).1
  have hbase := ht n hn
  rw [abs_le] at hs hh hl hbase ⊢
  constructor <;> linarith

end Erdos66.NearTailGate
