import Submission.SeamUniform
import Submission.SeamRemoteAll
import FormalConjecturesUtil

/-! # From a compressed incidence certificate to an integer set

All pools in this file consist of *actual ordered pairs* of natural numbers. Compression
forgets their names, but never their multiplicities. There is one global random bit per key,
including when several integers have the same key or the same unordered support recurs.
-/

open Filter Finset MeasureTheory AdditiveCombinatorics
open scoped Topology BigOperators unitInterval
noncomputable section
namespace Erdos66.Seam

abbrev RepPair := ℕ × ℕ
variable {V : Type*}

/-- Eligible ordered representations, including the diagonal and both orders. -/
def raw (live : ℕ → Prop) (n : ℕ) : Finset RepPair :=
  open Classical in (antidiagonal n).filter fun z => live z.1 ∧ live z.2

/-- The actual set thinned by a single assignment of bits to keys. -/
def candidate (live : ℕ → Prop) (key : ℕ → V) (ω : V → Bool) : Set ℕ :=
  {a | live a ∧ ω (key a) = true}

variable [DecidableEq V]

/-- The support has size one in the same-key case. -/
def support (key : ℕ → V) : RepPair → Finset V :=
  endsOf (key ∘ Prod.fst) (key ∘ Prod.snd)

def table (key : ℕ → V) (Q : Finset RepPair) : Multiset (Finset V) := Q.val.map (support key)

/-- All same-key pairs, not only pairs with equal integer endpoints. -/
def loops (live : ℕ → Prop) (key : ℕ → V) (n : ℕ) : Finset RepPair :=
  (raw live n).filter fun z => key z.1 = key z.2

lemma support_card_le (key : ℕ → V) (e : RepPair) : (support key e).card ≤ 2 :=
  (card_insert_le ..).trans (by simp)

lemma sumRep_candidate (live : ℕ → Prop) (key : ℕ → V) (ω : V → Bool) (n : ℕ) :
    sumRep (candidate live key ω) n = (kept (support key) (raw live n) ω).card := by
  classical
  rw [sumRep_def]; congr 1; ext e
  simp [candidate,raw,support,endsOf,and_assoc,and_left_comm,and_comm]

/-- Equality of tables transports every additive observable on supports. -/
lemma sum_eq_of_table_eq {key : ℕ → V} {Q T : Finset RepPair} (h : table key Q = table key T)
    {M : Type*} [AddCommMonoid M] (f : Finset V → M) :
    (∑ e ∈ Q, f (support key e)) = ∑ e ∈ T, f (support key e) := by
  simpa only [table, Multiset.map_map, Function.comp_def, Finset.sum_eq_multiset_sum] using
    congrArg (fun t : Multiset (Finset V) => (t.map f).sum) h

lemma mass_eq_of_table_eq {key : ℕ → V} {Q T : Finset RepPair} (h : table key Q = table key T)
    (p : V → I) : mass p (support key) Q = mass p (support key) T :=
  sum_eq_of_table_eq h (fun s => ∏ v ∈ s, (p v : ℝ))

lemma cnt_eq_of_table_eq {key : ℕ → V} {Q T : Finset RepPair} (h : table key Q = table key T)
    (ω : V → Bool) : cnt Q (hit ∘ support key) ω = cnt T (hit ∘ support key) ω := by
  simp only [cnt_apply]; exact sum_eq_of_table_eq h (fun s => (hit s).indicator (fun _ => (1 : ℝ)) ω)

/-- This is an ordinary disjoint partition of *edge names*, not of their key images. Stating
it as a multiset identity makes all four additive decompositions immediate. -/
def OrderedPartition (live : ℕ → Prop) (key : ℕ → V) (G B R : ℕ → Finset RepPair) (n : ℕ) : Prop :=
  (raw live n).val = (G n).val + (B n).val + (R n).val + (loops live key n).val

/-- Weight used by deterministic mean calculations: multiply the probabilities at the two
integer endpoints, even when their keys coincide. This is *not* the true mean on a loop. -/
def pairWeight (p : V → I) (key : ℕ → V) (Q : Finset RepPair) : ℝ :=
  ∑ z ∈ Q, (p (key z.1) : ℝ) * (p (key z.2) : ℝ)

/-- All block hypotheses apply only on the listed representative targets. No common
representative graph coloring, nor injective assignment of edge names to supports, is needed. -/
structure NearControl (key : ℕ → V) (p : V → I) (G B : ℕ → Finset RepPair) where
  block : ℕ → ℕ
  H : ℕ → Finset ℕ
  u : ℕ → ℝ
  block_top : Tendsto block atTop atTop
  scale : ∀ᶠ k : ℕ in atTop, (k : ℝ) ≤ u k
  scale_log : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, u (block n) ≤ c * Real.log n
  entropy : Subexp H u
  cover : ∀ᶠ n in atTop, ∃ i ∈ H (block n),
    table key (G n) = table key (G i) ∧ table key (B n) = table key (B i)
  C : ℕ
  good_degree : ∀ᶠ k in atTop, ∀ i ∈ H k, ∀ v : V,
    ((G i).filter (fun e => v ∈ support key e)).card ≤ C
  D : ℕ → ℕ → ℕ
  bad_degree : ∀ᶠ k in atTop, ∀ i ∈ H k, ∀ v : V,
    ((B i).filter (fun e => v ∈ support key e)).card ≤ D k i
  bad_colors : ∀ η : ℝ, 0 < η → ∀ᶠ k in atTop, ∀ i ∈ H k,
    ((2 * D k i + 1 : ℕ) : ℝ) ≤ Real.exp (η * u k)
  bad_mass : ∀ η : ℝ, 0 < η → ∀ᶠ k in atTop, ∀ i ∈ H k,
    (Real.exp ((2 * D k i + 1 : ℕ) : ℝ) - 1) * mass p (support key) (B i) ≤ η * u k

/-- Inputs on all actual targets for the remote star/matching estimate. Its vertex-count
bound follows from being part of an antidiagonal, and is not a field. -/
structure RemoteControl (key : ℕ → V) (p : V → I) (R : ℕ → Finset RepPair) where
  free : ℕ → V → Finset V
  W : ℕ → ℕ
  H : ℕ → ℕ
  K : ℕ → ℕ
  K_pos : ∀ᶠ n in atTop, 0 < K n
  copies : ∀ᶠ n in atTop, ∀ a b,
    parallelCount (key ∘ Prod.fst) (key ∘ Prod.snd) (R n) a b ≤ W n
  free_card : ∀ᶠ n in atTop, ∀ v ∈ (R n).biUnion (support key), (free n v).card ≤ H n
  remote_mass : ∀ᶠ n in atTop, mass p (support key) (R n) ≤
    Real.exp (-4 * Real.log ((n : ℝ) + 1) / (K n : ℝ))
  neighbor_mass : ∀ᶠ n in atTop, ∀ v ∈ (R n).biUnion (support key),
    (∑ w ∈ nbrs (key ∘ Prod.fst) (key ∘ Prod.snd) (R n) v \ free n v, (p w : ℝ)) ≤
      Real.exp (-4 * Real.log ((n : ℝ) + 1) / (K n : ℝ))
  threshold_small : Tendsto (fun n => (((2 * (2 * W n * (H n + K n)) + 1) * K n : ℕ) : ℝ) /
    Real.log n) atTop (𝓝 0)

/-- The deterministic certificate, common to the good-mean and total-near-weight forms. -/
structure Criterion (live : ℕ → Prop) (key : ℕ → V) (p : V → I) (G B R : ℕ → Finset RepPair) where
  partition : ∀ᶠ n in atTop, OrderedPartition live key G B R n
  near : NearControl key p G B
  remote : RemoteControl key p R
  loops_small : Tendsto (fun n => ((loops live key n).card : ℝ) / Real.log n) atTop (𝓝 0)

/- The good pool: bounded degree instead of a matching. -/
section Colored
variable {E J : Type*}

omit [DecidableEq V] in
/-- Relative-plus-additive version of the matching estimate. The deviation scale is `u + μ`,
not just `u`; this avoids imposing a redundant uniform cap on the mass of representatives. -/
private theorem ae_matching_relative (p : V → I) (S : ℕ → Finset J) (u : ℕ → ℝ)
    (s : ℕ → J → E → Finset V) (q : ℕ → J → Finset E)
    (hscale : ∀ᶠ k : ℕ in atTop, (k : ℝ) ≤ u k) (hS : Subexp S u)
    (hd : ∀ᶠ k in atTop, ∀ i ∈ S k, (q k i : Set E).PairwiseDisjoint (s k i)) :
    ∀ᵐ ω ∂law p, ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ i ∈ S k,
      |cnt (q k i) (hit ∘ s k i) ω - mass p (s k i) (q k i)| ≤
        ε * (u k + mass p (s k i) (q k i)) := by
  let m k i := mass p (s k i) (q k i)
  let Z k i := cnt (q k i) (hit ∘ s k i)
  let Y k i ω := |Z k i ω - m k i| / (u k + m k i) * u k
  have hu : ∀ᶠ k in atTop, 0 < u k := by
    filter_upwards [hscale,eventually_gt_atTop 0] with k hk h0
    exact (Nat.cast_pos.mpr h0).trans_le hk
  have hA : ∀ᵐ ω ∂law p, ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ i ∈ S k, Y k i ω ≤ ε * u k := by
    apply ae_uniform_of_tails S u Y hscale hS
    intro ε he
    let t := min 1 ε
    have ht : 0 < t := lt_min zero_lt_one he
    refine ⟨2,t*ε,by norm_num,mul_pos ht he,?_⟩
    filter_upwards [hd,hu] with k hdk huk i hi
    let a := ε * (u k + m k i)
    have hm : 0 ≤ m k i := mass_nonneg ..
    have hsub : {ω | ε*u k < Y k i ω} ⊆
        {ω | m k i + a ≤ Z k i ω} ∪ {ω | Z k i ω ≤ m k i - a} := by
      intro ω hω
      have h : a < |Z k i ω - m k i| := (lt_div_iff₀ (add_pos_of_pos_of_nonneg huk hm)).mp
        ((mul_lt_mul_iff_left₀ huk).mp hω)
      rcases lt_abs.mp h with H | H
      · exact Or.inl (by change m k i + a ≤ Z k i ω; linarith)
      · exact Or.inr (by change Z k i ω ≤ m k i - a; linarith)
    obtain ⟨h₁,h₂⟩ := matching_deviation p (s k i) (q k i) (hdk i hi) t a ht.le (min_le_left ..)
    have hExp : -t*a + t^2*m k i ≤ -(t*ε)*u k := by
      dsimp only [a]; nlinarith [mul_nonneg (mul_nonneg ht.le (sub_nonneg.mpr (min_le_right 1 ε))) hm]
    calc
      _ ≤ _ := measureReal_mono hsub (measure_ne_top (law p) _)
      _ ≤ _ := measureReal_union_le ..
      _ ≤ _ := add_le_add h₁ h₂
      _ ≤ _ := by grw [Real.exp_le_exp.mpr hExp]; ring_nf; rfl
  filter_upwards [hA] with ω hω ε hε
  filter_upwards [hω ε hε,hu] with k hk huk i hi
  exact (div_le_iff₀ (add_pos_of_pos_of_nonneg huk (mass_nonneg ..))).mp
    ((mul_le_mul_iff_left₀ huk).mp (hk i hi))

/-- Uniform good concentration for bounded incidence degree. `2*C+1` genuine matchings
suffice even for parallel copies indexed by distinct edges, and the coloring can depend on
the entire representative. Neither independence between colors nor a bound on `μ/u` is used. -/
theorem ae_uniform_good_degree (p : V → I) (S : ℕ → Finset J) (u : ℕ → ℝ)
    (s : ℕ → J → E → Finset V) (q : ℕ → J → Finset E) (C : ℕ)
    (hscale : ∀ᶠ k : ℕ in atTop, (k : ℝ) ≤ u k) (hS : Subexp S u)
    (hend : ∀ᶠ k in atTop, ∀ i ∈ S k, ∀ e ∈ q k i, (s k i e).card ≤ 2)
    (hdeg : ∀ᶠ k in atTop, ∀ i ∈ S k, ∀ v, ((q k i).filter (fun e => v ∈ s k i e)).card ≤ C) :
    ∀ᵐ ω ∂law p, ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ i ∈ S k,
      |cnt (q k i) (hit ∘ s k i) ω - mass p (s k i) (q k i)| ≤
        ε * (u k + mass p (s k i) (q k i)) := by
  classical
  let d := 2*C+1
  let OK k i (c : E → ℕ) := (∀ e ∈ q k i, c e < d) ∧
    ∀ j, (((q k i).filter (fun e => c e = j) : Finset E) : Set E).PairwiseDisjoint (s k i)
  let col k i := Classical.epsilon (OK k i)
  have hc : ∀ᶠ k in atTop, ∀ i ∈ S k, OK k i (col k i) := by
    filter_upwards [hend,hdeg] with k hk hk' i hi
    exact Classical.epsilon_spec (p := OK k i) (incidence_coloring _ _ C (hk i hi) (hk' i hi))
  let Q j k i := (q k i).filter fun e => col k i e = j
  let err ω k i T := cnt T (hit ∘ s k i) ω - mass p (s k i) T
  have hA : ∀ᵐ ω ∂law p, ∀ j : ℕ, ∀ η : ℝ, 0 < η → ∀ᶠ k in atTop, ∀ i ∈ S k,
      |err ω k i (Q j k i)| ≤ η * (u k + mass p (s k i) (Q j k i)) :=
    ae_all_iff.mpr fun j => ae_matching_relative p S u s (Q j) hscale hS
      (hc.mono fun k hk i hi => (hk i hi).2 j)
  filter_upwards [hA] with ω hω ε hε
  have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  let η := ε / (d : ℝ)
  have hη : 0 < η := div_pos hε hd
  have hall := (eventually_all_finite (range d).finite_toSet).mpr fun j _ => hω j η hη
  filter_upwards [hc,hall] with k hk h i hi
  have maps := fun e he => mem_range.mpr ((hk i hi).1 e he)
  have hcnt : ∑ j ∈ range d, cnt (Q j k i) (hit ∘ s k i) ω = cnt (q k i) (hit ∘ s k i) ω := by
    simp only [cnt_apply,Q]; exact sum_fiberwise_of_maps_to maps _
  have hm : ∑ j ∈ range d, mass p (s k i) (Q j k i) = mass p (s k i) (q k i) :=
    sum_fiberwise_of_maps_to maps _
  calc
    _ = |∑ j ∈ range d, err ω k i (Q j k i)| := by
      simp only [err,sum_sub_distrib,hcnt,hm]
    _ ≤ _ := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ range d, η * (u k + mass p (s k i) (q k i)) := by
      apply sum_le_sum; intro j hj
      exact (h j hj i hi).trans (mul_le_mul_of_nonneg_left
        (add_le_add_right (mass_mono p (s k i) (filter_subset _ _)) _) hη.le)
    _ = _ := by simp only [sum_const,card_range,nsmul_eq_mul,η]; field_simp
end Colored

section Transfer
variable {live : ℕ → Prop} {key : ℕ → V} {p : V → I} {G B R : ℕ → Finset RepPair}

private lemma log_nat_pos : ∀ᶠ n : ℕ in atTop, 0 < Real.log (n : ℝ) := by
  filter_upwards [eventually_gt_atTop 1] with n hn
  exact Real.log_pos (by exact_mod_cast hn)

/-- Convert uniform tolerance estimates with a one-sided scale comparison into a limit. -/
private lemma div_log_zero {f s : ℕ → ℝ}
    (hs : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, s n ≤ c * Real.log n)
    (hf : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, |f n| ≤ η * s n) :
    Tendsto (fun n => f n / Real.log n) atTop (𝓝 0) := by
  obtain ⟨c,hc,h⟩ := hs
  rw [Metric.tendsto_nhds]; intro ε hε
  let η := ε/(2*c)
  have hη : 0 < η := by dsimp [η]; positivity
  filter_upwards [hf η hη,h,log_nat_pos] with n hfn hsn hn
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hn]
  calc _ ≤ η*c := (div_le_iff₀ hn).mpr (hfn.trans ((mul_le_mul_of_nonneg_left hsn hη.le).trans_eq
          (mul_assoc ..).symm))
       _ = ε/2 := by dsimp [η]; field_simp
       _ < ε := half_lt_self hε

/-- Representatives control the actual good count in the `log n` normalization. -/
theorem NearControl.ae_good (N : NearControl key p G B)
    (mean : Tendsto (fun n => mass p (support key) (G n) / Real.log n) atTop (𝓝 1)) :
    ∀ᵐ ω ∂law p, Tendsto (fun n => cnt (G n) (hit ∘ support key) ω / Real.log n) atTop (𝓝 1) := by
  have ha := ae_uniform_good_degree p N.H N.u (fun _ _ => support key) (fun _ i => G i) N.C
    N.scale N.entropy (.of_forall fun _ _ _ e _ => support_card_le key e) N.good_degree
  obtain ⟨c,hc,hc'⟩ := N.scale_log
  have hs : ∀ᶠ n in atTop, N.u (N.block n) + mass p (support key) (G n) ≤ (c+2) * Real.log n := by
    filter_upwards [hc', log_nat_pos, mean.eventually_lt_const (by norm_num : (1:ℝ) < 2)] with n hu hn hm
    linarith [(div_lt_iff₀ hn).mp hm]
  filter_upwards [ha] with ω hω
  have he : Tendsto (fun n => (cnt (G n) (hit ∘ support key) ω - mass p (support key) (G n)) /
      Real.log n) atTop (𝓝 0) := by
    apply div_log_zero ⟨c+2,by linarith,hs⟩
    intro η hη
    filter_upwards [N.block_top.eventually (hω η hη),N.cover] with n hn hcov
    obtain ⟨i,hi,hg,_⟩ := hcov
    rw [cnt_eq_of_table_eq hg ω,mass_eq_of_table_eq hg p]; exact hn i hi
  simpa only [sub_div,sub_add_cancel,zero_add] using he.add mean

private theorem NearControl.bad_transfer (N : NearControl key p G B) (f : Finset RepPair → ℝ)
    (hf : ∀ Q, 0 ≤ f Q) (ht : ∀ {Q T}, table key Q = table key T → f Q = f T)
    (hb : ∀ η : ℝ, 0 < η → ∀ᶠ k in atTop, ∀ i ∈ N.H k, f (B i) ≤ η * N.u k) :
    Tendsto (fun n => f (B n) / Real.log n) atTop (𝓝 0) := by
  apply div_log_zero N.scale_log; intro η hη
  filter_upwards [N.block_top.eventually (hb η hη), N.cover] with n hn hcov
  obtain ⟨i,hi,_,hb'⟩ := hcov
  rw [abs_of_nonneg (hf _), ht hb']; exact hn i hi

/-- Selected rare count, without independence between colors or between blocks. -/
theorem NearControl.ae_bad (N : NearControl key p G B) :
    ∀ᵐ ω ∂law p, Tendsto (fun n => cnt (B n) (hit ∘ support key) ω / Real.log n) atTop (𝓝 0) := by
  have ha := ae_uniform_rare p N.H N.u (fun _ _ => support key) (fun _ i => B i) N.D
    N.scale N.entropy (.of_forall fun _ _ _ e _ => support_card_le key e) N.bad_degree N.bad_colors N.bad_mass
  filter_upwards [ha] with ω hω
  exact N.bad_transfer (fun Q => cnt Q (hit ∘ support key) ω)
    (fun Q => by rw [cnt_eq_card_kept]; positivity) (fun h => cnt_eq_of_table_eq h ω) hω

/-- The rare-tail input already implies the needed *deterministic* small mean. -/
theorem NearControl.bad_mass_small (N : NearControl key p G B) :
    Tendsto (fun n => mass p (support key) (B n) / Real.log n) atTop (𝓝 0) := by
  apply N.bad_transfer (mass p (support key)) (fun Q => mass_nonneg ..) (fun h => mass_eq_of_table_eq h p)
  intro η hη
  filter_upwards [N.bad_mass η hη] with k hk i hi
  apply le_trans _ (hk i hi)
  apply le_mul_of_one_le_left (mass_nonneg ..)
  have h : (1:ℝ) ≤ ((2 * N.D k i + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.le_add_left 1 _)
  linarith [Real.add_one_le_exp ((2 * N.D k i + 1 : ℕ) : ℝ)]

lemma OrderedPartition.remote_subset {n : ℕ} (h : OrderedPartition live key G B R n) :
    R n ⊆ antidiagonal n := by
  classical
  intro e he
  apply filter_subset (fun e : RepPair => live e.1 ∧ live e.2) (antidiagonal n)
  change e ∈ (raw live n).val
  rw [h]; simp only [Multiset.mem_add,mem_val]; tauto

/-- The vertex test in `ae_remote_free` costs no incidence/geometry assumption. -/
lemma vertices_le_of_antidiagonal {Q : Finset RepPair} {n : ℕ} (key : ℕ → V) (h : Q ⊆ antidiagonal n) :
    (Q.biUnion (support key)).card ≤ 2*(n+1) := by
  have hc := (card_le_card h).trans_eq (Nat.card_antidiagonal n)
  calc _ ≤ ∑ _e ∈ Q, 2 := card_biUnion_le.trans (sum_le_sum fun e _ => support_card_le key e)
       _ ≤ _ := by simp; omega

private theorem count_small_of_card_bound (Q : ℕ → Finset RepPair) (key : ℕ → V) (ω : V → Bool)
    (T : ℕ → ℕ) (h : ∀ᶠ n in atTop, (kept (support key) (Q n) ω).card ≤ T n)
    (ht : Tendsto (fun n => (T n : ℝ) / Real.log n) atTop (𝓝 0)) :
    Tendsto (fun n => cnt (Q n) (hit ∘ support key) ω / Real.log n) atTop (𝓝 0) := by
  simp_rw [cnt_eq_card_kept]
  apply squeeze_zero' _ _ ht
  · filter_upwards [log_nat_pos] with n hn; positivity
  · filter_upwards [log_nat_pos,h] with n hn hb
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hb) hn.le

theorem RemoteControl.ae_remote (F : RemoteControl key p R) (hR : ∀ᶠ n in atTop, R n ⊆ antidiagonal n) :
    ∀ᵐ ω ∂law p, Tendsto (fun n => cnt (R n) (hit ∘ support key) ω / Real.log n) atTop (𝓝 0) := by
  have ha := ae_remote_free p (fun _ => key ∘ Prod.fst) (fun _ => key ∘ Prod.snd) R
    F.free F.W F.H F.K F.K_pos F.copies F.free_card (hR.mono fun _ hn => vertices_le_of_antidiagonal key hn)
    F.remote_mass F.neighbor_mass
  filter_upwards [ha] with ω hω
  exact count_small_of_card_bound R key ω _ (hω.mono fun _ h => h.le) F.threshold_small

/-- Constructor from an ordinary disjoint-union decomposition. -/
theorem OrderedPartition.of_union {n : ℕ}
    (h : raw live n = G n ∪ B n ∪ R n ∪ loops live key n)
    (h₁ : Disjoint (G n) (B n)) (h₂ : Disjoint (G n ∪ B n) (R n))
    (h₃ : Disjoint (G n ∪ B n ∪ R n) (loops live key n)) : OrderedPartition live key G B R n := by
  unfold OrderedPartition
  rw [h,← disjUnion_eq_union _ _ h₃,disjUnion_val,← disjUnion_eq_union _ _ h₂,disjUnion_val,
    ← disjUnion_eq_union _ _ h₁,disjUnion_val]

private lemma OrderedPartition.split_cnt {n : ℕ} (h : OrderedPartition live key G B R n) (ω : V → Bool) :
    cnt (raw live n) (hit ∘ support key) ω = cnt (G n) (hit ∘ support key) ω +
      cnt (B n) (hit ∘ support key) ω + cnt (R n) (hit ∘ support key) ω +
        cnt (loops live key n) (hit ∘ support key) ω := by
  unfold OrderedPartition at h
  simp only [cnt_apply,sum_eq_multiset_sum,h,Multiset.map_add,Multiset.sum_add]

/-- The actual thinned set has the claimed ordered representation asymptotic almost surely. -/
theorem Criterion.ae_sumRep (C : Criterion live key p G B R)
    (mean : Tendsto (fun n => mass p (support key) (G n) / Real.log n) atTop (𝓝 1)) :
    ∀ᵐ ω ∂law p, Tendsto (fun n => (sumRep (candidate live key ω) n : ℝ) / Real.log n) atTop (𝓝 1) := by
  classical
  filter_upwards [C.near.ae_good mean, C.near.ae_bad,
    C.remote.ae_remote (C.partition.mono fun _ hn => hn.remote_subset)] with ω hg hb hr
  have hl := count_small_of_card_bound (loops live key) key ω _
    (.of_forall fun n => card_filter_le (loops live key n) _) C.loops_small
  have hsum := ((hg.add hb).add hr).add hl
  simp only [add_zero] at hsum
  apply Tendsto.congr' _ hsum
  filter_upwards [C.partition] with n hn
  rw [sumRep_candidate, ← cnt_eq_card_kept, hn.split_cnt]; ring

/-- Deterministic sufficiency theorem. No random object occurs in the conclusion. -/
theorem Criterion.exists_set (C : Criterion live key p G B R)
    (mean : Tendsto (fun n => mass p (support key) (G n) / Real.log n) atTop (𝓝 1)) :
    ∃ A : Set ℕ, Tendsto (fun n => (sumRep A n : ℝ) / Real.log n) atTop (𝓝 1) := by
  obtain ⟨ω,hω⟩ := (C.ae_sumRep mean).exists
  exact ⟨candidate live key ω,hω⟩

/-- The support product agrees with the independent-endpoint weight off same-key pairs. -/
lemma pairWeight_eq_mass (p : V → I) (key : ℕ → V) (Q : Finset RepPair)
    (off : ∀ z ∈ Q, key z.1 ≠ key z.2) : pairWeight p key Q = mass p (support key) Q := by
  apply sum_congr rfl; intro z hz; simp [support,endsOf,off z hz]

omit [DecidableEq V] in
lemma pairWeight_le_card (p : V → I) (key : ℕ → V) (Q : Finset RepPair) :
    pairWeight p key Q ≤ (Q.card : ℝ) := by
  apply (Q.sum_le_card_nsmul _ (1:ℝ) ?_).trans_eq (by simp)
  intro z _; simpa using mul_le_mul (p (key z.1)).2.2 (p (key z.2)).2.2 (p _).2.1 zero_le_one

private lemma OrderedPartition.off_loops {n : ℕ} (h : OrderedPartition live key G B R n)
    {e : RepPair} (he : e ∈ G n ∨ e ∈ B n) : key e.1 ≠ key e.2 := by
  intro eq
  have he' : e ∈ (G n).val + (B n).val + (R n).val := by simp [Multiset.mem_add,he]
  have hin : e ∈ (raw live n).val := by rw [h]; exact Multiset.mem_add.mpr (Or.inl he')
  have hd := (raw live n).nodup
  rw [h] at hd
  apply Multiset.disjoint_left.mp (Multiset.disjoint_of_nodup_add hd) he'
  change e ∈ (raw live n).filter _
  exact mem_filter.mpr ⟨hin,eq⟩

/-- Convert the total near independent-endpoint weight into true nonloop masses and the
residual loop weight. There is no fictitious `p(v)^2` in either probabilistic mass. -/
theorem OrderedPartition.near_weight_eq {n : ℕ} (h : OrderedPartition live key G B R n) (p : V → I) :
    pairWeight p key (raw live n \ R n) = mass p (support key) (G n) + mass p (support key) (B n) +
      pairWeight p key (loops live key n) := by
  have hval : (raw live n \ R n).val = (G n).val + (B n).val + (loops live key n).val := by
    rw [sdiff_val,h,add_right_comm ((G n).val + (B n).val) (R n).val, Multiset.add_sub_cancel_right]
  rw [← pairWeight_eq_mass p key (G n) (fun _ he => h.off_loops (.inl he)),
      ← pairWeight_eq_mass p key (B n) (fun _ he => h.off_loops (.inr he))]
  simp only [pairWeight,sum_eq_multiset_sum,hval,Multiset.map_add,Multiset.sum_add]

/-- It suffices to normalize the *whole near* endpoint-product weight, loops included.
The rare first-moment hypothesis and the deterministic loop-cardinality test pay for all losses. -/
theorem Criterion.good_mean_of_near_weight (C : Criterion live key p G B R)
    (mean : Tendsto (fun n => pairWeight p key (raw live n \ R n) / Real.log n) atTop (𝓝 1)) :
    Tendsto (fun n => mass p (support key) (G n) / Real.log n) atTop (𝓝 1) := by
  have hl : Tendsto (fun n => pairWeight p key (loops live key n) / Real.log n) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ C.loops_small
    · filter_upwards [log_nat_pos] with n hn
      exact div_nonneg (sum_nonneg (fun _ _ => mul_nonneg (p _).2.1 (p _).2.1)) hn.le
    · filter_upwards [log_nat_pos] with n hn; exact div_le_div_of_nonneg_right (pairWeight_le_card ..) hn.le
  have hh := (mean.sub C.near.bad_mass_small).sub hl
  simp only [sub_zero] at hh
  apply Tendsto.congr' _ hh
  filter_upwards [C.partition] with n hn
  rw [hn.near_weight_eq]; ring

theorem Criterion.exists_set_of_near_weight (C : Criterion live key p G B R)
    (mean : Tendsto (fun n => pairWeight p key (raw live n \ R n) / Real.log n) atTop (𝓝 1)) :
    ∃ A : Set ℕ, Tendsto (fun n => (sumRep A n : ℝ) / Real.log n) atTop (𝓝 1) :=
  C.exists_set (C.good_mean_of_near_weight mean)

end Transfer
end Erdos66.Seam
