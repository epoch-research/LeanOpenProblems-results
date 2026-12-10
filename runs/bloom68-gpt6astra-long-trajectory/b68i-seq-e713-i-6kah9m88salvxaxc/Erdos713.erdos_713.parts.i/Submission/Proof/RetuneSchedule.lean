import Submission.Proof.RetuneBalanced
import Submission.Proof.RetuneParameters
import Submission.Proof.SingleWeakWeighted
import Mathlib.Data.Nat.Find

/-! R134 parameter order: R=m FIRST, obtain u* from the kernel SINGLE-weak
law, set u=min(1/m,u*), compute K, then choose all uniform order cutoffs.
No relation m≫K or m≫log n is used or asserted. -/
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace Retune713
open Finset SimpleGraph Filter
open scoped Classical Topology
universe u
attribute [local instance] Classical.propDecidable
noncomputable section

def WeakLaw (D k R ε u₀ : ℝ) (N : ℕ) : Prop :=
  ∀ (V : Type u) [Fintype V] (G : SimpleGraph V), N ≤ Fintype.card V →
    (∀ x, (G.degree x:ℝ) ≤ D*Real.sqrt (Fintype.card V)) → F160.graph.Free G →
    ∀ (B : Set (Sym2 V)) (t : Sym2 V → ℝ),
      (∀ e ∈ G.edgeFinset, 0 ≤ t e) → (∀ e ∈ G.edgeFinset, t e ≤ 1) →
      SingleWeak.OffBMesocap G B (u₀*Real.sqrt (Fintype.card V)) →
      SingleWeak.singleMass G t B R (k/Real.sqrt (Fintype.card V)) ≤ ε*scale (Fintype.card V)

/-- An output of the fixed-R kernel theorem, chosen before K or cleanup. -/
structure WeakChoice (D σ₀ k : ℝ) (m : ℕ) where
  uStar : ℝ
  positive : 0 < uStar
  Nweak : ℕ
  law : 320 ≤ m → WeakLaw.{u} D k m (sigma σ₀/(m:ℝ)) uStar Nweak

namespace WeakChoice
variable {D σ₀ k : ℝ} {m : ℕ} (W : WeakChoice.{u} D σ₀ k m)

def cap : ℝ := min (1/(m:ℝ)) W.uStar

theorem cap_pos (hm : 320 ≤ m) : 0 < W.cap := by
  have hp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  exact lt_min (by positivity) W.positive

theorem cap_le_index : W.cap ≤ 1/(m:ℝ) := min_le_left _ _
theorem cap_le_single : W.cap ≤ W.uStar := min_le_right _ _

end WeakChoice

theorem exists_weakChoice (D σ₀ k : ℝ) (hD : 0 < D) (hσ : 0 < σ₀) (hk : 0 < k) (m : ℕ) :
    Nonempty (WeakChoice.{u} D σ₀ k m) := by
  by_cases hm : 320 ≤ m
  · have hp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    obtain ⟨u₀,hu,N,hN,hlaw⟩ := SingleWeak.weighted_product_single_weak_on_edges.{u}
      D k (m:ℝ) (sigma σ₀/(m:ℝ)) hD hk (by dsimp [sigma]; positivity)
    refine ⟨⟨u₀,hu,N,?_⟩⟩
    intro _ V _ G hn hd hf B t h0 h1 hc
    simpa only [scale,mul_assoc] using hlaw V G hn hd hf B t h0 h1 hc
  · exact ⟨⟨1,by norm_num,0,fun h => (hm h).elim⟩⟩

def growthBase (D u₀ : ℝ) (m : ℕ) : ℕ := K D u₀+m+2

def ScaleGuards (D σ₀ k : ℝ) (m : ℕ) (W : WeakChoice.{u} D σ₀ k m) (n : ℕ) : Prop :=
  (K D W.cap+1:ℕ)/W.cap ≤ Real.sqrt (n:ℝ) ∧
  174*((K D W.cap).choose 71:ℝ) ≤ σ₀*Real.sqrt (n:ℝ) ∧
  starCutoff.{u} (K D W.cap) D (σ₀/8) ≤ n ∧ W.Nweak ≤ n ∧
  (growthBase D W.cap m)^m ≤ n ∧
  2*(m:ℝ) ≤ highThreshold n ∧ highError D σ₀ k n ≤ 1/(m:ℝ)

/-- ALL order guards are imposed after the weak mesocap and star cutoff. -/
theorem fixed_cutoff (D σ₀ k : ℝ) (hσ : 0 < σ₀) (m : ℕ) (hm : 320 ≤ m)
    (W : WeakChoice.{u} D σ₀ k m) :
    ∃ N : ℕ, 1 ≤ N ∧ m ≤ N ∧ ∀ n, N ≤ n → ScaleGuards D σ₀ k m W n := by
  have hp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have ht : Tendsto (fun n : ℕ => Real.sqrt (n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h1 := ht.eventually (eventually_ge_atTop ((K D W.cap+1:ℕ)/W.cap))
  have h2 := ht.eventually (eventually_ge_atTop (174*((K D W.cap).choose 71:ℝ)/σ₀))
  have hH : Tendsto highThreshold atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2-1/568)).comp tendsto_natCast_atTop_atTop
  have h3 := hH.eventually (eventually_ge_atTop (2*(m:ℝ)))
  have h4 := (highError_tendsto D σ₀ k).eventually
    (eventually_lt_nhds (show (0:ℝ) < 1/(m:ℝ) by positivity))
  have hall : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ m ≤ n ∧ ScaleGuards D σ₀ k m W n := by
    filter_upwards [h1,h2,h3,h4,eventually_ge_atTop (1:ℕ),eventually_ge_atTop m,
      eventually_ge_atTop (starCutoff.{u} (K D W.cap) D (σ₀/8)),
      eventually_ge_atTop W.Nweak,eventually_ge_atTop ((growthBase D W.cap m)^m)]
      with n hn1 hn2 hn3 hn4 hnp hnm hns hnw hng
    exact ⟨hnp,hnm,hn1,by simpa only [mul_comm] using (div_le_iff₀ hσ).mp hn2,
      hns,hnw,hng,hn3,hn4.le⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 hall
  exact ⟨N,(hN N le_rfl).1,(hN N le_rfl).2.1,fun n hn => (hN n hn).2.2⟩

/-- One host-independent increasing schedule, independent even of original M. -/
structure Schedule (D σ₀ k : ℝ) where
  choice : ∀ m, WeakChoice.{u} D σ₀ k m
  N : ℕ → ℕ
  strict : StrictMono N
  le_N : ∀ m, m ≤ N m
  guards : ∀ m, 320 ≤ m → ∀ n, N m ≤ n → ScaleGuards D σ₀ k m (choice m) n

theorem exists_schedule (D σ₀ k : ℝ) (hD : 0 < D) (hσ : 0 < σ₀) (hk : 0 < k) :
    Nonempty (Schedule.{u} D σ₀ k) := by
  let W : ∀ m, WeakChoice.{u} D σ₀ k m := fun m =>
    Classical.choice (exists_weakChoice.{u} D σ₀ k hD hσ hk m)
  have hc : ∀ m : ℕ, ∃ N : ℕ, 320 ≤ m →
      1 ≤ N ∧ m ≤ N ∧ ∀ n, N ≤ n → ScaleGuards D σ₀ k m (W m) n := by
    intro m
    by_cases hm : 320 ≤ m
    · obtain ⟨N,hN⟩ := fixed_cutoff D σ₀ k hσ m hm (W m)
      exact ⟨N,fun _ => hN⟩
    · exact ⟨0,fun h => (hm h).elim⟩
  choose c hc using hc
  let N : ℕ → ℕ := fun m => m + ∑ i ∈ range (m+1), c i
  have hN (m : ℕ) : c m ≤ N m := by
    have h := single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_self m))
    change c m ≤ ∑ i ∈ range (m+1), c i at h
    exact h.trans (Nat.le_add_left _ _)
  have hstrict : StrictMono N := strictMono_nat_of_lt_succ (fun m => by
    dsimp [N]; rw [sum_range_succ (f := c) (m+1)]; omega)
  exact ⟨⟨W,N,hstrict,fun m => by dsimp [N]; omega,
    fun m hm n hn => (hc m hm).2.2 n ((hN m).trans hn)⟩⟩

namespace Schedule
variable {D σ₀ k : ℝ} (T : Schedule.{u} D σ₀ k)

abbrev cap (m : ℕ) : ℝ := (T.choice m).cap

def index (n : ℕ) : ℕ := Nat.findGreatest (fun m => T.N m ≤ n) n

theorem le_index {m n : ℕ} (h : T.N m ≤ n) : m ≤ T.index n :=
  Nat.le_findGreatest ((T.le_N m).trans h) h

theorem index_le (n : ℕ) : T.index n ≤ n := Nat.findGreatest_le n

theorem index_spec {n : ℕ} (hn : T.N 320 ≤ n) : T.N (T.index n) ≤ n :=
  Nat.findGreatest_spec (P := fun m => T.N m ≤ n) ((T.le_N 320).trans hn) hn

theorem index_positive {n : ℕ} (hn : T.N 320 ≤ n) : 320 ≤ T.index n := T.le_index hn

theorem index_maximal {m n : ℕ} (hm : T.index n < m) : n < T.N m := by
  by_contra h
  exact (not_le_of_gt hm) (T.le_index (le_of_not_gt h))

theorem index_tendsto : Tendsto T.index atTop atTop := by
  apply tendsto_atTop.2
  intro m
  filter_upwards [eventually_ge_atTop (T.N m)] with n hn
  exact T.le_index hn

theorem index_cast_tendsto : Tendsto (fun n => (T.index n:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp T.index_tendsto

/-- Optional power guard, not a width/global-degree comparison. -/
theorem subpower (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (K D (T.cap (T.index n))+1:ℕ) ≤ (n:ℝ)^ε ∧ (T.index n:ℝ) ≤ (n:ℝ)^ε := by
  have hi := T.index_cast_tendsto.inv_tendsto_atTop
  have he := hi.eventually (eventually_lt_nhds hε)
  filter_upwards [eventually_ge_atTop (T.N 320),he] with n hn hi
  have hm := T.index_positive hn
  have hp : (0:ℝ) < T.index n := by exact_mod_cast (show 0 < T.index n by omega)
  have hn1 : 1 ≤ n := (by have := T.le_N 320; omega : 1 ≤ T.N 320).trans hn
  have hg := T.guards _ hm n (T.index_spec hn)
  have hpow : (growthBase D (T.cap (T.index n)) (T.index n))^(T.index n) ≤ n := hg.2.2.2.2.1
  have hpowR : (growthBase D (T.cap (T.index n)) (T.index n):ℝ)^(T.index n:ℝ) ≤ (n:ℝ) := by
    rw [Real.rpow_natCast]; exact_mod_cast hpow
  have hroot := (Real.le_rpow_inv_iff_of_pos
    (Nat.cast_nonneg (growthBase D (T.cap (T.index n)) (T.index n))) (Nat.cast_nonneg n) hp).2 hpowR
  have hbase : (growthBase D (T.cap (T.index n)) (T.index n):ℝ) ≤ (n:ℝ)^ε := hroot.trans
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) hi.le)
  constructor
  · exact (Nat.cast_le.mpr (by dsimp [growthBase]; omega)).trans hbase
  · exact (Nat.cast_le.mpr (by dsimp [growthBase]; omega)).trans hbase

def rootEnvelope (n : ℕ) : ℝ := k/(T.index n:ℝ)
def betaEnvelope (n : ℕ) : ℝ := T.rootEnvelope n/theta D σ₀

theorem rootEnvelope_tendsto : Tendsto T.rootEnvelope atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop T.index_cast_tendsto

theorem betaEnvelope_tendsto : Tendsto T.betaEnvelope atTop (𝓝 0) := by
  change Tendsto (fun n => T.rootEnvelope n/theta D σ₀) atTop (𝓝 0)
  simpa only [zero_div] using T.rootEnvelope_tendsto.div_const (theta D σ₀)

theorem cap_tendsto : Tendsto (fun n => T.cap (T.index n)) atTop (𝓝 0) := by
  apply squeeze_zero' _ _ (tendsto_const_nhds.div_atTop T.index_cast_tendsto :
    Tendsto (fun n => 1/(T.index n:ℝ)) atTop (𝓝 0))
  · filter_upwards [eventually_ge_atTop (T.N 320)] with n hn
    exact ((T.choice _).cap_pos (T.index_positive hn)).le
  · exact Filter.Eventually.of_forall (fun n => (T.choice _).cap_le_index)

/-- The SAME original M is feasible at the explicit index ceil(kM/2). -/
theorem funds_of_index (M : ℝ) (hM : 0 < M) (hk : 0 < k) {n : ℕ}
    (hn : T.N 320 ≤ n) (hm : ⌈k*M/2⌉₊ ≤ T.index n) :
    k*T.cap (T.index n)/2 ≤ 1/M := by
  have hj : (0:ℝ) < T.index n := by
    exact_mod_cast (show 0 < T.index n by have := T.index_positive hn; omega)
  have hkm : k*M/2 ≤ (T.index n:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hm)
  calc
    _ ≤ k*(1/(T.index n:ℝ))/2 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (T.choice _).cap_le_index hk.le) (by norm_num)
    _ = k/(2*(T.index n:ℝ)) := by ring
    _ ≤ 1/M := (div_le_div_iff₀ (by positivity) hM).2 (by linarith)

end Schedule

namespace Normalization
variable {V : Type u} [Fintype V] {J : SimpleGraph V} {v : Balance713.SquareWeight J}
    {D σ₀ k u₀ : ℝ} (O : Normalization J v D σ₀ k u₀)

/-- Once-counted actual weight with AT LEAST ONE small diagonal. -/
def singleMass (R : ℝ) : ℝ :=
  ∑ q ∈ SingleWeak.singleSquares O.host O.residual.factor ((frozen J u₀).edgeFinset : Set (Sym2 V)) R,
    O.pack.weight q

theorem singleMass_eq (R : ℝ) : O.singleMass R =
    SingleWeak.singleMass O.host O.residual.factor ((frozen J u₀).edgeFinset : Set (Sym2 V)) R
      (k/Real.sqrt (Fintype.card V)) := by
  apply sum_congr rfl
  intro q hq
  have h := mem_filter.mp hq
  exact product_weak O.residual ((Gibbs713.mem_allowedSquares _ _ _).mpr
    ⟨h.1,(avoids_weak _ _).mpr h.2.1⟩)

end Normalization

/-- Applies the kernel SINGLE-weak law to the actually computed product. -/
theorem scheduled_single_bound {V : Type u} [Fintype V] {D σ₀ k : ℝ}
    (T : Schedule.{u} D σ₀ k) {J : SimpleGraph V} {v : Balance713.SquareWeight J}
    {a : Sym2 V → ℝ} (I : Input J v D σ₀ k a) (hσ : 0 < σ₀)
    (hn : T.N 320 ≤ Fintype.card V)
    (O : Normalization J v D σ₀ k (T.cap (T.index (Fintype.card V)))) :
    O.singleMass (T.index (Fintype.card V)) / O.pack.mass ≤ 1/(T.index (Fintype.card V):ℝ) := by
  let n := Fintype.card V
  have hm : 320 ≤ T.index n := T.index_positive hn
  have hp : (0:ℝ) < T.index n := by exact_mod_cast (show 0 < T.index n by omega)
  have hnp : 0 < n := lt_of_lt_of_le (by have := T.le_N 320; omega : 0 < T.N 320) hn
  have hmass : 0 < O.pack.mass := lt_of_lt_of_le
    (by dsimp [sigma,scale]; positivity : 0 < sigma σ₀*scale n) O.mass
  have hg := T.guards _ hm n (T.index_spec hn)
  have hc : SingleWeak.OffBMesocap O.host ((frozen J (T.cap (T.index n))).edgeFinset : Set (Sym2 V))
      ((T.choice (T.index n)).uStar*Real.sqrt (Fintype.card V)) := by
    intro x y hne hB
    rw [← pairCodeg_eq]
    exact (off_frozen_codegree_real O.host_le _ x y hne hB).le.trans
      (mul_le_mul_of_nonneg_right (T.choice _).cap_le_single (Real.sqrt_nonneg _))
  have h := (T.choice (T.index n)).law hm V O.host hg.2.2.2.1 (O.degree I) (O.free I.free)
    ((frozen J (T.cap (T.index n))).edgeFinset : Set (Sym2 V)) O.residual.factor
    (fun e _ => (O.residual.factor_pos e).le) (fun e _ => O.residual.factor_le_one e) hc
  rw [← O.singleMass_eq] at h
  apply (div_le_iff₀ hmass).2
  have hm' := div_le_div_of_nonneg_right O.mass hp.le
  calc
    _ ≤ (sigma σ₀/(T.index n:ℝ))*scale n := h
    _ = (sigma σ₀*scale n)/(T.index n:ℝ) := by ring
    _ ≤ O.pack.mass/(T.index n:ℝ) := hm'
    _ = _ := by ring

/-- Uniform actual construction, with no supplied star cut, Gibbs/product,
pruning witness, weak output, or same-M fund witness. -/
theorem uniform_retuning (D σ₀ : ℝ) (hD : 0 < D) (hσ : 0 < σ₀)
    (M : ℝ) (hM : 0 < M) (k : ℝ) (hk : 0 < k) :
    ∃ T : Schedule.{u} D σ₀ k, ∃ N : ℕ, T.N 320 ≤ N ∧
      ∀ (V : Type u) [Fintype V] (J : SimpleGraph V) (v : Balance713.SquareWeight J)
        (a : Sym2 V → ℝ), N ≤ Fintype.card V → Input J v D σ₀ k a →
      ∃ O : Normalization J v D σ₀ k (T.cap (T.index (Fintype.card V))),
        ∃ F : Balance713.FundedPack O.host (k/Real.sqrt (Fintype.card V)) M,
          F.pack = O.pack ∧ (∀ p y, F.mu (p,y) = O.pack.q p y/2) ∧ F.Tight ∧
          (∀ e, Balance713.activity F.pack F.mu e = 2*O.pack.edgeLoad e) ∧
          (∀ e, Balance713.activity F.pack F.mu e ≤ a e) ∧
          O.singleMass (T.index (Fintype.card V))/O.pack.mass ≤ 1/(T.index (Fintype.card V):ℝ) ∧
          O.pack.beta ≤ T.betaEnvelope (Fintype.card V) := by
  obtain ⟨T⟩ := exists_schedule.{u} D σ₀ k hD hσ hk
  let m₀ := max 320 ⌈k*M/2⌉₊
  refine ⟨T,T.N m₀,T.strict.monotone (le_max_left _ _),?_⟩
  intro V _ J v a hn I
  have hn1 : T.N 320 ≤ Fintype.card V := (T.strict.monotone (le_max_left _ _)).trans hn
  have hm := T.index_positive hn1
  have hnp : 0 < Fintype.card V := lt_of_lt_of_le (by have := T.le_N 320; omega) hn1
  have hg := T.guards _ hm _ (T.index_spec hn1)
  have hu := (T.choice _).cap_pos hm
  obtain ⟨O⟩ := exists_normalization J v I hD hσ hk hu hg.1 hg.2.1 hg.2.2.1
  have hfund := T.funds_of_index M hM hk hn1 ((le_max_right _ _).trans (T.le_index hn))
  let F := O.funded I M hk hnp hu hfund
  refine ⟨O,F,rfl,fun _ _ => rfl,O.pack.balanced_tight,O.pack.balanced_activity,
    O.original_activity I.activity,scheduled_single_bound T I hσ hn1 O,?_⟩
  have hb := O.beta_bound hD hσ hk hnp hu
  apply hb.trans
  apply div_le_div_of_nonneg_right _ (by dsimp [theta]; positivity)
  calc
    _ ≤ k*(1/(T.index (Fintype.card V):ℝ)) :=
      mul_le_mul_of_nonneg_left (T.choice _).cap_le_index hk.le
    _ = _ := by dsimp [Schedule.rootEnvelope]; ring

end
end Retune713
