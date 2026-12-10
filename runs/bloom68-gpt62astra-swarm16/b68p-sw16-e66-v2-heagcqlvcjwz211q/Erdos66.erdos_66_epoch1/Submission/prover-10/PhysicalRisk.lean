import Submission.ScheduledRisk
import Submission.ScheduledLedger
import Submission.SelectorCaps
import Submission.ArchBaseline
import Submission.KeyLowerPB
import Mathlib.NumberTheory.Harmonic.Bounds

/-! # Physical Bernoulli law for the scheduled residual bounds

A chain cutoff `cut` leaves physical stages `cut+1` and higher. All the
finite horizons and grounds use the *same* selector parameter. The residual
uses the large cap `ScheduledSlots.W`, not the near multiplicity bound.

`eventually_bounds` is a short application of the generic calibrated
residual estimate. The unconditional `eventually_model` uses a directly
verified coarse graph-mass estimate, independent of sharp near calibration.
-/

namespace Erdos66.PhysicalRisk
open Finset Filter Real Topology Erdos66.Stream Sliding ProductBernoulli ScheduledSlots
noncomputable section

/-- The finite-ground tail API and the graph certificate sum the same
conditional weights, including at vertices outside the finite ground. -/
theorem neighborMass_eq {V : Type*} [DecidableEq V] (U : Finset V) (p : V → ℝ) (hp : Legal p)
    (A : Finset (Finset V)) (v : V) :
    neighborMass A p v = (selLaw U p hp).neighbor A id v := by
  simp only [SparseGraph.SelLaw.neighbor, SparseGraph.SelLaw.incident, id_eq, sdiff_singleton_eq_erase]
  rfl

variable (s : Chain SlotCertificate.Good ScheduledSlots.F)

abbrev weight (cut : ℕ) := StreamCal.weight (C s) Arch.arc (prime s) (cut+1)
abbrev edges := ScheduledRisk.edges s (mask s) (color s)
abbrev bad {cut : ℕ} (hp : Legal (weight s cut)) (U : Finset Key) (J N : ℕ) :=
  ScheduledRisk.residual (s:=s) (S:=mask s) (col:=color s) (weight s cut) hp U cut J N (W (s.r J))

/-- Only the rough upper half of the mean calibration is needed for the
residual (no lower bound, bracket error, or comparison with a target net). -/
abbrev RoughUpper (cut J N : ℕ) : Prop := ∀ n ∈ s.targetSlice J N,
  (∑ e ∈ edges s J n, coeff (weight s cut) e)*2 ≤ 2*log n

/-- A single physical law simultaneously satisfying the local arithmetic
hypotheses, for every sufficiently large choice of *chain* cutoff. -/
theorem eventually_inputs : ∀ᶠ cut : ℕ in atTop,
    Legal (weight s cut) ∧
    (∀ i x, x ∈ (C s).cell i → weight s cut ((C s).key i x) ≤ StreamCal.theta (C s) i) ∧
    ScheduledRisk.Inputs s (mask s) (color s) (radixCost s) (StreamCal.theta (C s)) cut W := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp (weightLoss_bound s)
  filter_upwards [ScheduledCost.eventually_model s (mask s) (color s) Arch.arc (prime s)
    (radixCost s) (fun a ↦ (Arch.arc_pos a).le) Arch.arc_sq_mul_le_one (prime_sq_le s)
    (ScheduledLedger.eventually_envelope s), eventually_ge_atTop K] with cut h hk
  obtain ⟨hp,henv,hcap⟩ := h
  exact ⟨hp,hcap,⟨counts s,F_rank,fun _ ↦ sqrt_nonneg _,ScheduledCost.theta_admissible _,
    henv,fun i hi ↦ hK i (hk.trans hi),W_mono⟩⟩

/-- Uniform bound in the actual law: all vertices, and every finite ground
at every finite horizon, with the single rough upper calibration used only
for the residual probability. -/
theorem eventually_bounds : ∀ᶠ cut : ℕ in atTop, ∃ hp : Legal (weight s cut),
    ∀ᶠ J : ℕ in atTop,
      (∀ n, s.epoch n = J → ∀ v : Key, neighborMass (edges s J n) (weight s cut) v ≤ 1/2) ∧
      ∀ (N : ℕ) (U : Finset Key), RoughUpper s cut J N →
        prob U (weight s cut) (bad s hp U J N) ≤ exp (-(J:ℝ)) := by
  filter_upwards [eventually_inputs s] with cut h
  obtain ⟨hp,hcap,D⟩ := h
  refine ⟨hp, ?_⟩
  filter_upwards [ScheduledRisk.neighbor_half D _ hp hcap, ScheduledRisk.residual_risk D _ hp hcap]
    with J hdeg hrisk
  refine ⟨fun n hn v ↦ ?_,hrisk⟩
  rw [neighborMass_eq (∅ : Finset Key) _ hp]
  exact hdeg n hn ∅ v

/-- Interface to the calibrated graph mean on *physical* cells. The single
stage threshold is uniform in the prefix `N`, even when the slice is empty. -/
theorem roughUpper_of_cell {cut : ℕ} {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hupper : ∀ᶠ J : ℕ in atTop, ∀ n ∈ (C s).cell (J+1),
      2*(∑ e ∈ edges s J n, coeff (weight s cut) e) ≤ (1+δ J)*log n) :
    ∀ᶠ J : ℕ in atTop, ∀ N, RoughUpper s cut J N := by
  filter_upwards [hupper, hδ.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1)),
    eventually_ge_atTop 1] with J hu hδJ hJ N n hn
  obtain ⟨hl,hr⟩ := s.target_bounds (by omega : J ≠ 0) (mem_filter.mp hn).2
  have hcell : n ∈ (C s).cell (J+1) := by
    rw [show (C s).cell (J+1) = _ from s.config_cell_succ (mask s) (color s) J]
    exact mem_Ico.mpr ⟨hl,hr⟩
  have hlog : 0 ≤ log (n:ℝ) := log_nonneg (by exact_mod_cast (s.posQ J).le.trans hl)
  calc
    _ = 2*(∑ e ∈ edges s J n, coeff (weight s cut) e) := mul_comm ..
    _ ≤ (1+δ J)*log n := hu _ hcell
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hlog

/-- Intersect any cofinal restrictions on the cutoff with the physical model;
no later increase of a previously chosen cutoff is necessary. -/
theorem eventually_of_upper
    (hupper : ∀ cut, Legal (weight s cut) → ∀ᶠ J : ℕ in atTop, ∀ N, RoughUpper s cut J N) :
    ∀ᶠ cut : ℕ in atTop, ∃ hp : Legal (weight s cut), ∀ᶠ J : ℕ in atTop,
      (∀ n, s.epoch n = J → ∀ v : Key, neighborMass (edges s J n) (weight s cut) v ≤ 1/2) ∧
      ∀ (N : ℕ) (U : Finset Key), prob U (weight s cut) (bad s hp U J N) ≤ exp (-(J:ℝ)) := by
  filter_upwards [eventually_bounds s] with cut hc
  obtain ⟨hp,hb⟩ := hc
  refine ⟨hp,?_⟩
  filter_upwards [hb,hupper cut hp] with J hj hu
  exact ⟨hj.1,fun N U ↦ hj.2 N U (hu N)⟩

/- A coarse upper estimate for the actual activated graph.

For residual trimming alone the LD root allows a much coarser estimate than
sharp calibration. A complete period contains only a controlled number of
accepted pairs. On the block indexed by `w ≥ 1`, the two actual Bernoulli
weights contribute at most a constant times `1/w`. This leaves at most two
logarithms of the target, independently of the quality of the sharp near
mean approximation.
-/

section Chunks
variable {C : Configuration} {g pr : ℕ → ℕ}
private def digitGain (C : Configuration) (pr : ℕ → ℕ) (i u : ℕ) : ℕ :=
  if C.lo i ≤ u ∧ u < C.hi i then pr u else 1
private theorem prod_gain (i K : ℕ) (h : C.hi i ≤ K) :
    ∏ u ∈ range K, digitGain C pr i u = StreamCal.boost C pr i := by
  unfold digitGain StreamCal.boost
  rw [← prod_filter]
  congr 1
  ext u
  simp only [mem_filter, mem_range, mem_Ico]
  omega

private abbrev md (C : Configuration) (i : ℕ) := WindowCounts.mode (C.lo i) (C.hi i) none

private theorem free_gain (i j K : ℕ) (hp : ∀ u, pr u ^ 2 ≤ C.B u) (h : C.hi i ≤ K) :
    (∏ u ∈ range K, WindowCounts.freeCost (C.B u) (md C i u) (md C j u)) *
      StreamCal.boost C pr i ^ 2 ≤ place C.B K := by
  rw [← prod_gain i K h, ← prod_pow, ← prod_mul_distrib]
  apply prod_le_prod'
  intro u _
  by_cases h1 : C.lo i ≤ u ∧ u < C.hi i <;> by_cases h2 : C.lo j ≤ u ∧ u < C.hi j <;>
    simp [WindowCounts.freeCost,md,WindowCounts.mode,digitGain,h1,h2,hp]

private theorem block_count (P : CountsHyp C g) (hp : ∀ u, pr u^2 ≤ C.B u)
    {i j K lo k n w : ℕ} (hli : lo ≤ C.lo i) (hlj : lo ≤ C.lo j)
    (hi : C.hi i ≤ K) (hj : C.hi j ≤ K) (hk : K ≤ k)
    (A : Finset (ℕ × ℕ)) (hA : A ⊆ C.rawPairs i j n) (hq : ∀ z ∈ A, z.1 / place C.B K = w) :
    A.card * StreamCal.boost C pr i * StreamCal.boost C pr j ≤ weightLoss g lo k * place C.B K := by
  let ov u := WindowCounts.overhead (g u) (md C i u) (md C j u)
  have ho : ∏ u ∈ range K, ov u ≤ weightLoss g lo k := by
    calc
      _ ≤ ∏ u ∈ range K, (if lo ≤ u then g u else 1) := by
        apply prod_le_prod'; intro u _
        by_cases h : lo ≤ u
        · cases e : md C i u <;> cases f : md C j u <;> simp [ov,WindowCounts.overhead,h,e,f] <;> exact P.overhead_pos u
        · simp [ov,WindowCounts.overhead,md,WindowCounts.mode,h, show ¬ C.lo i ≤ u from fun t ↦ h (hli.trans t),
            show ¬ C.lo j ≤ u from fun t ↦ h (hlj.trans t)]
      _ = ∏ u ∈ Ico lo K, g u := by rw [← prod_filter]; congr 1; ext; simp [and_comm]
      _ ≤ _ := prod_le_prod_of_subset_of_one_le' (Ico_subset_Ico le_rfl hk) fun u _ _ ↦ P.overhead_pos u
  have hb := WindowCounts.key_count_sq P.block (md C i) (md C j) K n w A (by
    intro z hz
    obtain ⟨hn, hL,hR⟩ := Configuration.mem_rawPairs.mp (hA hz)
    exact ⟨hn,hq z hz, fun u _ ↦ ⟨P.supports_none hL u,P.supports_none hR u⟩⟩)
  let D := StreamCal.boost C pr
  let F u v := ∏ a ∈ range K, WindowCounts.freeCost (C.B a) (md C u a) (md C v a)
  change A.card ^ 2 ≤ (∏ u ∈ range K, ov u)^2 * F i j * F j i at hb
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  calc
    _ = A.card^2 * D i^2 * D j^2 := by simp only [mul_pow,D]
    _ ≤ ((∏ u ∈ range K, ov u)^2 * F i j * F j i) * D i^2 * D j^2 := by gcongr
    _ = (∏ u ∈ range K, ov u)^2 * (F i j * D i^2) * (F j i * D j^2) := by ring
    _ ≤ (weightLoss g lo k)^2 * place C.B K * place C.B K := by
      gcongr
      · exact free_gain i j K hp hi
      · exact free_gain j i K hp hj
    _ = _ := by ring

private abbrev sel (C : Configuration) (pr : ℕ → ℕ) (cut : ℕ) := StreamCal.weight C Arch.arc pr cut
private lemma selector_sq {cut i n x B : ℕ} (hd : place C.B (C.hi i) ∣ B) (hB : B ≤ x) (hn : x ≤ n) :
    (sel C pr cut (C.key i x))^2 * (B:ℝ) ≤ (StreamCal.boost C pr i : ℝ)^2 * log n := by
  by_cases h : cut ≤ i
  · rw [sel,StreamCal.weight_eq_prob _ _ _ _ _ _ h]
    exact Calibration.prob_sq_mul_le (fun a ↦ (Arch.arc_pos a).le) Arch.arc_sq_mul_le_one
      (by positivity) (Calibration.le_lower_of_dvd hd hB) hn
  · have h' : i < cut := Nat.lt_of_not_ge h
    simp [sel,StreamCal.weight,Configuration.key,h']
    positivity

private abbrev pairValue (C : Configuration) (pr : ℕ → ℕ) (cut i j : ℕ) (z : ℕ × ℕ) :=
  sel C pr cut (C.key i z.1) * sel C pr cut (C.key j z.2)

private theorem half_sum (P : CountsHyp C g) (hp : ∀ u, pr u^2 ≤ C.B u)
    {cut i j K lo k n : ℕ} (hli : lo ≤ C.lo i) (hlj : lo ≤ C.lo j)
    (hi : C.hi i ≤ K) (hj : C.hi j ≤ K) (hk : K ≤ k) (hki : K ≤ i)
    (A : Finset (ℕ × ℕ)) (hA : A ⊆ C.rawPairs i j n) (hs : ∀ z ∈ A, z.1 ≤ z.2) :
    ∑ z ∈ A, pairValue C pr cut i j z ≤ (weightLoss g lo k : ℝ) * log n * (1+log n) := by
  let B := place C.B K
  let D := StreamCal.boost C pr
  let L := (weightLoss g lo k : ℝ) * log n
  let q (z : ℕ × ℕ) := z.1 / B
  have hb : 0<B := StreamCal.place_pos P.base_pos K
  have hlog := log_natCast_nonneg n
  have hsupp z (hz : z∈A) := Configuration.mem_rawPairs.mp (hA hz)
  have hmaps (z) (hz : z∈A) : q z ∈ Icc 1 n := by
    obtain ⟨hn,hx,_⟩ := hsupp z hz
    have hbx := (Nat.le_of_dvd (StreamCal.place_pos P.base_pos i) (Stream.place_dvd hki)).trans
      (mem_Ico.mp hx.1).1
    exact mem_Icc.mpr ⟨Nat.div_pos hbx hb,(Nat.div_le_self ..).trans (by omega)⟩
  rw [← sum_fiberwise_of_maps_to hmaps]
  have block (w : ℕ) (hw : w∈Icc 1 n) :
      ∑ z ∈ A.filter (fun z ↦ q z=w), pairValue C pr cut i j z ≤ L * (w:ℝ)⁻¹ := by
    let T := A.filter (fun z ↦ q z=w)
    have hwpos : (0:ℝ) < w := Nat.cast_pos.mpr (mem_Icc.mp hw).1
    have hbpos : (0:ℝ) < B := Nat.cast_pos.mpr hb
    have hden : (0:ℝ) < (w:ℝ)*B := mul_pos hwpos hbpos
    have hcount : (T.card:ℝ) * D i * D j ≤ weightLoss g lo k * (B:ℝ) := by
      exact_mod_cast block_count P hp hli hlj hi hj hk T ((filter_subset ..).trans hA)
        (fun z hz ↦ (mem_filter.mp hz).2 : ∀z∈T, z.1 / place C.B K = w)
    let H := (D i:ℝ)*D j*log n / ((w:ℝ)*B)
    have hcoeff z (hz : z∈T) : pairValue C pr cut i j z ≤ H := by
      have hzA := (mem_filter.mp hz).1
      have hbx : w*B ≤ z.1 := (mem_filter.mp hz).2 ▸ Nat.div_mul_le_self _ _
      have hd' := hsupp z hzA
      have hL := selector_sq (C:=C) (pr:=pr) (cut:=cut) (i:=i)
        (dvd_mul_of_dvd_right (Stream.place_dvd hi) w) hbx (show z.1 ≤ n by omega)
      have hR := selector_sq (C:=C) (pr:=pr) (cut:=cut) (i:=j)
        (dvd_mul_of_dvd_right (Stream.place_dvd hj) w) (hbx.trans (hs z hzA)) (show z.2 ≤ n by omega)
      apply (le_div_iff₀ hden).mpr
      apply le_of_sq_le_sq _ (mul_nonneg (by positivity) hlog)
      push_cast at hL hR
      calc _ = (sel C pr cut (C.key i z.1)^2 * ((w:ℝ)*B)) *
                 (sel C pr cut (C.key j z.2)^2 * ((w:ℝ)*B)) := by dsimp only [pairValue]; ring
           _ ≤ ((D i:ℝ)^2 * log n) * ((D j:ℝ)^2 * log n) :=
             mul_le_mul hL hR (mul_nonneg (sq_nonneg _) hden.le) (mul_nonneg (sq_nonneg _) hlog)
           _ = _ := by ring
    calc
      _ ≤ ∑ _z ∈ T, H := sum_le_sum hcoeff
      _ = (T.card:ℝ) * H := by simp
      _ = ((T.card:ℝ) * D i * D j) * log n / ((w:ℝ)*B) := by dsimp [H]; ring
      _ ≤ ((weightLoss g lo k : ℝ) * B) * log n / ((w:ℝ)*B) := by gcongr
      _ = _ := by dsimp [L]; field_simp
  calc
    _ ≤ ∑ w ∈ Icc 1 n, L * (w:ℝ)⁻¹ := sum_le_sum block
    _ = L * (harmonic n : ℝ) := by rw [← mul_sum]; simp [harmonic_eq_sum_Icc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log n) (mul_nonneg (by positivity) hlog)

private theorem row_sum (P : CountsHyp C g) (hp : ∀ u, pr u^2 ≤ C.B u)
    {cut i j K lo k n : ℕ} (hli : lo ≤ C.lo i) (hlj : lo ≤ C.lo j)
    (hi : C.hi i ≤ K) (hj : C.hi j ≤ K) (hk : K ≤ k) (hki : K ≤ i) (hkj : K ≤ j) :
    ∑ z ∈ C.rawPairs i j n, pairValue C pr cut i j z ≤
      2*((weightLoss g lo k : ℝ) * log n * (1+log n)) := by
  let A := C.rawPairs i j n
  let t (z:ℕ×ℕ) := z.1 ≤ z.2
  let B := A.filter (fun z ↦ ¬t z)
  have h1 := half_sum (cut:=cut) P hp hli hlj hi hj hk hki (A.filter t) (filter_subset ..)
    (fun z hz ↦ (mem_filter.mp hz).2)
  have hBR : B.image Prod.swap ⊆ C.rawPairs j i n := by
    intro z hz; obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨hno,hx,hy⟩ := Configuration.mem_rawPairs.mp (mem_filter.mp hx).1
    exact Configuration.mem_rawPairs.mpr ⟨(Nat.add_comm ..).trans hno,hy,hx⟩
  have h2 := half_sum (cut:=cut) P hp hlj hli hj hi hk hkj _ hBR (by
    intro z hz; obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact (lt_of_not_ge (mem_filter.mp hx).2).le)
  rw [sum_image Prod.swap_injective.injOn] at h2
  rw [← sum_filter_add_sum_filter_not A t]
  have hB : ∑ x ∈ B, pairValue C pr cut i j x = ∑ x ∈ B, pairValue C pr cut j i x.swap :=
    sum_congr rfl fun x _ ↦ mul_comm ..
  change _+ ∑ x ∈ B, _ ≤ _
  rw [hB]; linarith

end Chunks


/-- The slow-rank ledger leaves room even for the full count overhead times
*two* powers of the endpoint logarithm. -/
private theorem dominates_coarse : ∀ᶠ J : ℕ in atTop,
    16392 * (W (s.r J):ℝ) * s.L (J+1) * (1+s.L (J+1)) ≤ s.ldRoot J := by
  let z (j : ℕ) := s.X j / (s.r j+1)
  have hz : Tendsto z atTop atTop := s.ld_arg_tendsto F_rank
  filter_upwards [((tendsto_exp_div_pow_atTop 10).comp hz).eventually_ge_atTop (16392*65*66:ℝ)]
    with J he
  change 16392*65*66 ≤ exp (z J)/(z J)^10 at he
  have hR : (s.r J:ℝ)+1 ≤ z J := s.ld_arg_large F_rank J
  have hz1 : 1 ≤ z J := by linarith [s.rpos J]
  have hrepr : z J * (s.r J+1) = s.X J := div_mul_cancel₀ _ (by positivity)
  have hx : s.X J ≤ z J ^ 2 := by
    rw [← hrepr, sq]; exact mul_le_mul_of_nonneg_left hR (by linarith)
  have hW : (W (s.r J):ℝ) ≤ z J^2 := (F_W _).trans ((s.dom J).trans hx)
  have hL : s.L J ≤ z J^4 := calc
    _ ≤ s.X J^2 := s.L_le_Xsq _
    _ ≤ (z J^2)^2 := pow_le_pow_left₀ (s.Xpos J).le hx 2
    _ = _ := by ring
  have h24 : z J^2 ≤ z J^4 := pow_le_pow_right₀ hz1 (by norm_num)
  have h4 : 1 ≤ z J^4 := one_le_pow₀ hz1
  have h65 : s.L (J+1) ≤ 65*z J^4 := by
    have hB : log (s.B J) ≤ 64*s.X J := (s.bound J).2
    rw [s.Lstep]; linarith only [hB,hL,hx,h24]
  have h66 : 1+s.L (J+1) ≤ 66*z J^4 := by linarith
  calc _ ≤ 16392*z J^2 * (65*z J^4) * (66*z J^4) := by
         gcongr <;> linarith [s.Lpos (J+1)]
       _ = (16392*65*66)*(z J)^10 := by ring
       _ ≤ _ := (le_div_iff₀ (pow_pos (by linarith) 10)).mp he

/-- Uniform over the selector cutoff: the actual physical graph mass fits
the LD root. This estimate uses no near flatness or convergence theorem. -/
theorem eventually_mass_le_root : ∀ᶠ J : ℕ in atTop, ∀ n, s.epoch n = J → ∀ cut,
    (∑ e ∈ edges s J n, coeff (weight s cut) e)*2 ≤ s.ldRoot J := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp (weightLoss_bound s)
  filter_upwards [s.costRow_nearList_physical (mask s) (color s) K,dominates_coarse s,
    eventually_ge_atTop 1] with J hne hdom hJ n hn cut
  let T := CutRows.TStage s J
  let A := T ∪ T.image Prod.swap
  have hA (u : ℕ×ℕ) : u∈A ↔ ScheduledRisk.Near s J u := by
    rw [show u∈A ↔ u∈T ∨ u∈T.image Prod.swap from mem_union]
    constructor
    · rintro (h|h); exact Or.inl h
      obtain ⟨v,hv,rfl⟩ := mem_image.mp h
      exact Or.inr ((Prod.swap_swap v).symm ▸ hv)
    · rintro (h|h); exact Or.inl h
      exact Or.inr (mem_image.mpr ⟨u.swap,h,Prod.swap_swap u⟩)
  have hT : T.card ≤ 4098 := by
    unfold T CutRows.TStage
    exact card_image_le.trans ((card_filter_le ..).trans (card_image_le.trans_eq (by norm_num)))
  have hnum : (A.card:ℝ) ≤ 8196 := by
    have hh := card_union_le T (T.image Prod.swap)
    change #A ≤ #T + #(T.image Prod.swap) at hh
    exact_mod_cast hh.trans <| (Nat.add_le_add hT (card_image_le.trans hT) : _ ≤ 8196)
  let L := log (n:ℝ)
  have hL : 0 ≤ L := log_natCast_nonneg n
  have hLt : L ≤ s.L (J+1) := by
    have hns := s.target_bounds (by omega : J≠0) hn
    exact log_le_log (Nat.cast_pos.mpr ((Nat.zero_lt_one.trans (s.posQ J)).trans_le hns.1)) (Nat.cast_le.mpr hns.2.le)
  let V := (W (s.r J):ℝ)*L*(1+L)
  let p := weight s cut
  let f (z : ℕ×ℕ) := p ((C s).keyAt s.stage z.1)*p ((C s).keyAt s.stage z.2)
  have valid : (C s).ValidIndex s.stage := fun i x hx ↦ ((s.mem_cell (mask s) (color s)).mp hx.1).2
  have rwRow (u : ℕ×ℕ) : ∑ z ∈ (C s).rawPairs u.1 u.2 n, f z =
      ∑ z ∈ (C s).rawPairs u.1 u.2 n, pairValue (C s) (prime s) (cut+1) u.1 u.2 z := by
    apply sum_congr rfl
    intro z hz
    obtain ⟨_,hz1,hz2⟩ := Configuration.mem_rawPairs.mp hz
    simp only [f, Configuration.keyAt, valid _ _ hz1,valid _ _ hz2]; rfl
  have rows {u : ℕ×ℕ} (hu : u∈T) :
      (∑ z ∈ (C s).rawPairs u.1 u.2 n, f z) ≤ 2*V ∧
      (∑ z ∈ (C s).rawPairs u.2 u.1 n, f z) ≤ 2*V := by
    have het : CutRows.TStage s J = ((s.nearList n).filter (fun ij ↦ s.hi ij.2 ≤ ij.1)).image
      (fun ij ↦ (ij.1+1,ij.2+1)) := by simp only [CutRows.TStage,Chain.nearList,hn]
    change u ∈ CutRows.TStage s J at hu
    rw [het] at hu
    obtain ⟨i,j,rfl,r⟩ := hne hn hu
    let lo := (C s).lo (i+1)
    let B := (C s).hi (j+1)
    have hki : B ≤ i+1 := Nat.succ_le_succ r.near
    have hkj := hki.trans (Nat.succ_le_succ r.ordered)
    have hcap : (weightLoss (radixCost s) lo (i+1+1):ℝ) ≤ W (s.r J) := by
      exact_mod_cast (hK i r.cut_le).trans (W_mono (s.rank_mono (r.ordered.trans r.right_le)))
    have hC : 2*((weightLoss (radixCost s) lo (i+1+1):ℝ)*L*(1+L)) ≤ 2*V := by dsimp only [V]; gcongr
    have lim (e : (C s).hi (i+1) ≤ B) := row_sum (cut:=cut+1) (n:=n) (counts s) (prime_sq_le s)
      (le_rfl : lo ≤ (C s).lo (i+1)) r.lows e le_rfl (hki.trans (Nat.le_succ (i+1))) hki hkj
    have rev := row_sum (cut:=cut+1) (n:=n) (counts s) (prime_sq_le s)
      r.lows (le_rfl : lo ≤ (C s).lo (i+1)) (le_refl B) r.highs (hki.trans (Nat.le_succ (i+1))) hkj hki
    rw [rwRow (i+1,j+1), rwRow (j+1,i+1)]
    exact ⟨(lim r.highs).trans hC,rev.trans hC⟩
  have hD (u : ℕ×ℕ) (hu : u∈A) : (∑ z ∈ (C s).rawPairs u.1 u.2 n, f z) ≤ 2*V :=
    ((hA u).mp hu).elim (fun h ↦ (rows h).1) (fun h ↦ (rows h).2)
  have hsym : ∀ i j, ScheduledRisk.Near s J (i,j) → ScheduledRisk.Near s J (j,i) := fun _ _ h ↦ h.symm
  have hp : Legal p := StreamCal.weight_mem_Icc (C s) Arch.arc (fun a ↦ (Arch.arc_pos a).le) (prime s) (cut+1)
  have hm := ((C s).mean_between s.stage (ScheduledRisk.Near s J) n hsym p hp le_rfl).2
  calc _ = 2*(∑ e ∈ edges s J n, coeff p e) := mul_comm ..
       _ ≤ (C s).rawMean s.stage (ScheduledRisk.Near s J) n p := hm
       _ = ∑ u ∈ A, ∑ z ∈ (C s).rawPairs u.1 u.2 n, f z :=
         (C s).sum_rows s.stage valid n A (fun u hu ↦ (hA u).mp hu)
           (fun z hz ↦ (hA _).mpr (((C s).mem_rows ..).mp hz).2.2.2) f
       _ ≤ ∑ _u ∈ A, 2*V := sum_le_sum hD
       _ = (A.card:ℝ)*(2*V) := by simp only [sum_const,nsmul_eq_mul]
       _ ≤ 8196*(2*V) := mul_le_mul_of_nonneg_right hnum (by dsimp [V]; positivity)
       _ = 16392*(W (s.r J):ℝ)*L*(1+L) := by dsimp [V]; ring
       _ ≤ _ := (show 16392*(W (s.r J):ℝ)*L*(1+L) ≤ 16392*(W (s.r J):ℝ)*s.L (J+1)*(1+s.L (J+1)) by gcongr; positivity [(s.Lpos (J+1))]).trans hdom

/-- The unconditional residual model. All horizons share one stage threshold
and one legal selector; the graph degree bound is for *all* vertices. -/
theorem eventually_model : ∀ᶠ cut : ℕ in atTop, ∃ hp : Legal (weight s cut),
    ∀ᶠ J : ℕ in atTop,
      (∀ n, s.epoch n = J → ∀ v : Key, neighborMass (edges s J n) (weight s cut) v ≤ 1/2) ∧
      ∀ (N : ℕ) (U : Finset Key), prob U (weight s cut) (bad s hp U J N) ≤ exp (-(J:ℝ)) := by
  filter_upwards [eventually_inputs s] with cut hc
  obtain ⟨hp,hθ,D⟩ := hc
  let p := weight s cut
  refine ⟨hp,?_⟩
  filter_upwards [ScheduledRisk.neighbor_half D p hp hθ, ScheduledRisk.neighbor_tenth D p hp hθ,
    ScheduledRisk.far_risk D p hp hθ, eventually_mass_le_root s, eventually_ge_atTop 1]
      with J hhalf hdeg hfar hmass hJ
  refine ⟨fun n hn v ↦ ?_,fun N U ↦ ?_⟩
  · rw [neighborMass_eq (∅ : Finset Key) _ hp]
    exact hhalf n hn ∅ v
  · have shape n (hn : n∈s.targetSlice J N) : s.epoch n=J ∧ n<s.Q (J+1) :=
      let he := (mem_filter.mp hn).2
      ⟨he,(s.target_bounds (by omega) he).2⟩
    have hq : 1 ≤ s.ldPower J := by change 0<4096*(s.r J+1)^2; positivity
    apply le_trans (Residual.stage_bound (C s) U p hp (s.targetSlice J N) (fun _ => s.farList cut J)
      (edges s J) (L:=(s.farList cut J).card) (s.ldRoot_ge_one J) hq
      (fun n _ _ he => ((C s).edge_size _ _ _ he).le) ?_ (fun n hn ↦ hmass n (shape n hn).1 cut)
      (fun n hn v ↦ hdeg n (shape n hn).1 U v) (fun _ _ ↦ le_rfl)
      (fun n hn u hu ↦ hfar n (shape n hn).2 U u hu))
      (s.residual_decay _ (s.card_targetSlice J N) (s.card_farList_le cut J))
    intro n hn
    apply Residual.graph_size (C s)
    have hnum : (n:ℝ)+1 ≤ s.Q (J+1) := by exact_mod_cast (shape n hn).2
    have hq1 : (1:ℝ) ≤ s.Q (J+1) := Nat.one_le_cast.mpr (s.posQ _).le
    exact hnum.trans ((le_self_pow₀ hq1 (by decide : 32 ≠ 0)).trans (s.ldPower_lower J))

/-- Choose one cutoff also obeying any later cofinal numerical constraint. -/
theorem exists_cut (q : ℕ → Prop) (hq : ∀ᶠ cut : ℕ in atTop, q cut) :
    ∃ cut : ℕ, q cut ∧ ∃ hp : Legal (weight s cut), ∀ᶠ J : ℕ in atTop,
      (∀ n, s.epoch n = J → ∀ v : Key, neighborMass (edges s J n) (weight s cut) v ≤ 1/2) ∧
      ∀ N U, prob U (weight s cut) (bad s hp U J N) ≤ exp (-(J:ℝ)) :=
  (hq.and (eventually_model s)).exists

end
end Erdos66.PhysicalRisk
