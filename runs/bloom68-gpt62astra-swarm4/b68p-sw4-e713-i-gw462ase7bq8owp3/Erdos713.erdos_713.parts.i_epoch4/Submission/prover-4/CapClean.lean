import Submission.CapCleanFinite

/-!
# Capped upper bound and cleanup at near equality

The only graph-theoretic inputs not contained in the finite capacity calculus
are the two uniform preparation properties below. In particular the threshold
choices do not call a fixed-cap theorem with a growing cap or a growing cut
parameter. All edge losses are unordered; all wedge statistics are ordered.
-/

noncomputable section
namespace E713.CapClean
open Finset
variable {W : Type*} {J : SimpleGraph W}

open scoped Classical in
/-- Abstract form of small-cut locking and the twice-rich wedge estimate.
The isolating operation is opaque: only its edge loss, subgraph relation and
lock matter. These hypotheses quantify over *all* capped free hosts, so one
can apply the rich-mass estimate to the isolated residual itself. -/
structure PrepHyp (J : SimpleGraph W) : Prop where
  small_locked_cut : ∀ (C B B₀ : ℕ), 0 < C → 0 < B → 0 < B₀ → ∃ N : ℕ,
    ∀ n ≥ N, ∀ (H : SimpleGraph (Fin n)) (d K : ℕ), d^2 ≤ C*n → (∀ v, H.degree v ≤ d) →
      n ≤ B₀*K^2 → 62 ≤ K → J.Free H → ∃ (S : Finset (Fin n)) (T : SimpleGraph (Fin n)),
        B*S.card < n ∧ T ≤ H ∧ CapLock.Locked T K ∧ H.edgeFinset.card - T.edgeFinset.card ≤ S.card*d
  small_rich_mass : ∀ (C B : ℕ), 0 < C → 0 < B → ∃ N : ℕ,
    ∀ n ≥ N, ∀ (H : SimpleGraph (Fin n)) (d : ℕ), d^2 ≤ C*n → (∀ v, H.degree v ≤ d) → J.Free H →
      B*CapLock.richWedgeMass H (CapLock.Rich H) < n^2

/-- Integer selection with both scale constraints and no additive rounding
error left over. The port coefficient `B₀` will be the fixed number `b²`. -/
theorem threshold_choice {b n : ℕ} (hb : 100 ≤ b) (hn : (b^2)^2 ≤ n) :
    ∃ K : ℕ, b ≤ K ∧ n ≤ b^2*K^2 ∧ (b : ℝ) ≤ Real.sqrt n ∧ (b : ℝ)*K ≤ 2*Real.sqrt n := by
  have hb0 : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast show 1 ≤ b by omega
  have hh0 := Real.sqrt_nonneg (n : ℝ)
  have hh2 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
  have hb2 : (b : ℝ)^2 ≤ Real.sqrt n :=
    (Real.le_sqrt (sq_nonneg _) (Nat.cast_nonneg _)).mpr (by exact_mod_cast hn)
  have hb' : (b : ℝ) ≤ Real.sqrt n := by nlinarith only [hb2,mul_nonneg hb0.le (sub_nonneg.mpr hb1)]
  let K := ⌈Real.sqrt n / (b : ℝ)⌉₊
  have hlo : Real.sqrt n ≤ (K : ℝ)*b := (div_le_iff₀ hb0).mp (Nat.le_ceil _)
  have hhi : (K : ℝ)*b ≤ Real.sqrt n + b := by
    have hlt := Nat.ceil_lt_add_one (div_nonneg hh0 hb0.le)
    have h := mul_le_mul_of_nonneg_right hlt.le hb0.le
    rwa [add_mul,div_mul_cancel₀ _ hb0.ne',one_mul] at h
  have hbk : (b : ℝ) ≤ K := le_of_mul_le_mul_right (by linarith only [hb2,hlo]) hb0
  have hpow : (n : ℝ) ≤ (b : ℝ)^2*(K : ℝ)^2 := calc
    _ = (Real.sqrt n)^2 := hh2.symm
    _ ≤ ((K : ℝ)*b)^2 := pow_le_pow_left₀ hh0 hlo 2
    _ = _ := by ring
  exact ⟨K,by exact_mod_cast hbk,by exact_mod_cast hpow,hb',by linarith only [hhi,hb']⟩

private theorem root_mul_rate (n : ℕ) : Real.sqrt n * CapClip.rate n = (n : ℝ)^2 := by
  rw [CapClip.rate]
  calc
    _ = (n : ℝ)*(Real.sqrt n)^2 := by ring
    _ = _ := by rw [Real.sq_sqrt (Nat.cast_nonneg n)]; ring

open scoped Classical in
/-- Explicit two-stage edge loss and reciprocal-budget error. The latter
contains the diagonal degree term, the failed ordered wedges and the rich
multiplicity term. Both constants are independent of the cut parameter. -/
theorem pruned_estimates {n b d K : ℕ} {A : ℝ} (H T : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (hd : (d : ℝ) ≤ A*Real.sqrt n) (hdeg : ∀ v, H.degree v ≤ d)
    (hK : 31 ≤ K) (hbk : b ≤ K) (hb : (b : ℝ) ≤ Real.sqrt n) (hhi : (b : ℝ)*K ≤ 2*Real.sqrt n)
    (hle : T ≤ H) (hl : CapLock.Locked T K) (hs : b*S.card ≤ n)
    (hc : H.edgeFinset.card - T.edgeFinset.card ≤ S.card*d)
    (hr : b*CapLock.richWedgeMass T (CapLock.Rich T) ≤ n^2) :
    let G := CapLock.prune T K
    (b : ℝ)*((H.edgeFinset.card : ℝ) - G.edgeFinset.card) ≤ 8*A*CapClip.rate n ∧
    (b : ℝ)*(CapEnergy.D G + CapEnergy.failCount G (CapLock.Pass G K)) ≤ (631495*A+1)*(n : ℝ)^2 := by
  let G := CapLock.prune T K
  change _ ∧ _
  have hGT : G ≤ T := CapLock.prune_le T K
  have hdG (F : SimpleGraph (Fin n)) (hleF : F ≤ H) : ∀ v, (F.degree v : ℝ) ≤ A*Real.sqrt n :=
    fun v => (Nat.cast_le.mpr ((SimpleGraph.degree_le_of_le hleF).trans (hdeg v))).trans hd
  have hD (F : SimpleGraph (Fin n)) (hleF : F ≤ H) : CapEnergy.D F ≤ A*CapClip.rate n := by
    simpa only [Fintype.card_fin, CapClip.rate, mul_left_comm, mul_assoc, mul_comm] using
      D_le_cap F (hdG F hleF)
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have hc' : (H.edgeFinset.card : ℝ) - T.edgeFinset.card ≤ (S.card : ℝ)*d := by
    rw [← Nat.cast_sub (card_le_card (SimpleGraph.edgeFinset_mono hle))]; exact_mod_cast hc
  have hs' : (b : ℝ)*S.card ≤ n := by exact_mod_cast hs
  have hcsmall : (b : ℝ)*((H.edgeFinset.card : ℝ) - T.edgeFinset.card) ≤ A*CapClip.rate n := calc
    _ ≤ (b : ℝ)*((S.card : ℝ)*d) := mul_le_mul_of_nonneg_left hc' hb0
    _ = ((b : ℝ)*S.card)*d := by ring
    _ ≤ (n : ℝ)*(A*Real.sqrt n) := mul_le_mul hs' hd (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    _ = _ := by unfold CapClip.rate; ring
  have hGTc := card_le_card (SimpleGraph.edgeFinset_mono hGT)
  have hpc : (K : ℝ)*((T.edgeFinset.card : ℝ) - G.edgeFinset.card) ≤ 7*CapEnergy.D T := by
    rw [← Nat.cast_sub hGTc]; unfold CapEnergy.D; exact_mod_cast CapLock.prune_cost T hK hl
  have hpr : (b : ℝ)*((T.edgeFinset.card : ℝ) - G.edgeFinset.card) ≤ 7*A*CapClip.rate n := calc
    _ ≤ (K : ℝ)*((T.edgeFinset.card : ℝ) - G.edgeFinset.card) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hbk) (sub_nonneg.mpr (Nat.cast_le.mpr hGTc))
    _ ≤ _ := hpc
    _ ≤ _ := by linarith only [hD T hle]
  refine ⟨by linarith only [hcsmall,hpr], ?_⟩
  have hmass : CapLock.richWedgeMass G (CapLock.Rich G) ≤ CapLock.richWedgeMass T (CapLock.Rich T) :=
    CapLock.richWedgeMass_mono T hGT (fun _ h => h.mono T hGT)
  have hr' : (b : ℝ)*CapLock.richWedgeMass G (CapLock.Rich G) ≤ (n : ℝ)^2 := by
    exact_mod_cast (Nat.mul_le_mul_left b hmass).trans hr
  have hD0 : 0 ≤ CapEnergy.D G := sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hgd (v) : (G.degree v : ℝ) ≤ A*Real.sqrt n :=
    (Nat.cast_le.mpr ((SimpleGraph.degree_le_of_le (hGT.trans hle)).trans (hdeg v))).trans hd
  have hDg : CapEnergy.D G ≤ A*CapClip.rate n := by
    simpa only [Fintype.card_fin, CapClip.rate, mul_left_comm, mul_assoc, mul_comm] using D_le_cap G hgd
  have hm : (b : ℝ)*CapEnergy.D G ≤ A*(n : ℝ)^2 := calc
    _ ≤ Real.sqrt n*(A*CapClip.rate n) := mul_le_mul hb hDg hD0 (Real.sqrt_nonneg _)
    _ = _ := by rw [← root_mul_rate]; ring
  have hmK : ((b : ℝ)*K)*CapEnergy.D G ≤ 2*A*(n : ℝ)^2 := calc
    _ ≤ (2*Real.sqrt n)*(A*CapClip.rate n) := mul_le_mul hhi hDg hD0 (by positivity)
    _ = _ := by rw [← root_mul_rate]; ring
  have hf := mul_le_mul_of_nonneg_left (fail_bound G hK (CapLock.prune_locked T hl)) hb0
  linarith only [hf,hm,hmK,hr']

open scoped Classical in
private theorem ready_mk {n K : ℕ} {A κ t : ℝ} (H G : SimpleGraph (Fin n)) [dec : DecidableRel G.Adj]
    (hle : G ≤ H) (hd : ∀ v, (G.degree v : ℝ) ≤ A*Real.sqrt n) (hK : 100 ≤ K) (hκ : (K : ℝ) ≤ κ*Real.sqrt n)
    (hl : CapLock.Locked G K) (ha : CapEnergy.Caps G (CapLock.capacity G K))
    (hp : CapEnergy.PassOK G (CapLock.capacity G K) (CapLock.Pass G K))
    (hc : (H.edgeFinset.card : ℝ) - G.edgeFinset.card ≤ t*CapClip.rate n)
    (hw : CapEnergy.D G + CapEnergy.failCount G (CapLock.Pass G K) ≤ t*(n : ℝ)^2) : Ready H G K A κ t := by
  have hi := Subsingleton.elim dec (fun x y => Classical.propDecidable (G.Adj x y))
  subst dec
  exact ⟨hle,hd,hK,hκ,hl,ha,hp,hc,hw⟩

open scoped Classical in
/-- Choose `b` first (cut budget and reciprocal scale), then take large order
and set `K = ⌈√n/b⌉`. In particular `κ` is an independently prescribed positive
upper bound on `K/√n`. This lemma does not assume near equality. -/
theorem prepare (prep : PrepHyp J) (A κ t : ℝ) (hA : 0 < A) (hκ : 0 < κ) (ht : 0 < t) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ H : SimpleGraph (Fin n), J.Free H → (∀ v, (H.degree v : ℝ) ≤ A*Real.sqrt n) →
      ∃ (G : SimpleGraph (Fin n)) (K : ℕ), Ready H G K A κ t := by
  let C := ⌈A^2⌉₊
  have hC : 0 < C := Nat.ceil_pos.mpr (sq_pos_of_pos hA)
  obtain ⟨b,hb⟩ := exists_nat_gt (max 100 (max (1000000*(A+1)/t) (2/κ)))
  have hb100 : 100 ≤ b := by
    exact_mod_cast (le_max_left (100:ℝ) _).trans hb.le
  have hb0 : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  have hbt : 1000000*(A+1) ≤ (b : ℝ)*t := (div_le_iff₀ ht).mp
    ((le_max_left _ _).trans ((le_max_right _ _).trans hb.le))
  have hbκ : 2 ≤ (b : ℝ)*κ := (div_le_iff₀ hκ).mp
    ((le_max_right _ _).trans ((le_max_right _ _).trans hb.le))
  obtain ⟨N,hN⟩ := prep.small_locked_cut C b (b^2) hC (by omega) (by positivity)
  obtain ⟨M,hM⟩ := prep.small_rich_mass C b hC (by omega)
  refine ⟨max (max N M) ((b^2)^2),fun n hn H hJ hcap => ?_⟩
  obtain ⟨K,hbk,hscale,hb',hhi⟩ := threshold_choice hb100 ((le_max_right _ _).trans hn)
  have hk100 : 100 ≤ K := hb100.trans hbk
  have hκ' : (K : ℝ) ≤ κ * Real.sqrt n := by
    apply le_of_mul_le_mul_left (a := (b : ℝ)) _ hb0
    linarith only [hhi,mul_le_mul_of_nonneg_right hbκ (Real.sqrt_nonneg (n:ℝ))]
  let d := ⌊A*Real.sqrt n⌋₊
  have hd : (d : ℝ) ≤ A*Real.sqrt n := Nat.floor_le (by positivity)
  have hdeg (v) : H.degree v ≤ d := Nat.le_floor (hcap v)
  have hscale' : d^2 ≤ C*n := by
    have h : (d : ℝ)^2 ≤ (C : ℝ)*n := calc
      _ ≤ (A*Real.sqrt n)^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hd 2
      _ = A^2*n := by rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg n)]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg n)
    exact_mod_cast h
  obtain ⟨S,T,hs,hle,hl,hc⟩ := hN n (by omega) H d K hscale' hdeg hscale (by omega) hJ
  have hr := hM n (by omega) T d hscale' (fun v => (SimpleGraph.degree_le_of_le hle).trans (hdeg v))
    (fun hj => hJ (hj.trans_le hle))
  let G := CapLock.prune T K
  have hGT : G ≤ T := CapLock.prune_le T K
  have hGH : G ≤ H := hGT.trans hle
  have ⟨hcost,herr⟩ := pruned_estimates H T S hd hdeg (by omega : 31 ≤ K) hbk hb' hhi hle hl hs.le hc hr.le
  refine ⟨G,K,ready_mk H G hGH (fun v => (Nat.cast_le.mpr (SimpleGraph.degree_le_of_le hGH)).trans (hcap v))
    hk100 hκ' (CapLock.prune_locked T hl) ?_ ?_ ?_ ?_⟩
  · exact ⟨fun v x _ => CapLock.capacity_pos G K v x, fun _ _ => CapLock.prune_capacity_le T (by omega) hl⟩
  · exact fun _ _ _ _ _ _ => CapLock.pass_codeg_le G
  · apply le_of_mul_le_mul_left (a := (b : ℝ)) _ hb0
    have hs' : 8*A ≤ (b : ℝ)*t := by linarith only [hbt,hA]
    linarith only [hcost, mul_le_mul_of_nonneg_right hs' (CapClip.rate_nonneg n)]
  · apply le_of_mul_le_mul_left (a := (b : ℝ)) _ hb0
    have hs' : 631495*A+1 ≤ (b : ℝ)*t := by linarith only [hbt,hA]
    linarith only [herr, mul_le_mul_of_nonneg_right hs' (sq_nonneg (n : ℝ))]

/-- The fixed-cap upper estimate, without a near-density assumption. -/
theorem capped_upper (prep : PrepHyp J) : CapClip.CappedUpper J (Real.sqrt 8) := by
  classical
  intro A hA ε hε
  obtain ⟨N,hN⟩ := prepare prep A 1 (ε/5) hA (by norm_num) (by positivity)
  refine ⟨N,fun n hn H hJ hd => ?_⟩
  obtain ⟨G,K,r⟩ := hN n hn H hJ hd
  linarith only [r.upper (by positivity)]

/-- The uniform fixed-cap energy cleanup in the precise CapClip sense. -/
theorem capped_cleanup (prep : PrepHyp J) : CapClip.CappedEnergyCleanup J (Real.sqrt 8) := by
  classical
  intro A hA δ hδ
  obtain ⟨N,hN⟩ := prepare prep A 1 (δ/16) hA (by norm_num) (by positivity)
  refine ⟨N,fun n hn H hJ hd => ?_⟩
  obtain ⟨G,K,r⟩ := hN n hn H hJ hd
  refine ⟨G,r.le_host,?_,?_⟩
  · linarith only [r.loss,mul_nonneg hδ.le (CapClip.rate_nonneg n)]
  · rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 8)]
    linarith only [r.energy_budget]

/-- Both inputs to CapClip, derived from the same two preparation properties. -/
theorem upper_and_cleanup (prep : PrepHyp J) : CapClip.CappedUpper J (Real.sqrt 8) ∧
    CapClip.CappedEnergyCleanup J (Real.sqrt 8) := ⟨capped_upper prep,capped_cleanup prep⟩

open scoped Classical in
/-- At *any fixed cap*, a sufficiently near-peak free graph has a single
spanning residual satisfying all the normalized conclusions. -/
theorem capped_near (prep : PrepHyp J) (A κ ε : ℝ) (hA : 0 < A) (hκ : 0 < κ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ H : SimpleGraph (Fin n), J.Free H →
      (∀ v, (H.degree v : ℝ) ≤ A*Real.sqrt n) → (Real.sqrt 8-δ)*CapClip.rate n ≤ 2*(H.edgeFinset.card : ℝ) →
      ∃ (G : SimpleGraph (Fin n)) (K : ℕ), CleanAt H G K A κ ε := by
  let q := min 1 (ε / stabilityCost A)
  have hbig := stabilityCost_ge hA.le
  have hpos : 0 < stabilityCost A := by linarith only [hbig]
  have hq : 0 < q := lt_min (by norm_num) (div_pos hε hpos)
  have hq1 : q ≤ 1 := min_le_left ..
  have hqε : q*stabilityCost A ≤ ε := (le_div_iff₀ hpos).mp (min_le_right ..)
  have hq' : q^2 ≤ q := by nlinarith only [mul_nonneg hq.le (sub_nonneg.mpr hq1)]
  have hsmall : 52*q^2 ≤ ε := by linarith only [hqε,hq',mul_le_mul_of_nonneg_left hbig hq.le,hq.le]
  obtain ⟨N,hN⟩ := prepare prep A κ (q^2) hA hκ (sq_pos_of_pos hq)
  refine ⟨q^2,sq_pos_of_pos hq,N,fun n hn H hJ hd hnear => ?_⟩
  obtain ⟨G,K,r⟩ := hN n hn H hJ hd
  have s := r.normalized_stability hA.le hq.le hq1 hnear
  refine ⟨G,K,r.mono (by linarith only [hsmall,sq_nonneg q]), ?_, ?_, ?_⟩
  · exact s.variance.trans (mul_le_mul_of_nonneg_right hsmall (sq_nonneg _))
  · exact s.nongeneric.trans (mul_le_mul_of_nonneg_right (by linarith only [hqε]) (sq_nonneg _))
  · have h3 : Real.sqrt 8-ε ≤ Real.sqrt 8-3*q^2 := by linarith only [hsmall,sq_nonneg q]
    exact (mul_le_mul_of_nonneg_right h3 (CapClip.rate_nonneg n)).trans s.retained

/-- Unrestricted ceiling for the twice-edge extremal function. -/
theorem uncapped_upper (prep : PrepHyp J) : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
    2*(SimpleGraph.extremalNumber n J : ℝ) ≤ (Real.sqrt 8+ε)*CapClip.rate n :=
  CapClip.uncapped_upper_sqrt_eight J (capped_upper prep)

open scoped Classical in
/-- Removing an initial cap costs another prescribed edge budget, but does
not change the order, lock, variance, or exceptional wedge statistics of the
final graph. The output cap is always `2√8`, independent of `ε` and `κ`. -/
theorem near_fixed_cap (prep : PrepHyp J) (κ ε : ℝ) (hκ : 0 < κ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ H : SimpleGraph (Fin n), J.Free H →
      (Real.sqrt 8-δ)*CapClip.rate n ≤ 2*(H.edgeFinset.card : ℝ) →
      ∃ (G : SimpleGraph (Fin n)) (K : ℕ), CleanAt H G K (2*Real.sqrt 8) κ ε := by
  obtain ⟨d,hd,M,hM⟩ := capped_near prep (2*Real.sqrt 8) κ (ε/2) (by positivity) hκ (by positivity)
  let t := min (ε/2) (d/4)
  have ht : 0 < t := lt_min (by positivity) (by positivity)
  obtain ⟨d',hd',N,hN⟩ := CapClip.near_fixed_cap J (by positivity : 0 < Real.sqrt 8)
    (capped_upper prep) (capped_cleanup prep) t ht
  let δ := min d' (d/2)
  refine ⟨δ,lt_min hd' (by positivity),max M N,fun n hn H hJ hnear => ?_⟩
  have hr := CapClip.rate_nonneg n
  have hclip : (Real.sqrt 8-d')*CapClip.rate n ≤ 2*(H.edgeFinset.card : ℝ) :=
    (mul_le_mul_of_nonneg_right (sub_le_sub_left (min_le_left ..) _) hr).trans hnear
  obtain ⟨P,hPH,hdP,hcost⟩ := hN n ((le_max_right _ _).trans hn) H hJ hclip
  have hPd : (Real.sqrt 8-d)*CapClip.rate n ≤ 2*(P.edgeFinset.card : ℝ) := by
    have h1 : δ ≤ d/2 := min_le_right ..
    have h2 : t ≤ d/4 := min_le_right ..
    linarith only [hnear,hcost,mul_le_mul_of_nonneg_right h1 hr,mul_le_mul_of_nonneg_right h2 hr]
  obtain ⟨G,K,c⟩ := hM n ((le_max_left _ _).trans hn) P (fun hj => hJ (hj.trans_le hPH)) hdP hPd
  have hhalf : ε/2 ≤ ε := by linarith only [hε]
  have hsq := mul_le_mul_of_nonneg_right hhalf (sq_nonneg (n:ℝ))
  have hc : (H.edgeFinset.card : ℝ) - G.edgeFinset.card ≤ ε*CapClip.rate n := by
    have h1 : t ≤ ε/2 := min_le_left ..
    linarith only [hcost,c.loss,mul_le_mul_of_nonneg_right h1 hr]
  have r : Ready H G K (2*Real.sqrt 8) κ ε :=
    { c.toReady.mono hhalf with le_host := c.le_host.trans hPH, loss := hc }
  exact ⟨G,K,r,c.variance_le.trans hsq,c.nongeneric_le.trans hsq,
    (mul_le_mul_of_nonneg_right (sub_le_sub_left hhalf _) hr).trans c.near⟩

end E713.CapClean
