import Submission.Proof.MixedCoverageClean
import Submission.Proof.SingleWeakCensus

/-! No-thin uniform-centre PHYSICAL coverage criterion. Fixed t=482 and
T=116083; the actual K8 removal bound is chosen BEFORE u. No density, copy,
collision, heavy-forcing or light-clique oracle is a public premise. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
open Finset WeakSector Subdivision SingleWeak
open scoped Classical
namespace MixedCoverage
attribute [local instance 2000] WeakSector.graphDecidable sampleFintype

noncomputable def lowerCoefficient (D a : ℝ) : ℝ := D^3 + 6400*D^5/a^2 + D^3/a^2

lemma bad_budget (D a u n s : ℝ) (hss : s^2=n) :
    n*(D*s)^3*n^5 + (u*s)*(D*s)^3*n^6 + 6400*(D*s)^5*n^6/(a*s)^2 +
      (D*s)^3*n^7/(a*s)^2 = D^3*u*n^8+lowerCoefficient D a*n^7*s := by
  rw [← hss]
  unfold lowerCoefficient
  by_cases ha : a=0
  · simp [ha]; ring
  by_cases hs : s=0
  · simp [hs]
  field_simp
  <;> ring

universe u
/-- Full finite kernel endpoint on the unchanged original carrier (isolates
included). Four-role sampling is derived from Qstar, not assumed. The source
copy is ordinary and globally injective, with all literal 160/247 data. -/
theorem physical_coverage_forcing (D a η : ℝ) (hD : 0 < D) (ha : 0 < a) (hη : 0 < η) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      ∀ (V : Type u) [Fintype V] (H T K B : SimpleGraph V), T ≤ K → K ≤ H → N₀ ≤ Fintype.card V →
        (∀ p, (K.degree p:ℝ) ≤ D*Real.sqrt (Fintype.card V)) →
        (∀ p, 0 < K.degree p → a*Real.sqrt (Fintype.card V) ≤ K.degree p) →
        SquareCore.LocalNine K B →
        SingleWeak.OffBMesocap K (B.edgeFinset:Set (Sym2 V)) (u₀*Real.sqrt (Fintype.card V)) →
        Grids T H → η*(Fintype.card V:ℝ)*Real.sqrt (Fintype.card V) ≤ Qstar T K B →
        Nonempty (F160.graph.Copy H) := by
  let A := η/256
  have hA : 0 < A := by dsimp [A]; positivity
  let lam := SingleWeak.rawDensity D A
  have hlam : 0 < lam := SingleWeak.rawDensity_pos hD hA
  let c := lam/4
  have hc : 0 < c := by dsimp [c]; positivity
  let p0 := lam/(4*D)
  have hp0 : 0 < p0 := by dsimp [p0]; positivity
  have hT : 2 ≤ heavyThreshold := by norm_num [heavyThreshold]
  let ε := markedEpsilon 8 1 heavyThreshold c
  have hε : 0 < ε := markedEpsilon_pos hT (by decide : 0 < 1) hc
  -- Fixed removal BEFORE the cap. This is the rebuilt finite removal theorem.
  let δ := SimpleGraph.cliqueRemovalBound 8 (ε/2)
  have hδ : 0 < δ := SimpleGraph.cliqueRemovalBound_pos 8 (half_pos hε)
  let B0 := lowerCoefficient D a
  let u₀ := min 1 (min (lam*a/(4*D*(middleCount:ℝ)^2)) (δ*p0/(4*D^3)))
  have ht : (0:ℝ) < middleCount := by norm_num [middleCount]
  have hu : 0 < u₀ := by dsimp [u₀]; positivity
  have huList : u₀ ≤ lam*a/(4*D*(middleCount:ℝ)^2) := (min_le_right _ _).trans (min_le_left _ _)
  have huBad : 4*D^3*u₀ ≤ δ*p0 := by
    have hh : u₀ ≤ δ*p0/(4*D^3) := (min_le_right _ _).trans (min_le_right _ _)
    have hh' := (le_div_iff₀ (show 0 < 4*D^3 by positivity)).mp hh
    nlinarith
  obtain ⟨N,hN0,hlarge⟩ := exists_order_sqrt_gt
    (max (4*D*(middleCount:ℝ)^2/(lam*a))
      (max (D*(ramseyBound 8 8:ℝ)^2/c^2) (4*B0/(δ*p0))))
  refine ⟨u₀,hu,N,hN0,?_⟩
  intro V _ H T K B hTK hKH hn hdeg hmin h9 hcap hgrids hQ
  let n : ℝ := Fintype.card V
  let s := Real.sqrt n
  have hn0 : 0 < Fintype.card V := lt_of_lt_of_le (by omega : 0 < N) hn
  have hnR : 0 < n := Nat.cast_pos.mpr hn0
  have hs : 0 < s := Real.sqrt_pos.mpr hnR
  have hss : s^2=n := Real.sq_sqrt hnR.le
  obtain ⟨role,hrole⟩ := exists_roles T K B hTK
  let μ := sampleLaw T K B
  let Γ := Gamma T K B role
  let P := univ.filter fun v => role v=0
  let Q := univ.filter fun v => role v=2
  let ecount (w : Sample V) : ℝ := (Γ w).edgeFinset.card
  let qcount (w : Sample V) : ℝ := ((Light T K B role w).cliqueFinset 8).card
  have hsum : A*(n*s) ≤ ∑ e ∈ candidatePairs K role, probability T K B role e.1 e.2 := by
    rw [probability_sum_candidates]
    calc
      _ = (η*n*s)/256 := by dsimp [A]; ring
      _ ≤ Qstar T K B/256 := div_le_div_of_nonneg_right hQ (by norm_num)
      _ ≤ _ := hrole
  have hcard : ((candidatePairs K role).card:ℝ) ≤ D*(n*s) := by
    have hh := candidatePairs_card K role hdeg
    convert hh using 1 <;> first | rfl | ring
  have hraw := density_with_bill T K B hTK role D A (n*s) (a*s) (u₀*s)
    hD hA (by positivity) (by positivity) (by positivity) hmin hcap hcard hsum
  have hu' : u₀*(4*D*(middleCount:ℝ)^2) ≤ lam*a :=
    (le_div_iff₀ (by positivity : 0 < 4*D*(middleCount:ℝ)^2)).mp huList
  have hsmall : 4*D*(middleCount:ℝ)^2 < lam*a*s := by
    have hh := (le_max_left _ _).trans_lt (hlarge _ hn)
    have hh' := (div_lt_iff₀ (show 0 < lam*a by positivity)).mp hh
    nlinarith
  have hcostCoeff : D*(middleCount:ℝ)^2*((u₀*s+1)/(a*s)) ≤ lam/2 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (show 0 < a*s by positivity)).mpr
    have hh := mul_le_mul_of_nonneg_right hu' hs.le
    nlinarith
  have hcost : D*(n*s)*(middleCount:ℝ)^2*((u₀*s+1)/(a*s)) ≤ (lam/2)*(n*s) := by
    have hh := mul_le_mul_of_nonneg_right hcostCoeff (show 0 ≤ n*s by positivity)
    calc
      _ = (D*(middleCount:ℝ)^2*((u₀*s+1)/(a*s)))*(n*s) := by ring
      _ ≤ _ := hh
  have hmean : 2*c*n*s ≤ μ.expect ecount := by dsimp [c]; linarith
  have hΓdeg (w : Sample V) (v : V) : ((Γ w).degree v:ℝ) ≤ D*s :=
    (Nat.cast_le.mpr ((Γ w).degree_le_of_le (Gamma_le T K B role w))).trans (hdeg v)
  have hecap (w : Sample V) : ecount w ≤ D*n*s := by
    have hh := edges_le_degree_cap (Γ w) (hΓdeg w)
    linarith [show 0 ≤ D*n*s by positivity]
  have hprob : p0 ≤ μ.prob (fun w => c*n*s ≤ ecount w) := by
    have hh := μ.prob_large_of_mean ecount (2*c*n*s) (D*n*s) (by positivity) (by positivity) hmean hecap
    have hth : 2*c*n*s/2=c*n*s := by ring
    have hr : (2*c*n*s)/(2*(D*n*s))=p0 := by dsimp [p0,c]; field_simp <;> ring
    simpa only [hth,hr] using hh
  have hfinish (seed : ActiveSeed T K) : Nonempty (F160.graph.Copy H) := by
    obtain ⟨f,_⟩ := complete_supported_seed T K H hKH seed hgrids
    exact ⟨f⟩
  by_contra hcopy
  have hbad (w : Sample V) : (Light T K B role w).cliqueFinset 8 ⊆ allBad T K B role w := by
    intro J hJ
    by_contra hclean
    obtain ⟨seed⟩ := seed_of_clean_light T K B hTK role w (SimpleGraph.mem_cliqueFinset_iff.mp hJ) hclean
    exact hcopy (hfinish seed)
  have hmany (w : Sample V) (hw : c*n*s ≤ ecount w) : δ*n^8 ≤ qcount w := by
    have hheavy : (Heavy T K B role w).CliqueFree 8 := by
      intro J hJ
      obtain ⟨seed⟩ := seed_of_heavy T K B hTK role w hJ
      exact hcopy (hfinish seed)
    have hPQ : (Γ w).IsBipartiteWith (P:Set V) Q := by simpa [P,Q] using Gamma_bipartite T K B role w
    have hid (v : V) (_ : v ∈ Q) (b : V) : (((Γ w).neighborFinset v).filter fun p => id p=b).card ≤ 1 := by
      apply (card_le_card (show ((Γ w).neighborFinset v).filter (fun p => id p=b) ⊆ {b} from ?_)).trans_eq (card_singleton b)
      intro p hp; exact mem_singleton.mpr (mem_filter.mp hp).2
    have hl : D*((1*ramseyBound 8 8:ℕ):ℝ)^2/c^2 ≤ s := by
      simpa only [one_mul] using ((le_max_left _ _).trans ((le_max_right _ _).trans (hlarge _ hn).le))
    exact marked_many_light_cliques (by decide : 2 ≤ 8) hT (by decide : 0 < 1) hPQ hid hheavy hc hn0 hw (hΓdeg w) hl
  have hcliqueMean : δ*n^8*p0 ≤ μ.expect qcount := by
    have hlower : δ*n^8*μ.prob (fun w => c*n*s ≤ ecount w) ≤ μ.expect qcount := by
      rw [FiniteLaw.prob,← FiniteLaw.expect_const_mul]
      apply μ.expect_mono
      intro w
      by_cases hw : c*n*s ≤ ecount w
      · simpa [hw] using hmany w hw
      · simp only [if_neg hw,mul_zero]; exact Nat.cast_nonneg _
    exact (mul_le_mul_of_nonneg_left hprob (by positivity : 0 ≤ δ*n^8)).trans hlower
  have hupper : μ.expect qcount ≤ μ.expect (fun w => ((allBad T K B role w).card:ℝ)) := by
    apply μ.expect_mono
    intro w
    exact Nat.cast_le.mpr (card_le_card (hbad w))
  have hbill := allBad_expect T K B hTK role h9 (u₀*s) (D*s) (a*s)
    (by positivity) (by positivity) (by positivity) hcap hmin hdeg
  rw [bad_budget D a u₀ n s hss] at hbill
  have hsize : 4*B0 < δ*p0*s := by
    have hh := (le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt (hlarge _ hn))
    have hh' := (div_lt_iff₀ (mul_pos hδ hp0)).mp hh
    nlinarith
  have hstrict := SingleWeak.bad_budget_strict (D^3) B0 u₀ n s δ p0 hs hss hδ hp0 huBad hsize
  exact (not_lt_of_ge (hcliqueMean.trans (hupper.trans hbill))) hstrict

end MixedCoverage
