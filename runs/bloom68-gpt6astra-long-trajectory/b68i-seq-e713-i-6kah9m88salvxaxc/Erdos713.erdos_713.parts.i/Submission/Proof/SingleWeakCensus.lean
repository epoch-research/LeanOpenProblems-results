import Submission.Proof.SingleWeakClean
import Submission.Proof.SingleWeakHeavy
import Submission.Proof.SingleWeakDensity

/-! Unconditional fixed-width physical census for the literal F160.
All constants, including the heavy threshold and the removal constant, are
fixed before u, the order cutoff, and the host. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Finset Subdivision WeakSector
open scoped Classical
namespace SingleWeak
attribute [local instance 2000] WeakSector.graphDecidable listFintype

noncomputable def sameCoefficient (D d : ℝ) (C : ℕ) : ℝ := (C : ℝ)^2*D^2/d
noncomputable def otherCoefficient (D d : ℝ) (C : ℕ) : ℝ := D^3 + (C : ℝ)^2*D^5/d^2

lemma bad_budget_le (D d u n s : ℝ) (C H : ℕ) (hD : 0 < D) (hd : 0 < d) (hs : 0 < s)
    (hss : s^2 = n) (hH : (H : ℝ) ≤ u*s) :
    n*(D*s)^3*n^5 + (C : ℝ)^2*H*(D*s)^2*n^7/(d*s) + (C : ℝ)^2*(D*s)^5*n^6/(d*s)^2 ≤
      sameCoefficient D d C*u*n^8 + otherCoefficient D d C*n^7*s := by
  have hn : 0 ≤ n := hss ▸ sq_nonneg s
  have hh := mul_le_mul_of_nonneg_right hH
    (show 0 ≤ (C : ℝ)^2*(D*s)^2*n^7/(d*s) by positivity)
  have hmid : (C : ℝ)^2*H*(D*s)^2*n^7/(d*s) ≤ (C : ℝ)^2*(u*s)*(D*s)^2*n^7/(d*s) := by
    calc
      _ = (H : ℝ)*((C : ℝ)^2*(D*s)^2*n^7/(d*s)) := by ring
      _ ≤ (u*s)*((C : ℝ)^2*(D*s)^2*n^7/(d*s)) := hh
      _ = _ := by ring
  calc
    _ ≤ n*(D*s)^3*n^5 + (C : ℝ)^2*(u*s)*(D*s)^2*n^7/(d*s) + (C : ℝ)^2*(D*s)^5*n^6/(d*s)^2 := by linarith
    _ = _ := by
      rw [← hss]
      unfold sameCoefficient otherCoefficient
      field_simp
      <;> ring

lemma bad_budget_strict (A B u n s δ p0 : ℝ) (hs : 0 < s) (hss : s^2 = n)
    (hδ : 0 < δ) (hp0 : 0 < p0) (hu : 4*A*u ≤ δ*p0) (hsize : 4*B < δ*p0*s) :
    A*u*n^8+B*n^7*s < δ*n^8*p0 := by
  have hn : 0 < n := hss ▸ sq_pos_of_pos hs
  have hfirst := mul_le_mul_of_nonneg_right hu (pow_nonneg hn.le 8)
  have hsecond := mul_lt_mul_of_pos_right hsize (show 0 < n^7*s by positivity)
  have he : (δ*p0*s)*(n^7*s) = δ*n^8*p0 := by
    calc
      _ = δ*p0*n^7*s^2 := by ring
      _ = _ := by rw [hss]; ring
  rw [he] at hsecond
  have hpos : 0 < δ*n^8*p0 := by positivity
  nlinarith

universe u
/-- Complete internal forcing: core, actual colored census, and the black
shore are the only local inputs. Heavy forcing and all collision estimates
are proved and discharged, not supplied as premises. -/
theorem colored_core_forcing (D η ζ : ℝ) (hD : 0 < D) (hη : 0 < η) (hζ : 0 < ζ)
    (C : ℕ) (hC : 0 < C) :
    ∃ u : ℝ, 0 < u ∧ ∃ N : ℕ, 1 ≤ N ∧
    ∀ (V : Type u) [Fintype V] (G K : SimpleGraph V), K ≤ G → ∀ χ : V → Bool,
      K.IsBipartiteWith {v | χ v = false} {v | χ v = true} → N ≤ Fintype.card V →
      (∀ v, (K.degree v : ℝ) ≤ D*Real.sqrt (Fintype.card V)) →
      ∀ H : ℕ, (H : ℝ) ≤ u*Real.sqrt (Fintype.card V) →
      (∀ b a, χ b = false → K.Adj b a → η*Real.sqrt (Fintype.card V) ≤ (edgeCellCount G K C H b a : ℝ)) →
      ∀ role : V → Fin 4, Aligned χ role → ζ*(Fintype.card V : ℝ)^2 ≤ coloredCells G K C H role →
      Nonempty (F160.graph.Copy G) := by
  have hCr : (0 : ℝ) < C := by exact_mod_cast hC
  let d := η/(C : ℝ)
  have hd : 0 < d := div_pos hη hCr
  let a := ζ/((C : ℝ)*D)
  have ha : 0 < a := by dsimp [a]; positivity
  let lam := rawDensity D a
  have hlam : 0 < lam := rawDensity_pos hD ha
  let c := lam/4
  have hc : 0 < c := by dsimp [c]; positivity
  let p0 := lam/(4*D)
  have hp0 : 0 < p0 := by dsimp [p0]; positivity
  have hT : 2 ≤ heavyThreshold := by norm_num [heavyThreshold]
  let ε := markedEpsilon 8 C heavyThreshold c
  have hε : 0 < ε := markedEpsilon_pos hT hC hc
  let δ := SimpleGraph.cliqueRemovalBound 8 (ε/2)
  have hδ : 0 < δ := SimpleGraph.cliqueRemovalBound_pos 8 (half_pos hε)
  let A := sameCoefficient D d C
  let B := otherCoefficient D d C
  have hA : 0 < A := by dsimp [A,sameCoefficient]; positivity
  let u₀ := min (lockWidth D d C 160) (min (lam*d/(2*D*(middleCount : ℝ)^2)) (δ*p0/(4*A)))
  have hu₀ : 0 < u₀ := by
    apply lt_min (lockWidth_pos hD hd C 160)
    apply lt_min
    · have ht : (0 : ℝ) < middleCount := by norm_num [middleCount]
      positivity
    · positivity
  have huLock : u₀ ≤ lockWidth D d C 160 := min_le_left _ _
  have huList : u₀ ≤ lam*d/(2*D*(middleCount : ℝ)^2) := (min_le_right _ _).trans (min_le_left _ _)
  have huBad : 4*A*u₀ ≤ δ*p0 := by
    have hh : u₀ ≤ δ*p0/(4*A) := (min_le_right _ _).trans (min_le_right _ _)
    have hh' := (le_div_iff₀ (show 0 < 4*A by positivity)).1 hh
    nlinarith
  obtain ⟨N₁,hN₁,hLock⟩ := black_rooted_locks.{u} D η hD hη C 160 hC
  obtain ⟨N₂,hN₂,hlarge⟩ := exists_order_sqrt_gt
    (max (D*((C*ramseyBound 8 8 : ℕ) : ℝ)^2/c^2) (4*B/(δ*p0)))
  refine ⟨u₀,hu₀,max N₁ N₂,le_trans hN₁ (le_max_left _ _),?_⟩
  intro V _ G K hKG χ hχ hn hdeg H hH hcore role halign hcolored
  have hn₁ : N₁ ≤ Fintype.card V := (le_max_left _ _).trans hn
  have hn₂ : N₂ ≤ Fintype.card V := (le_max_right _ _).trans hn
  have hn0 : 0 < Fintype.card V := lt_of_lt_of_le (by omega : 0 < N₂) hn₂
  let n : ℝ := Fintype.card V
  let s := Real.sqrt n
  have hnR : 0 < n := by change (0 : ℝ) < Fintype.card V; exact_mod_cast hn0
  have hs : 0 < s := Real.sqrt_pos.2 hnR
  have hss : s^2 = n := Real.sq_sqrt hnR.le
  let μ := listLaw K
  let Γ (B : Lists V) := listGamma G K C H role B
  let P := univ.filter fun v => role v = 0
  let Q := univ.filter fun v => role v = 2
  let R (B : Lists V) := markedLight (Γ B) P (firstMiddle B) heavyThreshold
  let qcount (B : Lists V) : ℝ := ((R B).cliqueFinset 8).card
  let ecount (B : Lists V) : ℝ := (Γ B).edgeFinset.card
  have hΓdeg (B : Lists V) (v : V) : ((Γ B).degree v : ℝ) ≤ D*s :=
    (show ((Γ B).degree v : ℝ) ≤ K.degree v by
      exact_mod_cast (Γ B).degree_le_of_le (listGamma_le G K C H role B)).trans (hdeg v)
  have hmin : ∀ p, role p = 0 → 0 < K.degree p → d*s ≤ K.degree p := by
    intro p hp hpdeg
    have hh := black_active_degree_floor G K hKG C H hC χ (η*s) hcore p (halign.1 p (Or.inl hp)) hpdeg
    simpa only [d,div_mul_eq_mul_div] using hh
  have hsum : a*(n*s) ≤ ∑ e ∈ candidatePairs K role, incidenceProbability G K C H role e.1 e.2 := by
    have hh := coloredCells_le_probability_sum G K hKG C H role (by positivity : 0 ≤ D*s) hdeg
    have he : ((C : ℝ)*(D*s))*(a*(n*s)) = ζ*n^2 := by
      dsimp [a]
      field_simp
      nlinarith [hss]
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < (C : ℝ)*(D*s))).1
    rw [he]
    exact hcolored.trans hh
  have hcard : ((candidatePairs K role).card : ℝ) ≤ D*(n*s) := by
    have hh := candidatePairs_card K role hdeg
    convert hh using 1 <;> first | rfl | ring
  have hraw := list_density_with_bill G K hKG C H role D a (n*s) (d*s)
    hD ha (by positivity) (by positivity) hmin hcard hsum
  have hcostCoeff : D*(middleCount : ℝ)^2*H/(d*s) ≤ lam/2 := by
    have ht : (0 : ℝ) < middleCount := by norm_num [middleCount]
    have hu' := (le_div_iff₀ (show 0 < 2*D*(middleCount : ℝ)^2 by positivity)).1 huList
    have hu's := mul_le_mul_of_nonneg_right hu' hs.le
    have hh := mul_le_mul_of_nonneg_left hH (show (0 : ℝ) ≤ D*(middleCount : ℝ)^2 by positivity)
    apply (div_le_iff₀ (show 0 < d*s by positivity)).2
    nlinarith
  have hcost : D*(n*s)*(middleCount : ℝ)^2*H/(d*s) ≤ (lam/2)*(n*s) := by
    have hh := mul_le_mul_of_nonneg_right hcostCoeff (show 0 ≤ n*s by positivity)
    calc
      _ = (D*(middleCount : ℝ)^2*H/(d*s))*(n*s) := by ring
      _ ≤ _ := hh
  have hmean : 2*c*n*s ≤ μ.expect ecount := by dsimp [c]; linarith
  have hecap (B : Lists V) : ecount B ≤ D*n*s := by
    have hh := edges_le_degree_cap (Γ B) (hΓdeg B)
    linarith [show 0 ≤ D*n*s by positivity]
  have hprob : p0 ≤ μ.prob (fun B => c*n*s ≤ ecount B) := by
    have hh := μ.prob_large_of_mean ecount (2*c*n*s) (D*n*s) (by positivity) (by positivity) hmean hecap
    have ht : 2*c*n*s/2 = c*n*s := by ring
    have hr : (2*c*n*s)/(2*(D*n*s)) = p0 := by dsimp [p0,c]; field_simp <;> ring
    simpa only [ht,hr] using hh
  have hHlock : (H : ℝ) ≤ lockWidth D d C 160*s :=
    hH.trans (mul_le_mul_of_nonneg_right huLock hs.le)
  have hfinish (seed : OrientedSeed K {v | χ v = false}) : Nonempty (F160.graph.Copy G) := by
    obtain ⟨f,_⟩ := complete_black_seed K _ seed (hLock V G K hKG χ hχ hn₁ hdeg H hHlock hcore)
    exact ⟨(SimpleGraph.Copy.ofLE K G hKG).comp f⟩
  by_contra hcopy
  have hbad (B : Lists V) : (R B).cliqueFinset 8 ⊆ allBad G K C H role B := by
    intro J hJ
    by_contra hclean
    obtain ⟨seed⟩ := seed_of_clean_light_clique G K C H heavyThreshold χ role halign B (SimpleGraph.mem_cliqueFinset_iff.1 hJ) hclean
    exact hcopy (hfinish seed)
  have hmany (B : Lists V) (hB : c*n*s ≤ ecount B) : δ*n^8 ≤ qcount B := by
    have hheavy : (markedHeavy (Γ B) P (firstMiddle B) heavyThreshold).CliqueFree 8 := by
      intro J hJ
      obtain ⟨seed⟩ := seed_of_heavy_clique G K C H χ role halign B hJ
      exact hcopy (hfinish seed)
    have hPQ : (Γ B).IsBipartiteWith (P : Set V) Q := by simpa [P,Q] using listGamma_bipartite G K C H role B
    exact marked_many_light_cliques (by decide : 2 ≤ 8) hT hC hPQ
      (fun v hv b => listGamma_same_middle_cap G K hKG C H role B v b (mem_filter.1 hv).2)
      hheavy hc hn0 hB (hΓdeg B) ((le_max_left _ _).trans_lt (hlarge _ hn₂)).le
  have hcliqueMean : δ*n^8*p0 ≤ μ.expect qcount := by
    have hlower : δ*n^8*μ.prob (fun B => c*n*s ≤ ecount B) ≤ μ.expect qcount := by
      rw [FiniteLaw.prob,← FiniteLaw.expect_const_mul]
      apply μ.expect_mono
      intro B
      by_cases hB : c*n*s ≤ ecount B
      · simpa [hB] using hmany B hB
      · simp only [if_neg hB,mul_zero]
        exact Nat.cast_nonneg _
    exact (mul_le_mul_of_nonneg_left hprob (by positivity : 0 ≤ δ*n^8)).trans hlower
  have hbill := allBad_expect G K hKG C H role (by positivity : 0 ≤ D*s) (by positivity : 0 < d*s) hdeg hmin
  have hupper : μ.expect qcount ≤ μ.expect (fun B => ((allBad G K C H role B).card : ℝ)) := by
    apply μ.expect_mono
    intro B
    change (((R B).cliqueFinset 8).card : ℝ) ≤ (allBad G K C H role B).card
    exact_mod_cast card_le_card (hbad B)
  have hbudget := bad_budget_le D d u₀ n s C H hD hd hs hss hH
  have hsize : 4*B < δ*p0*s := by
    have hh := (div_lt_iff₀ (mul_pos hδ hp0)).1 ((le_max_right _ _).trans_lt (hlarge _ hn₂))
    nlinarith
  have hstrict := bad_budget_strict A B u₀ n s δ p0 hs hss hδ hp0 huBad hsize
  exact (not_lt_of_ge (hcliqueMean.trans (hupper.trans (hbill.trans hbudget)))) hstrict

end SingleWeak
