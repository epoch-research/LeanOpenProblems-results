import Submission.E713.PortTrimDegrees
import Submission.E713.PortTrimCodeg
import Submission.E713.PortAdjTrim

/-! # Regular thinning on the original labels

`trim_regular_varying` is for the hereditary-record argument: no codegree
trim is needed and the constants are uniform in the varying `L i`.
`trim_regular_sequence` is for fixed `L`: cap degrees, cut high-codegree
edges, then peel low degrees. The same family works for *all* later choices
of the edge-codegree tolerance. It does not require a uniform near bound as
the tolerance tends to zero, nor extraction of a subsequence. -/

open Filter Finset SimpleGraph
open scoped Classical BigOperators Topology
noncomputable section
namespace E713.Port

/-- Case A: pointwise regularization with a varying hereditary-record value. -/
theorem trim_regular_varying {I : Type*} {n : I → ℕ} (G : (i : I) → SimpleGraph (Fin (n i)))
    {L : I → ℝ} {δ : ℝ} (hL : ∀ i, 0 < L i) (hδ : 0 < δ) (hh : ∀ i, HereditaryBound (G i) (L i)) :
    ∃ H : (i : I) → SimpleGraph (Fin (n i)), (∀ i, H i ≤ G i) ∧
      (∀ i, SemiRegular (H i) ((δ/8)*L i*Real.sqrt (n i)) ((64/δ)^2*L i*Real.sqrt (n i))) ∧
      ∀ i, (Darts (G i) : ℝ)-Darts (H i) ≤ δ*L i*n i*Real.sqrt (n i) := by
  choose H hsub hreg hloss using fun i => trim_regular (hL i) hδ (hh i)
  exact ⟨H,hsub,fun i => by simpa only [Fintype.card_fin] using hreg i,
    fun i => by simpa only [Fintype.card_fin] using hloss i⟩

/-- The middle edge-cut alone: `o(n√n)` dart loss, bounded additionally by any
prescribed positive budget at *every* index. On exceptional early indices
one may skip the cut without affecting the limit or edge-codegree result. -/
theorem trimCodeg_diagonal_budget {I : Type*} {l : Filter I} {n : I → ℕ}
    (G : (i : I) → SimpleGraph (Fin (n i))) {h : ℕ} {U ε : ℝ} (hn : Tendsto n l atTop) (hε : 0 < ε)
    (hf : ∀ᶠ i in l, (completeBipartiteGraph (Fin h) (Fin h)).Free (G i))
    (hd : ∀ᶠ i in l, ∀ x, ((G i).degree x : ℝ) ≤ U*Real.sqrt (n i)) :
    ∃ K : (i : I) → SimpleGraph (Fin (n i)), (∀ i, K i ≤ G i) ∧
      (∀ i, (Darts (G i) : ℝ)-Darts (K i) ≤ ε*(n i*Real.sqrt (n i))) ∧
      Tendsto (fun i => ((Darts (G i) : ℝ)-Darts (K i))/(n i*Real.sqrt (n i))) l (𝓝 0) ∧
      ∀ η : ℝ, 0 < η → ∀ᶠ i in l, ∀ x y, (K i).Adj x y → (C (K i) x y : ℝ) < η*Real.sqrt (n i) := by
  classical
  obtain ⟨J,hJ,hlim,hedge⟩ := exists_adjTrim G hn (trim_near_eventually G hf hd)
  let ok := fun i => (Darts (G i) : ℝ)-Darts (J i) ≤ ε*(n i*Real.sqrt (n i))
  have hok : ∀ᶠ i in l, ok i := by
    filter_upwards [hn.eventually_gt_atTop 0,hlim.eventually_lt_const hε] with i hni hi
    have hn' : 0 < (n i : ℝ) := Nat.cast_pos.mpr hni
    exact ((div_lt_iff₀ (mul_pos hn' (Real.sqrt_pos.mpr hn'))).mp hi).le
  let K (i : I) := if ok i then J i else G i
  have heq : ∀ᶠ i in l, K i = J i := hok.mono fun i hi => if_pos hi
  refine ⟨K,fun i => ?_,fun i => ?_,?_,adjTrim_edge_lt_real_of_le (heq.mono fun _ e => e.le) hedge⟩
  · dsimp only [K]; split <;> first | exact hJ i | rfl
  · dsimp only [K]; split_ifs with hi
    · exact hi
    · rw [sub_self]; positivity
  · apply hlim.congr'
    filter_upwards [heq] with i he
    rw [he]

/-- Case B: same-label semiregularity, small dart loss at every index, and
uniformly `o(√n)` actual edge codegrees. Only freeness is eventual. To budget
`ε n√n` rather than `δ L n√n`, take `δ = ε/L`. -/
theorem trim_regular_sequence {I : Type*} {l : Filter I} {n : I → ℕ}
    (G : (i : I) → SimpleGraph (Fin (n i))) {L δ : ℝ} {h : ℕ} (hn : Tendsto n l atTop)
    (hL : 0 < L) (hδ : 0 < δ) (hh : ∀ i, HereditaryBound (G i) L)
    (hf : ∀ᶠ i in l, (completeBipartiteGraph (Fin h) (Fin h)).Free (G i)) :
    ∃ H : (i : I) → SimpleGraph (Fin (n i)), (∀ i, H i ≤ G i) ∧
      (∀ i, SemiRegular (H i) ((δ/8)*L*Real.sqrt (n i)) ((64/δ)^2*L*Real.sqrt (n i))) ∧
      (∀ i, (Darts (G i) : ℝ)-Darts (H i) ≤ δ*L*n i*Real.sqrt (n i)) ∧
      ∀ η : ℝ, 0 < η → ∀ᶠ i in l, ∀ x y, (H i).Adj x y → (C (H i) x y : ℝ) < η*Real.sqrt (n i) := by
  classical
  choose J hJ hcap hhigh using fun i => trim_high (q := 64/δ) hL (by positivity) (hh i)
  have hfJ : ∀ᶠ i in l, (completeBipartiteGraph (Fin h) (Fin h)).Free (J i) :=
    hf.mono fun i hi hk => hi (hk.mono_right (hJ i))
  have hcJ (i : I) (x) : ((J i).degree x : ℝ) ≤ (64/δ)^2*L*Real.sqrt (n i) := by
    simpa only [Fintype.card_fin] using hcap i x
  obtain ⟨K,hK,hmid,_,hedge⟩ := trimCodeg_diagonal_budget J (ε := δ/2*L) hn (by positivity)
    hfJ (Eventually.of_forall hcJ)
  choose H hH hlo hpeel using fun i => trim_peel (K i) (lo := δ/8*L*Real.sqrt (n i)) (by positivity)
  refine ⟨H,fun i => ((hH i).trans (hK i)).trans (hJ i),fun i => ?_,fun i => ?_,?_⟩
  · exact ⟨hlo i,fun x => (Nat.cast_le.mpr (degree_le_of_le ((hH i).trans (hK i)))).trans (hcJ i x)⟩
  · have ha := hhigh i
    have hb := hmid i
    have hc := hpeel i
    have hq : 16/(64/δ) = δ/4 := by field_simp; ring
    rw [hq,Fintype.card_fin] at ha
    rw [Fintype.card_fin] at hc
    linarith only [ha,hb,hc]
  · intro η hη
    filter_upwards [hedge η hη] with i hi x y he
    exact (Nat.cast_le.mpr (trim_C_mono (hH i) x y)).trans_lt (hi x y (hH i he))

/-- Data for a subsequent regular-family theorem, with an absolute `ε n√n` dart
allowance. The near and edge conditions refer to the *same* family `graph`. -/
structure TrimmedFamily {I A : Type*} [Fintype A] {n : I → ℕ} (l : Filter I)
    (G : (i : I) → SimpleGraph (Fin (n i))) (F : SimpleGraph A) (L ε : ℝ) where
  graph : (i : I) → SimpleGraph (Fin (n i))
  sub : ∀ i, graph i ≤ G i
  low : ℝ
  high : ℝ
  low_pos : 0 < low
  high_pos : 0 < high
  regular : ∀ i, SemiRegular (graph i) (low*Real.sqrt (n i)) (high*Real.sqrt (n i))
  loss : ∀ i, (Darts (G i) : ℝ)-Darts (graph i) ≤ ε*(n i*Real.sqrt (n i))
  hereditary : ∀ i, HereditaryBound (graph i) L
  free : ∀ᶠ i in l, F.Free (graph i)
  near : ∀ η : ℝ, 0 < η → ∃ B : ℕ, ∀ᶠ i in l, ∀ x, (nearF (graph i) x ⌈η*Real.sqrt (n i)⌉₊).card ≤ B
  edge : ∀ η : ℝ, 0 < η → ∀ᶠ i in l, ∀ x y, (graph i).Adj x y → (C (graph i) x y : ℝ) < η*Real.sqrt (n i)

/-- Direct ordinary `F`-free interface; neither a near bound nor biclique freeness
is an additional input. No prescribed enumeration of `F` is required. -/
theorem trim_free_family {I A : Type*} [Fintype A] {l : Filter I} {n : I → ℕ}
    (F : SimpleGraph A) (hb : F.IsBipartite) (G : (i : I) → SimpleGraph (Fin (n i)))
    {L ε : ℝ} (hn : Tendsto n l atTop) (hL : 0 < L) (hε : 0 < ε)
    (hh : ∀ i, HereditaryBound (G i) L) (hf : ∀ᶠ i in l, F.Free (G i)) :
    Nonempty (TrimmedFamily l G F L ε) := by
  let δ := ε/L
  have hδ : 0 < δ := div_pos hε hL
  have hfK := hf.mono fun _ hi => trim_biclique_free hb (le_refl (Fintype.card A)) hi
  obtain ⟨H,hsub,hreg,hloss,hedge⟩ := trim_regular_sequence G hn hL hδ hh hfK
  have hfH := hfK.mono fun i hi (hk : completeBipartiteGraph (Fin (Fintype.card A)) (Fin (Fintype.card A)) ⊑ H i) =>
    hi (hk.mono_right (hsub i))
  have hδL : δ*L = ε := div_mul_cancel₀ _ hL.ne'
  refine ⟨⟨H,hsub,δ/8*L,(64/δ)^2*L,by positivity,by positivity,hreg,?_,
    fun i => (hh i).mono (hsub i),hf.mono (fun i hi hk => hi (hk.mono_right (hsub i))),
    trim_near_eventually H hfH (Eventually.of_forall fun i => (hreg i).2),hedge⟩⟩
  intro i
  simpa only [hδL,mul_assoc] using hloss i

end E713.Port
