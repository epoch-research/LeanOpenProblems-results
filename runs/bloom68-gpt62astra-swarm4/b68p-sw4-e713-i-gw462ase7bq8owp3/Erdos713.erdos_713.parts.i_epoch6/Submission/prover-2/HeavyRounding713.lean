import Submission.HeavyRoundEdges713
import Submission.HeavyRoundExcess713
import Submission.HeavyRoundScales713
import Submission.HeavyQuotientLift713

/-! Final finite rounding and pruning (§4–5), on the original class type.
`exists_rounded_free_quotient` is the raw tolerance-first API.
`exists_pruned_dense_rounding` retains the explicit class graph, the pruning
certificate, and sharper constants. Neither pads nor samples the class type. -/
namespace HeavyTag713
open SimpleGraph Route713 Finset Rounding
open scoped Classical symmDiff
variable {V C : Type*} [Fintype V] [Fintype C]

/-- Physical hypotheses, with exact natural scales and ordered-pair L1
including the diagonal. The pairwise-disjoint parts need not cover `V`. -/
structure RoundInput (G : SimpleGraph V) (part : C → Finset V) (s q : ℕ) (δ : ℝ) : Prop where
  cardV : Fintype.card V = s*q^2
  edges : (1-δ)*(Fintype.card V:ℝ)*(s*q:ℕ) ≤ 2*(G.edgeFinset.card:ℝ)
  degree : ∀ x, (G.degree x:ℝ) ≤ 2*(s*q:ℕ)
  free : (H s).Free G
  moment : (∑ x, ∑ z, |(cn G x z:ℝ)-s|) ≤ δ*s*(Fintype.card V:ℝ)^2
  disjoint : ∀ i j, i ≠ j → Disjoint (part i) (part j)
  size : ∀ i, (1-δ)*(s:ℝ) ≤ (part i).card ∧ ((part i).card:ℝ) ≤ (1+δ)*s
  covered : (1-δ)*(Fintype.card V:ℝ) ≤ (univ.biUnion part).card
  close : ∀ i, ∀ x ∈ part i, ∀ z ∈ part i, ((G.neighborFinset x ∆ G.neighborFinset z).card:ℝ) ≤ δ*(s*q:ℕ)

/-- Conventional raw-count constructor, for clients using a concrete equality
or adjacency decider. A near-optimal *maximum degree* instead of `2D`, the
sum of the part sizes instead of the union size, and mathlib set codegrees
all suffice. -/
theorem RoundInput.of_maxDegree (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]
    (P : C → Finset V) {s q : ℕ} {δ : ℝ} (d1 : δ ≤ 1) (hn : Fintype.card V = s*q^2)
    (he : (1-δ)*(Fintype.card V:ℝ)*(s*q:ℕ) ≤ 2*(G.edgeFinset.card:ℝ))
    (hΔ : (G.maxDegree:ℝ) ≤ (1+δ)*(s*q:ℕ)) (hf : (H s).Free G)
    (hL : (∑ x, ∑ z, |((G.commonNeighbors x z).ncard:ℝ)-s|) ≤ δ*s*(Fintype.card V:ℝ)^2)
    (hd : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hsize : ∀ i, (1-δ)*(s:ℝ) ≤ (P i).card ∧ ((P i).card:ℝ) ≤ (1+δ)*s)
    (hu : (1-δ)*(Fintype.card V:ℝ) ≤ ((∑ i, (P i).card : ℕ):ℝ))
    (hc : ∀ i, ∀ x ∈ P i, ∀ z ∈ P i, ((G.neighborFinset x ∆ G.neighborFinset z).card:ℝ) ≤ δ*(s*q:ℕ)) :
    RoundInput G P s q δ := by
  refine ⟨hn,?_,?_,hf,?_,hd,hsize,?_,?_⟩
  · simpa only [edgeFinset_card,← Nat.card_eq_fintype_card] using he
  · intro x
    have one : (G.degree x:ℝ) ≤ G.maxDegree := by exact_mod_cast G.degree_le_maxDegree x
    have h := (one.trans hΔ).trans (mul_le_mul_of_nonneg_right (show 1+δ ≤ 2 by linarith) (Nat.cast_nonneg (s*q)))
    simpa only [← card_neighborSet_eq_degree,← Nat.card_eq_fintype_card] using h
  · simpa only [cn_eq_ncard] using hL
  · rw [← sum_sizes P hd,← Nat.cast_sum]; exact hu
  · simpa only [neighDiff_eq_ncard] using hc

/-- Explicit certificate: `R` is obtained by successively isolating vertices
of current degree in `[1,412]` of the `1-τ` dense-block graph. All `m` class
labels survive. `δ` can be any nonnegative number at most `τ²`. -/
theorem exists_pruned_dense_rounding (G : SimpleGraph V) (part : C → Finset V)
    {s q : ℕ} {δ τ : ℝ} (hs : 10^10 ≤ s) (hτ : 0 < τ) (htiny : τ ≤ 1/10^16)
    (hδ : 0 ≤ δ) (hδτ : δ ≤ τ^2) (hq : 1 ≤ τ*q) (h : RoundInput G part s q δ) :
    ∃ R : SimpleGraph C, LowPruning 413 (denseQuotient G part τ) R ∧ R ≤ denseQuotient G part τ ∧
      (∀ i, 0 < R.degree i → 413 ≤ R.degree i) ∧
      (denseQuotient G part τ).edgeFinset.card ≤ R.edgeFinset.card + 412*Fintype.card C ∧
      NonFano.B.Free R ∧ |(Fintype.card C:ℝ)-(q:ℝ)^2| ≤ 3*δ*(q:ℝ)^2 ∧
      (1-2000*τ)*(q:ℝ)^3 ≤ 2*(R.edgeFinset.card:ℝ) ∧ (offExcess R:ℝ) ≤ 8*δ*(q:ℝ)^4 := by
  have hs0 : 0 < (s:ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 10^10) hs
  have ht : τ ≤ 1/16 := by linarith only [htiny]
  have dt : δ ≤ τ := by nlinarith only [hδτ,mul_nonneg hτ.le (show 0 ≤ 1-τ by linarith)]
  have small : δ ≤ 1/16 := dt.trans ht
  have hn : (Fintype.card V:ℝ) = (s:ℝ)*(q:ℝ)^2 := by exact_mod_cast h.cardV
  have lower (i : C) : (7/8)*(s:ℝ) ≤ (part i).card :=
    (mul_le_mul_of_nonneg_right (by linarith : (7/8:ℝ) ≤ 1-δ) hs0.le).trans (h.size i).1
  have half (i : C) : (s:ℝ)/2 ≤ (part i).card := by linarith only [lower i,hs0]
  have hw (i : C) : (3/4)*(s:ℝ) ≤ (1-2*τ)*(part i).card := calc
    _ ≤ (7/8)*((7/8)*(s:ℝ)) := by linarith only [hs0]
    _ ≤ _ := mul_le_mul (by linarith only [ht]) (lower i) (by positivity) (by linarith only [ht])
  have coarse : ∀ i, (1-τ)*(s:ℝ) ≤ (part i).card ∧ ((part i).card:ℝ) ≤ (1+τ)*s := fun i =>
    ⟨(mul_le_mul_of_nonneg_right (by linarith only [dt]) hs0.le).trans (h.size i).1,
      (h.size i).2.trans (mul_le_mul_of_nonneg_right (by linarith only [dt]) hs0.le)⟩
  let Q := denseQuotient G part τ
  obtain ⟨R,cert,hle,deg,loss,free⟩ := exists_pruned_free_quotient G Q part hs hτ.le htiny h.disjoint
    coarse (fun _ _ e => denseQuotient_missing G part e) (D := 413) (by decide) h.free
  obtain ⟨hm,order⟩ := class_order part h.disjoint hs0 hδ (by linarith : δ ≤ 1/2) hn h.size h.covered
  refine ⟨R,cert,hle,deg,loss,free,order,?_,?_⟩
  · have he := dense_edge_account G part h.disjoint (s := (s:ℝ)) (τ := τ) (a := (1+δ)*s)
        (w := δ*((s:ℝ)*q)) (k := 2*((s:ℝ)*q)) hs0 hτ (by positivity)
        (mul_le_mul_of_nonneg_right (by linarith only [small]) hs0.le) (by positivity)
        (fun x => by simpa only [Nat.cast_mul] using h.degree x) (fun i => ⟨half i,(h.size i).2⟩)
        (fun i x hx z hz => by simpa only [Nat.cast_mul] using h.close i x hx z hz)
    have loss' : (Q.edgeFinset.card:ℝ) ≤ R.edgeFinset.card+412*(Fintype.card C:ℝ) := by exact_mod_cast loss
    exact pruned_edge_scale hs0 (Nat.cast_nonneg q) hτ ht hq hδ hδτ hn hm h.covered
      (by simpa only [Nat.cast_mul] using h.edges) he (by dsimp only [Q] at loss'; linarith only [loss'])
  · apply excess_scale hs0 hn
    have mono : (offExcess R:ℝ) ≤ offExcess Q := by exact_mod_cast offExcess_mono hle
    exact (mul_le_mul_of_nonneg_left mono (by positivity)).trans
      ((dense_excess_account G part h.disjoint hs0.le half hw).trans h.moment)

/-- Density tolerance for the high-level extraction. -/
noncomputable def roundingTau (ε : ℝ) : ℝ := min (ε/10000) (1/10^16)

/-- Explicit tolerances, stronger than the existential interface: take
`τ = min(ε/10000,10⁻¹⁶)`, physical tolerance `τ²`, `S = 10¹⁰`, and any
`q ≥ 1/τ`. Outputs use the *target* scale `q`, not `sqrt(card C)`. -/
theorem rounded_free_explicit (G : SimpleGraph V) (part : C → Finset V)
    {s q : ℕ} {ε : ℝ} (hε : 0 < ε) (hs : 10^10 ≤ s) (hq : 1 ≤ roundingTau ε*q)
    (h : RoundInput G part s q ((roundingTau ε)^2)) :
    ∃ R : SimpleGraph C, NonFano.B.Free R ∧ |(Fintype.card C:ℝ)-(q:ℝ)^2| ≤ ε*(q:ℝ)^2 ∧
      (1-ε)*(q:ℝ)^3 ≤ 2*(R.edgeFinset.card:ℝ) ∧ (offExcess R:ℝ) ≤ ε*(q:ℝ)^4 := by
  let τ := roundingTau ε
  have ht : 0 < τ := lt_min (by positivity) (by norm_num)
  have tiny : τ ≤ 1/10^16 := min_le_right ..
  have te : τ ≤ ε/10000 := min_le_left ..
  have t2 : τ^2 ≤ τ := by nlinarith only [mul_nonneg ht.le (show 0 ≤ 1-τ by linarith only [tiny])]
  obtain ⟨R,_,_,_,_,hf,hm,he,hx⟩ := exists_pruned_dense_rounding G part hs ht tiny (sq_nonneg τ) le_rfl hq h
  exact ⟨R,hf,hm.trans (mul_le_mul_of_nonneg_right (by linarith only [t2,te,hε]) (by positivity)),
    (mul_le_mul_of_nonneg_right (by linarith only [te,hε]) (by positivity)).trans he,
    hx.trans (mul_le_mul_of_nonneg_right (by linarith only [t2,te,hε]) (by positivity))⟩

/-- Tolerance-first finite extraction, uniform in the host and class types
and in the scales. The excess is ordered, off diagonal, and truncated in `ℕ`.
There is no inherited degree lower bound, exact-cover or exact-class-size premise. -/
theorem exists_rounded_free_quotient (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ S Qmin : ℕ, ∀ (s q : ℕ), S ≤ s → Qmin ≤ q →
    ∀ {V C : Type*} [Fintype V] [Fintype C] (G : SimpleGraph V) (part : C → Finset V),
      Fintype.card V = s*q^2 →
      (1-δ)*(Fintype.card V:ℝ)*(s*q:ℕ) ≤ 2*(G.edgeFinset.card:ℝ) →
      (∀ x, (G.degree x:ℝ) ≤ 2*(s*q:ℕ)) → (H s).Free G →
      (∑ x, ∑ z, |(cn G x z:ℝ)-s|) ≤ δ*s*(Fintype.card V:ℝ)^2 →
      (∀ i j, i ≠ j → Disjoint (part i) (part j)) →
      (∀ i, (1-δ)*(s:ℝ) ≤ (part i).card ∧ ((part i).card:ℝ) ≤ (1+δ)*s) →
      (1-δ)*(Fintype.card V:ℝ) ≤ (univ.biUnion part).card →
      (∀ i, ∀ x ∈ part i, ∀ z ∈ part i, ((G.neighborFinset x ∆ G.neighborFinset z).card:ℝ) ≤ δ*(s*q:ℕ)) →
      ∃ R : SimpleGraph C, NonFano.B.Free R ∧ |(Fintype.card C:ℝ)-(q:ℝ)^2| ≤ ε*(q:ℝ)^2 ∧
        (1-ε)*(q:ℝ)^3 ≤ 2*(R.edgeFinset.card:ℝ) ∧
        ((∑ i, ∑ j, if i ≠ j then cn R i j - 1 else 0 : ℕ):ℝ) ≤ ε*(q:ℝ)^4 := by
  let τ := roundingTau ε
  have ht : 0 < τ := lt_min (by positivity) (by norm_num)
  refine ⟨τ^2,sq_pos_of_pos ht,10^10,⌈1/τ⌉₊,?_⟩
  intro s q hs hq V C _ _ G part hn he hdeg hf hL hd hsize hu hclose
  have hqr : (1:ℝ)/τ ≤ (q:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hq)
  have hq' := (div_le_iff₀ ht).mp hqr
  exact rounded_free_explicit G part hε hs (by simpa only [mul_comm] using hq')
    ⟨hn,he,hdeg,hf,hL,hd,hsize,hu,hclose⟩

end HeavyTag713
