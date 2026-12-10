import Mathlib

/-!
# The deterministic neighborhood-witness step of sampled robust expansion

This companion to `elementary-bucket-router.md` concerns finite neighborhood maps. For an
undirected graph take `N` to be its neighbor finsets. No probabilistic independence is used here:
there are only three scalar cardinality tests for each nonempty fingerprint. The probability
bounds for those tests are in the note. This file also checks the deterministic pruning core;
the short-path and greedy-halving arguments are in the note.
-/

namespace ElementaryBucketSampling
noncomputable section
open Finset
open scoped BigOperators Classical
variable {V : Type*} [DecidableEq V]

/-- Real-valued cardinality for inequalities with expansion parameters. -/
def sz (s : Finset V) : ℝ := s.card

omit [DecidableEq V] in
private lemma sz_nonneg (s : Finset V) : 0 ≤ sz s := Nat.cast_nonneg _
omit [DecidableEq V] in
private lemma sz_mono {s u : Finset V} (h : s ⊆ u) : sz s ≤ sz u :=
  Nat.cast_le.mpr (card_le_card h)
private lemma sz_union_le (s u : Finset V) : sz (s ∪ u) ≤ sz s + sz u := by
  unfold sz; exact_mod_cast card_union_le s u
private lemma sz_union3_le (s u t : Finset V) : sz (s ∪ u ∪ t) ≤ sz s + sz u + sz t :=
  (sz_union_le _ _).trans (add_le_add_left (sz_union_le _ _) _)
private lemma sz_sdiff_add {s u : Finset V} (h : s ⊆ u) : sz (u \ s) + sz s = sz u := by
  unfold sz; exact_mod_cast card_sdiff_add_card_eq_card h

def countTo (N : V → Finset V) (X Y : Finset V) : ℝ := ∑ x ∈ X, sz (N x ∩ Y)

/-- Allow `W` to overlap `X`: replacing it by `W \ X` only decreases its order. -/
def CutOn (N : V → Finset V) (V₀ : Finset V) (α t : ℝ) : Prop :=
  ∀ X ⊆ V₀, ∀ W ⊆ V₀, X.Nonempty → X.card ≤ V₀.card / 2 → sz W < α * sz X →
    t * sz X < countTo N X (V₀ \ (X ∪ W))

/-- Deterministic encoding: a positive-score maximizer gives a nonempty small witness.
Using `≤ t` for membership in the closure avoids tie-breaking between maximizers. -/
theorem fingerprint (N : V → Finset V) (X₀ : Finset V) (t : ℝ) (ht : 0 ≤ t)
    (hne : X₀.Nonempty) (hdeg : ∀ x ∈ X₀, t < sz (N x)) :
    ∃ R ⊆ X₀, R.Nonempty ∧ t * sz R ≤ sz (R.biUnion N) ∧
      ∀ x ∈ X₀, sz (N x \ R.biUnion N) ≤ t := by
  classical
  let f (R : Finset V) := sz (R.biUnion N) - t * sz R
  obtain ⟨R, hR, hm⟩ := X₀.powerset.exists_max_image f ⟨∅, mem_powerset.mpr (empty_subset _)⟩
  refine ⟨R, mem_powerset.mp hR, ?_, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hne
    have h := hm {x} (by simpa using hx)
    rw [nonempty_iff_ne_empty]; intro hr; subst R
    simp [f, sz] at h
    exact (not_lt_of_ge h) (hdeg x hx)
  · have h := hm ∅ (by simp)
    simpa [f, sz] using h
  · intro x hx
    by_cases hr : x ∈ R
    · have h : N x \ R.biUnion N = ∅ := sdiff_eq_empty_iff_subset.mpr (subset_biUnion_of_mem N hr)
      simpa [h, sz] using ht
    · have h := hm (insert x R) (mem_powerset.mpr (insert_subset hx (mem_powerset.mp hR)))
      simp only [f, biUnion_insert, sz, card_insert_of_notMem hr, Nat.cast_add, Nat.cast_one] at h ⊢
      have hh : ((N x \ R.biUnion N).card : ℝ) + (R.biUnion N).card = (N x ∪ R.biUnion N).card := by
        exact_mod_cast card_sdiff_add_card (N x) (R.biUnion N)
      linarith

/-- Pick as much of `U ∩ A` as fits in a test set of size `m`. -/
theorem truncateOverlap (U A : Finset V) (m : ℕ) (hm : m ≤ A.card) :
    ∃ T ⊆ A, T.card = m ∧ (sz (U \ T) ≤ sz (U \ A) ∨ sz (U \ T) + (m : ℝ) = sz U) := by
  classical
  by_cases hi : (U ∩ A).card ≤ m
  · obtain ⟨T, hIT, hTA, hTm⟩ := exists_subsuperset_card_eq inter_subset_right hi hm
    refine ⟨T, hTA, hTm, Or.inl (sz_mono ?_)⟩
    intro x hx
    simp only [mem_sdiff] at hx ⊢
    exact ⟨hx.1, fun h => hx.2 (hIT (mem_inter.mpr ⟨hx.1,h⟩))⟩
  · obtain ⟨T, hTI, hTm⟩ := exists_subset_card_eq (le_of_lt (lt_of_not_ge hi))
    exact ⟨T, hTI.trans inter_subset_right, hTm, Or.inr (by
      have h := sz_sdiff_add (hTI.trans inter_subset_left)
      simpa only [sz, hTm] using h)⟩

private lemma few_bad (N : V → Finset V) (X Y : Finset V) (ε τ : ℝ) (hτ : 0 < τ)
    (hcut : countTo N X Y ≤ ε * τ * sz X) :
    ∃ B ⊆ X, sz B ≤ ε * sz X ∧ ∀ x ∈ X \ B, sz (N x ∩ Y) ≤ τ := by
  classical
  let B := X.filter (fun x => τ < sz (N x ∩ Y))
  have hBX : B ⊆ X := filter_subset _ _
  refine ⟨B, hBX, (mul_le_mul_iff_right₀ hτ).mp ?_, ?_⟩
  · calc τ * sz B = ∑ _x ∈ B, τ := by simp [sz, mul_comm]
         _ ≤ ∑ x ∈ B, sz (N x ∩ Y) := sum_le_sum (fun i hi => (mem_filter.mp hi).2.le)
         _ ≤ countTo N X Y := sum_le_sum_of_subset_of_nonneg hBX (fun x _ _ => sz_nonneg _)
         _ ≤ τ * (ε * sz X) := by linarith only [hcut]
  · intro x hx
    obtain ⟨hx, hn⟩ := mem_sdiff.mp hx
    exact le_of_not_gt (fun h => hn (mem_filter.mpr ⟨hx,h⟩))

/-- The total number of escaped sampled neighbors of `R` is bounded by the sum of their
individual numbers, without any disjointness assumption. -/
private lemma escape_le (N : V → Finset V) (R Y : Finset V) (τ : ℝ)
    (h : ∀ x ∈ R, sz (N x ∩ Y) ≤ τ) : sz (R.biUnion N ∩ Y) ≤ τ * sz R := by
  have hsub : R.biUnion N ∩ Y ⊆ R.biUnion (fun x => N x ∩ Y) := by
    intro y hy
    obtain ⟨hy, hY⟩ := mem_inter.mp hy
    obtain ⟨x, hx, hxy⟩ := mem_biUnion.mp hy
    exact mem_biUnion.mpr ⟨x,hx,mem_inter.mpr ⟨hxy,hY⟩⟩
  calc sz (R.biUnion N ∩ Y) ≤ _ := sz_mono hsub
       _ ≤ ∑ x ∈ R, sz (N x ∩ Y) := by unfold sz; exact_mod_cast card_biUnion_le
       _ ≤ ∑ _x ∈ R, τ := sum_le_sum h
       _ = τ * sz R := by simp [sz, mul_comm]

variable [Fintype V]

private lemma degree_of_cut (N : V → Finset V) {α t : ℝ} (hord : 2 ≤ Fintype.card V)
    (hα : 0 < α) (hcut : CutOn N univ α t) (x : V) : t < sz (N x) := by
  have hc : ({x} : Finset V).card ≤ (univ : Finset V).card / 2 := by
    simp only [card_singleton, card_univ]; omega
  have hsmall : sz (∅ : Finset V) < α * sz {x} := by simpa [sz] using hα
  have h := hcut {x} (subset_univ _) ∅ (subset_univ _) (singleton_nonempty _) hc hsmall
  calc t = t * sz {x} := by simp [sz]
       _ < _ := h
       _ = sz (N x ∩ (univ \ ({x} ∪ ∅))) := by simp [countTo]
       _ ≤ _ := sz_mono inter_subset_left

def closure (N : V → Finset V) (U : Finset V) (t : ℝ) : Finset V :=
  univ.filter (fun x => sz (N x \ U) ≤ t)

/-- Two one-sided versions of the scalar deviation bound with additive cost per witness vertex. -/
def Accurate (Q : Finset V) (p ε K : ℝ) (R Z : Finset V) : Prop :=
  (1 - ε) * (p * sz Z) ≤ sz (Z ∩ Q) + K * sz R ∧
  sz (Z ∩ Q) ≤ (1 + ε) * (p * sz Z) + K * sz R

/-- The deterministic three-test calculation, stated for real cardinalities. -/
private lemma witnessBounds {ε k b Kᵣ τᵣ u a d : ℝ}
    (he : 0 < ε) (he1 : ε ≤ 1/100) (hk : 0 < k) (hb : 0 ≤ b)
    (hK : Kᵣ ≤ ε*b/16) (hτ : τᵣ ≤ ε*b/16) (hbu : b ≤ u)
    (hu : (1-ε)*u ≤ (1+ε)*k + τᵣ + Kᵣ)
    (ha : (1-ε)*k ≤ (1+ε)*a + Kᵣ) (hd : (1-ε)*d ≤ 2*ε*k + τᵣ + Kᵣ) :
    b ≤ 2*k ∧ u ≤ (1+3*ε)*k ∧ (1-3*ε)*k ≤ a ∧ d ≤ 3*ε*k := by
  have h1 : 0 < 1-ε := by linarith
  have hbb : b ≤ 2*k := by
    have h' := mul_le_mul_of_nonneg_left hbu h1.le
    nlinarith only [h',hu,hK,hτ, mul_le_mul_of_nonneg_right he1 hb,
      mul_le_mul_of_nonneg_right he1 hk.le,hk.le]
  have hh := mul_le_mul_of_nonneg_left hbb he.le
  have hK' : Kᵣ ≤ ε*k/8 := by linarith only [hK,hh]
  have hτ' : τᵣ ≤ ε*k/8 := by linarith only [hτ,hh]
  have hek := mul_pos he hk
  have h2 := mul_le_mul_of_nonneg_right he1 hek.le
  refine ⟨hbb,?_,?_,?_⟩
  · by_contra! h
    have hh := mul_lt_mul_of_pos_left h h1
    nlinarith only [hh,hu,hK',hτ',h2,hek]
  · by_contra! h
    have hh := mul_lt_mul_of_pos_left h (show 0 < 1+ε by linarith)
    nlinarith only [hh,ha,hK',hek, mul_nonneg he.le hek.le]
  · by_contra! h
    have hh := mul_lt_mul_of_pos_left h h1
    nlinarith only [hh,hd,hK',hτ',h2,hek]

/-- A failing sampled cut is impossible when the scalar tests hold for all fingerprints.
The assumptions `hK, hlarge` follow from `K = 40*log(2*n)/ε` and `pt ≥ 10^4*log(2*n)/ε²`.
`p > 0` and `p ≤ 1` are the sampling rate restrictions. -/
theorem sampleCut_of_tests (N : V → Finset V) (Q : Finset V) {p ε t K : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) (he : 0 < ε) (he1 : ε ≤ 1/100) (ht : 0 < t)
    (hK : K ≤ ε*(p*t)/16) (hlarge : 2 ≤ ε*(p*t)) (hord : 2 ≤ Fintype.card V)
    (hG : CutOn N univ (100*ε) t)
    (hq : sz Q ≤ (1+ε)*(p*sz (univ : Finset V)))
    (tests : ∀ R : Finset V, R.Nonempty → let U := R.biUnion N; let A := closure N U t
      Accurate Q p ε K R U ∧ Accurate Q p ε K R A ∧ Accurate Q p ε K R (U \ A)) :
    CutOn N Q ε (ε*(ε*(p*t)/16)) := by
  classical
  intro X hXQ W hWQ hXne hXhalf hW
  by_contra! hfail
  let τ := ε*(p*t)/16
  let k := sz X
  let Y := Q \ (X ∪ W)
  have hk : 0 < k := by unfold k sz; exact_mod_cast card_pos.mpr hXne
  have hτ : 0 < τ := by dsimp [τ]; positivity
  obtain ⟨B,hBX,hB,hgood⟩ := few_bad N X Y ε τ hτ hfail
  have hX₀ : (1-ε)*k ≤ sz (X \ B) := by
    change sz B ≤ ε*k at hB
    have hh : sz (X \ B) + sz B = k := sz_sdiff_add hBX
    linarith
  have hne : (X \ B).Nonempty := by
    apply card_pos.mp
    have h : 0 < sz (X \ B) := (mul_pos (by linarith : 0 < 1-ε) hk).trans_le hX₀
    unfold sz at h; exact_mod_cast h
  obtain ⟨R,hRX,hRne,hwide,hcovered⟩ := fingerprint N (X \ B) t ht.le hne
    (fun x _ => degree_of_cut N hord (by positivity) hG x)
  let U := R.biUnion N
  let A := closure N U t
  let r := sz R
  have hr : 1 ≤ r := by
    unfold r sz; exact_mod_cast (card_pos.mpr hRne : 1 ≤ R.card)
  have hr0 : 0 ≤ r := sz_nonneg _
  have hcov : X \ B ⊆ A := by
    intro x hx
    simpa [A,closure,U] using hcovered x hx
  obtain ⟨hU, hA, hD⟩ := tests R hRne
  change Accurate Q p ε K R U at hU
  change Accurate Q p ε K R A at hA
  change Accurate Q p ε K R (U \ A) at hD
  have hy : sz (U ∩ Y) ≤ τ*r := escape_le N R Y τ (fun x hx => hgood x (hRX hx))
  have h1 : U ∩ Q ⊆ X ∪ W ∪ (U ∩ Y) := by
    intro x hx
    simp only [Y,mem_inter,mem_sdiff,mem_union] at hx ⊢
    tauto
  have h2 : X \ B ⊆ A ∩ Q := by
    intro x hx; exact mem_inter.mpr ⟨hcov hx,hXQ (mem_sdiff.mp hx).1⟩
  have h3 : (U \ A) ∩ Q ⊆ B ∪ W ∪ (U ∩ Y) := by
    intro x hx
    obtain ⟨hu,hq'⟩ := mem_inter.mp hx
    obtain ⟨hu,ha'⟩ := mem_sdiff.mp hu
    have hb : x ∈ X → x ∈ B := fun h => Classical.byContradiction (fun hn => ha' (hcov (mem_sdiff.mpr ⟨h,hn⟩)))
    simp only [Y,mem_union,mem_inter,mem_sdiff]
    tauto
  have huQ := (sz_mono h1).trans (sz_union3_le X W (U ∩ Y))
  have haQ := sz_mono h2
  have hdQ := (sz_mono h3).trans (sz_union3_le B W (U ∩ Y))
  change sz W < ε*k at hW
  change sz B ≤ ε*k at hB
  change sz (U ∩ Q) ≤ k + sz W + sz (U ∩ Y) at huQ
  let b := (p*t)*r
  have hKᵣ : K*r ≤ ε*b/16 := by
    have h := mul_le_mul_of_nonneg_right hK hr0
    dsimp [b]; linarith only [h]
  have hτᵣ : τ*r ≤ ε*b/16 := by dsimp [τ,b]; ring_nf; rfl
  have hbu : b ≤ p*sz U := by
    have h := mul_le_mul_of_nonneg_left hwide hp.le
    simpa only [b,r,U,mul_assoc] using h
  have hbounds := witnessBounds (ε := ε) (k := k) (b := b) (Kᵣ := K*r) (τᵣ := τ*r)
    (u := p*sz U) (a := p*sz A) (d := p*sz (U \ A)) he he1 hk (by dsimp [b]; positivity)
    hKᵣ hτᵣ hbu (by linarith only [hU.1,huQ,hy,hW])
    (by linarith only [hX₀,hA.2,haQ]) (by linarith only [hD.1,hdQ,hB,hy,hW])
  obtain ⟨hb,hu,ha,hd⟩ := hbounds
  let M := (univ : Finset V).card / 2
  let m := min A.card M
  have hh : p*t ≤ b := by
    simpa [b] using mul_le_mul_of_nonneg_left hr (mul_pos hp ht).le
  have hεk : 1 ≤ ε*k := by
    have hh' := mul_le_mul_of_nonneg_left (hh.trans hb) he.le
    linarith only [hlarge,hh']
  have hhalfQ : 2*k ≤ sz Q := by
    have hn : 2 * X.card ≤ Q.card := by omega
    unfold k sz; exact_mod_cast hn
  have hhalfN : (1-ε)*(2*k) ≤ p*sz (univ : Finset V) := by
    have hl := mul_le_mul_of_nonneg_left (hhalfQ.trans hq) (by linarith : 0 ≤ 1-ε)
    nlinarith only [hl,mul_nonneg (sq_nonneg ε) (mul_nonneg hp.le (sz_nonneg (univ : Finset V)))]
  have hround : (1-3*ε)*k ≤ p*(M:ℝ) := by
    have hN : (univ : Finset V).card ≤ 2*M+1 := by dsimp [M]; omega
    have hNr : sz (univ : Finset V) ≤ 2*(M:ℝ)+1 := by unfold sz; exact_mod_cast hN
    have hNr' := mul_le_mul_of_nonneg_left hNr hp.le
    nlinarith only [hp1,hεk,hhalfN,hNr']
  have hm : (1-3*ε)*k ≤ p*(m:ℝ) := by
    by_cases h : A.card ≤ M
    · simpa only [m,min_eq_left h,sz] using ha
    · simpa only [m,min_eq_right (le_of_not_ge h)] using hround
  obtain ⟨T,hTA,hTm,hov⟩ := truncateOverlap U A m (min_le_left _ _)
  have hTsz : sz T = m := by unfold sz; exact_mod_cast hTm
  have hTlarge : k/2 ≤ p*sz T := by
    rw [hTsz]
    nlinarith only [hm, mul_le_mul_of_nonneg_right he1 hk.le,hk.le]
  have hTne : T.Nonempty := by
    by_contra! h
    rw [h] at hTlarge
    simp [sz] at hTlarge
    linarith
  have hW' : sz (U \ T) < (100*ε)*sz T := by
    have hmiss : p*sz (U \ T) ≤ 6*ε*k := by
      cases hov with
      | inl h =>
        have hh := (mul_le_mul_of_nonneg_left h hp.le).trans hd
        nlinarith only [hh,mul_nonneg he.le hk.le]
      | inr h =>
        have hh := congrArg (p * ·) h
        nlinarith only [hh,hm,hu]
    apply (mul_lt_mul_iff_right₀ hp).mp
    have hh := mul_le_mul_of_nonneg_left hTlarge (show 0 ≤ 100*ε by positivity)
    nlinarith only [hmiss,hh,mul_pos he hk]
  have hGT := hG T (subset_univ _) (U \ T) (subset_univ _) hTne
    (by rw [hTm]; exact min_le_right _ _) hW'
  refine (not_le_of_gt hGT) ?_
  calc countTo N T (univ \ (T ∪ (U \ T))) ≤ ∑ _x ∈ T, t := by
        apply sum_le_sum; intro x hx
        have hcl : sz (N x \ U) ≤ t := by
          have := hTA hx
          simpa [A,closure] using this
        refine (sz_mono ?_).trans hcl
        intro y hy
        simp only [mem_inter,mem_sdiff,mem_union,mem_univ,true_and] at hy ⊢
        tauto
       _ = t*sz T := by simp [sz,mul_comm]

/-- External neighbors in a specified ambient vertex set. -/
def ext (N : V → Finset V) (Q S : Finset V) : Finset V := S.biUnion N ∩ (Q \ S)

omit [Fintype V] in
/-- In the application `E` bounds all edges deleted, so every cut with empty residual
escaping boundary had at most `E` escaping edges before deletion. -/
theorem expansion_after_budget (N N' : V → Finset V) (Q : Finset V) {α u E : ℝ}
    (hG : CutOn N Q α u)
    (hE : ∀ S ⊆ Q, countTo N S (Q \ (S ∪ ext N' Q S)) ≤ E) :
    ∀ S ⊆ Q, S.Nonempty → 2*sz S ≤ sz Q → E ≤ u*sz S → α*sz S ≤ sz (ext N' Q S) := by
  intro S hSQ hne hhalf hsize
  by_contra! hfail
  have hhalf' : S.card ≤ Q.card / 2 := by
    unfold sz at hhalf
    have h : 2 * S.card ≤ Q.card := by exact_mod_cast hhalf
    omega
  have hbQ : ext N' Q S ⊆ Q := inter_subset_right.trans sdiff_subset
  exact (not_lt_of_ge (hE S hSQ)) (hsize.trans_lt (hG S hSQ _ hbQ hne hhalf' hfail))

omit [Fintype V] in
/-- Pruning with a global edge-deletion budget: if sets of size at least `z` still expand,
one may discard at most `z` vertices and recover ordinary expansion at every scale. -/
theorem pruneAbove (N : V → Finset V) (Q : Finset V) {α z : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hz0 : 0 ≤ z) (hz : z ≤ α*sz Q/20)
    (hG : ∀ S ⊆ Q, S.Nonempty → 2*sz S ≤ sz Q → z ≤ sz S → α*sz S ≤ sz (ext N Q S)) :
    ∃ P ⊆ Q, sz P ≤ z ∧ ∀ S ⊆ Q \ P, S.Nonempty → 2*sz S ≤ sz (Q \ P) →
      (α/2)*sz S ≤ sz (ext N (Q \ P) S) := by
  classical
  let opts := Q.powerset.filter (fun P => 2*sz P ≤ sz Q ∧ sz (ext N Q P) ≤ (α/2)*sz P)
  have h₀ : ∅ ∈ opts := by
    apply mem_filter.mpr; exact ⟨mem_powerset.mpr (empty_subset _), by simp [sz], by simp [ext,sz]⟩
  obtain ⟨P,hP,hmax⟩ := opts.exists_max_image sz ⟨_,h₀⟩
  obtain ⟨hpQ,hpHalf,hpOut⟩ := mem_filter.mp hP
  have hPQ := mem_powerset.mp hpQ
  have hpsz : sz P ≤ z := by
    by_contra! hlt
    have hpos := hz0.trans_lt hlt
    have hpne : P.Nonempty := by apply card_pos.mp; unfold sz at hpos; exact_mod_cast hpos
    have hh := hG P hPQ hpne hpHalf hlt.le
    nlinarith only [hh,hpOut,mul_pos hα hpos]
  refine ⟨P,hPQ,hpsz,?_⟩
  intro S hSr hne hShalf
  have hSQ : S ⊆ Q := hSr.trans sdiff_subset
  have hSpos : 0 < sz S := by unfold sz; exact_mod_cast card_pos.mpr hne
  have hdis : Disjoint P S := disjoint_left.mpr (fun _ hp hs => (mem_sdiff.mp (hSr hs)).2 hp)
  have hsum : sz (P ∪ S) = sz P + sz S := by unfold sz; exact_mod_cast card_union_of_disjoint hdis
  by_contra! hfail
  by_cases hhalf : 2*sz (P ∪ S) ≤ sz Q
  · have hsub : ext N Q (P ∪ S) ⊆ ext N Q P ∪ ext N (Q \ P) S := by
      intro x hx
      simp only [ext,mem_inter,mem_sdiff,mem_biUnion,mem_union] at hx ⊢
      obtain ⟨⟨v,hv,hxv⟩,hq,hn⟩ := hx
      rcases hv with hp | hs
      · exact Or.inl ⟨⟨v,hp,hxv⟩,hq,fun h => hn (Or.inl h)⟩
      · exact Or.inr ⟨⟨v,hs,hxv⟩,⟨hq,fun h => hn (Or.inl h)⟩,fun h => hn (Or.inr h)⟩
    have hbnd := (sz_mono hsub).trans (sz_union_le _ _)
    have hopt : P ∪ S ∈ opts := mem_filter.mpr ⟨mem_powerset.mpr (union_subset hPQ hSQ),hhalf,by
      rw [hsum]; linarith only [hbnd,hpOut,hfail]⟩
    have h := hmax _ hopt
    linarith only [h,hsum,hSpos]
  · have hQ := mul_le_mul_of_nonneg_right hα1 (sz_nonneg Q)
    have hSbig : sz Q/10 ≤ sz S := by linarith only [not_le.mp hhalf,hsum,hpsz,hz,hQ,sz_nonneg Q]
    have hzS : z ≤ sz S := by linarith only [hSbig,hz,hQ,sz_nonneg Q]
    have hPsmall : sz P ≤ (α/2)*sz S := by
      nlinarith only [mul_le_mul_of_nonneg_left hSbig hα.le,hz,hpsz]
    have hsub : ext N Q S ⊆ ext N (Q \ P) S ∪ P := by
      intro x hx; simp only [ext,mem_inter,mem_sdiff,mem_union] at hx ⊢; tauto
    have hres := hG S hSQ hne (hShalf.trans (sz_mono sdiff_subset)) hzS
    have hh := (sz_mono hsub).trans (sz_union_le _ _)
    linarith only [hres,hh,hPsmall,hfail]

end
end ElementaryBucketSampling
