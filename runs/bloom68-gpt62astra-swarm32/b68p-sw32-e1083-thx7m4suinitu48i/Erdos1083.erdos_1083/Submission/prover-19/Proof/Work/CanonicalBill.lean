import Submission.Proof.Work.PolarClaims5
import Submission.Proof.Work.CanonicalPromote

/-! # Uniform pricing of subspace traces and complete rectangles in split polarity

Price actual canonical carriers rather than ambient markers. Reducible and semidefinite
sections are permitted on the *query* side. The current parent scale alone is used.
-/

noncomputable section
namespace Erdos1083.CanonicalBill
open Module Submodule Finset
open QuadricCore (Carrier TotallyNull geomOrder canonicalize_span span_sites_sup)
open PolarClaims5

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
variable {B : LinearMap.BilinForm ℝ V} {P e R : ℕ} {X : Finset (Space V)}

/-- Sharp range of linear ranks for guaranteed order ≤t of the actual null-site span.
At the extra rank (`t+2`) a totally-null container must be excluded. -/
def RankCut (B : LinearMap.BilinForm ℝ V) (t : ℕ) (J : Space V) : Prop :=
  finrank ℝ J ≤ t+1 ∨ (finrank ℝ J ≤ t+2 ∧ ¬ TotallyNull B J)

/-- Every bounded-rank *arbitrary* subspace test contains at most twice the canonical
cap at `t`. This remains valid when the tested subspace is not itself site-spanned or
canonical, and for positive-dimensional labels. -/
theorem canonical_inside {J : Space V} {t : ℕ} (hs : B.IsSymm) (hR : 1 ≤ R)
    (hX : Good (Carrier B) P e R X) (ht : t < P) (hc : RankCut B t J) :
    (inside X J).card ≤ 2 * R^(t-e) := by
  classical
  let S := inside X J
  let W := S.sup id
  by_cases h0 : S.Nonempty
  · obtain ⟨U₀,hU₀⟩ := h0
    have hS (U) (hU : U ∈ S) := mem_inside.mp hU
    have hca (U) (hU : U ∈ S) := hX.mem_carrier U (hS U hU).1
    have hi (U) (hU : U ∈ S) : U ≤ W := Finset.le_sup (f := id) hU
    have hsub : W ≤ J := Finset.sup_le (fun U hU => (hS U hU).2)
    have nw : W ≠ ⊥ := fun h => (hca U₀ hU₀).ne_bot (eq_bot_iff.mpr (h ▸ hi U₀ hU₀))
    have hgeom : geomOrder B W ≤ t := by
      have hr := Submodule.finrank_mono hsub
      by_cases htN : TotallyNull B W
      · simp only [geomOrder,if_pos htN]
        rcases hc with h | ⟨h,hn⟩
        · omega
        · have hlt : W < J := lt_of_le_of_ne hsub (fun he => hn (he ▸ htN))
          have := Submodule.finrank_lt_finrank_of_lt hlt
          omega
      · simp only [geomOrder,if_neg htN]
        rcases hc with h | ⟨h,_⟩ <;> omega
    obtain ⟨T,hT,hL,hcover⟩ := canonicalize_span hs nw
      (span_sites_sup hs S (fun U hU => ⟨_,hca U hU⟩))
    have cov : S ⊆ T.biUnion (inside X) := by
      intro U hU
      obtain ⟨L,hL',hu⟩ := hcover e U (hca U hU) (hi U hU)
      exact mem_biUnion.mpr ⟨L,hL',mem_inside.mpr ⟨(hS U hU).1,hu⟩⟩
    obtain ⟨L₀,hL₀,hle⟩ := hcover e U₀ (hca _ hU₀) (hi _ hU₀)
    have he : e ≤ geomOrder B W := (hca _ hU₀).order_le_of_le (hL _ hL₀).2 hs hle
    calc
      S.card ≤ _ := Finset.card_le_card cov
      _ ≤ ∑ L ∈ T, (inside X L).card := card_biUnion_le
      _ ≤ ∑ _L ∈ T, R ^ (t-e) := sum_le_sum fun L h =>
        (hX.cap _ he (hgeom.trans_lt ht) _ (hL _ h).2).trans
          (Nat.pow_le_pow_right hR (Nat.sub_le_sub_right hgeom e))
      _ ≤ _ := by simpa using Nat.mul_le_mul_right (R^(t-e)) hT
  · rw [show inside X J = ∅ from Finset.not_nonempty_iff_eq_empty.mp h0]
    simp

/-- Ordinary linear red cap for any vector container of rank at most `t+1`. -/
theorem linear_inside {J : Space V} {t : ℕ} (hR : 1 ≤ R) (hX : Good LinearCarrier P e R X)
    (ht : t < P) (hJ : finrank ℝ J ≤ t+1) : (inside X J).card ≤ R^(t-e) := by
  classical
  by_cases h : (inside X J).Nonempty
  · obtain ⟨U,hU⟩ := h
    obtain ⟨hx,hUJ⟩ := mem_inside.mp hU
    have hr := hX.mem_carrier U hx
    change finrank ℝ U = e+1 at hr
    have := Submodule.finrank_mono hUJ
    apply (hX.cap (finrank ℝ J - 1) (by omega) (by omega) J (show LinearCarrier _ J from by
      change finrank ℝ J = finrank ℝ J - 1 + 1; omega)).trans
    exact Nat.pow_le_pow_right hR (by omega)
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]; simp

omit [FiniteDimensional ℝ V] in
private lemma inside_le_total (X : Finset (Space V)) (J : Space V) :
    (inside X J).card ≤ X.card := card_le_card (fun _ h => (mem_inside.mp h).1)

private lemma pay_left {m n C a b : ℕ} (ha : 0 < a)
    (hm : m ≤ C * R^(a-1)) (hn : n ≤ R^b) : m*n ≤ C * R^(a+b-1) := by
  calc m*n ≤ C * R^(a-1) * R^b := Nat.mul_le_mul hm hn
       _ = C * R^(a+b-1) := by rw [Nat.mul_assoc,← pow_add,show a-1+b=a+b-1 by omega]

private lemma pay_right {m n C a b : ℕ} (hb : 0 < b)
    (hm : m ≤ R^a) (hn : n ≤ C * R^(b-1)) : m*n ≤ C * R^(a+b-1) := by
  rw [Nat.mul_comm m n, Nat.add_comm a b]; exact pay_left hb hn hm

/-- In split rank `2d+2`, either a subspace or its polar has a trace of order ≤d−1,
or it is an actual rank-`d+1` totally null space equal to its polar. -/
theorem split_cut_or_max {d : ℕ} (hd : 0 < d) (hr : finrank ℝ V = 2*d+2)
    (hB : B.Nondegenerate) (J : Space V) :
    RankCut B (d-1) J ∨ RankCut B (d-1) (B.orthogonal J) ∨
      (MaxNull B d J ∧ B.orthogonal J = J) := by
  have hpol := LinearMap.BilinForm.finrank_orthogonal hB J
  rcases lt_trichotomy (finrank ℝ J) (d+1) with hl | he | hg
  · exact Or.inl (Or.inl (by omega))
  · by_cases hn : TotallyNull B J
    · have hself : Perp B J J := (perp_iff ..).mpr hn
      exact Or.inr (Or.inr ⟨⟨he,hself⟩,(Submodule.eq_of_le_of_finrank_eq hself (by omega)).symm⟩)
    · exact Or.inl (Or.inr ⟨by omega,hn⟩)
  · exact Or.inr (Or.inl (Or.inl (by omega)))

/-- All ordinary incidences in one prescribed orthogonal sum-space rectangle cost
at most `max 2 L` times the desired power, even if one or both underlying groups vary
with the node. The exception uses actual parent memberships and the actual max-null
space, with no exemption for an artificial rectangle. -/
theorem split_span_bill {d f L : ℕ} {Y : Finset (Space V)} (he : e < d) (hf : f < d)
    (hR : 1 ≤ R) (hs : B.IsSymm) (nd : B.Nondegenerate) (dim : finrank ℝ V = 2*d+2)
    (hX : Good (Carrier B) d e R X) (hY : Good (Carrier B) d f R Y) (J : Space V)
    (S : Finset (Space V × Space V)) (hS : S ⊆ ordinary B d e f R L X Y)
    (hJ : ∀ z ∈ S, z.1 ≤ J ∧ z.2 ≤ B.orthogonal J) :
    S.card ≤ max 2 L * R^((d-e)+(d-f)-1) := by
  classical
  have hc (z) (hz : z∈S) := mem_flags.mp (hS hz)
  have hc' (z) (hz : z∈S) : z.1 ∈ inside X J ∧ z.2 ∈ inside Y (B.orthogonal J) :=
    ⟨mem_inside.mpr ⟨(hc z hz).1,(hJ z hz).1⟩,mem_inside.mpr ⟨(hc z hz).2.1,(hJ z hz).2⟩⟩
  have hp : S.card ≤ (inside X J).card * (inside Y (B.orthogonal J)).card := by
    rw [← card_product]
    exact card_le_card (fun _ hz => mem_product.mpr (hc' _ hz))
  have hx := (inside_le_total X J).trans hX.size
  have hy := (inside_le_total Y (B.orthogonal J)).trans hY.size
  rcases split_cut_or_max (by omega) dim nd J with cut | cut | ⟨hmax,hEq⟩
  · apply hp.trans (pay_left (by omega) _ hy)
    have hsmall := canonical_inside hs hR hX (by omega) cut
    rw [show d-1-e = d-e-1 by omega] at hsmall
    exact hsmall.trans (Nat.mul_le_mul_right _ (le_max_left ..))
  · apply hp.trans (pay_right (by omega) hx _)
    have hsmall := canonical_inside hs hR hY (by omega) cut
    rw [show d-1-f = d-f-1 by omega] at hsmall
    exact hsmall.trans (Nat.mul_le_mul_right _ (le_max_left ..))
  · rw [hEq] at hp hy
    by_cases x : Rich X (d-e) R L J
    · by_cases y : Rich Y (d-f) R L J
      · have hnone : S = ∅ := eq_empty_iff_forall_notMem.mpr (by
          intro z hz
          exact (hc z hz).2.2.2 ⟨J,hmax,(hJ z hz).1,hEq ▸ (hJ z hz).2,x,y⟩)
        simp [hnone]
      · exact hp.trans (pay_right (by omega) hx ((le_of_not_gt y).trans (Nat.mul_le_mul_right _ (le_max_right ..))))
    · exact hp.trans (pay_left (by omega) ((le_of_not_gt x).trans (Nat.mul_le_mul_right _ (le_max_right ..))) hy)

omit [FiniteDimensional ℝ V] in
/-- Produce a witnessing sum space from just the cross-tests on two possibly
coincident endpoint groups. -/
theorem split_span_exists (hs : B.IsSymm) (S : Finset (Space V × Space V))
    (h : ∀ z∈S, ∀ z'∈S, Perp B z.1 z'.2) :
    ∃ J : Space V, ∀ z ∈ S, z.1 ≤ J ∧ z.2 ≤ B.orthogonal J := by
  let J := S.sup Prod.fst
  refine ⟨J,fun z hz => ⟨Finset.le_sup (f := Prod.fst) hz,?_⟩⟩
  have hle : J ≤ B.orthogonal z.2 := Finset.sup_le (fun z' h' => by
    intro x hx y hy
    exact (hs.eq ..).trans (h z' h' z hz hy _ hx))
  intro y hy x hx
  exact (hs.eq ..).trans (hle hx _ hy)

open QuadraticMap in
/-- Signature-input version for the split-claim interface. -/
theorem split_rectangle {d f L : ℕ} {Y : Finset (Space V)} (he : e < d) (hf : f < d)
    (hR : 1 ≤ R) (Q : QuadraticForm ℝ V) (dim : finrank ℝ V = 2*d+2)
    (hpos : sigPos Q = d+1) (hneg : sigNeg Q = d+1)
    (hX : Good (Carrier (associated Q)) d e R X) (hY : Good (Carrier (associated Q)) d f R Y)
    (S : Finset (Space V × Space V)) (hS : S ⊆ ordinary (associated Q) d e f R L X Y)
    (h : ∀ z∈S, ∀ z'∈S, Perp (associated Q) z.1 z'.2) :
    S.card ≤ max 2 L * R^((d-e)+(d-f)-1) := by
  have hh := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q)
  have hrad : Q.radical = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  have nd : (associated Q).Nondegenerate :=
    nondegenerate_associated_iff.mpr (nondegenerate_iff_radical_eq_bot.mpr hrad)
  have hs : LinearMap.BilinForm.IsSymm (associated Q) := ⟨associated_isSymm ℝ Q⟩
  obtain ⟨J,hJ⟩ := split_span_exists hs S h
  exact split_span_bill he hf hR hs nd dim hX hY J S hS hJ

/-- All flags in one true compressed rectangle cost at most twice the desired power,
in either terminal mode and without any restriction on the inertia. -/
theorem term_rectangle {P Q e f : ℕ} {X : Finset (Space (Dual V))} {Y : Finset (Space V)}
    (he : e < P) (hf : f < Q) (hR : 1 ≤ R) (hs : B.IsSymm) (dim : finrank ℝ V = P+Q+1)
    (hX : Good LinearCarrier P e R X) (hY : Good (Carrier B) Q f R Y)
    (S : Finset (Space (Dual V) × Space V)) (hS : S ⊆ X ×ˢ Y)
    (h : ∀ z∈S, ∀ z'∈S, Annihilates z.1 z'.2) : S.card ≤ 2 * R^((P-e)+(Q-f)-1) := by
  classical
  let J := S.sup Prod.fst
  have hJ (z) (hz : z∈S) : z.1 ≤ J ∧ z.2 ≤ J.dualCoannihilator := by
    refine ⟨Finset.le_sup (f := Prod.fst) hz,le_dualAnnihilator_iff_le_dualCoannihilator.mp ?_⟩
    exact Finset.sup_le (fun z' h' => h z' h' z hz)
  have hprod : S.card ≤ (inside X J).card * (inside Y J.dualCoannihilator).card := by
    rw [← card_product]
    apply card_le_card
    intro z hz
    obtain ⟨hx,hy⟩ := mem_product.mp (hS hz)
    exact mem_product.mpr ⟨mem_inside.mpr ⟨hx,(hJ z hz).1⟩, mem_inside.mpr ⟨hy,(hJ z hz).2⟩⟩
  have rank_sum : finrank ℝ J + finrank ℝ J.dualCoannihilator = P+Q+1 :=
    (Subspace.finrank_add_finrank_dualCoannihilator_eq J).trans dim
  by_cases hr : finrank ℝ J ≤ P
  · apply hprod.trans (pay_left (by omega) _ ((inside_le_total ..).trans hY.size))
    have hh := linear_inside (J := J) (t := P-1) hR hX (by omega) (by omega)
    rw [show P-1-e=P-e-1 by omega] at hh
    omega
  · apply hprod.trans (pay_right (by omega) ((inside_le_total ..).trans hX.size) _)
    have hh := canonical_inside (J := J.dualCoannihilator) (t := Q-1) hs hR hY (by omega) (Or.inl (by omega))
    rwa [show Q-1-f=Q-f-1 by omega] at hh

end Erdos1083.CanonicalBill
