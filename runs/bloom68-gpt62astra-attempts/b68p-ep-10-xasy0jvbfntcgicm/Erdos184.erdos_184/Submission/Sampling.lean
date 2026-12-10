import Submission.Core
import Submission.SamplingProbability
import Submission.SamplingScale

/-! # Robust return sets on one block or many

* `sample_block` has explicit finite numerical hypotheses, independent of a
  rank sequence. `sample_of_tenth` specializes to the concrete scales.
* `sample_tail_of_tenth` bounds the failure probability of the actual fair
  draw by `2^(-Q)`, including third-mark retention for large mark sets.
* `eventually_sample_internal` uses only the block's minimum internal degree,
  the full-block cut condition, and `Q^20 ≤ D`, `D^10 ≤ n`.
* `sample_blocks` takes a `Hierarchy.Blocks` certificate, with all blocks at
  the same rank. It returns **one physical finset**; `Pooled.block` is its
  restriction to any kept block. No independence across blocks is needed.
* `Reservoir.spokes` and `Reservoir.paths` are suitable for routing: faults
  can include sites and edges outside the block. Every path is simple.
-/

open Finset SimpleGraph Filter
open scoped Classical
namespace EGSolve.Sampling
open Hierarchy (degreeTo Robust Blocks Scales RankBounds cover Q K)
universe u
variable {V : Type u} [Fintype V]

omit [Fintype V] in
/-- The hierarchy's `Robust` predicate is exactly the full-block cut condition
quantified over deletions. -/
theorem robust_iff_full_cut (G : SimpleGraph V) (B : Finset V) (k D : ℕ) :
    Robust G B k D ↔ ∀ Z ⊆ B, Z.card ≤ k → ∀ X Y : Finset V, X.Nonempty → Y.Nonempty →
      Disjoint X Y → X ∪ Y = B \ Z →
      (∃ v ∈ X, D < degreeTo G Y v) ∨ (∃ v ∈ Y, D < degreeTo G X v) := by
  constructor
  · intro h Z _ hz X Y hx hy hj hu; exact h.after_delete Z X Y hz hu hx hy hj
  · intro h X Y hs
    exact h _ sdiff_subset hs.deleted X Y hs.left_nonempty hs.right_nonempty hs.disjoint
      (Finset.sdiff_sdiff_eq_self hs.sub).symm

/-- The usual graph-theoretic statement, including nonemptiness (when the
original block was nonempty). The path field actually gives `24*q`. -/
theorem Reservoir.after_faults {G : SimpleGraph V} {B M R : Finset V} {q d k D : ℕ}
    (h : Reservoir G B M R q d k D) (hb : B.Nonempty) (Z : Finset V) (F : SimpleGraph V)
    (hz : Z.card ≤ k/1000) (hf : F.maxDegree ≤ D/100) :
    (faulted G F R Z).Connected ∧ (faulted G F R Z).diam ≤ 40*q := by
  classical
  obtain ⟨b,hb⟩ := hb
  obtain ⟨v,hv,_⟩ := h.spokes Z F hz hf b hb
  let : Nonempty ↥(R \ Z) := ⟨⟨v,hv⟩⟩
  refine ⟨{preconnected := preconnected_of_robust h.robust hz hf},?_⟩
  obtain ⟨x,y,hxy⟩ := (faulted G F R Z).exists_dist_eq_diam
  obtain ⟨p,_,hl⟩ := h.paths Z F hz hf x y
  have := SimpleGraph.dist_le p; omega

/-- A simple path on the original vertex type, for callers joining it to
spokes. Its entire support, including the two ports, is in the surviving
return set. Equal ports are allowed. -/
theorem Reservoir.physical_path {G : SimpleGraph V} {B M R : Finset V} {q d k D : ℕ}
    (h : Reservoir G B M R q d k D) (Z : Finset V) (F : SimpleGraph V)
    (hz : Z.card ≤ k/1000) (hf : F.maxDegree ≤ D/100) {x y : V}
    (hx : x ∈ R \ Z) (hy : y ∈ R \ Z) :
    ∃ p : (G \ F).Walk x y, p.IsPath ∧ p.length ≤ 24*q ∧ ∀ w ∈ p.support, w ∈ R \ Z := by
  obtain ⟨p,hp,hl⟩ := h.paths Z F hz hf ⟨x,hx⟩ ⟨y,hy⟩
  let e : faulted G F R Z ↪g (G \ F) := Embedding.induce _
  refine ⟨p.map e.toHom,hp.map e.injective,(p.length_map _).trans_le hl,?_⟩
  intro w hw
  change w ∈ (p.map e.toHom).support at hw
  rw [Walk.support_map] at hw
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hw
  exact v.property

/-- Concrete scales, with a free rank. Both the hierarchy envelope and the
more general tenth-power bound imply the supplied `D ≤ K n` (see below). -/
theorem sample_of_scales {n d D : ℕ} (h : Scales n) (G : SimpleGraph V) (B M : Finset V)
    (hM : M ⊆ B) (hn : B.card ≤ n) (hd : n ≤ Q n*d) (hD : (Q n)^20 ≤ D) (hDK : D ≤ K n)
    (hdeg : ∀ x ∈ B, d ≤ 2*degreeTo G B x) (hrob : Robust G B (K n) D) :
    ∃ R, Reservoir G B M R (Q n) d (K n) D := by
  have hq := h.q_large
  exact sample_block G B M _ _ _ _ hM (by omega) (hn.trans hd) (hn.trans (order_bits h))
    (anchor_slack h hd) hDK ((bits_le_rank (by omega)).trans hD) hdeg hrob

theorem sample_of_tenth {n d D : ℕ} (h : Scales n) (G : SimpleGraph V) (B M : Finset V)
    (hM : M ⊆ B) (hn : B.card ≤ n) (hd : n ≤ Q n*d) (hD : (Q n)^20 ≤ D) (hsmall : D^10 ≤ n)
    (hdeg : ∀ x ∈ B, d ≤ 2*degreeTo G B x) (hrob : Robust G B (K n) D) :
    ∃ R, Reservoir G B M R (Q n) d (K n) D :=
  sample_of_scales h G B M hM hn hd hD (tenth_le_K h hsmall) hdeg hrob

/-- Quantitative fair-draw specialization. For marks of order at least
`cutoff (Q n) (Q n)` (only quadratic in `Q n`), third-mark retention is
included in the same `2^(-Q n)` failure bound as all the routing properties. -/
theorem sample_tail_of_tenth {n d D : ℕ} (h : Scales n) (G : SimpleGraph V) (B M : Finset V)
    (hM : M ⊆ B) (hn : B.card ≤ n) (hd : n ≤ Q n*d) (hD : (Q n)^20 ≤ D) (hsmall : D^10 ≤ n)
    (hdeg : ∀ x ∈ B, d ≤ 2*degreeTo G B x) (hrob : Robust G B (K n) D) :
    (B.powerset.filter (fun R => Failed G B M R (Q n) d (K n) D (Q n))).card * 2^(Q n) ≤ B.powerset.card := by
  have hq := h.q_large
  exact sample_block_tail G B M _ _ _ _ _ hM (by omega) (hn.trans hd) (hn.trans (order_bits h))
    (anchor_slack h hd) (tenth_le_K h hsmall) ((bits_with_margin (by omega)).trans hD) hdeg hrob

/-- Standalone asymptotic statement. There is no global minimum-degree
hypothesis on `G`. The output degree scale is `⌈n/Q⌉`, avoiding any loss from
rounding in the statement `deg_B ≥ n/(2Q)`. -/
theorem eventually_sample_internal : ∀ᶠ n : ℕ in atTop,
    ∀ {W : Type u} [Fintype W] (G : SimpleGraph W) (B M : Finset W) (D : ℕ),
      M ⊆ B → B.card ≤ n → (Q n)^20 ≤ D → D^10 ≤ n →
      (∀ x ∈ B, n ≤ (2*Q n)*degreeTo G B x) → Robust G B (K n) D →
      ∃ R, Reservoir G B M R (Q n) (n ⌈/⌉ Q n) (K n) D := by
  filter_upwards [Hierarchy.eventually_scales] with n hn
  intro W _ G B M D hM hB hD hsmall hdeg hrob
  have hq : 0 < Q n := by have := Hierarchy.two_le_Q n; omega
  apply sample_of_tenth hn G B M hM hB ((ceilDiv_le_iff_le_mul hq).mp le_rfl) hD hsmall _ hrob
  intro x hx
  apply (ceilDiv_le_iff_le_mul hq).mpr
  simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hdeg x hx

/-- Physical terminals, separated from *all* the returns. -/
noncomputable def terminals (U : Finset V) (P : Finset (Finset V)) (R : Finset V) : Finset V :=
  (U ∩ cover P) \ R

structure Pooled (G : SimpleGraph V) (U : Finset V) (P : Finset (Finset V))
    (R : Finset V) (q d k D : ℕ) : Prop where
  sub : R ⊆ cover P
  block : ∀ B ∈ P, Reservoir G B (U ∩ B) (R ∩ B) q d k D
  retained : (U ∩ cover P).card ≤ 2*(terminals U P R).card

omit [Fintype V] in
private lemma card_marked_cover (U : Finset V) (P : Finset (Finset V))
    (hp : (P : Set (Finset V)).PairwiseDisjoint id) :
    (U ∩ cover P).card = ∑ B ∈ P, (U ∩ B).card := by
  classical
  rw [Hierarchy.cover, inter_biUnion]
  exact card_biUnion fun a ha b hb hn => (hp ha hb hn).mono inter_subset_right inter_subset_right

/-- Assemble separately chosen samples. This also applies to blocks obtained
by some other hierarchy or with no hierarchy at all. -/
theorem pool_samples (G : SimpleGraph V) (U : Finset V) (P : Finset (Finset V)) (q d k D : ℕ)
    (hp : (P : Set (Finset V)).PairwiseDisjoint id)
    (hs : ∀ B ∈ P, ∃ r, Reservoir G B (U ∩ B) r q d k D) :
    ∃ R, Pooled G U P R q d k D := by
  classical
  choose f hf using hs
  let r := fun B => if hb : B ∈ P then f B hb else ∅
  have hr (B) (hb : B ∈ P) : Reservoir G B (U ∩ B) (r B) q d k D := by simpa [r,hb] using hf B hb
  let R := P.biUnion r
  have hloc (B) (hB : B ∈ P) : R ∩ B = r B := by
    ext x; constructor
    · intro h
      obtain ⟨hR,hxB⟩ := mem_inter.mp h
      obtain ⟨C,hC,hx⟩ := mem_biUnion.mp hR
      have := Hierarchy.eq_of_common_vertex hp hC hB ((hr C hC).sub hx) hxB
      simpa [this] using hx
    · exact fun hx => mem_inter.mpr ⟨mem_biUnion.mpr ⟨B,hB,hx⟩,(hr B hB).sub hx⟩
  have hblocks (B) (hB : B ∈ P) : Reservoir G B (U ∩ B) (R ∩ B) q d k D := hloc B hB ▸ hr B hB
  refine ⟨R,?_,hblocks,?_⟩
  · intro x hx; obtain ⟨B,hB,hy⟩ := mem_biUnion.mp hx
    exact Hierarchy.mem_cover.mpr ⟨B,hB,(hr B hB).sub hy⟩
  · have hper (B) (hB : B ∈ P) : (U ∩ B).card ≤ 2*((U \ R) ∩ B).card := by
      have he : (U ∩ B) \ (R ∩ B) = (U \ R) ∩ B := by ext x; simp only [Finset.mem_sdiff,Finset.mem_inter]; tauto
      simpa only [he] using (hblocks B hB).marks
    have ht : terminals U P R = (U \ R) ∩ cover P := (sdiff_inter_right_comm ..).symm
    rw [ht,card_marked_cover _ _ hp,card_marked_cover _ _ hp,mul_sum]
    exact sum_le_sum hper

/-- Hierarchy-to-routing interface: common faults/rank and at least a quarter
of the original marks in the terminal set (a sixth would suffice). -/
theorem sample_blocks {G : SimpleGraph V} {P : Finset (Finset V)} {U : Finset V} {n d old D : ℕ}
    (hn : Fintype.card V = n) (hd : n ≤ Q n*d) (h : Scales n) (r : RankBounds n old D)
    (b : Blocks G U (Q n) d (K n) old D P) :
    ∃ R, Pooled G U P R (Q n) d (K n) D ∧ U.card ≤ 4*(terminals U P R).card := by
  classical
  have hq := Hierarchy.two_le_Q n
  have hpos : 0 < (Q n)^20 := by positivity
  have hD : (Q n)^20 ≤ D := r.gap ▸ Nat.le_mul_of_pos_right _ (hpos.trans_le r.old_ge)
  obtain ⟨R,hr⟩ := pool_samples G U P (Q n) d (K n) D b.pairwise (fun B hB =>
    sample_of_scales h G B (U ∩ B) inter_subset_right ((card_le_univ B).trans_eq hn) hd hD
      (r.big_le.trans (envelope_le_K h)) (b.degree B hB) (b.robust B hB))
  exact ⟨R,hr,by have := hr.retained; have := b.marks; omega⟩

/-- A single eventual invocation returning the hierarchy and its samples at
the exact physical scale used in `DenseInput`. -/
theorem dense_sampled_hierarchy : ∀ᶠ n : ℕ in atTop, ∀ {W : Type u} [Fintype W] (G : SimpleGraph W)
    (U : Finset W), Fintype.card W = n → n ≤ 6*U.card →
    (∀ v, (n : ℝ) ≤ (G.degree v : ℝ)*(Real.log (n : ℝ))^4) →
    ∃ old D P R, Scales n ∧ RankBounds n old D ∧ n ≤ Q n*G.minDegree ∧
      Blocks G U (Q n) G.minDegree (K n) old D P ∧ Pooled G U P R (Q n) G.minDegree (K n) D ∧
      U.card ≤ 4*(terminals U P R).card := by
  filter_upwards [Hierarchy.dense_hierarchy_of_log_degree.{u}] with n hn
  intro W _ G U hc hm hdeg
  obtain ⟨old,D,P,hs,hr,hd,hb⟩ := hn G U hc hm hdeg
  obtain ⟨R,hR,hT⟩ := sample_blocks hc hd hs hr hb
  exact ⟨old,D,P,R,hs,hr,hd,hb,hR,hT⟩

end EGSolve.Sampling
