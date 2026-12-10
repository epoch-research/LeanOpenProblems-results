import Submission.RemoteGeomTier

/-! Pair-of-stages gain certificates for the actual endpoint maps in
`Seam.ae_remote_free`. No assembly over stages, dyads or target schedules here. -/
noncomputable section
namespace Erdos66.Geom.Remote
open Finset Layout Erdos66.Seam
open scoped unitInterval
variable {A : Layout} {s t n S : ℕ} {X : Finset Pair} {U V B p R : ℕ → ℕ}

/-- Multiplicity without a cross-radix divisibility hypothesis. In the readable
case there is no label cost in W (only in the other tier overheads). -/
def copies (A : Layout) (s t : ℕ) (B : ℕ → ℕ) :=
  if P A.K (A.hi s) ∣ D A t then ov A s t B else ov A s t (twoCost A B)

open Classical in
theorem parallel_le (h : Windows A s t) (hb : LocalBounds A U V B) (he : X ⊆ A.edges s t n) (v u : Key) :
    parallelCount (left A) (right A) X v u ≤ copies A s t B := by
  unfold copies; split
  · rename_i hd; exact parallel_read h hb he hd v u
  · exact two_keys h hb (filter_subset _ _ |>.trans he) v u
      (fun _ hz => (keys (he (mem_filter.mp hz).1)).1.symm.trans (mem_filter.mp hz).2.1)
      (fun _ hz => (keys (he (mem_filter.mp hz).1)).2.symm.trans (mem_filter.mp hz).2.2)

/-- Useful also on a pool truncated *inside* a dyad. -/
theorem tiny_star_zero (ht : A.lo t ≤ A.hi t) (he : X ⊆ A.edges s t n) (ha : ∀ z ∈ X, z.1 < D A t)
    (θ : Key → I) (v : Key) (hv : v.stage ≠ s) : starMass A θ n X v = 0 := by
  classical
  apply sum_eq_zero; intro w hw; exfalso; obtain ⟨hn,hf⟩ := mem_sdiff.mp hw
  rcases mem_union.mp hn with hw|hw
  · obtain ⟨z,hz,_⟩ := mem_image.mp hw
    exact hv (congrArg Key.stage ((keys (he (mem_filter.mp hz).1)).1.symm.trans (mem_filter.mp hz).2)).symm
  · obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
    apply hf; rw [←(mem_filter.mp hz).2]; exact tiny_free (he (mem_filter.mp hz).1) ht (ha z (mem_filter.mp hz).1)

/-- To feed this dyad's mass and nonfree neighbor sums into `ae_remote_free`,
only three scalar comparisons are left. The big-center comparison is needed
only when a *non-tiny actual edge* exists in this subpool. -/
theorem dyad_gains {θ : Key → I} {x y N Lx Ly μ δ : ℝ} (h : Windows A s t) (hne : s ≠ t)
    (hm : ∀ f, A.M f=(p f*R f)^2) (hr : ∀ f, 0<R f) (hb : LocalBounds A (singleU p R) (pairV R) four)
    (hd : X ⊆ dyad A s t n S) (hs : C A s ≤ 2*S) (H : SelectorBound A p s t θ X x y)
    (hN : 0 < N) (hx : x^2*S ≤ Lx) (hy : y^2*N ≤ Ly) (hμ : 0 ≤ μ) (hδ : 0 ≤ δ)
    (hmean : 30*(totalCharge A s t:ℝ)*(max S (C A t):ℕ)*(Lx*Ly) ≤ μ^2*N)
    (hold : (oldCharge A s t R:ℝ)*C A t*Ly ≤ δ^2*D A s*N)
    (hbig : (∃ z ∈ X, D A t ≤ z.1) → 10*(bigCharge A s t R:ℝ)*Lx ≤ δ^2*D A s) :
    edgeMass A θ X ≤ μ ∧ ∀ v, starMass A θ n X v ≤ δ := by
  have hD : (0:ℝ) < D A s := Nat.cast_pos.mpr (P_pos A.hM _)
  refine ⟨(sq_le_sq₀ (mass_nonneg ..) hμ).mp ((mul_le_mul_iff_left₀ hN).mp
    ((weighted_mass h hne hm hr hb hd hs H hN.le hx hy).trans hmean)),?_⟩
  intro v
  have hs₀ : 0 ≤ starMass A θ n X v := sum_nonneg (fun _ _ => (θ _).2.1)
  by_cases hv : v.stage=s
  · exact (sq_le_sq₀ hs₀ hδ).mp ((mul_le_mul_iff_left₀ hD).mp ((mul_le_mul_iff_left₀ hN).mp
      ((weighted_old h hne hm hr hb hd H hN.le hy v hv).trans hold)))
  · by_cases ha : ∃ z ∈ X, D A t ≤ z.1
    · exact (sq_le_sq₀ hs₀ hδ).mp ((mul_le_mul_iff_left₀ hD).mp
        ((weighted_big h hne hm hr hb hd hs H hx v hv).trans (hbig ha)))
    · push Not at ha; rw [tiny_star_zero h.wt (to_edges hd) ha θ v hv]; exact hδ

open Classical in
/-- One finite-target application, without duplicating the global graph assembly. -/
theorem dyad_tail {θ : Key → I} {μ δ : ℝ} (h : Windows A s t) (hb : LocalBounds A U V B)
    (he : X ⊆ A.edges s t n) (hm : edgeMass A θ X ≤ μ) (hn : ∀ v, starMass A θ n X v ≤ δ) (K L : ℕ) :
    (law θ).real {ω | (2*(2*(copies A s t B)*(1+K))+1)*L ≤ (kept (endsOf (left A) (right A)) X ω).card} ≤
      μ^L + (2*((n:ℝ)+1))*δ^K := by
  let E := endsOf (left A) (right A)
  let T := X.biUnion E
  apply (remote_free_upper θ (left A) (right A) X (free A n) (copies A s t B) 1 K L (parallel_le h hb he)
    (fun v _ => (card_singleton _).le)).trans
  apply add_le_add (pow_le_pow_left₀ (mass_nonneg ..) hm _)
  have hb' : (T.card:ℝ) ≤ 2*((n:ℝ)+1) := by exact_mod_cast vertices_le (A:=A) (edges_sums he)
  have hδ : 0 ≤ δ := le_trans (sum_nonneg (fun _ _ => (θ _).2.1)) (hn (A.key 0))
  apply (T.sum_le_card_nsmul _ (δ^K) (fun v _ => pow_le_pow_left₀ (sum_nonneg (fun _ _ => (θ _).2.1)) (hn v) _)).trans
  simpa only [nsmul_eq_mul] using mul_le_mul_of_nonneg_right hb' (pow_nonneg hδ _)

end Erdos66.Geom.Remote
