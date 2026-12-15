import Submission.U.Base
noncomputable section
namespace Erdos104.U
open Erdos104 D A M W T Z H P L B G I J Filter Topology
open scoped Classical
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι : Type} [Fintype ι] {h : Lab Y ι} {l : Line z} {p : Dots}

-- Move a supported label to any intercept in the central interval.
private lemma affine_on_supp (hh : EquippedLab h C) {A : Params ι}
    (he : ∀ l : Line z, central l → ∀ X : ℝ, affine h.m A (h.val l) l.b (l.point X) = 0)
    {j : R} {x : Vec ι} (hx : h.Supp z j x) {b : ℝ} (hb : |b| < 1) (X : ℝ) :
    affine h.m A x b (X,x h.m*X+b) = 0 := by
  have hc : Continuous (fun q : Vec ι × ℝ => affine h.m A q.1 q.2 (X,q.1 h.m*X+q.2)) := by
    unfold affine; fun_prop
  apply (isClosed_eq hc (continuous_const (y := (0:ℝ)))).closure_subset (a := (x,b))
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨l,hl,_,h₁,h₂⟩ := (L.cover hh hx b (lt_min hε (sub_pos.mpr hb))).witness
  have hlt : |l.b| < 1 := by
    have hle := abs_add_le (l.b-b) b
    rw [sub_add_cancel] at hle
    linarith only [hle,(lt_min_iff.mp h₁).2]
  have hs : l.b^2 < 1 := by simpa using hlt
  have hcl := central_of hl (hs.trans_le (le_add_of_nonneg_right (sq_nonneg l.m)))
  refine ⟨(h.val l,l.b), ?_, ?_⟩
  · change affine h.m A (h.val l) l.b (X,h.val l h.m*X+l.b) = 0
    rw [(L.normed hh hl).2]
    exact he l hcl X
  · rw [dist_comm, Prod.dist_eq, Real.dist_eq]
    exact max_lt (lt_min_iff.mp h₂).1 (lt_min_iff.mp h₁).1

lemma affine_ext (ht : 0 < τ) (hs : Sane h z) {A : Params ι} (ha : Free h.m (loci h) A)
    (he : ∀ l : Line z, central l → ∀ X : ℝ, affine h.m A (h.val l) l.b (l.point X) = 0) : A = 0 := by
  apply J.poly_inj (P.radius_pos a)
  intro p hp
  apply (I.pencils ht hs).span
  intro x hx j
  rw [← J.affine_poly ha hx j p]
  have hv := hs.thick x hx j
  have hb : |p.2 - x j h.m*p.1| < 1 := by
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_lt_iff] at hp
    have hr : (a.K+4)*radius a = 1 := mul_inv_cancel₀ (by linarith [a.hk])
    have hm := (Lab.pole hs.eq hv).2
    refine (abs_sub _ _).trans_lt ?_
    rw [abs_mul]
    linarith only [hr, hp.2, P.radius_pos a,
      mul_le_mul hm hp.1.le (abs_nonneg _) (by linarith [a.hk] : 0 ≤ a.K)]
  have h0 := affine_on_supp hs.eq he hv hb p.1
  rw [show x j h.m*p.1 + (p.2 - x j h.m*p.1) = p.2 by ring] at h0
  exact h0

private lemma retract_ball {r : ℝ} (hr : 0 < r) :
    ∃ c : Pt → Pt, Continuous c ∧ (∀ p, ‖c p‖ ≤ r) ∧ ∀ p, ‖p‖ ≤ r → c p = p := by
  have hd (p : Pt) : 0 < max r ‖p‖ := hr.trans_le (le_max_left _ _)
  refine ⟨fun p => (r / max r ‖p‖) • p, ?_, ?_, ?_⟩
  · exact (continuous_const.div (continuous_const.max continuous_norm)
      (fun p => (hd p).ne')).smul continuous_id
  · intro p
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr (hd p))]
    exact (mul_le_mul_of_nonneg_left (le_max_right r ‖p‖)
      (div_pos hr (hd p)).le).trans_eq (div_mul_cancel₀ _ (hd p).ne')
  · intro p hp
    simp only [max_eq_left hp, div_self hr.ne', one_smul]

-- Project the graph restricted to a closed set in the compact range ball.
private lemma continuous_of_graph {g : FieldV ι} {M : ℝ} (hb : ∀ p, ‖g p‖ ≤ M)
    (hc : IsClosed {q : Pt × Vec ι | q.2 = g q.1}) : Continuous g := by
  let K := Metric.closedBall (0 : Vec ι) M
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hg (p : Pt) : g p ∈ K := Metric.mem_closedBall.mpr (by simpa using hb p)
  refine continuous_iff_isClosed.mpr fun S hS => ?_
  let H : Set (Pt × K) := {q | q.2.val = g q.1 ∧ q.2.val ∈ S}
  have hH : IsClosed H := (hc.preimage (continuous_fst.prodMk continuous_snd.subtype_val)).inter
    (hS.preimage continuous_snd.subtype_val)
  have he : g ⁻¹' S = Prod.fst '' H := by
    ext p
    constructor
    · intro hp
      exact ⟨(p,⟨g p,hg p⟩),⟨rfl,hp⟩,rfl⟩
    · rintro ⟨⟨p,u⟩,⟨hu,hu'⟩,rfl⟩
      change u.val = g p at hu
      change g p ∈ S
      rw [← hu]
      exact hu'
  rw [he]
  exact isClosedMap_fst_of_compactSpace H hH

theorem field {κ : Type} [Fintype κ] {Q : N.Film z κ} {w : Crop z} {f : Pay}
    (ht : 0 < τ) (hs : Sane h z) (ho : N.Shows Q w f) :
    ∃ g : FieldV ι, Continuous g ∧ ∀ p : Pt, ‖p‖ < radius a / 2 →
      ∀ x u, N.Visit h Q x p u ↔ (∃ j, h.Supp z j x) ∧ u = g p ⬝ᵥ x := by
  obtain ⟨_,hg⟩ := hs.known
  obtain ⟨M,t,_,hv⟩ := N.compatible ht hs.top hs.eq hs.full (I.strong ht hs) hg ho
  obtain ⟨c,hc,hb,hi⟩ := retract_ball (half_pos (P.radius_pos a))
  have ht' (p : Pt) := hv (c p) ((hb p).trans_lt (half_lt_self (P.radius_pos a)))
  refine ⟨fun p => t (c p), ?_, ?_⟩
  · apply continuous_of_graph (M := M) (fun p => (ht' p).1)
    -- A vector lies on the graph precisely when all its supported coordinates are visited.
    let S := {x | ∃ j, h.Supp z j x}
    have he : {q : Pt × Vec ι | q.2 = t (c q.1)} =
        ⋂ x ∈ S, {q : Pt × Vec ι | N.Visit h Q x (c q.1) (q.2 ⬝ᵥ x)} := by
      ext q
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      constructor
      · intro hu x hx
        exact ((ht' q.1).2 x _).mpr ⟨hx,congrArg (· ⬝ᵥ x) hu⟩
      · intro hu
        apply sub_eq_zero.mp
        apply hs.full
        intro j x hx
        rw [sub_dotProduct, sub_eq_zero]
        exact (((ht' q.1).2 x _).mp (hu x ⟨j,hx⟩)).2
    rw [he]
    refine isClosed_biInter fun x _ => ?_
    exact (N.track_closed hs.eq Q).preimage (continuous_const.prodMk
      ((hc.comp continuous_fst).prodMk (continuous_snd.dotProduct continuous_const)))
  · intro p hp
    simpa only [hi p hp.le] using (ht' p).2

end Erdos104.U
