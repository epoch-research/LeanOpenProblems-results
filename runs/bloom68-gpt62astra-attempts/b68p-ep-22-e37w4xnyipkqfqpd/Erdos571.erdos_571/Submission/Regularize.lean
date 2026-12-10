import Submission.RegularCore
import Submission.RegularTrim
import Submission.RegularScale

/-! Finite almost-regularization for the superlinear normalization `n^(1+β)`.
Use a smaller witness as long as it beats the same density threshold; on a
vertex-minimal witness the partition estimates bound the price of removing high
degrees. All restrictions are carried by actual graph copies. -/
namespace E571
open Finset SimpleGraph
namespace Regular

/-- A `K`-almost-regular copy whose density beats `a` at exponent `p`. -/
def DenseCopy {W : Type} (G : SimpleGraph W) (K : ℕ) (a p : ℝ) : Prop :=
  ∃ (U : Type) (_ : Fintype U) (A : SimpleGraph U) (_ : DecidableRel A.Adj) (d : ℕ),
    Nonempty (Copy A G) ∧ (∀ u, d ≤ A.degree u ∧ A.degree u ≤ K*d) ∧
    a * (Fintype.card U : ℝ)^p < edges A

lemma DenseCopy.map {U W : Type} {A : SimpleGraph U} {G : SimpleGraph W} {K : ℕ} {a p : ℝ}
    (h : DenseCopy A K a p) (f : Copy A G) : DenseCopy G K a p := by
  obtain ⟨V,hV,B,hB,d,⟨g⟩,hdeg,hdense⟩ := h
  exact ⟨V,hV,B,hB,d,⟨f.comp g⟩,hdeg,hdense⟩

private theorem regular_step {t : ℕ} {a β : ℝ} (ht : 4 ≤ t) (hta : (t:ℝ) ≤ a) (hβ : 0 < β)
    (hscale : ∀ n : ℝ, 0 ≤ n → (t:ℝ) * (3*n/t)^(1+β) ≤ n^(1+β)/2)
    (W : Type) [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (hdense : a * (Fintype.card W : ℝ)^(1+β) < edges G) :
    DenseCopy G (8*t) (a/4) (1+β) := by
  classical
  let n := Fintype.card W
  have ha : 0 ≤ a := (Nat.cast_nonneg _).trans hta
  have he : 0 < edges G := Nat.cast_pos.mp ((by positivity : (0:ℝ) ≤ a * (Fintype.card W:ℝ)^(1+β)).trans_lt hdense)
  have hsq : edges G ≤ n*n := edges_le_sq G
  have hn : 0 < n := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hsq; omega
  have htn : t ≤ n := by
    by_contra! h
    have hna : (n:ℝ) ≤ a := (Nat.cast_le.mpr h.le).trans hta
    have hnp : (n:ℝ) ≤ (n:ℝ)^(1+β) := by
      calc (n:ℝ) = (n:ℝ)^(1:ℝ) := (Real.rpow_one _).symm
           _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
    have hh : (edges G:ℝ) ≤ (n:ℝ)*n := by exact_mod_cast hsq
    exact hdense.not_ge (hh.trans (mul_le_mul hna hnp (by positivity) ha))
  by_cases hstep : ∃ s : Finset W, s.card < n ∧ a*(s.card:ℝ)^(1+β) < edges (G.induce (s:Set W))
  · obtain ⟨s,hs,hm⟩ := hstep
    have hs' : a * (Fintype.card s : ℝ)^(1+β) < edges (G.induce (s:Set W)) := by
      simpa only [Fintype.card_coe] using hm
    exact (regular_step ht hta hβ hscale s (G.induce (s : Set W)) hs').map (Copy.induce G _)
  · let S := (high G t)ᶜ
    let B := G.induce (S : Set W)
    have hm : (edges G:ℝ)/2 < edges B := trim_mass G (by linarith) ha ht htn hscale hdense
      (fun s hs => le_of_not_gt fun h => hstep ⟨s,hs,h⟩)
    have hcard : Fintype.card S ≤ n := (Fintype.card_coe S).le.trans S.card_le_univ
    have hcap (u : S) : n * B.degree u ≤ 2*t*edges G := by
      calc n * B.degree u ≤ n * G.degree u := Nat.mul_le_mul_left n ((Copy.induce G (S:Set W)).degree_le u)
           _ ≤ _ := degree_low G t u u.prop
    obtain ⟨U,hU,A,hA,d,⟨f⟩,hdeg,hret⟩ := capped_core B hn hcard hcap hm
    let g := (Copy.induce G (S:Set W)).comp f
    refine ⟨U,hU,A,hA,d,⟨g⟩,hdeg,?_⟩
    have hcn : (Fintype.card U:ℝ) ≤ (n:ℝ) := by exact_mod_cast Fintype.card_le_of_injective g g.injective
    calc a/4 * (Fintype.card U:ℝ)^(1+β) ≤ a/4 * (n:ℝ)^(1+β) := by gcongr
         _ < (edges G:ℝ)/4 := by change a*(n:ℝ)^(1+β) < _ at hdense; linarith
         _ < _ := hret
termination_by Fintype.card W
decreasing_by simpa only [Fintype.card_coe] using hs

end Regular

/-- Almost-regularization at fixed normalized density. The degree ratio `K` and
the minimum meaningful coefficient `B` depend only on the exponent. -/
theorem regularize_copy {β : ℝ} (hβ : 0 < β) (hβ' : β < 1) :
    ∃ (K : ℕ) (B : ℝ), 0 < B ∧ ∀ a : ℝ, B ≤ a →
      ∀ (W : Type) [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj],
        a * (Fintype.card W : ℝ)^(1+β) < edges G → Regular.DenseCopy G K (a/4) (1+β) := by
  obtain ⟨t,ht,hscale⟩ := Regular.choose_scale hβ hβ'
  exact ⟨8*t,t,by exact_mod_cast (show 0 < t by omega),fun _ hta => Regular.regular_step ht hta hβ hscale⟩

/-- To prove a uniform bipartite upper bound, it suffices to prove it on each
fixed-ratio class of almost-regular hosts. The domain of each copy has the host
coloring pulled back along the embedding. -/
theorem regularize_upper (H : Shape) {β : ℝ} (hβ : 0 < β) (hβ' : β < 1)
    (h : ∀ K : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ (W : Type) [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj] (c : W → Bool) (d : ℕ),
        (∀ ⦃u v⦄, G.Adj u v → c u ≠ c v) → (∀ w, d ≤ G.degree w ∧ G.degree w ≤ K*d) →
        ¬ H.Fits G c → (edges G : ℝ) ≤ C * (Fintype.card W : ℝ)^(1+β)) : H.Upper β := by
  classical
  obtain ⟨K,B,hB,hreg⟩ := regularize_copy hβ hβ'
  obtain ⟨C,hC,hupper⟩ := h K
  let a := B+4*C
  have ha : B ≤ a := by dsimp [a]; linarith
  refine ⟨a, hB.trans_le ha, ?_⟩
  intro W _ G c hc hfree
  by_contra! hbig
  obtain ⟨U,hU,A,hA,d,⟨f⟩,hdeg,hdense⟩ := hreg a ha W G hbig
  have hh := hupper U A (c ∘ f) d (fun _ _ h => hc (f.toHom.map_rel h)) hdeg
    (fun hf => hfree (Regular.fits_of_copy f hf))
  have hca : C ≤ a/4 := by dsimp [a]; linarith
  exact hdense.not_ge (hh.trans (mul_le_mul_of_nonneg_right hca (by positivity)))

end E571
