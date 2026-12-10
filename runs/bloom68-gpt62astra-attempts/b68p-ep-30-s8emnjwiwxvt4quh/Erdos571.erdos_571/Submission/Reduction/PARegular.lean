import Submission.Reduction.PACore
import Submission.Reduction.PAScale
import Submission.Reduction.PAMaximal
import Submission.Reduction.PATruncate
import Submission.Extremal.F571Cut

/-! # Almost-regularization at a power scale

Take a dense cut, maximize ordered edge count divided by `m^(1+β)`, discard
high-degree vertices, and finally peel at one eighth of the maximizing
average degree. The coefficient of the input power can pay for any fixed
threshold on the *new* order; one need not assume that the maximizing set
is a fixed fraction of the original graph. -/
namespace PP.PA
open SimpleGraph Finset
noncomputable section
open Classical

/-- The degree ratio `K` is fixed by the exponent *before* any density or
order threshold is specified. The scale conclusion uses the extracted order.
`N` is a simultaneous arbitrary lower threshold on degree and (strictly) order. -/
theorem almost_regular {β : ℝ} (hb : 0 < β) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ C : ℝ, 0 < C → ∀ N : ℕ, ∃ M : ℝ, 0 < M ∧
      ∀ {V : Type} [Fintype V] (G : SimpleGraph V), 0 < Fintype.card V →
        M*(Fintype.card V : ℝ)^(1+β) ≤ G.edgeFinset.card →
        ∃ Q : Core G K, N ≤ Q.d ∧ C*(Q.n : ℝ)^β ≤ Q.d := by
  obtain ⟨k,hk,hcost⟩ := exists_blocks hb
  refine ⟨k*16, by omega, ?_⟩
  intro C hC N
  let M : ℝ := k + 16*(C+N+1)
  have hkM : (k : ℝ) ≤ M := by dsimp [M]; linarith [Nat.cast_nonneg N (α := ℝ)]
  have hMC : 16*C ≤ M := by dsimp [M]; linarith [Nat.cast_nonneg k (α := ℝ),Nat.cast_nonneg N (α := ℝ)]
  have hMN : 16*(N : ℝ) ≤ M := by dsimp [M]; linarith [Nat.cast_nonneg k (α := ℝ)]
  have hM16 : 16 ≤ M := by dsimp [M]; linarith [Nat.cast_nonneg k (α := ℝ),Nat.cast_nonneg N (α := ℝ)]
  have hM : 0 < M := by linarith
  refine ⟨M,hM,?_⟩
  intro V _ G hn hd
  obtain ⟨B,hBG,hbi,hcut⟩ := Family571.exists_dense_cut G
  have hfull : M*(Fintype.card V : ℝ)^(1+β) ≤ arcs B univ univ := hd.trans (by rw [arcs_univ]; exact_mod_cast hcut)
  obtain ⟨s,A,hs,hMA,heq,hmax⟩ := exists_maximal_set B hM hn hfull
  let a := A*(s.card : ℝ)^β
  have hs' : (0 : ℝ) < s.card := by exact_mod_cast hs
  have hav : (arcs B s s : ℝ) = (s.card : ℝ)*a := by
    rw [heq, Real.rpow_add hs',Real.rpow_one]; dsimp [a]; ring
  have hA := hM.trans_le hMA
  have hAa : A ≤ a := le_mul_of_one_le_right hA.le (Real.one_le_rpow (by exact_mod_cast hs) hb.le)
  have ha := hA.trans_le hAa
  have ham : a ≤ s.card := by
    have h : (arcs B s s : ℝ) ≤ (s.card : ℝ)*s.card := by exact_mod_cast arcs_le B s s
    rw [hav] at h; exact (mul_le_mul_iff_right₀ hs').mp h
  -- The maximizing set is large enough for all k blocks: k ≤ M ≤ A ≤ a ≤ |s|.
  have hks : k ≤ s.card := by exact_mod_cast hkM.trans (hMA.trans (hAa.trans ham))
  obtain ⟨l,hls,hmass,hupper⟩ := truncate_maximal B hb.le hA.le ha hk hks hcost hav heq hmax
  obtain ⟨d,hda,had⟩ := floor_scale (hM16.trans (hMA.trans hAa))
  let H := B.induce (l : Set V)
  have hcard : Fintype.card l ≤ s.card := (Fintype.card_coe l).le.trans (card_le_card hls)
  -- The retained graph has at least |s|*a/4 undirected edges, strictly
  -- more than |l|*d at the chosen peeling scale.
  have he : Fintype.card l*d < H.edgeFinset.card := by
    have heq' : arcs B s s ≤ 2*(2*H.edgeFinset.card) := by rwa [arcs_induce B l] at hmass
    have h1 : (s.card : ℝ)*a ≤ 2*(2*(H.edgeFinset.card : ℝ)) := by rw [← hav]; exact_mod_cast heq'
    have h2 : (s.card : ℝ)*(d : ℝ) ≤ (s.card : ℝ)*(a/8) := by gcongr
    have h3 : (s.card : ℝ)*(d : ℝ) < (H.edgeFinset.card : ℝ) := by
      nlinarith only [h1,h2,mul_pos hs' ha]
    exact (Nat.mul_le_mul_right d hcard).trans_lt (by exact_mod_cast h3)
  have hdeg (v : l) : H.degree v ≤ (k*16)*d := by
    change (B.induce (l : Set V)).degree v ≤ _
    rw [degree_on]
    have h1 := hupper v v.prop
    have h2 := mul_le_mul_of_nonneg_left had (Nat.cast_nonneg k (α := ℝ))
    exact_mod_cast (show (row B l v : ℝ) ≤ ((k : ℝ)*16)*d by linarith only [h1,h2])
  let f : Copy H B := Copy.induce B (l : Set V)
  obtain ⟨Q,hQd,hQn⟩ := peel_core H ((Copy.ofLE B G hBG).comp f) (Colorable.of_hom f.toHom hbi) hdeg he
  refine ⟨Q,?_,?_⟩ <;> rw [hQd]
  · exact_mod_cast (show (N : ℝ) ≤ d by linarith only [hMN,hMA,hAa,had])
  · have hn' : (Q.n : ℝ) ≤ s.card := by exact_mod_cast hQn.trans hcard
    have h1 := Real.rpow_le_rpow (by positivity : 0 ≤ (Q.n : ℝ)) hn' hb.le
    have h2 := mul_le_mul_of_nonneg_right (hMC.trans hMA) (Real.rpow_nonneg (Nat.cast_nonneg s.card) β)
    have h3 : C*(s.card : ℝ)^β ≤ d := by dsimp [a] at had; linarith only [h2,had]
    exact (mul_le_mul_of_nonneg_left h1 hC.le).trans h3

end
end PP.PA
