import Submission.Proof.SingleWeakCensus

/-! Public physical endpoint: min diagonal codegree ≤ C, max ≤ u√n.
There are no pair caps outside the counted square family and no exceptions. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Finset Subdivision WeakSector
open scoped Classical
namespace SingleWeak
attribute [local instance 2000] WeakSector.graphDecidable
variable {V : Type*} [Fintype V]

lemma physicalSquares_mono_cap (G K : SimpleGraph V) {C C' : ℕ} (hC : C ≤ C') (U : ℝ) :
    physicalSquares G K C U ⊆ physicalSquares G K C' U := by
  intro q hq
  obtain ⟨hq,hcap⟩ := mem_filter.1 hq
  refine mem_filter.2 ⟨hq,?_⟩
  induction q using Sym2.ind with
  | _ p q =>
    exact ⟨hcap.1.elim (fun h => Or.inl (h.trans hC)) (fun h => Or.inr (h.trans hC)),hcap.2⟩

lemma physicalSquares_floor (G K : SimpleGraph V) (C : ℕ) (U : ℝ) :
    physicalSquares G K C U ⊆ physicalSquares G K C (⌊U⌋₊ : ℕ) := by
  intro q hq
  obtain ⟨hq,hcap⟩ := mem_filter.1 hq
  refine mem_filter.2 ⟨hq,?_⟩
  induction q using Sym2.ind with
  | _ p q =>
    refine ⟨hcap.1,?_,?_⟩
    · exact_mod_cast Nat.le_floor hcap.2.1
    · exact_mod_cast Nat.le_floor hcap.2.2

universe u
/-- The positive-C physical theorem, including all original isolates. -/
theorem physical_forcing_pos (D ζ : ℝ) (hD : 0 < D) (hζ : 0 < ζ) (C : ℕ) (hC : 0 < C) :
    ∃ u : ℝ, 0 < u ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
      N ≤ Fintype.card V →
      (∀ v, (G.degree v : ℝ) ≤ D*Real.sqrt (Fintype.card V)) →
      ζ*(Fintype.card V : ℝ)^2 ≤ (physicalSquares G G C (u*Real.sqrt (Fintype.card V))).card →
      Nonempty (F160.graph.Copy G) := by
  let η := ζ/(16*D)
  have hη : 0 < η := by dsimp [η]; positivity
  let ζ' := ζ/8192
  have hζ' : 0 < ζ' := by dsimp [ζ']; positivity
  obtain ⟨u₀,hu,N,hN0,hN⟩ := colored_core_forcing.{u} D η ζ' hD hη hζ' C hC
  refine ⟨u₀,hu,N,hN0,?_⟩
  intro V _ G hn hdeg hcount
  let n : ℝ := Fintype.card V
  let s := Real.sqrt n
  have hnR : 0 < n := by
    have hn0 : 0 < Fintype.card V := lt_of_lt_of_le (by omega : 0 < N) hn
    change (0 : ℝ) < Fintype.card V
    exact_mod_cast hn0
  have hs : 0 < s := Real.sqrt_pos.2 hnR
  have hss : s^2 = n := Real.sq_sqrt hnR.le
  let L := ⌊u₀*s⌋₊
  have hL : (L : ℝ) ≤ u₀*s := Nat.floor_le (by positivity)
  have hfloorcount : ζ*n^2 ≤ (physicalSquares G G C L).card :=
    hcount.trans (by exact_mod_cast card_le_card (physicalSquares_floor G G C (u₀*s)))
  obtain ⟨χ,hχ⟩ := exists_bipartite_selected G G C L
  let H := bipGraph G χ
  have hHG : H ≤ G := bipGraph_le G χ
  have hHχ : H.IsBipartiteWith {v | χ v = false} {v | χ v = true} := bipGraph_bipartite G χ
  have hHdeg (v : V) : (H.degree v : ℝ) ≤ D*s :=
    (by exact_mod_cast H.degree_le_of_le hHG : (H.degree v : ℝ) ≤ G.degree v).trans (hdeg v)
  obtain ⟨K,hKH,hcore,hretained⟩ := exists_selected_edge_core G H χ C L hHχ (η*s) (by positivity)
  have hKG : K ≤ G := hKH.trans hHG
  have hKχ : K.IsBipartiteWith {v | χ v = false} {v | χ v = true} := bipartite_mono K H hKH _ _ hHχ
  have hKdeg (v : V) : (K.degree v : ℝ) ≤ D*s :=
    (by exact_mod_cast K.degree_le_of_le hKG : (K.degree v : ℝ) ≤ G.degree v).trans (hdeg v)
  have hretained' : ζ*n^2/32 ≤ (selectedSquares G K χ C L).card := by
    have he := edges_le_degree_cap H hHdeg
    have hpay : (η*s)*(H.edgeFinset.card : ℝ) ≤ ζ*n^2/32 := by
      calc
        _ ≤ (η*s)*(D*n*s/2) := mul_le_mul_of_nonneg_left he (by positivity)
        _ = _ := by dsimp [η]; field_simp; nlinarith [hss]
    have hfirst : ζ*n^2/16 ≤ (selectedSquares G H χ C L).card :=
      (div_le_div_of_nonneg_right hfloorcount (by norm_num : (0 : ℝ) ≤ 16)).trans hχ
    linarith
  obtain ⟨role,halign,hrole⟩ := exists_colored_cells G K χ C L hKχ
  have hcolored : ζ'*n^2 ≤ coloredCells G K C L role := by
    have hh := div_le_div_of_nonneg_right hretained' (by norm_num : (0 : ℝ) ≤ 256)
    dsimp [ζ']
    linarith
  exact hN V G K hKG χ hKχ hn hKdeg L hL hcore role halign hcolored

/-- TARGET 1: an ordinary globally injective literal F160 copy. The only
codegree conditions are min≤C and max≤u√n on the COUNTED physical squares. -/
theorem selective_physical_single_square_forcing (D : ℝ) (C : ℕ) (ζ : ℝ)
    (hD : 0 < D) (hζ : 0 < ζ) :
    ∃ u : ℝ, 0 < u ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
      N ≤ Fintype.card V →
      (∀ v, (G.degree v : ℝ) ≤ D*Real.sqrt (Fintype.card V)) →
      ζ*(Fintype.card V : ℝ)^2 ≤ (physicalSquares G G C (u*Real.sqrt (Fintype.card V))).card →
      Nonempty (F160.graph.Copy G) := by
  obtain ⟨u₀,hu,N,hN0,hN⟩ := physical_forcing_pos.{u} D ζ hD hζ (C+1) (by omega)
  refine ⟨u₀,hu,N,hN0,?_⟩
  intro V _ G hn hdeg hcount
  apply hN V G hn hdeg
  exact hcount.trans (by exact_mod_cast card_le_card (physicalSquares_mono_cap G G (show C ≤ C+1 by omega) _))

theorem selective_physical_single_square_forcing_maxDegree (D : ℝ) (C : ℕ) (ζ : ℝ)
    (hD : 0 < D) (hζ : 0 < ζ) :
    ∃ u : ℝ, 0 < u ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
      N ≤ Fintype.card V → (G.maxDegree : ℝ) ≤ D*Real.sqrt (Fintype.card V) →
      ζ*(Fintype.card V : ℝ)^2 ≤ (physicalSquares G G C (u*Real.sqrt (Fintype.card V))).card →
      Nonempty (F160.graph.Copy G) := by
  obtain ⟨u₀,hu,N,hN0,hN⟩ := selective_physical_single_square_forcing.{u} D C ζ hD hζ
  refine ⟨u₀,hu,N,hN0,?_⟩
  intro V _ G hn hdeg
  exact hN V G hn (fun v => (show (G.degree v : ℝ) ≤ G.maxDegree by exact_mod_cast G.degree_le_maxDegree v).trans hdeg)

end SingleWeak
