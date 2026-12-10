import Submission.Proof.StratGermCut

/-! .                                                                              

                                                                                      
                                                                                      
                                                                                      
                                                                                           
-/

open MvPolynomial Finset Filter
open scoped Topology Classical
noncomputable section
namespace Erdos1083.Strat.Block

variable (σ : Type*) [Fintype σ]

/-- .                                                                           -/
def cutModel (k m D : ℕ) (col : Fin k → σ) : Block σ (URing σ (k + m) D) :=
  ⟨k, fun r => modelEqn σ (k + m) D (Fin.castAdd m r), col⟩

/-- .                                   -/
def cutSeeds (k m D : ℕ) : Finset (MvPolynomial σ (URing σ (k + m) D)) :=
  univ.image fun j : Fin m => modelEqn σ (k + m) D (Fin.natAdd k j)

/-- .                                                                                     
                                                                        -/
def formatBound (m D : ℕ) : ℕ :=
  univ.sup fun k : Fin (Fintype.card σ + 1) => univ.sup fun col : Fin k.val → σ =>
    (cutModel σ k m D col).cutBound (cutSeeds σ k m D)

variable {σ} {K : Type*} [CommRing K] {m D : ℕ}

/-- .                                                                                 
                                                                                        -/
def tupleTests (f : Fin m → MvPolynomial σ K) : Finset (MvPolynomial σ K) := univ.image f

omit [Fintype σ] in
lemma vanishAt_tupleTests_iff (f : Fin m → MvPolynomial σ K) (ν : K →+* ℝ) (x : σ → ℝ) :
    VanishAt (tupleTests f) ν x ↔ ∀ j, eval₂ ν x (f j) = 0 := by
  simp [VanishAt, tupleTests, eval_map]

omit [Fintype σ] in
lemma zeroGerm_tupleTests_iff (b : Block σ K) (f : Fin m → MvPolynomial σ K) (ν : K →+* ℝ) (x : σ → ℝ) :
    b.ZeroGerm (tupleTests f) ν x ↔
      ∀ᶠ y in 𝓝[{y | ∀ r, eval₂ ν y (b.eqn r) = 0}] x, ∀ j, eval₂ ν y (f j) = 0 := by
  simp [ZeroGerm, eqLocus, mapCoeff, tupleTests, eval_map]

/-- .                                                                                  
                                                                                        
                                                                          -/
theorem formatBound_spec (b : Block σ K) (f : Fin m → MvPolynomial σ K)
    (hb : ∀ r, (b.eqn r).totalDegree ≤ D) (hf : ∀ j, (f j).totalDegree ≤ D) :
    ∃ (Z : Finset (MvPolynomial σ K)) (L : List (Block σ K)), ∀ ν : K →+* ℝ,
      b.CutDescription (tupleTests f) ν (formatBound σ m D) Z L := by
  by_cases hk : b.k ≤ Fintype.card σ
  · let a := cutModel σ b.k m D b.col
    let G := cutSeeds σ b.k m D
    let F := Fin.append b.eqn f
    have hF (i : Fin (b.k + m)) : (F i).totalDegree ≤ D :=
      Fin.addCases (fun r => by simpa only [F, Fin.append_left] using hb r)
        (fun j => by simpa only [F, Fin.append_right] using hf j) i
    let ρ : URing σ (b.k + m) D →+* K := coeffParam F
    have he (r : Fin b.k) : MvPolynomial.map ρ (a.eqn r) = b.eqn r :=
      (spec_modelEqn F hF (Fin.castAdd m r)).trans (Fin.append_left ..)
    have ha : a.mapCoeff ρ = b :=
      congrArg (fun g : Fin b.k → MvPolynomial σ K => (⟨b.k, g, b.col⟩ : Block σ K)) (funext he)
    have hs (j : Fin m) : MvPolynomial.map ρ (modelEqn σ (b.k + m) D (Fin.natAdd b.k j)) = f j :=
      (spec_modelEqn F hF (Fin.natAdd b.k j)).trans (Fin.append_right ..)
    have hG : G.image (MvPolynomial.map ρ) = tupleTests f := by
      simp only [tupleTests, G, cutSeeds, image_image, Function.comp_def, hs]
    have hE : a.cutBound G ≤ formatBound σ m D :=
      le_sup_of_le (mem_univ (⟨b.k, Nat.lt_succ_of_le hk⟩ : Fin (Fintype.card σ + 1)))
        (le_sup (f := fun col : Fin b.k → σ => (cutModel σ b.k m D col).cutBound G) (mem_univ b.col))
    refine ⟨(a.germTests G).image (MvPolynomial.map ρ), (a.properBlocks G).toList.map (mapCoeff ρ), fun ν => ?_⟩
    simpa only [ha, hG] using (a.specialize_cut G ρ ν).mono hE
  · refine ⟨∅, [], fun ν => ?_⟩
    constructor
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · intro x hx; exact (hk hx.size_le).elim
    · intro x hx; exact (hk hx.size_le).elim

/-- .                                                                                 
                                                                                          
                                                                                       -/
theorem uniform_proper_cut (σ : Type*) [Fintype σ] (m D : ℕ) :
    ∃ E : ℕ, ∀ (K : Subfield ℝ) (b : Block σ K) (f : Fin m → MvPolynomial σ K),
      (∀ r, (b.eqn r).totalDegree ≤ D) → (∀ j, (f j).totalDegree ≤ D) →
      ∃ (Z : Finset (MvPolynomial σ K)) (L : List (Block σ K)),
        b.CutDescription (tupleTests f) K.subtype E Z L ∧
        ∀ c ∈ L, ∃ x : σ → ℝ, (c.mapCoeff K.subtype).ValidAt (eval x) := by
  refine ⟨formatBound σ m D, fun K b f hb hf => ?_⟩
  obtain ⟨Z, L, d⟩ := b.formatBound_spec f hb hf
  obtain ⟨L', hd, hreg⟩ := (d K.subtype).realized
  exact ⟨Z, L', hd, hreg⟩

end Erdos1083.Strat.Block
end
