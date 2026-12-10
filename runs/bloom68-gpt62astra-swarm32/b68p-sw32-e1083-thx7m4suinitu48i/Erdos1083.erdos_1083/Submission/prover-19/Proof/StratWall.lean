import Submission.Proof.StratWallProjection

/-! .                                                               

                                                                                     
                                                                                       
                                                                                        
                                                                                     
                                                                     
-/

open Filter MvPolynomial
open scoped Topology Classical
noncomputable section
namespace Erdos1083.Strat.Block

variable {σ ι K : Type*} {n D E : ℕ}

/-- .                                                                                  
                                                                                      
                                                                                         -/
structure WallDescent [Fintype σ] [CommRing K] (b : Block σ K) (ν : K →+* ℝ)
    (j : ι ↪ σ) (P : MvPolynomial ι K) (E : ℕ) (L : List (Block σ K)) : Prop where
  length_le : L.length ≤ E
  rank : ∀ c ∈ L, b.k < c.k ∧ c.k ≤ Fintype.card σ
  inherits : ∀ c ∈ L, Set.range b.eqn ⊆ Set.range c.eqn
  child_complexity : ∀ c ∈ L, c.guardedComplexity ≤ E
  realized : ∀ c ∈ L, ∃ x, (c.mapCoeff ν).ValidAt (eval x)
  cover : ∀ x, (b.mapCoeff ν).ValidAt (eval x) → eval₂ ν (x ∘ j) P = 0 →
    ∃ c ∈ L, (c.mapCoeff ν).ValidAt (eval x) ∧
      ∀ᶠ y in 𝓝[(c.mapCoeff ν).eqLocus] x, eval₂ ν (y ∘ j) P = 0

section Description
variable [Fintype σ] [CommRing K] {b : Block σ K} {ν : K →+* ℝ} {j : ι ↪ σ}
  {P : MvPolynomial ι K} {L : List (Block σ K)}

/-- .                                                                            
                                                                         -/
theorem WallDescent.freeDim_lt (w : b.WallDescent ν j P E L) {c : Block σ K} (hc : c ∈ L) :
    Fintype.card σ - c.k < Fintype.card σ - b.k := by
  obtain ⟨hlt, hle⟩ := w.rank c hc
  omega

/-- .                                                                                      -/
theorem WallDescent.child_eqLocus_subset (w : b.WallDescent ν j P E L) {c : Block σ K} (hc : c ∈ L) :
    (c.mapCoeff ν).eqLocus ⊆ (b.mapCoeff ν).eqLocus := by
  intro x hx r
  obtain ⟨s, hs⟩ := range_eqn_mapCoeff_subset (w.inherits c hc) ν (Set.mem_range_self r)
  rw [← hs]
  exact hx s

/-- .                                                                                  
                                                          -/
theorem CutDescription.wallDescent [Fintype ι] {Z : Finset (MvPolynomial σ K)}
    (d : b.CutDescription {rename j P} ν E Z L) (hj : Set.range j = (Set.range b.col)ᶜ)
    (hP : MvPolynomial.map ν P ≠ 0) (hr : ∀ c ∈ L, ∃ x, (c.mapCoeff ν).ValidAt (eval x)) :
    b.WallDescent ν j P E L := by
  refine ⟨d.length_le, d.rank, d.inherits, d.child_complexity, hr, fun x hx hwall => ?_⟩
  have hH : VanishAt {rename j P} ν x := by simpa [VanishAt, eval_map, eval₂_rename] using hwall
  obtain ⟨c, hc, hv, hg⟩ := d.proper x hx hH (b.not_zeroGerm_rename_of_map_ne_zero ν hx j hj P hP)
  refine ⟨c, hc, hv, ?_⟩
  filter_upwards [hg] with y hy
  simpa only [eval_map, eval₂_rename] using hy _ (Finset.mem_singleton_self _)

end Description

private theorem tupleTests_one [CommRing K] (Q : MvPolynomial σ K) :
    tupleTests (fun _ : Fin 1 => Q) = {Q} := by simp [tupleTests]

/-- .                                                                                  
                                                                                -/
theorem wallDescent_of_map_ne_zero [Fintype σ] [Fintype ι] [CommRing K] (b : Block σ K)
    (ν : K →+* ℝ) (j : ι ↪ σ) (hj : Set.range j = (Set.range b.col)ᶜ)
    (hb : ∀ r, (b.eqn r).totalDegree ≤ D) (P : MvPolynomial ι K) (hP : MvPolynomial.map ν P ≠ 0)
    (hd : P.totalDegree ≤ D) : ∃ L, b.WallDescent ν j P (formatBound σ 1 D) L := by
  obtain ⟨Z, L, hL⟩ := b.formatBound_spec (fun _ : Fin 1 => rename j P) hb
    (fun _ => (totalDegree_rename_le _ _).trans hd)
  obtain ⟨L', desc, hr⟩ := (hL ν).realized
  rw [tupleTests_one] at desc
  exact ⟨L', desc.wallDescent hj hP hr⟩

/-- .                                                                                    -/
theorem wallDescent_of_ne_zero [Fintype σ] [Fintype ι] [Field K] (b : Block σ K)
    (ν : K →+* ℝ) (j : ι ↪ σ) (hj : Set.range j = (Set.range b.col)ᶜ)
    (hb : ∀ r, (b.eqn r).totalDegree ≤ D) (P : MvPolynomial ι K) (hP : P ≠ 0)
    (hd : P.totalDegree ≤ D) : ∃ L, b.WallDescent ν j P (formatBound σ 1 D) L :=
  b.wallDescent_of_map_ne_zero ν j hj hb P
    ((map_ne_zero_iff _ (MvPolynomial.map_injective ν ν.injective)).mpr hP) hd

/-- .                                                                                
                                                                                         
                                                                                        -/
theorem uniform_wall_descent (n D : ℕ) :
    ∃ E : ℕ, ∀ (K : Subfield ℝ) (b : Block (Fin n) K),
      (∀ r, (b.eqn r).totalDegree ≤ D) → (∃ x, (b.mapCoeff K.subtype).ValidAt (eval x)) →
      ∃ j : Fin (n - b.k) ↪ Fin n, Set.range j = (Set.range b.col)ᶜ ∧
        ∀ P : MvPolynomial (Fin (n - b.k)) K, P ≠ 0 → P.totalDegree ≤ D →
          ∃ L, b.WallDescent K.subtype j P E L := by
  obtain ⟨E, hE⟩ := uniform_proper_cut (Fin n) 1 D
  refine ⟨E, fun K b hb ⟨x, hx⟩ => ?_⟩
  let j := b.freeEmbedding hx.injective
  have hj : Set.range j = (Set.range b.col)ᶜ := b.range_freeEmbedding _
  refine ⟨j, hj, fun P hP hd => ?_⟩
  obtain ⟨Z, L, desc, hr⟩ := hE K b (fun _ : Fin 1 => rename j P) hb
    (fun _ => (totalDegree_rename_le _ _).trans hd)
  rw [tupleTests_one] at desc
  exact ⟨L, desc.wallDescent hj
    ((map_ne_zero_iff _ (MvPolynomial.map_injective K.subtype K.subtype.injective)).mpr hP) hr⟩

end Erdos1083.Strat.Block
end
