import Submission.Proof.StratGeneric
import Submission.Proof.StratGermUniform

/-! .                                                             

                                                                                           
                                                                                          
                                                                                        
                                                                                          
                                                                                
-/

open Filter MvPolynomial
open scoped Topology Classical
noncomputable section
namespace Erdos1083.Strat.Block

variable {σ ι K : Type*} {n : ℕ}

/-- .                                                                                   
                                                                         -/
def freeEmbedding [CommRing K] (b : Block (Fin n) K) (hc : Function.Injective b.col) :
    Fin (n - b.k) ↪ Fin n :=
  ((Finset.univ.image b.col)ᶜ.orderEmbOfFin (by
    simp [Finset.card_compl, Finset.card_image_of_injective _ hc])).toEmbedding

@[simp] theorem range_freeEmbedding [CommRing K] (b : Block (Fin n) K) (hc : Function.Injective b.col) :
    Set.range (b.freeEmbedding hc) = (Set.range b.col)ᶜ := by
  unfold freeEmbedding
  rw [RelEmbedding.coe_toEmbedding, Finset.range_orderEmbOfFin]
  simp

/-- .                                                                   -/
@[simp] theorem freeEmbedding_mapCoeff [CommRing K] {R : Type*} [CommRing R]
    (b : Block (Fin n) K) (ν : K →+* R) (hc : Function.Injective b.col) :
    (b.mapCoeff ν).freeEmbedding hc = b.freeEmbedding hc := rfl

namespace RegularChart
variable {b : Block σ ℝ} {x : σ → ℝ} (c : RegularChart b x)

/-- .                                                                                   -/
theorem range_freeSlots : Set.range (fun i : Fin c.n => c.e (.inl i)) = (Set.range b.col)ᶜ := by
  ext z
  constructor
  · rintro ⟨i, rfl⟩ ⟨r, hr⟩
    exact Sum.inr_ne_inl (c.e.injective ((c.col_eq r).trans hr))
  · intro hz
    obtain ⟨i | r, rfl⟩ := c.e.surjective z
    · exact ⟨i, rfl⟩
    · exact (hz ⟨r, (c.col_eq r).symm⟩).elim

/-- .                                                                                  -/
theorem exists_freeReindex (j : ι ↪ σ) (hj : Set.range j = (Set.range b.col)ᶜ) :
    ∃ e : Fin c.n ≃ ι, ∀ i, j (e i) = c.e (.inl i) := by
  let f (i : Fin c.n) := c.e (Sum.inl i)
  have hf : Function.Injective f := c.e.injective.comp Sum.inl_injective
  have he : Set.range f = Set.range j := c.range_freeSlots.trans hj.symm
  let g := (Equiv.ofInjective f hf).trans (Equiv.setCongr he)
  exact ⟨g.trans (Equiv.ofInjective j j.injective).symm, fun i =>
    Equiv.apply_ofInjective_symm j.injective (g i)⟩

include c in
/-- .                                                                                    
                                                                    -/
theorem image_proj_mem_nhds [Fintype σ] (j : ι ↪ σ) (hj : Set.range j = (Set.range b.col)ᶜ)
    {S : Set (σ → ℝ)} (hS : S ∈ 𝓝[b.eqLocus] x) :
    (fun y : σ → ℝ => y ∘ j) '' S ∈ 𝓝 (x ∘ j) := by
  obtain ⟨e, he⟩ := c.exists_freeReindex j hj
  --                                                                          
  have ht : Tendsto (fun u : ι → ℝ => u ∘ e) (𝓝 (x ∘ j)) (𝓝 (c.free x)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    simpa only [Function.comp_apply, he, free, RealCoords.splitCoords_fst] using
      (continuous_apply (e i) : Continuous (fun u : ι → ℝ => u (e i))).continuousAt.tendsto
        (x := x ∘ j)
  filter_upwards [ht.eventually (c.tendsto_param_nhdsWithin.eventually hS)] with u hu
  refine ⟨c.param (u ∘ e), hu, funext fun a => ?_⟩
  obtain ⟨i, rfl⟩ := e.surjective a
  simpa only [Function.comp_apply, he, free, RealCoords.splitCoords_fst] using
    congrFun (c.free_param (u ∘ e)) i

end RegularChart

variable {b : Block σ ℝ} {x : σ → ℝ}

/-- .                                                                                  
                                                                          -/
theorem ValidAt.image_proj_mem_nhds [Fintype σ] (hx : b.ValidAt (eval x))
    (j : ι ↪ σ) (hj : Set.range j = (Set.range b.col)ᶜ)
    {S : Set (σ → ℝ)} (hS : S ∈ 𝓝[b.eqLocus] x) :
    (fun y : σ → ℝ => y ∘ j) '' S ∈ 𝓝 (x ∘ j) :=
  (b.nonempty_regularChart x hx).some.image_proj_mem_nhds j hj hS

/-- .                                                                                    -/
theorem ValidAt.map_proj_nhdsWithin [Fintype σ] (hx : b.ValidAt (eval x))
    (j : ι ↪ σ) (hj : Set.range j = (Set.range b.col)ᶜ) :
    Filter.map (fun y : σ → ℝ => y ∘ j) (𝓝[b.eqLocus] x) = 𝓝 (x ∘ j) := by
  refine le_antisymm ?_ (le_map_iff.mpr fun _ => hx.image_proj_mem_nhds j hj)
  exact (continuous_pi fun i => continuous_apply (j i)).continuousAt.continuousWithinAt

/-- .                                                                                 
                                                                 -/
theorem ValidAt.frequently_eval_proj_ne_zero [Fintype σ] [Fintype ι] (hx : b.ValidAt (eval x))
    (j : ι ↪ σ) (hj : Set.range j = (Set.range b.col)ᶜ) (P : MvPolynomial ι ℝ) (hP : P ≠ 0) :
    ∃ᶠ y in 𝓝[b.eqLocus] x, eval (y ∘ j) P ≠ 0 := by
  have h : ∃ᶠ u in 𝓝 (x ∘ j), eval u P ≠ 0 :=
    mem_closure_iff_frequently.mp (AC.dense_eval_ne_zero P hP (x ∘ j))
  rw [← hx.map_proj_nhdsWithin j hj] at h
  exact frequently_map.mp h

/-- .                                                                                  
                                                                                      -/
theorem not_zeroGerm_rename_of_map_ne_zero [Fintype σ] [Fintype ι] [CommRing K]
    (a : Block σ K) (ν : K →+* ℝ) {x : σ → ℝ} (hx : (a.mapCoeff ν).ValidAt (eval x))
    (j : ι ↪ σ) (hj : Set.range j = (Set.range a.col)ᶜ) (P : MvPolynomial ι K)
    (hP : MvPolynomial.map ν P ≠ 0) : ¬ a.ZeroGerm {rename j P} ν x := by
  intro hg
  have h := hx.frequently_eval_proj_ne_zero j hj _ hP
  apply h
  filter_upwards [hg] with y hy
  simpa only [not_ne_iff, map_rename, eval_rename] using hy _ (Finset.mem_singleton_self _)

/-- .                                                                                     
                                                                                  -/
theorem not_zeroGerm_rename [Fintype σ] [Fintype ι] [Field K]
    (a : Block σ K) (ν : K →+* ℝ) {x : σ → ℝ} (hx : (a.mapCoeff ν).ValidAt (eval x))
    (j : ι ↪ σ) (hj : Set.range j = (Set.range a.col)ᶜ) (P : MvPolynomial ι K) (hP : P ≠ 0) :
    ¬ a.ZeroGerm {rename j P} ν x :=
  a.not_zeroGerm_rename_of_map_ne_zero ν hx j hj P (by
    exact fun h => hP (MvPolynomial.map_injective ν ν.injective (h.trans (map_zero _).symm)))

@[simp] theorem mapCoeff_id [CommRing K] (a : Block σ K) : a.mapCoeff (RingHom.id K) = a := by
  cases a
  simp [mapCoeff, MvPolynomial.map_id]

/-- .                                                                                     -/
theorem ValidAt.not_zeroGerm_rename_id [Fintype σ] [Fintype ι] (hx : b.ValidAt (eval x))
    (j : ι ↪ σ) (hj : Set.range j = (Set.range b.col)ᶜ) (P : MvPolynomial ι ℝ) (hP : P ≠ 0) :
    ¬ b.ZeroGerm {rename j P} (RingHom.id ℝ) x :=
  b.not_zeroGerm_rename (RingHom.id ℝ) (by simpa only [mapCoeff_id] using hx) j hj P hP

/-- .                                                                                   
                                                                        -/
theorem exists_common_free_projection [CommRing K] (a : Block (Fin n) K) (ν : K →+* ℝ)
    (hreg : ∃ x, (a.mapCoeff ν).ValidAt (eval x)) :
    ∃ j : Fin (n - a.k) ↪ Fin n, Set.range j = (Set.range a.col)ᶜ ∧
      ∀ x, (a.mapCoeff ν).ValidAt (eval x) → ∀ S ∈ 𝓝[(a.mapCoeff ν).eqLocus] x,
        (fun y : Fin n → ℝ => y ∘ j) '' S ∈ 𝓝 (x ∘ j) := by
  obtain ⟨_, hx⟩ := hreg
  exact ⟨a.freeEmbedding hx.injective, a.range_freeEmbedding _,
    fun _ h _ => h.image_proj_mem_nhds _ (a.range_freeEmbedding _)⟩

end Erdos1083.Strat.Block
end
