import Submission.Proof.Work.SplitRoot32
import Submission.Proof.RealTrace29

/-! .                                                            

                                                                                            
                                                                                               
                                                                                        
-/

namespace Erdos1083.RankRoot29
open PolarClaims5 PolarForest32 SplitRoot32 SplitEndpoint32 Strat.Block MvPolynomial

variable {d e f L δ θ : ℕ} {i : SplitInput RealCanon d e f L}
    {X Y : Finset (Space i.A.V)} (T : Charts i X Y δ θ)

private theorem singleton_iff {n : ℕ} {p : MvPolynomial (Fin n) ℝ} {z : Pt n} :
    z ∈ queryZeros {p} (RingHom.id ℝ) ↔ eval z p = 0 := by
  change (∀ q ∈ ({p} : Finset _), eval z q = 0) ↔ _
  simp

/-- .                                                                                        -/
theorem selected_queries {E : Finset (Space i.A.V × Space i.A.V)}
    (mask : E ⊆ (splitFamily RealCanon d e f L).flags i) (ends : E ⊆ X ×ˢ Y) :
    ∀ z ∈ E, T.rx z.1 ∈ queryZeros {T.redEq z.2} (RingHom.id ℝ) ∧
      T.by' z.2 ∈ queryZeros {T.blueEq z.1} (RingHom.id ℝ) := by
  intro z hz
  obtain ⟨_, hr, _, hb⟩ := T.selected mask ends z hz
  exact ⟨singleton_iff.mpr hr, singleton_iff.mpr hb⟩

private theorem dim_inter_query_le {n : ℕ} {U R : Set (Pt n)} (h : U ⊆ R)
    (p : MvPolynomial (Fin n) ℝ) :
    RealRank.dim (U ∩ queryZeros {p} (RingHom.id ℝ)) ≤ RealRank.dim (R ∩ {z | eval z p = 0}) := by
  apply Finset.sup_mono (f := Finset.card) (RealRank.active_mono ?_)
  exact fun _ hz => ⟨h hz.1, singleton_iff.mp hz.2⟩

/-- .                                                                                 
                                                                              -/
theorem dim_queries {U : Set (Pt (width d (e + δ)))} {V : Set (Pt (width d (f + θ)))}
    (hU : U ⊆ T.redRoot) (hV : V ⊆ T.blueRoot) (he : 2 ≤ d-e) (hf : 2 ≤ d-f)
    (hδ : δ ≤ 1) (hθ : θ ≤ 1) :
    (∀ y ∈ Y, RealRank.dim (U ∩ queryZeros {T.redEq y} (RingHom.id ℝ)) ≤ 2*d-e-f-1-θ) ∧
    (∀ x ∈ X, RealRank.dim (V ∩ queryZeros {T.blueEq x} (RingHom.id ℝ)) ≤ 2*d-e-f-1-δ) := by
  have ht := T.dim_tests he hf hδ hθ
  rw [show (d-e) + (d-f) = 2*d-e-f by omega] at ht
  exact ⟨fun y hy => (dim_inter_query_le hU _).trans (ht.1 y hy),
         fun x hx => (dim_inter_query_le hV _).trans (ht.2 x hx)⟩

/-- .                                                                                         -/
theorem red_query_iff {x y : Space i.A.V} (hx : x ∈ X) (hy : y ∈ Y) :
    T.rx x ∈ queryZeros {T.redEq y} (RingHom.id ℝ) ↔ Perp (AmbientForm i.A) x y :=
  singleton_iff.trans (T.red_iff hx hy)

theorem blue_query_iff {x y : Space i.A.V} (hx : x ∈ X) (hy : y ∈ Y) :
    T.by' y ∈ queryZeros {T.blueEq x} (RingHom.id ℝ) ↔ Perp (AmbientForm i.A) x y :=
  singleton_iff.trans (T.blue_iff hx hy)

/-- .                                                                                     
                                                                                           
                                                                                 -/
theorem perp_iff_annihilates (x y : Space i.A.V) :
    Perp (AmbientForm i.A) x y ↔ Annihilates (x.map (AmbientForm i.A)) y := by
  rw [perp_iff, annihilates_iff]
  constructor
  · intro h l hl
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hl
    exact h u hu
  · intro h u hu
    exact h _ (Submodule.mem_map_of_mem hu)

/-- .                                                                                      
                                                                                              -/
theorem rect_queries_iff {A B : Finset (Space i.A.V)} (hA : A ⊆ X) (hB : B ⊆ Y) :
    ((∀ x ∈ A, ∀ y ∈ B, T.rx x ∈ queryZeros {T.redEq y} (RingHom.id ℝ)) ↔
      ∀ x ∈ A, ∀ y ∈ B, Perp (AmbientForm i.A) x y) ∧
    ((∀ y ∈ B, ∀ x ∈ A, T.by' y ∈ queryZeros {T.blueEq x} (RingHom.id ℝ)) ↔
      ∀ x ∈ A, ∀ y ∈ B, Perp (AmbientForm i.A) x y) :=
  ⟨⟨fun h x hx y hy => (red_query_iff T (hA hx) (hB hy)).mp (h x hx y hy),
    fun h x hx y hy => (red_query_iff T (hA hx) (hB hy)).mpr (h x hx y hy)⟩,
   ⟨fun h x hx y hy => (blue_query_iff T (hA hx) (hB hy)).mp (h y hy x hx),
    fun h y hy x hx => (blue_query_iff T (hA hx) (hB hy)).mpr (h x hx y hy)⟩⟩

/-- .                                                                                     -/
theorem query_degrees :
    (∀ y : Space i.A.V, ∀ p ∈ ({T.redEq y} : Finset _), p.totalDegree ≤ 2) ∧
    (∀ x : Space i.A.V, ∀ p ∈ ({T.blueEq x} : Finset _), p.totalDegree ≤ 2) := by
  constructor <;> intro j p hp <;> obtain rfl := Finset.mem_singleton.mp hp
  · exact hit_degree T.red i.hdim j
  · exact hit_degree T.blue i.hdim j

end Erdos1083.RankRoot29
