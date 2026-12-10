import Submission.Proof.Work.QuadricRank

/-! .                                                                         

                                                                                
                                                                             
                                                                                 
-/

namespace Erdos1083.JetSigns9
open Module Set Submodule QuadricCore

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {B : LinearMap.BilinForm ℝ V}
    (hs : B.IsSymm) (L : Submodule ℝ V) [FiniteDimensional ℝ L] {k : ℕ}

include hs

/-- .                                                                            
                                                                             
                                                        -/
theorem pair_of_open (π : V →ₗ[ℝ] (Fin k → ℝ)) (Z : Set V) (hin : Z ⊆ L)
    (hq : ∀ z ∈ Z, B z z = 0) (ho : (interior (π '' Z)).Nonempty)
    (hr : finrank ℝ L < k + finrank ℝ (B.restrict L).range) :
    Nonempty (Pair (B.restrict L)) := by
  apply (nulls_eq_radical_or_pair (B.restrict L) (hs.restrict L)).resolve_left
  intro hh
  let K := (B.restrict L).ker
  have him : π '' Z ⊆ (K.map (π.domRestrict L) : Set (Fin k → ℝ)) := by
    rintro _ ⟨z,hz,rfl⟩
    refine ⟨⟨z,hin hz⟩, ?_, rfl⟩
    change (⟨z,hin hz⟩ : L) ∈ ((B.restrict L).ker : Set L)
    rw [← hh]
    exact hq z hz
  have ht := (K.map (π.domRestrict L)).eq_top_of_nonempty_interior' (ho.mono (interior_mono him))
  have hk := Submodule.finrank_map_le (π.domRestrict L) K
  rw [ht, finrank_top, finrank_fin_fun] at hk
  have hl := (B.restrict L).finrank_range_add_finrank_ker
  dsimp only [K] at hk
  omega

/-- .                                                                      
                                                                            
                                                                               -/
theorem signs_of_high {m : ℕ} (hm : finrank ℝ L = m)
    (hr : 3 ≤ finrank ℝ (B.restrict L).range) (π : V →ₗ[ℝ] (Fin (m-2) → ℝ))
    (Z : Set V) (hin : Z ⊆ L) (hq : ∀ z ∈ Z, B z z = 0) (ho : (interior (π '' Z)).Nonempty) :
    (∃ p : L, 0 < B p p) ∧ ∃ n : L, B n n < 0 := by
  obtain ⟨H⟩ := pair_of_open hs L π Z hin hq ho (by omega)
  have hpos : 0 < (B.restrict L) (H.e+H.f) (H.e+H.f) := by
    norm_num only [map_add, LinearMap.add_apply, H.ee, H.ff, H.ef, H.fe (hs.restrict L)]
  have hneg : (B.restrict L) (H.e-H.f) (H.e-H.f) < 0 := by
    norm_num only [map_sub, LinearMap.sub_apply, H.ee, H.ff, H.ef, H.fe (hs.restrict L)]
  exact ⟨⟨H.e + H.f, hpos⟩, ⟨H.e - H.f, hneg⟩⟩

/-- .                                                                       
                                                                                    -/
theorem good_of_high {m : ℕ} (hm : finrank ℝ L = m)
    (hr : 3 ≤ finrank ℝ (B.restrict L).range) (π : V →ₗ[ℝ] (Fin (m-2) → ℝ))
    (Z : Set V) (hin : Z ⊆ L) (hq : ∀ z ∈ Z, B z z = 0) (ho : (interior (π '' Z)).Nonempty) :
    Nonempty (Good (B.restrict L)) := by
  obtain ⟨H⟩ := pair_of_open hs L π Z hin hq ho (by omega)
  exact H.good_of_finrank_range (hs.restrict L) hr

end Erdos1083.JetSigns9
