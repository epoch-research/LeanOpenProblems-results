import Submission.Proof.Work.CanonicalRestrict

/-!
.                                                                  

                                                                                         
                                                                                           
                                                                                         
                                                                                          
                                                                                           
-/

namespace Erdos1083.CoreCarrier31
open Module LinearMap Submodule QuadricCore
open LinearMap (BilinForm)

variable {k E E' : Type*} [Field k] [AddCommGroup E] [Module k E]
variable [AddCommGroup E'] [Module k E']
variable {B : BilinForm k E} {C : BilinForm k E'}

section Transport
variable (f : E →ₗ[k] E') (hform : ∀ x y, C (f x) (f y) = B x y)
include hform

/-- .                                                                                          -/
theorem image_sites (U : Submodule k E) : f '' sites B U = sites C (U.map f) := by
  ext y
  constructor
  · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
    exact ⟨mem_map_of_mem hx, (hform ..).trans hx0⟩
  · rintro ⟨⟨x, hx, rfl⟩, hx0⟩
    exact ⟨x, ⟨hx, (hform ..).symm.trans hx0⟩, rfl⟩

/-- .                                                                                      -/
theorem image_sites_off_ker (U : Submodule k E) :
    f '' (sites B U \ (f.ker : Set E)) = sites C (U.map f) \ {0} := by
  rw [← image_sites f hform U]
  ext y
  constructor
  · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, hx0⟩
  · rintro ⟨⟨x, hx, rfl⟩, hx0⟩
    exact ⟨x, ⟨hx, hx0⟩, rfl⟩

/-- .                                                                      -/
theorem totallyNull_map_iff (U : Submodule k E) : TotallyNull C (U.map f) ↔ TotallyNull B U := by
  constructor
  · intro h x hx y hy
    exact (hform x y).symm.trans (h _ (mem_map_of_mem hx) _ (mem_map_of_mem hy))
  · rintro h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (hform x y).trans (h x hx y hy)

/-- .                                                                                   
                                                                                 -/
theorem good_map_iff (U : Submodule k E) :
    Nonempty (Good (C.restrict (U.map f))) ↔ Nonempty (Good (B.restrict U)) := by
  let p := f.submoduleMap U
  have hp (x y : U) : C.restrict (U.map f) (p x) (p y) = B.restrict U x y := hform _ _
  constructor
  · rintro ⟨G⟩
    choose lift hlift using (show Function.Surjective p from f.submoduleMap_surjective U)
    refine ⟨G.transfer lift (fun x y ↦ ?_)⟩
    rw [← hp, hlift, hlift]
  · exact fun ⟨G⟩ ↦ ⟨G.transfer p hp⟩

/-- .                                                                                    
                                                      -/
theorem carrier_map_add_iff (U : Submodule k E) [FiniteDimensional k U] (t : ℕ) :
    Carrier C t (U.map f) ↔ Carrier B (t + finrank k (U ⊓ f.ker : Submodule k E)) U := by
  have hd := (f.domRestrict U).finrank_range_add_finrank_ker
  rw [range_domRestrict, ker_domRestrict, ← Submodule.finrank_map_subtype_eq U,
    map_comap_subtype] at hd
  simp only [Carrier, totallyNull_map_iff f hform U, good_map_iff f hform U]
  exact or_congr (and_congr_right fun _ ↦ by omega) (and_congr_right fun _ ↦ by omega)

omit hform in
private theorem finite_of_carrier {e : ℕ} {U : Submodule k E} (hU : Carrier B e U) :
    FiniteDimensional k U :=
  Module.finite_of_finrank_pos (by rcases hU with ⟨_, hd⟩ | ⟨_, hd⟩ <;> omega)

/-- .                                                                                  
                                                                                     -/
theorem carrier_project_iff {e t : ℕ} {U : Submodule k E} (hU : Carrier B e U) :
    Carrier C t (U.map f) ↔ t + finrank k (U ⊓ f.ker : Submodule k E) = e := by
  let := finite_of_carrier hU
  rw [carrier_map_add_iff f hform U t]
  exact ⟨fun h ↦ h.order_unique hU, fun he ↦ he ▸ hU⟩

omit hform in
private theorem two_le_dim_of_pair {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {D : BilinForm k V} (P : Pair D) : 2 ≤ finrank k V := by
  have hn : (D P.e).ker ≠ ⊥ := by
    intro h
    have he : P.e ∈ (D P.e).ker := P.ee
    have h0 : P.e = 0 := by simpa [h] using he
    have hf := P.ef
    simp [h0] at hf
  have hpos := Submodule.one_le_finrank_iff.mpr hn
  have hd := P.kernel_finrank
  omega

/-- .                                                                               
                                                                                       -/
theorem loss_le_order {e : ℕ} {U : Submodule k E} (hU : Carrier B e U) (hne : U.map f ≠ ⊥) :
    finrank k (U ⊓ f.ker : Submodule k E) ≤ e := by
  let := finite_of_carrier hU
  have hex : ∃ t, Carrier C t (U.map f) := by
    rcases hU with ⟨hn, _⟩ | ⟨hg, _⟩
    · have hd := Submodule.one_le_finrank_iff.mpr hne
      exact ⟨finrank k (U.map f) - 1, Or.inl ⟨(totallyNull_map_iff f hform U).2 hn, by omega⟩⟩
    · obtain ⟨G⟩ := (good_map_iff f hform U).2 hg
      have hd := two_le_dim_of_pair G.toPair
      exact ⟨finrank k (U.map f) - 2, Or.inr ⟨⟨G⟩, by omega⟩⟩
  obtain ⟨t, ht⟩ := hex
  have he := (carrier_project_iff f hform hU).1 ht
  omega

/-- .                                                                                 -/
theorem carrier_project {e : ℕ} {U : Submodule k E} (hU : Carrier B e U) (hne : U.map f ≠ ⊥) :
    Carrier C (e - finrank k (U ⊓ f.ker : Submodule k E)) (U.map f) :=
  (carrier_project_iff f hform hU).2 (Nat.sub_add_cancel (loss_le_order f hform hU hne))

/-- .                                                                               
                                                                        -/
theorem carrier_in_ker {e : ℕ} {U : Submodule k E} (hU : Carrier B e U) (hc : U ≤ f.ker) :
    TotallyNull B U ∧ finrank k U = e + 1 ∧ ∀ t, ¬ Carrier C t (U.map f) := by
  have hbot := LinearMap.le_ker_iff_map.mp hc
  have hn : TotallyNull B U := (totallyNull_map_iff f hform U).1 <| by
    rw [hbot]
    rintro x hx y _
    simp [show x = 0 from hx]
  refine ⟨hn, ?_, fun _ h ↦ h.ne_bot hbot⟩
  rcases hU with h | ⟨⟨G⟩, _⟩
  · exact h.2
  · exact (G.not_totallyNull_restrict hn).elim

/-- .                                                                               
                                      -/
theorem carrier_comap_iff [FiniteDimensional k E] (hsur : Function.Surjective f)
    (J : Submodule k E') (t : ℕ) :
    Carrier B (t + finrank k f.ker) (J.comap f) ↔ Carrier C t J := by
  have h := (carrier_map_add_iff f hform (J.comap f) t).symm
  rwa [map_comap_eq_of_surjective hsur, inf_of_le_right (ker_le_comap f)] at h

end Transport

section RestrictedDomain
variable (H K : Submodule k E) (p : H →ₗ[k] E') (hp : ∀ x y : H, C (p x) (p y) = B x y)

/-- .                                                                                
                                                                                      -/
theorem project_le_iff {U : Submodule k E} (hUH : U ≤ H) (J : Submodule k E') :
    (U.submoduleOf H).map p ≤ J ↔ U ≤ (J.comap p).map H.subtype := by
  rw [map_le_iff_le_comap, ← map_le_map_iff_of_injective H.subtype_injective,
    Submodule.submoduleOf, map_comap_subtype, inf_of_le_right hUH]

include hp

/-- .                                                                           
                                                                                      
                                                  -/
theorem carrier_project_from {e : ℕ} {U : Submodule k E} (hker : p.ker = K.submoduleOf H)
    (hU : Carrier B e U) (hUH : U ≤ H) (hUK : ¬ U ≤ K) :
    Carrier C (e - finrank k (U ⊓ K : Submodule k E)) ((U.submoduleOf H).map p) := by
  have hU' : Carrier (B.restrict H) e (U.submoduleOf H) := (carrier_restrict_iff ..).2 <| by
    simpa only [Submodule.submoduleOf, map_comap_subtype, inf_of_le_right hUH] using hU
  have hne : (U.submoduleOf H).map p ≠ ⊥ := by
    intro he
    have hle := LinearMap.le_ker_iff_map.mpr he
    rw [hker] at hle
    exact hUK fun x hx ↦ hle (show (⟨x, hUH hx⟩ : H) ∈ U.submoduleOf H from hx)
  have h := carrier_project p (B := B.restrict H) hp hU' hne
  rwa [hker, show U.submoduleOf H ⊓ K.submoduleOf H = (U ⊓ K).submoduleOf H from
    (comap_inf U K H.subtype).symm, (submoduleOfEquivOfLe (inf_le_left.trans hUH : U ⊓ K ≤ H)).finrank_eq] at h

/-- .                                                                                    -/
theorem carrier_lift_iff [FiniteDimensional k E] (hsur : Function.Surjective p)
    (hker : p.ker = K.submoduleOf H) (hKH : K ≤ H) (J : Submodule k E') (t : ℕ) :
    Carrier B (t + finrank k K) ((J.comap p).map H.subtype) ↔ Carrier C t J := by
  rw [← carrier_restrict_iff]
  have h := carrier_comap_iff p (B := B.restrict H) hp hsur J t
  rwa [hker, (submoduleOfEquivOfLe hKH).finrank_eq] at h

end RestrictedDomain
end Erdos1083.CoreCarrier31
