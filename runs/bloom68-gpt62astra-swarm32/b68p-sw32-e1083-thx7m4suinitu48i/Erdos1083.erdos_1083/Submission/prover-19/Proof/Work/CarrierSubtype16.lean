import Submission.Proof.Work.CanonicalRestrict
import Submission.Proof.Work.PolarCanonical5

/-! .                                                      

                                                                                     
                                                                                      
                                                                                         
                                                                 
-/

noncomputable section
namespace Erdos1083.CarrierSubtype16
open PolarClaims5
open QuadricCore (Carrier carrier_restrict_iff)

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- .                                                     -/
def up (W : Space E) : Space W ↪ Space E :=
  ⟨Submodule.map W.subtype, Submodule.map_injective_of_injective W.subtype_injective⟩

/-- .                                                                             -/
theorem map_submoduleOf {W S : Space E} (h : S ≤ W) :
    (S.submoduleOf W).map W.subtype = S := by
  rw [Submodule.submoduleOf, Submodule.map_comap_subtype, inf_eq_right.mpr h]

open Classical in
/-- .                                                    -/
def blue (W : Space E) (Y : Finset (Space E)) : Finset (Space W) :=
  (inside Y W).image (fun S ↦ S.submoduleOf W)

@[simp] theorem mem_blue {W : Space E} {Y : Finset (Space E)} {J : Space W} :
    J ∈ blue W Y ↔ J.map W.subtype ∈ Y := by
  classical
  constructor
  · intro h
    obtain ⟨S,hS,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hY,hle⟩ := mem_inside.mp hS
    rwa [map_submoduleOf hle]
  · intro h
    exact Finset.mem_image.mpr ⟨J.map W.subtype, mem_inside.mpr ⟨h,W.map_subtype_le J⟩,
      Submodule.comap_map_eq_of_injective W.subtype_injective J⟩

theorem inside_eq_self {W : Space E} {Y : Finset (Space E)} (hW : ∀ S ∈ Y, S ≤ W) :
    inside Y W = Y := Finset.Subset.antisymm (fun _ h ↦ (mem_inside.mp h).1)
      (fun S h ↦ mem_inside.mpr ⟨h,hW S h⟩)

/-- .                                                                       -/
theorem map_blue (W : Space E) (Y : Finset (Space E)) :
    (blue W Y).map (up W) = inside Y W := by
  ext S
  constructor
  · intro h
    obtain ⟨J,hJ,rfl⟩ := Finset.mem_map.mp h
    exact mem_inside.mpr ⟨mem_blue.mp hJ,W.map_subtype_le J⟩
  · intro h
    obtain ⟨hY,hle⟩ := mem_inside.mp h
    exact Finset.mem_map.mpr ⟨S.submoduleOf W, mem_blue.mpr (by rwa [map_submoduleOf hle]),
      map_submoduleOf hle⟩

theorem card_blue (W : Space E) (Y : Finset (Space E)) :
    (blue W Y).card = (inside Y W).card := by rw [← map_blue, Finset.card_map]

/-- .                                                                      -/
theorem inside_blue (W : Space E) (Y : Finset (Space E)) (J : Space W) :
    inside (blue W Y) J = blue W (inside Y (J.map W.subtype)) := by
  ext S
  simp only [mem_inside, mem_blue, Submodule.map_le_map_iff_of_injective W.subtype_injective]

theorem map_inside_blue (W : Space E) (Y : Finset (Space E)) (J : Space W) :
    (inside (blue W Y) J).map (up W) = inside Y (J.map W.subtype) := by
  rw [inside_blue, map_blue]
  exact inside_eq_self fun _ h ↦ (mem_inside.mp h).2.trans (W.map_subtype_le J)

theorem card_inside_blue (W : Space E) (Y : Finset (Space E)) (J : Space W) :
    (inside (blue W Y) J).card = (inside Y (J.map W.subtype)).card := by
  rw [← map_inside_blue, Finset.card_map]

/-- .                                                                                   -/
theorem good_blue_of_iff (W : Space E) {C : ℕ → Space E → Prop} {D : ℕ → Space W → Prop}
    {d f R : ℕ} {Y : Finset (Space E)} (htest : ∀ t J, D t J ↔ C t (J.map W.subtype))
    (hY : Good C d f R Y) : Good D d f R (blue W Y) where
  mem_carrier J hJ := (htest f J).mpr (hY.mem_carrier _ (mem_blue.mp hJ))
  size := (card_blue W Y).le.trans ((Finset.card_le_card (fun _ h ↦ (mem_inside.mp h).1)).trans hY.size)
  cap l hfl hld J hJ := (card_inside_blue W Y J).le.trans (hY.cap l hfl hld _ ((htest l J).mp hJ))

/-- .                                                                                     
                                                                                 -/
theorem good_blue (W : Space E) {B : LinearMap.BilinForm ℝ E} {d f R : ℕ} {Y : Finset (Space E)}
    (hY : Good (Carrier B) d f R Y) : Good (Carrier (B.restrict W)) d f R (blue W Y) :=
  good_blue_of_iff W (carrier_restrict_iff B W) hY

open Classical in
/-- .                                                                                    -/
theorem good_image_of_le (W : Space E) {B : LinearMap.BilinForm ℝ E} {d f R : ℕ}
    {Y : Finset (Space E)} (hY : Good (Carrier B) d f R Y) (hW : ∀ S ∈ Y, S ≤ W) :
    Good (Carrier (B.restrict W)) d f R (Y.image fun S ↦ S.submoduleOf W) := by
  simpa only [blue, inside_eq_self hW] using good_blue W hY

/-- .                                                                           -/
theorem good_blue_restrict {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (Q : QuadraticForm ℝ V) (W : Space V) {d f R : ℕ} {Y : Finset (Space V)}
    (hY : Good (RealCanon (QuadraticMap.associated Q)) d f R Y) :
    Good (RealCanon (QuadraticMap.associated (Q.restrict W))) d f R (blue W Y) :=
  good_blue W hY

section Flags
variable {A F : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup F] [Module ℝ F]

open Classical in
/-- .                                                                                        
                                                                                         -/
theorem image_flags (W : Space E) (X : Finset (Space A)) (Y : Finset (Space E))
    (name : Space A → Space F) (p : Space A → Space E → Prop) (q : Space F → Space W → Prop)
    (hc : ∀ U ∈ X, ∀ S ∈ inside Y W, p U S ↔ q (name U) (S.submoduleOf W)) :
    (flags p X (inside Y W)).image (fun z ↦ (name z.1,z.2.submoduleOf W)) =
      flags q (X.image name) (blue W Y) := by
  classical
  ext ⟨U,J⟩
  constructor
  · intro h
    obtain ⟨⟨T,S⟩,hTS,he⟩ := Finset.mem_image.mp h
    cases he
    obtain ⟨hT,hS,hp⟩ := mem_flags.mp hTS
    exact mem_flags.mpr ⟨Finset.mem_image_of_mem _ hT, Finset.mem_image_of_mem _ hS,
      (hc T hT S hS).mp hp⟩
  · intro h
    obtain ⟨hU,hJ,hq⟩ := mem_flags.mp h
    obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hU
    obtain ⟨S,hS,rfl⟩ := Finset.mem_image.mp hJ
    exact Finset.mem_image.mpr ⟨(T,S),mem_flags.mpr ⟨hT,hS,(hc T hT S hS).mpr hq⟩,rfl⟩

open Classical in
/-- .                                                                            -/
theorem card_flags (W : Space E) (X : Finset (Space A)) (Y : Finset (Space E))
    (name : Space A → Space F) (p : Space A → Space E → Prop) (q : Space F → Space W → Prop)
    (hinj : Set.InjOn name X)
    (hc : ∀ U ∈ X, ∀ S ∈ inside Y W, p U S ↔ q (name U) (S.submoduleOf W)) :
    (flags p X (inside Y W)).card = (flags q (X.image name) (blue W Y)).card := by
  classical
  rw [← image_flags W X Y name p q hc]
  symm
  apply Finset.card_image_of_injOn
  rintro ⟨U,S⟩ h ⟨T,J⟩ h' he
  obtain ⟨hU,hS,_⟩ := mem_flags.mp h
  obtain ⟨hT,hJ,_⟩ := mem_flags.mp h'
  apply Prod.ext (hinj hU hT (congrArg Prod.fst he))
  have hs : S.submoduleOf W = J.submoduleOf W := congrArg Prod.snd he
  simpa only [map_submoduleOf (mem_inside.mp hS).2, map_submoduleOf (mem_inside.mp hJ).2] using
    congrArg (Submodule.map W.subtype) hs

end Flags

/-- .                                                                       -/
theorem perp_iff_annihilates (B : LinearMap.BilinForm ℝ E) (W U S : Space E) (hle : S ≤ W) :
    Perp B U S ↔ Annihilates (U.map (W.dualRestrict.comp B)) (S.submoduleOf W) := by
  rw [perp_iff, annihilates_iff]
  constructor
  · intro h q hq v hv
    obtain ⟨u,hu,rfl⟩ := hq
    exact h u hu v.val hv
  · intro h u hu v hv
    exact h _ (Submodule.mem_map_of_mem hu) ⟨v,hle hv⟩ hv

open Classical in
/-- .                                                                               
                                                                                    
                                                                                  -/
theorem card_perp_flags (B : LinearMap.BilinForm ℝ E) (W : Space E) (X Y : Finset (Space E))
    (hinj : Set.InjOn (Submodule.map (W.dualRestrict.comp B)) X) :
    (flags (Perp B) X (inside Y W)).card =
      (flags Annihilates (X.image (Submodule.map (W.dualRestrict.comp B))) (blue W Y)).card :=
  card_flags W X Y _ _ _ hinj (fun U _ S hS ↦ perp_iff_annihilates B W U S (mem_inside.mp hS).2)

end Erdos1083.CarrierSubtype16
