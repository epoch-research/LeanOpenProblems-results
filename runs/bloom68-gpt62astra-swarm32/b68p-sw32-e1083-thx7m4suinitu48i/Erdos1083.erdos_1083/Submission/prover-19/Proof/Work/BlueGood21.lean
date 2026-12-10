import Submission.Proof.Work.CorePairing21
import Submission.Proof.Work.CanonicalRestrict
import Submission.Proof.Work.CanonicalBill
import Submission.Proof.Work.PolarCanonical5

/-! .                                                               

                                                                                   
                                                                                                    
                                                                                     
                                                                                
                                                                                    
                                           
-/

noncomputable section
namespace Erdos1083.BlueGood21

open Module Submodule CorePairing21
open QuadricCore (Carrier TotallyNull)

section Geometry
variable {k E : Type*} [Field k] [AddCommGroup E] [Module k E]
variable (B : LinearMap.BilinForm k E) (L : Submodule k E)

/-- .                                        -/
abbrev projectSpace (S : Submodule k E) : Submodule k (E1 B L) :=
  (S.submoduleOf (Y B L)).map (project B L)

/-- .                                                                              -/
abbrev liftSpace (J : Submodule k (E1 B L)) : Submodule k E :=
  (pullback B L J).map (Y B L).subtype

variable {B L}

theorem lift_projectSpace {S : Submodule k E} (hLS : L ≤ S) (hSY : S ≤ Y B L) :
    liftSpace B L (projectSpace B L S) = S := by
  rw [liftSpace, projectSpace, pullback_map_project B L (S := S.submoduleOf (Y B L)) (Submodule.comap_mono hLS)]
  exact ((Y B L).map_comap_subtype S).trans (inf_eq_right.mpr hSY)

@[simp] theorem project_liftSpace (J : Submodule k (E1 B L)) :
    projectSpace B L (liftSpace B L J) = J := by
  rw [projectSpace, liftSpace, Submodule.submoduleOf,
    Submodule.comap_map_eq_of_injective (Y B L).subtype_injective,
    pullback, Submodule.map_comap_eq_of_surjective (project_surjective B L)]

theorem le_liftSpace (hL : L ≤ Y B L) (J : Submodule k (E1 B L)) : L ≤ liftSpace B L J :=
  fun x hx ↦ ⟨⟨x, hL hx⟩, Lsub_le_pullback B L J (show (⟨x, hL hx⟩ : Y B L) ∈ Lsub B L from hx), rfl⟩

/-- .                                                         -/
theorem projectSpace_le_iff {S : Submodule k E} (hSY : S ≤ Y B L) (J : Submodule k (E1 B L)) :
    projectSpace B L S ≤ J ↔ S ≤ liftSpace B L J := by
  rw [projectSpace, Submodule.map_le_iff_le_comap]
  have h := Submodule.map_le_map_iff_of_injective (Y B L).subtype_injective
    (S.submoduleOf (Y B L)) (pullback B L J)
  rw [Submodule.submoduleOf, Submodule.map_comap_subtype, inf_eq_right.mpr hSY] at h
  exact h.symm

theorem projectSpace_injOn {F : Finset (Submodule k E)}
    (hcore : ∀ S ∈ F, L ≤ S) (horth : ∀ S ∈ F, S ≤ Y B L) :
    Set.InjOn (projectSpace B L) (F : Set _) := by
  intro S hS T hT he
  simpa only [lift_projectSpace (hcore _ hS) (horth _ hS),
    lift_projectSpace (hcore _ hT) (horth _ hT)] using congrArg (liftSpace B L) he

private theorem null_iff_perp {A : Type*} [AddCommGroup A] [Module k A]
    (C : LinearMap.BilinForm k A) (S : Submodule k A) :
    TotallyNull C S ↔ S ≤ C.orthogonal S :=
  ⟨fun h _ hy x hx ↦ h x hx _ hy, fun h x hx _ hy ↦ h hy x hx⟩

theorem le_orthogonal_core {S : Submodule k E} (hLS : L ≤ S) (hn : TotallyNull B S) :
    S ≤ Y B L := fun _ hy x hx ↦ hn x (hLS hx) _ hy

private theorem null_pullback_iff (hs : B.IsSymm) (hL : L ≤ Y B L) (J : Submodule k (E1 B L)) :
    TotallyNull (B.restrict (Y B L)) (pullback B L J) ↔ TotallyNull (form B L hs hL) J := by
  rw [null_iff_perp, null_iff_perp, pullback_le_orthogonal_iff hs hL]

theorem null_lift_iff (hs : B.IsSymm) (hL : L ≤ Y B L) (J : Submodule k (E1 B L)) :
    TotallyNull B (liftSpace B L J) ↔ TotallyNull (form B L hs hL) J := by
  rw [← null_pullback_iff hs hL J]
  constructor
  · intro h x hx y hy
    exact h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  · rintro h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact h x hx y hy

/-- .                                                                                
                                                                       -/
private theorem good_pullback_iff (hs : B.IsSymm) (hL : L ≤ Y B L) (J : Submodule k (E1 B L)) :
    Nonempty (QuadricCore.Good ((B.restrict (Y B L)).restrict (pullback B L J))) ↔
      Nonempty (QuadricCore.Good ((form B L hs hL).restrict J)) := by
  constructor
  · rintro ⟨G⟩
    exact ⟨G.transfer (projectOn B L J) (fun _ _ ↦ rfl)⟩
  · rintro ⟨G⟩
    choose s hr using projectOn_surjective B L J
    refine ⟨G.transfer s (fun x y ↦ ?_)⟩
    change (form B L hs hL).restrict J (projectOn B L J (s x)) (projectOn B L J (s y)) = _
    rw [hr, hr]

/-- .                                                                            
                                                                          -/
theorem mk_project_eq_iff (x y : Y B L) (hx : project B L x ≠ 0) (hy : project B L y ≠ 0) :
    Projectivization.mk k (project B L x) hx = Projectivization.mk k (project B L y) hy ↔
      ∃ a : kˣ, (x : E) - (a : k) • (y : E) ∈ L := by
  rw [Projectivization.mk_eq_mk_iff]
  apply exists_congr
  intro a
  change (a : k) • project B L y = project B L x ↔ _
  rw [← map_smul, eq_comm, project_eq_iff_sub_mem]
  rfl

variable [FiniteDimensional k E]

theorem finrank_liftSpace (hL : L ≤ Y B L) (J : Submodule k (E1 B L)) :
    finrank k (liftSpace B L J) = finrank k J + finrank k L := by
  rw [liftSpace, (Y B L).finrank_map_subtype_eq, finrank_pullback hL]

/-- .                                                                                    -/
theorem carrier_lift_iff (hs : B.IsSymm) (hL : L ≤ Y B L) (J : Submodule k (E1 B L)) (j : ℕ) :
    Carrier B (j + finrank k L) (liftSpace B L J) ↔ Carrier (form B L hs hL) j J := by
  rw [liftSpace, ← QuadricCore.carrier_restrict_iff]
  have hd := finrank_pullback hL J
  have h₁ : finrank k (pullback B L J) = j + finrank k L + 1 ↔ finrank k J = j + 1 := by omega
  have h₂ : finrank k (pullback B L J) = j + finrank k L + 2 ↔ finrank k J = j + 2 := by omega
  simp only [Carrier, null_pullback_iff hs hL, good_pullback_iff hs hL, h₁, h₂]

theorem project_null_line (hs : B.IsSymm) (hL : L ≤ Y B L) {S : Submodule k E}
    (hc : L ≤ S) (hn : TotallyNull B S) (hd : finrank k S = finrank k L + 1) :
    finrank k (projectSpace B L S) = 1 ∧ TotallyNull (form B L hs hL) (projectSpace B L S) := by
  obtain ⟨d, n⟩ := project_null_extension hs hL hc ((null_iff_perp ..).mp hn) hd
  exact ⟨d, (null_iff_perp ..).mpr n⟩

/-- .                                                                           
                                                                                -/
def nullPointEquiv (hs : B.IsSymm) (hL : L ≤ Y B L) :
    {S : Submodule k E // L ≤ S ∧ TotallyNull B S ∧ finrank k S = finrank k L + 1} ≃
    {p : Projectivization k (E1 B L) // TotallyNull (form B L hs hL) p.submodule} where
  toFun S :=
    let h := project_null_line hs hL S.2.1 S.2.2.1 S.2.2.2
    ⟨Projectivization.mk'' _ h.1, by simpa only [Projectivization.submodule_mk''] using h.2⟩
  invFun p := ⟨liftSpace B L p.1.submodule, le_liftSpace hL _, (null_lift_iff hs hL _).mpr p.2,
    by rw [finrank_liftSpace hL, p.val.finrank_submodule, Nat.add_comm]⟩
  left_inv S := by
    apply Subtype.ext
    simp only [Projectivization.submodule_mk'']
    exact lift_projectSpace S.2.1 (le_orthogonal_core S.2.1 S.2.2.1)
  right_inv p := by
    apply Subtype.ext
    apply Projectivization.submodule_injective
    simp only [Projectivization.submodule_mk'', project_liftSpace]

@[simp] theorem nullPointEquiv_submodule (hs : B.IsSymm) (hL : L ≤ Y B L) (S) :
    ((nullPointEquiv hs hL S).val).submodule = projectSpace B L S.val :=
  Projectivization.submodule_mk'' ..

end Geometry

section FiniteInput
open PolarClaims5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable (B : LinearMap.BilinForm ℝ E) (L : Space E)

open Classical in
/-- .                                                                             -/
def blueImage (F : Finset (Space E)) : Finset (Space (E1 B L)) := F.image (projectSpace B L)

variable {B L} {F : Finset (Space E)}

theorem card_blueImage (hc : ∀ S ∈ F, L ≤ S) (ho : ∀ S ∈ F, S ≤ Y B L) :
    (blueImage B L F).card = F.card :=
  Finset.card_image_of_injOn (projectSpace_injOn hc ho)

/-- .                                                                     -/
def blueImageEquiv (hc : ∀ S ∈ F, L ≤ S) (ho : ∀ S ∈ F, S ≤ Y B L) : F ≃ blueImage B L F :=
  Equiv.ofBijective (fun S ↦ ⟨projectSpace B L S.val, Finset.mem_image_of_mem _ S.property⟩) <| by
    constructor
    · intro S T he
      exact Subtype.ext (projectSpace_injOn hc ho S.property T.property (congrArg Subtype.val he))
    · rintro ⟨T, hT⟩
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hT
      exact ⟨⟨S, hS⟩, rfl⟩

@[simp] theorem blueImageEquiv_apply (hc : ∀ S ∈ F, L ≤ S) (ho : ∀ S ∈ F, S ≤ Y B L) (S : F) :
    (blueImageEquiv hc ho S).val = projectSpace B L S.val := rfl

open Classical in
/-- .                                                                                 -/
theorem inside_blueImage (ho : ∀ S ∈ F, S ≤ Y B L) (J : Space (E1 B L)) :
    inside (blueImage B L F) J = (inside F (liftSpace B L J)).image (projectSpace B L) := by
  ext T
  constructor
  · intro hT
    obtain ⟨hT, hle⟩ := mem_inside.mp hT
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hT
    exact Finset.mem_image.mpr ⟨S, mem_inside.mpr ⟨hS, (projectSpace_le_iff (ho S hS) J).mp hle⟩, rfl⟩
  · intro hT
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hT
    obtain ⟨hS, hle⟩ := mem_inside.mp hS
    exact mem_inside.mpr ⟨Finset.mem_image_of_mem _ hS, (projectSpace_le_iff (ho S hS) J).mpr hle⟩

theorem card_inside_blueImage (hc : ∀ S ∈ F, L ≤ S) (ho : ∀ S ∈ F, S ≤ Y B L) (J : Space (E1 B L)) :
    (inside (blueImage B L F) J).card = (inside F (liftSpace B L J)).card := by
  rw [inside_blueImage ho]
  exact Finset.card_image_of_injOn ((projectSpace_injOn hc ho).mono fun _ h ↦ (mem_inside.mp h).1)

variable [FiniteDimensional ℝ E] {Q f R : ℕ}

/-- .                                                                           
                                                                                -/
theorem blue_good_carrier (hs : B.IsSymm) (hL : L ≤ Y B L) (hd : finrank ℝ L = f)
    (hF : Good (Carrier B) Q f R F) (hc : ∀ S ∈ F, L ≤ S) (hn : ∀ S ∈ F, TotallyNull B S) :
    Good (Carrier (form B L hs hL)) (Q - f) 0 R (blueImage B L F) := by
  have ho S (hS : S ∈ F) := le_orthogonal_core (hc S hS) (hn S hS)
  constructor
  · intro T hT
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hT
    have hcar : Carrier B f S := hF.mem_carrier S hS
    have hdS : finrank ℝ S = finrank ℝ L + 1 := by
      rw [hd]
      rcases hcar with h | ⟨⟨G⟩, _⟩
      · exact h.2
      · exact (G.not_totallyNull_restrict (hn S hS)).elim
    obtain ⟨d, n⟩ := project_null_line hs hL (hc S hS) (hn S hS) hdS
    exact Or.inl ⟨n, d⟩
  · simpa only [card_blueImage hc ho, Nat.sub_zero] using hF.size
  · intro j _ hj J hJ
    have hlift := (carrier_lift_iff hs hL J j).mpr hJ
    rw [hd] at hlift
    rw [card_inside_blueImage hc ho]
    simpa only [Nat.add_sub_cancel, Nat.sub_zero] using
      hF.cap (j + f) (by omega) (by omega) (liftSpace B L J) hlift

open Classical in
/-- .                                                      -/
theorem blue_quotient (hs : B.IsSymm) (hL : L ≤ Y B L) (hd : finrank ℝ L = f)
    (hF : Good (Carrier B) Q f R F) (hc : ∀ S ∈ F, L ≤ S) (hn : ∀ S ∈ F, TotallyNull B S) :
    let p := fun S : Space E ↦ (S.submoduleOf (Y B L)).map (project B L)
    Set.InjOn p (F : Set _) ∧ Good (Carrier (form B L hs hL)) (Q - f) 0 R (F.image p) :=
  ⟨projectSpace_injOn hc (fun S hS ↦ le_orthogonal_core (hc S hS) (hn S hS)),
    blue_good_carrier hs hL hd hF hc hn⟩

/-- .                                                                             
                                                  -/
theorem blue_low_rank_inside (hs : B.IsSymm) (hL : L ≤ Y B L) (hd : finrank ℝ L = f)
    (hF : Good (Carrier B) Q f R F) (hc : ∀ S ∈ F, L ≤ S) (hn : ∀ S ∈ F, TotallyNull B S)
    (hR : 1 ≤ R) (hf : f < Q) (J : Space (E1 B L)) (hJ : finrank ℝ J ≤ Q - f) :
    (inside F (liftSpace B L J)).card ≤ 2 * R ^ (Q - f - 1) := by
  rw [← card_inside_blueImage hc (fun S hS ↦ le_orthogonal_core (hc S hS) (hn S hS))]
  have hZ := blue_good_carrier hs hL hd hF hc hn
  simpa only [Nat.sub_zero] using CanonicalBill.canonical_inside (J := J) (t := Q - f - 1)
    (form_isSymm hs hL) hR hZ (by omega) (Or.inl (by omega))

/-- .                                                            -/
theorem blue_card_of_lt_ell {P : ℕ} (hs : B.IsSymm) (hL : L ≤ Y B L) (hd : finrank ℝ L = f)
    (hF : Good (Carrier B) Q f R F) (hc : ∀ S ∈ F, L ≤ S) (hn : ∀ S ∈ F, TotallyNull B S)
    (hR : 1 ≤ R) (hf : f < Q) (dim : finrank ℝ E = P + Q + 1) (he : P < ell B L) :
    F.card ≤ 2 * R ^ (Q - f - 1) := by
  classical
  have hdim : finrank ℝ (⊤ : Space (E1 B L)) ≤ Q - f := by
    rw [finrank_top, finrank_E1 hL, hd, dim]
    omega
  have h := blue_low_rank_inside hs hL hd hF hc hn hR hf ⊤ hdim
  have hall : inside F (liftSpace B L ⊤) = F := Finset.filter_eq_self.mpr fun S hS ↦
    (projectSpace_le_iff (le_orthogonal_core (hc S hS) (hn S hS)) ⊤).mp le_top
  rwa [hall] at h

end FiniteInput

section RealCanon
open PolarClaims5 QuadraticMap
variable {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
variable {B : LinearMap.BilinForm ℝ E} {L : Space E} {F : Finset (Space E)} {Q f R : ℕ}

/-- .                                                                      -/
theorem blue_good (hs : B.IsSymm) (hL : L ≤ Y B L) (hd : finrank ℝ L = f)
    (hF : Good (RealCanon B) Q f R F) (hc : ∀ S ∈ F, L ≤ S) (hn : ∀ S ∈ F, TotallyNull B S) :
    Good (RealCanon (form B L hs hL)) (Q - f) 0 R (blueImage B L F) :=
  blue_good_carrier hs hL hd hF hc hn

/-- .                                                                                   -/
theorem blue_good_associated (hs : B.IsSymm) (hL : L ≤ Y B L) (hd : finrank ℝ L = f)
    (hF : Good (RealCanon B) Q f R F) (hc : ∀ S ∈ F, L ≤ S) (hn : ∀ S ∈ F, TotallyNull B S) :
    Good (RealCanon (associated (form B L hs hL).toQuadraticMap)) (Q - f) 0 R (blueImage B L F) := by
  rw [associated_left_inverse _ (form_isSymm hs hL).eq]
  exact blue_good hs hL hd hF hc hn

end RealCanon
end Erdos1083.BlueGood21
