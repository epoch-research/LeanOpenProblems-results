import Submission.Proof.Work.SplitRoot32
import Submission.Proof.Work.SplitHom2
import Submission.Proof.BlockJet17

/-! .                                                     

                                                                                   
                                                                                
                                                                                  
-/
noncomputable section
namespace Erdos1083.PrimaryNullChart17
open Module MvPolynomial PolarClaims5 PolarForest32 SplitRoot32 SplitEndpoint32
open ConeDep17 ConedPatch17
open scoped Classical

section Finite
variable {α β : Type*}

def rows (E : Finset (α × β)) : Finset α := E.image Prod.fst
def cols (E : Finset (α × β)) : Finset β := E.image Prod.snd
def flip (E : Finset (α × β)) : Finset (β × α) := E.image Prod.swap

theorem ends_rosters (E : Finset (α × β)) : E ⊆ rows E ×ˢ cols E :=
  fun _ hz ↦ Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hz, Finset.mem_image_of_mem _ hz⟩

theorem rosters_sub {E : Finset (α × β)} {X : Finset α} {Y : Finset β} (hh : E ⊆ X ×ˢ Y) :
    rows E ⊆ X ∧ cols E ⊆ Y :=
  ⟨Finset.image_subset_iff.mpr (fun _ hz ↦ (Finset.mem_product.mp (hh hz)).1),
   Finset.image_subset_iff.mpr (fun _ hz ↦ (Finset.mem_product.mp (hh hz)).2)⟩

@[simp] theorem rows_flip (E : Finset (α × β)) : rows (flip E) = cols E := by
  simp only [rows, cols, flip, Finset.image_image]; rfl
@[simp] theorem cols_flip (E : Finset (α × β)) : cols (flip E) = rows E := by
  simp only [rows, cols, flip, Finset.image_image]; rfl
@[simp] theorem flip_card (E : Finset (α × β)) : (flip E).card = E.card :=
  Finset.card_image_of_injective _ Prod.swap_injective
@[simp] theorem mem_flip {E : Finset (α × β)} {u : α} {v : β} : (v,u) ∈ flip E ↔ (u,v) ∈ E := by
  constructor
  · rintro hz
    obtain ⟨⟨a,b⟩, hab, he⟩ := Finset.mem_image.mp hz
    cases he; exact hab
  · exact fun hz ↦ Finset.mem_image_of_mem Prod.swap hz

theorem ends_flip {E : Finset (α × β)} {X : Finset α} {Y : Finset β} (h : E ⊆ X ×ˢ Y) :
    flip E ⊆ Y ×ˢ X := by
  rintro ⟨v,u⟩ hz
  obtain ⟨hu,hv⟩ := Finset.mem_product.mp (h (mem_flip.mp hz))
  exact Finset.mem_product.mpr ⟨hv,hu⟩
end Finite

variable {d e f L : ℕ} {i : SplitInput RealCanon d e f L} {X Y : Finset (Space i.A.V)}
variable (T : Charts i X Y 0 0)

abbrev hdim (d e f : ℕ) := (d-e)+(d-f)

/-- .                                                                       
                                                                         -/
abbrev transposeInput (i : SplitInput RealCanon d e f L) : SplitInput RealCanon d f e L :=
  ⟨i.A,i.hdim,i.hpos,i.hneg,i.R,i.R_one,i.Y,i.X,i.hY,i.hX⟩

/-- .                                                                               -/
abbrev transposeChart : Charts (transposeInput i) Y X 0 0 :=
  ⟨T.blue,T.red,T.blue_original,T.red_original,T.blue_rank,T.red_rank⟩

theorem mask_flip {E : Finset (Space i.A.V × Space i.A.V)}
    (hE : E ⊆ (splitFamily RealCanon d e f L).flags i) :
    flip E ⊆ (splitFamily RealCanon d f e L).flags (transposeInput i) := by
  rintro ⟨v,u⟩ hz
  obtain ⟨hu,hv,hp,hn⟩ := mem_flags.mp (hE (mem_flip.mp hz))
  apply mem_flags.mpr
  refine ⟨hv,hu,?_,?_⟩
  · rw [perp_iff] at hp ⊢
    exact fun a ha b hb ↦ (QuadraticMap.associated_isSymm ℝ i.A.Q a b).trans (hp b hb a ha)
  · rintro ⟨M,hM,hvM,huM,hrv,hru⟩
    exact hn ⟨M,hM,huM,hvM,hru,hrv⟩

private theorem ambient_symm (A : Ambient) : LinearMap.BilinForm.IsSymm (AmbientForm A) :=
  ⟨QuadraticMap.associated_isSymm ℝ A.Q⟩

private theorem ambient_nondeg (i : SplitInput RealCanon d e f L) : (AmbientForm i.A).Nondegenerate := by
  rw [QuadraticMap.nondegenerate_associated_iff, QuadraticMap.nondegenerate_iff_radical_eq_bot,
    ← Submodule.finrank_eq_zero]
  have h := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := i.A.Q)
  rw [i.hpos,i.hneg,i.hdim] at h
  omega

include T in
/-- .                                                                         
                                           -/
theorem target_null {U : Space i.A.V} (hU : U ∈ Y) : Perp (AmbientForm i.A) U U := by
  have hu := T.blue_rank U hU
  have hc : QuadricCore.Carrier (AmbientForm i.A) f U := i.hY.mem_carrier _ (T.blue_original hU)
  rcases hc with ⟨hn,_⟩ | ⟨_,hd⟩
  · exact (perp_iff ..).mpr hn
  · omega

abbrev Aff (d e : ℕ) := Fin (width d e) → ℝ
abbrev Hom (d e : ℕ) := Option (Fin (width d e)) → ℝ
abbrev chartMap := (chart T.red i.hdim).homLift
abbrev form : LinearMap.BilinForm ℝ (Hom d e) := SplitHom2.sectionForm T.red (chart T.red i.hdim)
abbrev plane (U : Space i.A.V) := SplitHom2.cut T.red (chart T.red i.hdim) U
abbrev mark (U : Space i.A.V) := gradeOne (T.rx U)

private theorem chart_grade (z : Aff d e) : chartMap T (gradeOne z) = (chart T.red i.hdim).F z :=
  (chart T.red i.hdim).homLift_gradeOne z

/-- .                                                                              -/
theorem nullTrace_eq {s : Set (Aff d e)} (hs : s ⊆ T.redRoot) (U : Space i.A.V) :
    nullTrace s (plane T U) (form T) = s ∩ {z | eval z (T.redEq U) = 0} := by
  ext z
  change ((z ∈ s ∧ chartMap T (gradeOne z) ∈ LinearMap.BilinForm.orthogonal (AmbientForm i.A) U) ∧
      AmbientForm i.A (chartMap T (gradeOne z)) (chartMap T (gradeOne z)) = 0) ↔
    z ∈ s ∧ eval z (T.redEq U) = 0
  rw [chart_grade, SplitEndpoint32.eval_hit]
  exact ⟨fun hz ↦ hz.1, fun hz ↦ ⟨hz,(mem_root T.red i.hdim z).mp (hs hz.1) rfl⟩⟩

theorem mark_mem {U : Space i.A.V} (hU : U ∈ X) : chartMap T (mark T U) ∈ U := by
  let u : X := ⟨U,hU⟩
  change chartMap T (gradeOne (point T.red i.hdim u.val)) ∈ u.val
  rw [chart_grade,point_val,F_coord]
  exact (T.red.x_mem u).1

theorem patch_null {s : Set (Aff d e)} (hs : s ⊆ T.redRoot) {z : Aff d e} (hz : z ∈ s) :
    form T (gradeOne z) (gradeOne z) = 0 := by
  change AmbientForm i.A (chartMap T (gradeOne z)) (chartMap T (gradeOne z)) = 0
  rw [chart_grade]; exact (mem_root T.red i.hdim z).mp (hs hz) rfl

variable (E : Finset (Space i.A.V × Space i.A.V)) (s : Set (Aff d e))

/-- .                                                                               
                                                                                  
                                                   -/
structure Native : Prop where
  symm : LinearMap.BilinForm.IsSymm (AmbientForm i.A)
  nondeg : (AmbientForm i.A).Nondegenerate
  inj : Function.Injective (chartMap T)
  hm : d+1 ≤ (hdim d e f+1)-2+e
  hmp : 2 < hdim d e f+1
  hH : finrank ℝ (Hom d e) = (hdim d e f+1)+1+f
  codim : finrank ℝ (Hom d e) + e = finrank ℝ i.A.V
  ends : E ⊆ rows E ×ˢ cols E
  red : rows E ⊆ i.X
  blue : cols E ⊆ i.Y
  hu : ∀ U ∈ cols E, finrank ℝ U = f+1
  blueNull : ∀ U ∈ cols E, Perp (AmbientForm i.A) U U
  reg : ∀ U ∈ cols E, ∀ V ∈ cols E, let W := LinearMap.BilinForm.orthogonal (AmbientForm i.A) (U ⊔ V);
    finrank ℝ ((chartMap T).range ⊓ W : Space i.A.V) = finrank ℝ W - e ∧
    PolarSection.formRank (AmbientForm i.A) ((chartMap T).range ⊓ W) =
      min (PolarSection.formRank (AmbientForm i.A) W) (finrank ℝ ((chartMap T).range ⊓ W : Space i.A.V))
  dimCut : ∀ U ∈ cols E, finrank ℝ (plane T U) = hdim d e f+1
  rankCut : ∀ U ∈ cols E, 3 ≤ finrank ℝ ((form T).restrict (plane T U)).range
  trace_eq : ∀ U, nullTrace s (plane T U) (form T) = s ∩ {z | eval z (T.redEq U) = 0}
  high : ∀ U ∈ cols E, Strat.Block.ProjGE (nullTrace s (plane T U) (form T)) ((hdim d e f+1)-2)
  trueFlag : ∀ z ∈ E, z.2 ≤ LinearMap.BilinForm.orthogonal (AmbientForm i.A) z.1
  point : ∀ u : rows E, T.rx u.val ∈ s
  hx : ∀ u : rows E, chartMap T (mark T u.val) ∈ u.val
  hq : ∀ u : rows E, form T (mark T u.val) (mark T u.val) = 0

/-- .                                                                    
                                                                -/
theorem native (he : 2 ≤ d-e) (hf : 2 ≤ d-f)
    (mask : E ⊆ (splitFamily RealCanon d e f L).flags i) (ends : E ⊆ X ×ˢ Y)
    (root : s ⊆ T.redRoot) (point : ∀ u ∈ rows E, T.rx u ∈ s)
    (hi : ∀ U ∈ cols E, Strat.Block.ProjGE (s ∩ {z | eval z (T.redEq U) = 0}) (hdim d e f-1)) :
    Native T E s := by
  have hxy := rosters_sub ends
  have hp : finrank ℝ (Hom d e) = (2*d+1-e)+1 := by simp [Hom, width]
  have rank (U : Space i.A.V) (hU : U ∈ cols E) : finrank ℝ (plane T U) = hdim d e f+1 ∧
      3 ≤ finrank ℝ ((form T).restrict (plane T U)).range := by
    have hj := hxy.2 hU
    obtain ⟨hr,hq⟩ := SplitHom2.null_null_ranks T.red (chart T.red i.hdim) (ambient_symm _) (ambient_nondeg i) i.hdim
      ⟨U,hj⟩ (T.blue_rank U hj) (target_null T hj) (by omega) (by omega)
    change finrank ℝ (plane T U) = hdim d e f+1 at hr
    change finrank ℝ ((form T).restrict (plane T U)).range = min (finrank ℝ (plane T U)) (2*(d-f)) at hq
    refine ⟨hr, ?_⟩
    rw [hq, hr]
    exact le_min (by dsimp [hdim]; omega) (by omega)
  exact {
    symm := ambient_symm _, nondeg := ambient_nondeg _, inj := (chart T.red i.hdim).homLift_injective,
    hm := by dsimp [hdim]; omega, hmp := by dsimp [hdim]; omega,
    hH := by dsimp [hdim]; omega, codim := SplitHom2.codim T.red (chart T.red i.hdim), ends := ends_rosters E,
    red := hxy.1.trans T.red_original, blue := hxy.2.trans T.blue_original,
    hu := fun U hU ↦ T.blue_rank U (hxy.2 hU),
    blueNull := fun _ hU ↦ target_null T (hxy.2 hU),
    reg := fun U hU V hV ↦ SplitHom2.regularPair T.red (chart T.red i.hdim) U (hxy.2 hU) V (hxy.2 hV),
    dimCut := fun U hU ↦ (rank U hU).1,
    rankCut := fun U hU ↦ (rank U hU).2,
    trace_eq := nullTrace_eq T root,
    high := fun U hU ↦ by rw [nullTrace_eq T root, show (hdim d e f+1)-2 = hdim d e f-1 by omega]; exact hi U hU,
    trueFlag := fun _ hz ↦ (mem_flags.mp (mask hz)).2.2.1,
    point := fun u ↦ point u.val u.property,
    hx := fun u ↦ mark_mem T (hxy.1 u.property), hq := fun u ↦ patch_null T root (point u.val u.property) }

variable (D : ℕ)

/-- .                                                                                 
                                                                                 -/
structure Inputs extends Native T E s where
  patch : ConedPatch17.Data s (hdim d e f) (blockJetDegree (width d e) (hdim d e f) D)
    (blockProjDegree (width d e) (hdim d e f) D)
  test : ∀ U ∈ cols E, finrank ℝ (plane T U) = hdim d e f+1 ∧
    3 ≤ finrank ℝ ((form T).restrict (plane T U)).range ∧
    (∃ v ∈ plane T U, 0 < form T v v) ∧ ∃ v ∈ plane T U, form T v v < 0
  full : ∀ U ∈ cols E, ∀ v ∈ plane T U, form T v v = 0 → ∀ q ∈ patch.eqs, eval v q = 0
  ht : ∀ u : rows E, finrank ℝ (FlatDivisor.tangent patch.eqs (mark T u.val)) ≤ hdim d e f+1

/-- .                                                                           
                                                                          -/
theorem regular {K : Type*} [CommRing K] (b : Strat.Block (Fin (width d e)) K) (ν : K →+* ℝ)
    (hb : b.guardedComplexity ≤ D) (hs : s ⊆ (b.mapCoeff ν).regLocus) (hh : width d e-b.k ≤ hdim d e f)
    (he : 2 ≤ d-e) (hf : 2 ≤ d-f) (mask : E ⊆ (splitFamily RealCanon d e f L).flags i) (ends : E ⊆ X ×ˢ Y)
    (root : s ⊆ T.redRoot) (point : ∀ u ∈ rows E, T.rx u ∈ s)
    (hi : ∀ U ∈ cols E, Strat.Block.ProjGE (s ∩ {z | eval z (T.redEq U)=0}) (hdim d e f-1)) :
    Nonempty (Inputs T E s D) := by
  let N := native T E s he hf mask ends root point hi
  obtain ⟨H⟩ := of_regular b ν hb hs hh
  have full (U) (hU : U ∈ cols E) := H.full_quad (form T)
    ⟨fun x y ↦ N.symm.eq ((chartMap T) x) ((chartMap T) y)⟩ (plane T U) (N.dimCut U hU) (N.rankCut U hU) (N.high U hU)
  exact ⟨{ toNative := N, patch := H,
           test := fun U hU ↦ ⟨N.dimCut U hU,N.rankCut U hU,(full U hU).1⟩,
           full := fun U hU ↦ (full U hU).2, ht := fun u ↦ H.tangent_rank (T.rx u.val) (N.point u) }⟩

/-- .                                                                             
                                                                                 
                                                                                         -/
theorem regular_blue (s' : Set (Aff d f)) {K : Type*} [CommRing K]
    (b : Strat.Block (Fin (width d f)) K) (ν : K →+* ℝ)
    (hb : b.guardedComplexity ≤ D) (hs : s' ⊆ (b.mapCoeff ν).regLocus) (hh : width d f-b.k ≤ hdim d e f)
    (he : 2 ≤ d-e) (hf : 2 ≤ d-f) (mask : E ⊆ (splitFamily RealCanon d e f L).flags i) (ends : E ⊆ X ×ˢ Y)
    (root : s' ⊆ T.blueRoot) (point : ∀ v ∈ cols E, T.by' v ∈ s')
    (hi : ∀ U ∈ rows E, Strat.Block.ProjGE (s' ∩ {z | eval z (T.blueEq U)=0}) (hdim d e f-1)) :
    Nonempty (Inputs (transposeChart T) (flip E) s' D) := by
  have hh' : hdim d f e = hdim d e f := Nat.add_comm ..
  apply regular (transposeChart T) (flip E) s' D b ν hb hs (hh.trans_eq hh'.symm) hf he (mask_flip mask) (ends_flip ends) root
  · simpa only [rows_flip] using point
  · rw [hh']; simpa only [cols_flip] using hi

end Erdos1083.PrimaryNullChart17
