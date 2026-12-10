import Submission.Proof.Work.SplitRoot32
import Submission.Proof.Work.LowSupport16

/-! .                                                                  

                                                                                
                                                                                    
                                                                            
-/

noncomputable section
namespace Erdos1083.NativeLow16
open Module (finrank)
open PolarClaims5 PolarForest32 PolarJoint19 SplitRoot32 SplitEndpoint32 QuadraticMap
open scoped Classical

/-- .                                                                               
                                                                -/
theorem open_projection {ι : Type*} [Fintype ι] {s : Set (ι → ℝ)} {j : ℕ}
    (hj : 0 < j) (hdim : j ≤ RealRank.dim s) : ∃ p : Fin j ↪ ι,
    (interior ((LinearMap.funLeft ℝ ℝ p) '' s)).Nonempty := by
  classical
  obtain ⟨J, hJ, hcard⟩ := (Finset.le_sup_iff (f := Finset.card) hj).mp hdim
  obtain ⟨r⟩ : Nonempty (Fin j ↪ J) := Function.Embedding.nonempty_of_card_le (by simpa using hcard)
  let L := LinearMap.funLeft ℝ ℝ r
  have ho : IsOpenMap L := L.toContinuousLinearMap.isOpenMap r.injective.surjective_comp_right
  let S := RealRank.project ((↑) : J → ι) s
  have hS : (interior S).Nonempty := RealRank.mem_active.mp hJ
  refine ⟨r.trans (Function.Embedding.subtype (· ∈ J)), ?_⟩
  have H := (hS.image L).mono (ho.image_interior_subset S)
  change (interior ((fun x : ι → ℝ => L (x ∘ ((↑) : J → ι))) '' s)).Nonempty
  simpa only [S, RealRank.project, Set.image_image] using H

variable {d e L : ℕ} {i : SplitInput RealCanon d e 0 L} {X Y : Finset (Space i.A.V)}

/-- .                                                                    -/
abbrev core (T : Charts i X Y 0 0) (s : Set (Pt (width d 0))) : Space i.A.V :=
  LinearMap.BilinForm.orthogonal (associated i.A.Q) (Submodule.span ℝ ((chart T.blue i.hdim).F '' s))

/-- .                                                                        
                                                  -/
theorem red_type (T : Charts i X Y 0 0) {U : Space i.A.V} (hu : U ∈ X) :
    Perp (associated i.A.Q) U U ∧ finrank ℝ U = e+1 := by
  have hr : finrank ℝ U = e+1 := T.red_rank U hu
  rcases i.hX.mem_carrier U (T.red_original hu) with hn | hq
  · exact ⟨(perp_iff ..).mpr hn.1, hr⟩
  · have := hq.2; omega

/-- .                                                                         
                                                       -/
theorem blue_line (T : Charts i X Y 0 0) {U : Space i.A.V} (hu : U ∈ Y) :
    ℝ ∙ ((chart T.blue i.hdim).F (T.by' U)) = U := by
  let y : Y := ⟨U,hu⟩
  have hk : T.blue.g.ker = ⊤ := LinearMap.ker_eq_top.mpr <|
    LinearMap.ext (fun _ ↦ funext fun b ↦ Fin.elim0 b)
  change ℝ ∙ ((chart T.blue i.hdim).F (point T.blue i.hdim y.val)) = y.val
  rw [point_val, F_coord, T.blue.span_x, hk, inf_top_eq]

/-- .                                                                      
                                                       -/
theorem blue_sites (T : Charts i X Y 0 0) {s : Set (Pt (width d 0))} (hs : s ⊆ T.blueRoot) :
    ∀ x ∈ s, T.blue.ell ((chart T.blue i.hdim).F x) = 1 ∧ i.A.Q ((chart T.blue i.hdim).F x) = 0 := by
  intro x hx
  refine ⟨(chart T.blue i.hdim).ell_F x, ?_⟩
  simpa only [AmbientForm, associated_eq_self_apply] using (mem_root T.blue i.hdim x).mp (hs hx) rfl

/-- .                                                                      
                                                                             
                                                             -/
theorem selected {ε : ℝ} (he : 0 < e) (ht : e+1 < d) (hL : 2 ≤ L) (hε : 0 < ε)
    (calls : SplitGate d e 0) : ∃ C : ℝ, 0 < C ∧
    ∀ (i : SplitInput RealCanon d e 0 L) {X Y : Finset (Space i.A.V)} (T : Charts i X Y 0 0)
      (s : Set (Pt (width d 0))), s ⊆ T.blueRoot → (d-e)+d-1 ≤ RealRank.dim s →
    ∀ E ⊆ (splitFamily RealCanon d e 0 L).flags i, E ⊆ X ×ˢ Y → (∀ z ∈ E, T.by' z.2 ∈ s) →
      let K := core T s
      let low := E.filter (fun z ↦ finrank ℝ (z.1.map K.mkQ) ≤ 1)
      finrank ℝ K ≤ e+1 ∧ (low.card : ℝ) ≤ C * price (d-e) d i.R ε ∧
        ∀ z ∈ E \ low, 2 ≤ finrank ℝ (z.1.map K.mkQ) := by
  classical
  obtain ⟨C,hC,pay⟩ := LowSupport16.selected he ht hL hε calls
  refine ⟨C,hC,?_⟩
  intro i X Y T s hs hdim E hE ends marks
  let c := chart T.blue i.hdim
  obtain ⟨p, hp⟩ := open_projection (j := 2*d-e-1) (by omega) (s := s) (by omega)
  let π := LinearMap.funLeft ℝ ℝ p
  have grade (x) (hx : x ∈ s) := (blue_sites T hs x hx).1
  have null (x) (hx : x ∈ s) := (blue_sites T hs x hx).2
  have hK := NormalizedSpan16.polar_span_affine ht i.A.Q i.hdim i.hpos i.hneg s c.x0 c.A c.A_injective
    T.blue.ell grade null π hp
  refine ⟨hK, ?_, ?_⟩
  · apply pay i _ s c.x0 c.A c.A_injective T.blue.ell grade null π hp _ ((Finset.filter_subset ..).trans hE)
    intro z hz
    obtain ⟨hzE,hlow⟩ := Finset.mem_filter.mp hz
    obtain ⟨hr,hb⟩ := Finset.mem_product.mp (ends hzE)
    exact ⟨(red_type T hr).1,(red_type T hr).2,hlow,T.by' z.2,marks z hzE,(blue_line T hb).ge⟩
  · intro z hz
    obtain ⟨hzE, hn⟩ := Finset.mem_sdiff.mp hz
    exact Nat.le_of_not_gt (fun h ↦ hn (Finset.mem_filter.mpr ⟨hzE,by omega⟩))

end Erdos1083.NativeLow16
