import Submission.QuaternionFrames

/-! # Joining the two quaternion motion parities and changing physical coordinates

`ClosureCount.HasClosure` allows taking unions of finite motion batches. Its value depends only
on the match relation on the product of the specified finite label and motion clouds. This lets
the inverse-parity Study wall be used twice, once after a fixed physical coordinate reflection.
-/
noncomputable section
open scoped Quaternion
attribute [local instance low] Classical.propDecidable
namespace Erdos1083.ClosureCount
variable {Z G : Type*}

theorem deg_congr_on {E F : Z → G → Prop} {U : Finset Z} {g : G}
    (h : ∀ z ∈ U, E z g ↔ F z g) : deg E U g = deg F U g := by
  apply congrArg Finset.card
  ext z
  simp only [Finset.mem_filter]
  exact and_congr_right (h z)

/-- Transport closure counting along a relation identification on a finite rectangle. -/
theorem HasClosure.congr_on {E F : Z → G → Prop} {U : Finset Z} {M : Finset G} {k T : ℕ}
    (h : HasClosure E U M k T) (hm : ∀ z ∈ U, ∀ g ∈ M, E z g ↔ F z g) :
    HasClosure F U M k T := by
  intro Y hY S hS
  obtain ⟨C,hC,hk,hz⟩ := h Y hY S hS
  refine ⟨C,hC,hk,fun z hzy hzc => ?_⟩
  apply (le_of_eq (deg_congr_on (E := _) (F := fun g w => T < deg E S g ∧ E w g) ?_)).trans
        (hz z hzy hzc)
  intro g hg
  have heq := deg_congr_on (U := S) (g := g) (fun i hi => hm i (hY (hS hi)) g hg)
  rw [← heq,(hm z (hY hzy) g hg).symm]

/-- A union of motion families at common degree creates only additive losses in both parameters. -/
theorem HasClosure.union {E : Z → G → Prop} {U : Finset Z} {M N : Finset G} {k l T : ℕ}
    (h : HasClosure E U M k T) (h' : HasClosure E U N l T) :
    HasClosure E U (M ∪ N) (k+l) (2*T) := by
  intro Y hY S hS
  obtain ⟨A,hAY,hA,hz⟩ := h Y hY S hS
  obtain ⟨B,hBY,hB,hz'⟩ := h' Y hY S hS
  refine ⟨A∪B,Finset.union_subset hAY hBY,?_,?_⟩
  · exact (Finset.card_union_le ..).trans ((Nat.add_le_add hA hB).trans_eq (add_mul _ _ _).symm)
  · intro z hzY hn
    let fan (v : ℕ) (X : Finset G) := X.filter (fun g => v < deg E S g ∧ E z g)
    have hcM : (fan T M).card ≤ T := by
      apply le_trans (le_of_eq ?_) (hz z hzY (fun ha => hn (Finset.mem_union_left _ ha)))
      apply congrArg Finset.card; ext g; simp only [fan,Finset.mem_filter]
    have hcN : (fan T N).card ≤ T := by
      apply le_trans (le_of_eq ?_) (hz' z hzY (fun hb => hn (Finset.mem_union_right _ hb)))
      apply congrArg Finset.card; ext g; simp only [fan,Finset.mem_filter]
    have heq : deg (fun (g:G) (w:Z) => 2*T < deg E S g ∧ E w g) (M∪N) z = (fan (2*T) (M∪N)).card := by
      apply congrArg Finset.card; ext g; simp only [fan,Finset.mem_filter]
    have hs : fan (2*T) (M∪N) ⊆ fan T M ∪ fan T N := by
      intro g hg
      obtain ⟨hm,hgt,hmz⟩ := Finset.mem_filter.mp hg
      obtain hm|hn := Finset.mem_union.mp hm
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm,by omega,hmz⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn,by omega,hmz⟩)
    rw [heq]
    exact (Finset.card_le_card hs).trans <| (Finset.card_union_le ..).trans <| by omega
end Erdos1083.ClosureCount

namespace Erdos1083.ClosureCount
variable {Z G : Type*}

/-- Aggregate two (possibly empty) parity classes of motions. -/
theorem hasClosure_of_binary {E : Z → G → Prop} {U : Finset Z} {M : Finset G} {k T : ℕ}
    (sign : G → Bool) (h : ∀ s : Bool, HasClosure E U (M.filter (fun g => sign g = s)) k T) :
    HasClosure E U M (2*k) (2*T) := by
  have hM : M = (M.filter (fun g => sign g = false)) ∪ (M.filter (fun g => sign g = true)) := by
    ext g; cases h : sign g <;> simp [h]
  rw [hM,two_mul k]
  exact (h false).union (h true)
end Erdos1083.ClosureCount

namespace Erdos1083.StudyPackets
open ClosureCount

/-- Fixed parity reflection of the source pure quaternion coordinates. -/
def euSource (s : Bool) (x : ℍ) : ℍ := if s then -x else x

lemma euSource_inj (s : Bool) : Function.Injective (euSource s) := by
  cases s <;> simp [euSource,Function.Injective]

lemma vecQ_injective : Function.Injective vecQ := fun _ _ h => pureEuclideanEquiv.injective (Subtype.ext h)

lemma vecQ_add (x y : Euclidean3) : vecQ (x+y) = vecQ x + vecQ y :=
  congrArg Subtype.val (pureEuclideanEquiv.map_add x y)

/-- Parity choice for any actual affine isometry; no prior list of quaternion rotations is required. -/
theorem eu_affine_rep (g : Euclidean3 ≃ᵃⁱ[ℝ] Euclidean3) :
    ∃ (r t : ℍ) (s : Bool), r ≠ 0 ∧ ∀ x, vecQ (g x) = antiEu r t (euSource s (vecQ x)) := by
  obtain ⟨r,hr,hp|hn⟩ := euclidean3_motion_repr g.linearIsometryEquiv
  all_goals have htrans (x : Euclidean3) : g x = g.linearIsometryEquiv x + g 0 := by
              simpa only [vadd_eq_add,add_zero] using g.map_vadd (0:Euclidean3) x
  · refine ⟨r,vecQ (g 0),true,hr,fun x => ?_⟩
    rw [htrans,vecQ_add,hp]; simp [euSource,antiEu,add_comm]
  · refine ⟨r,vecQ (g 0),false,hr,fun x => ?_⟩
    rw [htrans,vecQ_add,hn]; simp [euSource,antiEu,sub_eq_add_neg,add_comm]

/-- Local closure for **all** Euclidean three-dimensional affine isometries, with the physical
match relation and without any injectivity or parameter assumptions on the motion batch. -/
theorem eu_affine_hasClosure {Z : Type*} {a b : Z → Euclidean3} (U : Finset Z)
    (M : Finset (Euclidean3 ≃ᵃⁱ[ℝ] Euclidean3)) {k D : ℕ}
    (hi : Set.InjOn (fun z => (a z,b z)) U)
    (h : ∀ s : Bool, MatrixTranslatedSplit (xyz ∘ euSource s ∘ vecQ ∘ a) (xyz ∘ vecQ ∘ b) U k D) :
    HasClosure (fun z (g : Euclidean3 ≃ᵃⁱ[ℝ] Euclidean3) => b z = g (a z)) U M (2*(k*14641)) (2*(2*D)) := by
  choose r t sign hr hrep using eu_affine_rep
  apply hasClosure_of_binary sign
  intro s
  let A := euSource s ∘ vecQ ∘ a
  let B := vecQ ∘ b
  let M' := M.filter (fun g => sign g = s)
  let f := fun g => antiEu (r g) (t g)
  have hM (g) (hg : g ∈ M') (x) : vecQ (g x) = f g (euSource s (vecQ x)) := by
    have hh := hrep g x
    rw [(Finset.mem_filter.mp hg).2] at hh; exact hh
  have hMv : Set.InjOn f M' := by
    intro g hg g' hg' hgg
    apply AffineIsometryEquiv.ext
    intro x
    apply vecQ_injective
    rw [hM g hg x,hM g' hg' x,hgg]
  have hI : Set.InjOn (fun z => (A z,B z)) U := by
    intro i hi' j hj hij
    exact hi hi' hj (Prod.ext (vecQ_injective (euSource_inj s (congrArg Prod.fst hij)))
      (vecQ_injective (congrArg Prod.snd hij)))
  have hA (z) : (A z).re=0 := by
    cases s
    · rfl
    · change (-(vecQ (a z))).re=0; rw [Quaternion.re_neg]; exact neg_zero
  have hsc : HasStudyClosure A B f U M' (k*14641) (2*D) :=
    eu_hasStudyClosure U M' hI (fun i _ => hA i) (fun g _ => hr g) hMv (translatedSplit_of_matrix (h s))
  apply ((hasClosure_iff A B f U M' _ _).mpr hsc).congr_on
  intro z _ g hg
  change vecQ (b z) = f g (euSource s (vecQ (a z))) ↔ b z = g (a z)
  rw [← hM g hg (a z),vecQ_injective.eq_iff]
end Erdos1083.StudyPackets

namespace Erdos1083.StudyPackets
open ClosureCount

/-- Fixed conjugation on spherical source coordinates for changing the motion parity. -/
def sphSource (s : Bool) (x : ℍ) : ℍ := if s then star x else x

lemma sphSource_inj (s : Bool) : Function.Injective (sphSource s) := by
  cases s
  · exact fun _ _ h => h
  · exact star_injective

lemma sphSource_neg (s : Bool) (x : ℍ) : sphSource s (-x) = -sphSource s x := by
  cases s <;> simp [sphSource]

@[simp] lemma sphSource_re (s : Bool) (x : ℍ) : (sphSource s x).re=x.re := by
  cases s <;> simp [sphSource]

@[simp] lemma sphSource_normSq (s : Bool) (x : ℍ) : Quaternion.normSq (sphSource s x)=Quaternion.normSq x := by
  cases s
  · rfl
  · exact Quaternion.normSq_star _

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Choice of two arbitrary ambient real spherical frames, together with one fixed parity
switch. All O(4)-actions in these frames then use the same matching predicates. -/
theorem sph_linear_rep (L R : V ≃ₗᵢ[ℝ] ℍ) (g : V ≃ₗᵢ[ℝ] V) :
    ∃ (l r : ℍ) (s : Bool), r ≠ 0 ∧ ∀ x : V, R (g x) = antiSph l r (sphSource s (L x)) := by
  let G := (L.symm.trans g).trans R
  obtain ⟨l,r,_,hr,hp|hn⟩ := spherical_motion_repr G
  · exact ⟨l,r,true,hr,fun x => by simpa [antiSph,sphSource,G] using hp (L x)⟩
  · exact ⟨l,r,false,hr,fun x => by simpa [antiSph,sphSource,G] using hn (L x)⟩

/-- Actual local closure for the antipode-free unit sphere in any four-space, expressed using
two arbitrary physical quaternion frames admitting the affine Witt chart. -/
theorem sph_linear_hasClosure {Z : Type*} {a b : Z → V} (U : Finset Z)
    (M : Finset (V ≃ₗᵢ[ℝ] V)) {k D : ℕ} (L R : V ≃ₗᵢ[ℝ] ℍ)
    (hi : Set.InjOn (fun z => (a z,b z)) U)
    (ha : ∀ z ∈ U, ‖a z‖=1) (hb : ∀ z ∈ U, ‖b z‖=1) (hn : ∀ i ∈ U, ∀ j ∈ U, a i ≠ -a j)
    (hd : ∀ z ∈ U, (L (a z)).re+(R (b z)).re≠0)
    (h : ∀ s : Bool, MatrixTranslatedSplit
      (fun z => xyz (chartSrc (sphSource s (L (a z))) (R (b z))))
      (fun z => xyz (chartTgt (sphSource s (L (a z))) (R (b z)))) U k D) :
    HasClosure (fun z (g : V ≃ₗᵢ[ℝ] V) => b z = g (a z)) U M (2*(k*14641)) (2*(2*D)) := by
  choose l r sign hr hrep using sph_linear_rep L R
  apply hasClosure_of_binary sign
  intro s
  let A := sphSource s ∘ L ∘ a
  let B := R ∘ b
  let M' := M.filter (fun g => sign g = s)
  let f := fun g => antiSph (l g) (r g)
  have hM (g) (hg : g ∈ M') (x) : R (g x) = f g (sphSource s (L x)) := by
    have hh := hrep g x
    rw [(Finset.mem_filter.mp hg).2] at hh; exact hh
  have hMv : Set.InjOn f M' := by
    intro g hg g' hg' hgg
    apply LinearIsometryEquiv.ext
    intro x
    apply R.injective
    rw [hM g hg x,hM g' hg' x,hgg]
  have hI : Set.InjOn (fun z => (A z,B z)) U := by
    intro i hi' j hj hij
    exact hi hi' hj (Prod.ext (L.injective (sphSource_inj s (congrArg Prod.fst hij)))
      (R.injective (congrArg Prod.snd hij)))
  have hA (i) (h : i∈U) : Quaternion.normSq (A i)=1 := by
    change Quaternion.normSq (sphSource s (L (a i))) = _
    rw [sphSource_normSq,Quaternion.normSq_eq_norm_mul_self,L.norm_map,ha i h,one_mul]
  have hB (i) (h : i∈U) : Quaternion.normSq (B i)=1 := by
    simp [B,Quaternion.normSq_eq_norm_mul_self,hb i h]
  have hN (i) (hi' : i∈U) (j) (hj : j∈U) : A i ≠ -A j := by
    intro H
    apply hn i hi' j hj
    apply L.injective
    apply sphSource_inj s
    rw [map_neg,sphSource_neg]; exact H
  have hD (i) (hi' : i∈U) : (A i).re+(B i).re≠0 := by
    simpa only [A,B,Function.comp_apply,sphSource_re] using hd i hi'
  have hC : HasStudyClosure A B f U M' (k*14641) (2*D) :=
    sph_hasStudyClosure U M' hI hA hB hN hD (fun g _ => hr g) hMv (translatedSplit_of_matrix (h s))
  apply ((hasClosure_iff A B f U M' _ _).mpr hC).congr_on
  intro z _ g hg
  change R (b z) = f g (sphSource s (L (a z))) ↔ b z = g (a z)
  rw [← hM g hg (a z), R.injective.eq_iff]
end Erdos1083.StudyPackets

namespace Erdos1083.StudyPackets
abbrev Euclidean4 := EuclideanSpace ℝ (Fin 4)

/-- Standard physical four-frame, using the zeroth coordinate as the real quaternion part. -/
def quatFour : Euclidean4 ≃ₗᵢ[ℝ] ℍ where
  toLinearEquiv := (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).trans qCoord.symm
  norm_map' x := by
    change ‖qCoord.symm x.ofLp‖ = ‖x‖
    rw [norm_eq_sqrt_real_inner, Quaternion.inner_self, Quaternion.normSq_def',
      norm_eq_sqrt_real_inner x, PiLp.inner_apply, Fin.sum_univ_four]
    change Real.sqrt ((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2) = _
    simp [sq]

@[simp] lemma quatFour_re (x : Euclidean4) : (quatFour x).re = x 0 := rfl
@[simp] lemma xyz_quatFour (x : Euclidean4) : xyz (quatFour x) = fun j => x j.succ := by
  ext j; fin_cases j <;> rfl

lemma xyz_im (a : ℍ) : xyz a.im = xyz a := by ext i; fin_cases i <;> rfl

-- Spherical coordinates, written individually on the intrinsic separate physical endpoint frames.
lemma xyz_chartSrc_frame (s : Bool) (u v : Euclidean4) :
    xyz (chartSrc (sphSource s (quatFour u)) (quatFour v)) =
      fun j => (u 0+v 0)⁻¹ * (if s then -u j.succ else u j.succ) := by
  ext j
  cases s <;> simp [chartSrc,sphSource,xyz_im,Pi.smul_apply]

lemma xyz_chartTgt_frame (s : Bool) (u v : Euclidean4) :
    xyz (chartTgt (sphSource s (quatFour u)) (quatFour v)) =
      fun j => (u 0+v 0)⁻¹ * v j.succ := by
  ext j; simp [chartTgt,xyz_im,Pi.smul_apply]
end Erdos1083.StudyPackets
