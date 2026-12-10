import Submission.QuaternionMotions
import Submission.DistanceEstimateImports

/-! # Study Moment and its supporting estimates -/

section File_StudyClosure
/-  # Transfer of the generic projected-label interpolation estimate to actual Study walls -/
noncomputable section
open scoped Quaternion RealInnerProductSpace
open MvPolynomial
namespace Erdos1083.StudyPackets
open PacketForcing PacketClosure
def linearEntries {K I J : Type*} [Field K] [Fintype I] [DecidableEq I]
    (f : (I → K) →ₗ[K] (J → K)) (j : J) : MvPolynomial I K :=
  ∑ i, C (f (Pi.single i 1) j) * X i
lemma degree_linearEntries {K I J : Type*} [Field K] [Fintype I] [DecidableEq I]
    (f : (I → K) →ₗ[K] (J → K)) (j : J) : (linearEntries f j).totalDegree ≤ 1 := by
  apply totalDegree_finsetSum_le
  intro i _
  exact (totalDegree_mul _ _).trans (by simp)
lemma eval_linearEntries {K I J : Type*} [Field K] [Fintype I] [DecidableEq I]
    (f : (I → K) →ₗ[K] (J → K)) (x : I → K) (j : J) : eval x (linearEntries f j) = f x j := by
  classical
  have hx : ∑ i, (x i) • (Pi.single i 1 : I → K) = x := by
    ext j; simp [Finset.sum_apply,Pi.single_apply]
  conv_rhs => rw [← hx, map_sum, Finset.sum_apply]
  simp [linearEntries,mul_comm]
abbrev qCoord : ℍ ≃ₗ[ℝ] (Fin 4 → ℝ) := QuaternionAlgebra.linearEquivTuple (-1:ℝ) 0 (-1)
def xyz : ℍ →ₗ[ℝ] (Fin 3 → ℝ) := LinearMap.pi fun i =>
  (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i.succ).comp qCoord.toLinearMap
def packetEntries (a b : ℍ) : Fin 4 → MvPolynomial (Fin 4) ℝ :=
  linearEntries (qCoord.toLinearMap.comp
    ((LinearMap.mulLeft ℝ b - LinearMap.mulRight ℝ a).comp qCoord.symm.toLinearMap))
lemma packetEntries_deg (a b : ℍ) (j : Fin 4) : (packetEntries a b j).totalDegree ≤ 1 :=
  degree_linearEntries _ _
lemma packetEntries_eval (a b q : ℍ) (j : Fin 4) :
    eval (qCoord q) (packetEntries a b j) = qCoord (b*q-q*a) j := by
  unfold packetEntries; rw [eval_linearEntries]
  simp
def TranslatedSplit {Z : Type*} [DecidableEq Z] (a b : Z → ℍ) (U : Finset Z) (k D : ℕ) :=
  ∀ C ⊆ U, ∃ A ⊆ C, C.card ≤ k*A.card ∧
    ∃ (r : ℍ), r ≠ 0 ∧ ∃ P : A → MvPolynomial (Fin 3) ℝ, (∀ i, (P i).totalDegree ≤ D) ∧
      ∀ i j : A, eval (xyz (b i-(r*a i*r⁻¹))) (P j) = if i.val=j.val then 1 else 0
theorem singleFrameSplit_of_translated {Z : Type*} [DecidableEq Z]
    {a b : Z → ℍ} {U : Finset Z} {k D : ℕ} (h : TranslatedSplit a b U k D) :
    SingleFrameSplit (fun z => packetEntries (a z) (b z)) U k D := by
  classical
  intro C hC
  obtain ⟨A,hAC,hk,r,hr,P,hdeg,hδ⟩ := h C hC
  let T : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := xyz.comp ((LinearMap.mulRight ℝ r⁻¹).comp qCoord.symm.toLinearMap)
  let H := linearEntries T
  refine ⟨A,hAC,hk,qCoord r,fun j => aeval H (P j), ?_,?_⟩
  · intro j
    change ((aeval H) (P j)).totalDegree ≤ D
    rw [← graph_inr H (P j)]
    exact (graph_degree H (degree_linearEntries T) _).trans ((totalDegree_rename_le _ _).trans (hdeg j))
  · intro i j
    simp only [packetEntries_eval]
    rw [← hδ i j]
    change (aeval _ : MvPolynomial (Fin 4) ℝ →ₐ[ℝ] ℝ) ((aeval H) (P j)) = (aeval _) (P j)
    rw [comp_aeval_apply]
    congr 2
    ext1 u
    change eval (qCoord _) (linearEntries T u) = _
    rw [eval_linearEntries]
    change xyz ((qCoord.symm (qCoord ((b i)*r-r*a i)))*r⁻¹) u = _
    rw [qCoord.symm_apply_apply, sub_mul, mul_assoc (b i), mul_inv_cancel₀ hr, mul_one]
def SmallWall {Z : Type*} [DecidableEq Z] (pack : Z → ℍ →ₗ[ℝ] (ℍ×ℍ))
    (U B : Finset Z) (k T : ℕ) :=
  ∃ C ⊆ U, C.card ≤ k*B.card ∧ ∀ z ∈ U \ C, ∃ W : ℍ × ℍ → ℝ, LineDegreeLE T W ∧
    (∀ b ∈ B, ∀ q, W (pack b q) = 0) ∧ ∃ q, W (pack z q) ≠ 0
def pairCoords : (ℍ × ℍ) →ₗ[ℝ] ((Fin 4 ⊕ Fin 4) → ℝ) :=
  (LinearEquiv.sumArrowLequivProdArrow (Fin 4) (Fin 4) ℝ ℝ).symm.toLinearMap.comp
    (qCoord.prodCongr qCoord).toLinearMap
lemma eval_packet_graph (p : MvPolynomial (Fin 4 ⊕ Fin 4) ℝ) (a b q : ℍ) :
    eval (qCoord q) (graph (packetEntries a b) p) = eval (pairCoords (euPacket a b q)) p := by
  rw [eval_graph]
  congr 2
  ext1 j; cases j with
  | inl i => rfl
  | inr j => exact packetEntries_eval a b q j
theorem small_euWall {Z : Type*} [DecidableEq Z] {a b : Z → ℍ} {U B : Finset Z}
    {k D : ℕ} (h : TranslatedSplit a b U k D) :
    SmallWall (fun z => euPacket (a z) (b z)) U B (k*14641) (2*D) := by
  classical
  let g := fun z => packetEntries (a z) (b z)
  obtain ⟨C,hC,hk,hw⟩ := small_graph_closure (B := B) (g := g)
    (fun b hb j => packetEntries_deg _ _ j) (singleFrameSplit_of_translated h)
  refine ⟨C,hC,?_,?_⟩
  · simpa using hk
  · intro z hz
    obtain ⟨p,hp,hblue,hred⟩ := hw z hz
    refine ⟨fun w => eval (pairCoords w) p,?_,?_,?_⟩
    · intro x v
      obtain ⟨p',hp',he'⟩ := ((LineDegreeLE.eval p).comp pairCoords) x v
      exact ⟨p', hp'.trans hp, he'⟩
    · intro w hB q
      change eval (pairCoords (euPacket (a w) (b w) q)) p = 0
      rw [← eval_packet_graph]
      change eval _ (graph (g w) p) = 0
      rw [hblue w hB, map_zero]
    · by_contra! hn
      apply hred
      apply MvPolynomial.funext
      intro q
      rw [map_zero]
      obtain ⟨q,rfl⟩ := qCoord.surjective q
      exact (eval_packet_graph p (a z) (b z) q).trans (hn q)
theorem small_sphWall {Z : Type*} [DecidableEq Z] {a b : Z → ℍ} {U B : Finset Z}
    {k D : ℕ} (hBU : B ⊆ U)
    (ha : ∀ z ∈ U, Quaternion.normSq (a z)=1) (hb : ∀ z ∈ U, Quaternion.normSq (b z)=1)
    (hd : ∀ z ∈ U, (a z).re+(b z).re ≠ 0)
    (h : TranslatedSplit (fun z => chartSrc (a z) (b z)) (fun z => chartTgt (a z) (b z)) U k D) :
    SmallWall (fun z => sphPacket (a z) (b z)) U B (k*14641) (2*D) := by
  classical
  obtain ⟨C,hC,hk,hw⟩ := small_euWall (B := B) h
  refine ⟨C,hC,hk,?_⟩
  intro z hz
  obtain ⟨W,hW,hblue,q,hred⟩ := hw z hz
  refine ⟨W ∘ packetChart,hW.comp _,?_,?_⟩
  · intro w hw v
    rw [Function.comp_apply, chart_sphPacket _ _ _ (ha w (hBU hw)) (hb w (hBU hw)) (hd w (hBU hw))]
    exact hblue w hw _
  · have hz' := (Finset.mem_sdiff.mp hz).1
    obtain ⟨v,hv⟩ := (range_chart_sphPacket _ _ (ha z hz') (hb z hz') (hd z hz')) ▸
      (show euPacket _ _ q ∈ Set.range (euPacket (chartSrc (a z) (b z)) (chartTgt (a z) (b z))) from ⟨q,rfl⟩)
    refine ⟨v,?_⟩
    change W (packetChart (sphPacket (a z) (b z) v)) ≠ 0
    change packetChart _ = _ at hv
    rw [hv]
    exact hred
end Erdos1083.StudyPackets
end
end File_StudyClosure

section File_StudyTriggers
/-  # Actual trigger counts for degree-bounded quaternion motion charts -/
noncomputable section
open scoped Quaternion
attribute [local instance low] Classical.propDecidable
namespace Erdos1083.StudyPackets
open PacketForcing
variable {Z G : Type*}
def matchSet (a b : Z → ℍ) (f : ℍ → ℍ) (B : Finset Z) : Finset Z :=
  B.filter (fun i => b i = f (a i))
def triggered (a b : Z → ℍ) (f : G → ℍ → ℍ) (B : Finset Z) (M : Finset G) (T : ℕ) (z:Z) :=
  M.filter (fun g => T < (matchSet a b (f g) B).card ∧ b z = f g (a z))
lemma match_source_inj (a b : Z → ℍ) (f : ℍ → ℍ) {B : Finset Z}
    (hi : Set.InjOn (fun z => (a z,b z)) B) :
    Function.Injective (fun z : matchSet a b f B => a z.val) := by
  intro i j h
  obtain ⟨hiB,hmi⟩ := Finset.mem_filter.mp i.prop
  obtain ⟨hjB,hmj⟩ := Finset.mem_filter.mp j.prop
  apply Subtype.ext (hi hiB hjB (Prod.ext h ?_))
  exact hmi.trans ((congrArg f h).trans hmj.symm)
def antiEu (r t x : ℍ) := t - r*x*r⁻¹
def antiSph (l r x : ℍ) := l*star x*r⁻¹
lemma eu_match_mul {r t a b : ℍ} (hr : r ≠ 0) (hm : b=antiEu r t a) : b*r=t*r-r*a := by
  rw [hm,antiEu,sub_mul,inv_mul_cancel_right₀ hr]
lemma sph_match_mul {l r a b : ℍ} (hr : r ≠ 0) (hm : b=antiSph l r a) : b*r=l*star a := by
  rw [hm,antiSph,inv_mul_cancel_right₀ hr]
theorem eu_trigger_bound {a b : Z → ℍ} {r t : G → ℍ} {M : Finset G} {B : Finset Z} {z : Z} {T : ℕ}
    (hB : Set.InjOn (fun z => (a z,b z)) B)
    (ha : ∀ i ∈ B, (a i).re=0) (haz : (a z).re=0) (hr : ∀ g ∈ M, r g ≠ 0)
    (hM : Set.InjOn (fun g => antiEu (r g) (t g)) M)
    (W : ℍ×ℍ → ℝ) (hW : LineDegreeLE T W)
    (hblue : ∀ i ∈ B, ∀ q, W (euPacket (a i) (b i) q) = 0)
    (hred : ∃ q, W (euPacket (a z) (b z) q) ≠ 0) :
    (triggered a b (fun g => antiEu (r g) (t g)) B M T z).card ≤ T := by
  classical
  let f := fun g => antiEu (r g) (t g)
  let S := triggered a b f B M T z
  have hg (g : S) : g.val ∈ M ∧ b z=f g (a z) ∧ T < (matchSet a b (f g) B).card :=
    let h := Finset.mem_filter.mp g.prop; ⟨h.1,h.2.2,h.2.1⟩
  have hinj : Function.Injective (fun g : S => f g) := fun i j h =>
    Subtype.ext (hM (hg i).1 (hg j).1 h)
  have hcon (g : S) : b z*r g=t g*r g-r g*a z := eu_match_mul (hr g (hg g).1) (hg g).2.1
  rw [← Fintype.card_coe S]
  apply eu_red_card_le hW (a z) (b z) haz hred (fun g : S => r g) (fun g : S => t g)
    (fun g => hr g (hg g).1) (eu_dirs_of_matches _ _ (fun g : S => hr g (hg g).1) _ _ hcon hinj) hcon
  intro g
  let A := matchSet a b (f g) B
  have hall (i:A) : i.val∈B ∧ b i=f g (a i) := Finset.mem_filter.mp i.prop
  apply force_euGenerator hW (fun i:A => a i) (fun i:A => b i)
    (fun i => ha i (hall i).1) (match_source_inj a b (f g) hB)
  · exact fun i => eu_match_mul (hr g (hg g).1) (hall i).2
  · exact fun i => hblue i (hall i).1
  · simpa using (hg g).2.2
theorem sph_trigger_bound {a b : Z → ℍ} {l r : G → ℍ} {M : Finset G} {B : Finset Z} {z : Z} {T : ℕ}
    (hB : Set.InjOn (fun z => (a z,b z)) B)
    (ha : ∀ i ∈ B, Quaternion.normSq (a i)=1) (haz : Quaternion.normSq (a z)=1)
    (hn : ∀ i ∈ B, ∀ j ∈ B, a i ≠ -a j) (hr : ∀ g ∈ M, r g ≠ 0)
    (hM : Set.InjOn (fun g => antiSph (l g) (r g)) M)
    (W : ℍ×ℍ → ℝ) (hW : LineDegreeLE T W)
    (hblue : ∀ i ∈ B, ∀ q, W (sphPacket (a i) (b i) q) = 0)
    (hred : ∃ q, W (sphPacket (a z) (b z) q) ≠ 0) :
    (triggered a b (fun g => antiSph (l g) (r g)) B M T z).card ≤ T := by
  classical
  let f := fun g => antiSph (l g) (r g)
  let S := triggered a b f B M T z
  have hg (g : S) : g.val ∈ M ∧ b z=f g (a z) ∧ T < (matchSet a b (f g) B).card :=
    let h := Finset.mem_filter.mp g.prop; ⟨h.1,h.2.2,h.2.1⟩
  have hinj : Function.Injective (fun g : S => f g) := fun i j h =>
    Subtype.ext (hM (hg i).1 (hg j).1 h)
  have hcon (g : S) : b z*r g=l g*star (a z) := sph_match_mul (hr g (hg g).1) (hg g).2.1
  rw [← Fintype.card_coe S]
  apply sph_red_card_le hW (a z) (b z) haz hred (fun g : S => l g) (fun g : S => r g)
    (fun g => hr g (hg g).1) (sph_dirs_of_matches _ _ (fun g : S => hr g (hg g).1) _ _ haz hcon hinj) hcon
  intro g
  let A := matchSet a b (f g) B
  have hall (i:A) : i.val∈B ∧ b i=f g (a i) := Finset.mem_filter.mp i.prop
  apply force_sphGenerator hW (fun i:A => a i) (fun i:A => b i)
    (fun i => ha i (hall i).1)
  · exact sph_dirs_of_noAntipodes (fun i:A => a i) (fun i => ha i (hall i).1)
      (match_source_inj a b (f g) hB) (fun i j => hn i (hall i).1 j (hall j).1)
  · exact fun i => sph_match_mul (hr g (hg g).1) (hall i).2
  · exact fun i => hblue i (hall i).1
  · simpa using (hg g).2.2
def HasStudyClosure (a b : Z → ℍ) (f : G → ℍ → ℍ)
    (U : Finset Z) (M : Finset G) (k T : ℕ) : Prop :=
  ∀ Y ⊆ U, ∀ S ⊆ Y, ∃ C ⊆ Y, C.card ≤ k*S.card ∧ ∀ z ∈ Y, z ∉ C →
    (triggered a b f S M T z).card ≤ T
lemma TranslatedSplit.subset {a b : Z → ℍ} {U Y : Finset Z} {k D : ℕ}
    (h : TranslatedSplit a b U k D) (hY : Y ⊆ U) : TranslatedSplit a b Y k D :=
  fun C hC => h C (hC.trans hY)
theorem eu_hasStudyClosure {a b : Z → ℍ} {r t : G → ℍ} (U : Finset Z) (M : Finset G) {k D : ℕ}
    (hI : Set.InjOn (fun z => (a z,b z)) U) (ha : ∀ z ∈ U, (a z).re=0)
    (hr : ∀ g ∈ M, r g ≠ 0) (hM : Set.InjOn (fun g => antiEu (r g) (t g)) M)
    (h : TranslatedSplit a b U k D) :
    HasStudyClosure a b (fun g => antiEu (r g) (t g)) U M (k*14641) (2*D) := by
  intro Y hYU S hSY
  obtain ⟨C,hCY,hC,hw⟩ := small_euWall (B := S) (h.subset hYU)
  refine ⟨C,hCY,hC,?_⟩
  intro z hzY hn
  obtain ⟨W,hW,hblue,hred⟩ := hw z (Finset.mem_sdiff.mpr ⟨hzY,hn⟩)
  exact eu_trigger_bound (hI.mono (hSY.trans hYU)) (fun i hi => ha i (hYU (hSY hi)))
    (ha z (hYU hzY)) hr hM W hW hblue hred
theorem sph_hasStudyClosure {a b : Z → ℍ} {l r : G → ℍ} (U : Finset Z) (M : Finset G) {k D : ℕ}
    (hI : Set.InjOn (fun z => (a z,b z)) U)
    (ha : ∀ z ∈ U, Quaternion.normSq (a z)=1) (hb : ∀ z ∈ U, Quaternion.normSq (b z)=1)
    (hn : ∀ i ∈ U, ∀ j ∈ U, a i ≠ -a j) (hd : ∀ z ∈ U, (a z).re+(b z).re ≠ 0)
    (hr : ∀ g ∈ M, r g ≠ 0) (hM : Set.InjOn (fun g => antiSph (l g) (r g)) M)
    (h : TranslatedSplit (fun z => chartSrc (a z) (b z)) (fun z => chartTgt (a z) (b z)) U k D) :
    HasStudyClosure a b (fun g => antiSph (l g) (r g)) U M (k*14641) (2*D) := by
  intro Y hYU S hSY
  obtain ⟨C,hCY,hC,hw⟩ := small_sphWall hSY (fun z hz => ha z (hYU hz))
    (fun z hz => hb z (hYU hz)) (fun z hz => hd z (hYU hz)) (h.subset hYU)
  refine ⟨C,hCY,hC,?_⟩
  intro z hzY hnot
  obtain ⟨W,hW,hblue,hred⟩ := hw z (Finset.mem_sdiff.mpr ⟨hzY,hnot⟩)
  exact sph_trigger_bound (hI.mono (hSY.trans hYU)) (fun i hi => ha i (hYU (hSY hi)))
    (ha z (hYU hzY)) (fun i hi j hj => hn i (hYU (hSY hi)) j (hYU (hSY hj)))
    hr hM W hW hblue hred
end Erdos1083.StudyPackets
end
end File_StudyTriggers

section File_ClosureCount
/-  # A deterministic rich-object bound from finite closure sampling -/
namespace Erdos1083.ClosureCount
open Finset
variable {α β : Type*}
private noncomputable def bit (p : Prop) : ℕ := by
  classical exact if p then 1 else 0
noncomputable def deg (E : α → β → Prop) (U : Finset α) (g : β) : ℕ := by
  classical exact (U.filter fun z ↦ E z g).card
private lemma deg_eq_sum (E : α → β → Prop) (U : Finset α) (g : β) :
    deg E U g = ∑ z ∈ U, bit (E z g) := by
  classical exact card_filter _ _
lemma deg_le_card (E : α → β → Prop) (U : Finset α) (g : β) : deg E U g ≤ U.card := by
  classical exact card_filter_le _ _
noncomputable def excess (E : α → β → Prop) (U : Finset α) (M : Finset β) (cut : ℕ) : ℕ :=
  ∑ g ∈ M, (deg E U g - cut)
def HasClosure (E : α → β → Prop) (U : Finset α) (M : Finset β) (K D : ℕ) : Prop := by
  classical exact ∀ A ⊆ U, ∀ S ⊆ A, ∃ B ⊆ A, B.card ≤ K*S.card ∧
    ∀ z ∈ A, z ∉ B → deg (fun (g : β) (w : α) ↦ D < deg E S g ∧ E w g) M z ≤ D
section Partition
variable [DecidableEq α]
private lemma good_inc (E : α → β → Prop) (M : Finset β) (A B S : Finset α) (D : ℕ)
    (hg : ∀ z ∈ A \ B, deg (fun g w ↦ D < deg E S g ∧ E w g) M z ≤ D) :
    (∑ g ∈ M, if D < deg E S g then deg E (A \ B) g else 0) ≤ A.card * D := by
  classical
  calc
    _ = ∑ g ∈ M, ∑ z ∈ A \ B, bit (D < deg E S g ∧ E z g) := by
      apply sum_congr rfl; intro g _
      by_cases h : D < deg E S g
      · simp only [h, if_true, true_and]; exact deg_eq_sum _ _ _
      · simp [h, bit]
    _ = ∑ z ∈ A \ B, ∑ g ∈ M, bit (D < deg E S g ∧ E z g) := sum_comm
    _ ≤ ∑ _z ∈ A \ B, D := sum_le_sum (fun z hz ↦ by rw [← deg_eq_sum (fun g w ↦ D < deg E S g ∧ E w g)]; exact hg z hz)
    _ ≤ A.card * D := by simpa using Nat.mul_le_mul_right D (card_le_card (sdiff_subset (s := A) (t := B)))
private lemma split_deg {E : α → β → Prop} {A B : Finset α} (hB : B ⊆ A) (g : β) :
    deg E A g = deg E (A \ B) g + deg E B g := by
  classical
  simp only [deg_eq_sum]
  rw [← sum_union sdiff_disjoint, sdiff_union_of_subset hB]
set_option linter.style.existsImplication false in
private lemma cover_step {E : α → β → Prop} {A : Finset α} {M : Finset β} {K D b : ℕ}
    (hb : 0 < b) (hle : b ≤ A.card)
    (hc : ∀ S ⊆ A, ∃ B ⊆ A, B.card ≤ K*S.card ∧
       ∀ z ∈ A \ B, deg (fun (g : β) (w : α) ↦ D < deg E S g ∧ E w g) M z ≤ D) :
    ∃ (P : Finpartition A) (B : Finset α → Finset α), P.parts.card = b ∧
       (∀ S ∈ P.parts, B S ⊆ A ∧ (B S).card ≤ K * (A.card / b + 1)) ∧
       excess E A M (b*D) ≤ b * A.card * D + ∑ S ∈ P.parts, excess E (B S) M (b*D) := by
  classical
  obtain ⟨P, hs, hp⟩ := Finpartition.exists_equipartition_card_eq A hb.ne' hle
  have hc' : ∀ S, ∃ B : Finset α, S ∈ P.parts → B ⊆ A ∧ B.card ≤ K*S.card ∧
      ∀ z ∈ A \ B, deg (fun (g : β) (w : α) ↦ D < deg E S g ∧ E w g) M z ≤ D := by
    intro S; by_cases hS : S ∈ P.parts
    · obtain ⟨B, h1,h2,h3⟩ := hc S (P.subset hS)
      exact ⟨B, fun _ ↦ ⟨h1,h2,h3⟩⟩
    · exact ⟨∅, fun h ↦ (hS h).elim⟩
  choose B hB using hc'
  refine ⟨P,B,hp,fun S hS ↦ ⟨(hB S hS).1,(hB S hS).2.1.trans (Nat.mul_le_mul_left K (by
    simpa [hp] using hs.card_part_le_average_add_one hS))⟩,?_⟩
  have obj (g : β) : deg E A g - b*D ≤ ∑ S ∈ P.parts,
      ((if D < deg E S g then deg E (A \ B S) g else 0) + (deg E (B S) g - b*D)) := by
    by_cases hdeg : b*D < deg E A g
    · have hex : ∃ S ∈ P.parts, D < deg E S g := by
        by_contra! h
        have v : ∑ S ∈ P.parts, deg E S g ≤ ∑ _S ∈ P.parts, D := sum_le_sum h
        have v' : deg E A g = ∑ S ∈ P.parts, deg E S g := by
          simp only [deg_eq_sum]; simpa only [P.biUnion_parts, id_eq] using
            (sum_biUnion (f := fun z ↦ bit (E z g)) P.supIndep.pairwiseDisjoint)
        rw [← v'] at v
        simp [hp] at v; omega
      obtain ⟨S,hS,hD⟩ := hex
      calc
        _ ≤ (if D < deg E S g then deg E (A \ B S) g else 0) + (deg E (B S) g - b*D) := by
          rw [if_pos hD]; have := split_deg (E := E) (hB S hS).1 g; omega
        _ ≤ _ := single_le_sum_of_canonicallyOrdered (f := fun S ↦
          (if D < deg E S g then deg E (A \ B S) g else 0) + (deg E (B S) g - b * D)) hS
    · simp [Nat.sub_eq_zero_of_le (le_of_not_gt hdeg)]
  calc
    _ ≤ _ := sum_le_sum (fun g (_ : g ∈ M) ↦ obj g)
    _ = ∑ S ∈ P.parts, ((∑ g ∈ M, if D < deg E S g then deg E (A \ B S) g else 0) +
        excess E (B S) M (b*D)) := by rw [sum_comm]; simp [excess,sum_add_distrib]
    _ ≤ ∑ S ∈ P.parts, (A.card * D + excess E (B S) M (b*D)) := by
      apply sum_le_sum; intro S hS
      exact Nat.add_le_add_right (good_inc E M A (B S) S D (hB S hS).2.2) _
    _ = _ := by rw [sum_add_distrib]; simp [hp, Nat.mul_assoc]
end Partition
theorem bound_explicit {E : α → β → Prop} {U : Finset α} {M : Finset β} {K D b : ℕ}
    {ε : ℝ} (hε : 0 < ε) (hD : 0 < D) (hb : 2*K < b)
    (hs : (b : ℝ) * ((2 * (K:ℝ))/(b:ℝ))^(1+ε) ≤ 1/2)
    (hc : HasClosure E U M K D) :
    (excess E U M (b*D) : ℝ) ≤ 2*(b:ℝ)*D*(U.card : ℝ)^(1+ε) := by
  classical
  have hb0 : 0 < b := by omega
  have hb0' : (0:ℝ) < b := by exact_mod_cast hb0
  have hK := (show (0:ℝ) ≤ K by positivity)
  have aux (m : ℕ) : ∀ A : Finset α, A ⊆ U → A.card = m →
      (excess E A M (b*D) : ℝ) ≤ 2*(b:ℝ)*D*(m:ℝ)^(1+ε) := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro A hA hm
      by_cases small : m ≤ b*D
      · have hz : excess E A M (b*D) = 0 := sum_eq_zero fun g _ ↦
          Nat.sub_eq_zero_of_le ((deg_le_card E A g).trans (hm ▸ small))
        rw [hz, Nat.cast_zero]; positivity
      have hm0 : 0 < m := by omega
      have hbm : b ≤ m := by have := Nat.mul_le_mul_left b (show 1 ≤ D by omega); omega
      obtain ⟨P,B,hP,hB,hrec⟩ := cover_step (E := E) (M := M) (K := K) (D := D) hb0 (hm ▸ hbm) (by
        intro S hS; obtain ⟨B,h1,h2,h3⟩ := hc A hA S hS
        exact ⟨B,h1,h2,fun z hz ↦ h3 z (mem_sdiff.mp hz).1 (mem_sdiff.mp hz).2⟩)
      let ρ : ℝ := 2 * (K:ℝ) / b
      have hr0 : 0 ≤ ρ := by dsimp [ρ]; positivity
      have hr1 : ρ < 1 := (div_lt_one hb0').2 (by exact_mod_cast hb)
      have hmb : (m/b : ℕ)*b ≤ m := Nat.div_mul_le_self ..
      have hmb' : ((m/b : ℕ):ℝ) * (b:ℝ) ≤ (m:ℝ) := by exact_mod_cast hmb
      have hmb'' : ((m/b : ℕ):ℝ) ≤ (m:ℝ)/(b:ℝ) := (le_div_iff₀ hb0').2 hmb'
      have hbml : (1:ℝ) ≤ (m:ℝ)/b := (one_le_div hb0').2 (by exact_mod_cast hbm)
      have sc (S) (hS : S ∈ P.parts) : ((B S).card:ℝ) ≤ (m:ℝ)*ρ := by
        have t := (hB S hS).2
        rw [hm] at t
        have tr : ((B S).card:ℝ) ≤ (K:ℝ)*(((m/b:ℕ):ℝ)+1) := by exact_mod_cast t
        calc
          _ ≤ _ := tr
          _ ≤ (K:ℝ)*((m:ℝ)/b + (m:ℝ)/b) := by gcongr
          _ = _ := by dsimp [ρ]; ring
      have hpos : (0:ℝ) < m := by exact_mod_cast hm0
      have step S (hS : S ∈ P.parts) : (excess E (B S) M (b*D):ℝ) ≤
          2*(b:ℝ)*D*((m:ℝ)*ρ)^(1+ε) := by
        have v := sc S hS
        have v' : ((B S).card:ℝ) < (m:ℝ) := lt_of_le_of_lt v (by simpa using mul_lt_mul_of_pos_left hr1 hpos)
        have vs : (B S).card < m := by exact_mod_cast v'
        exact (ih _ vs _ ((hB S hS).1.trans hA) rfl).trans (by gcongr)
      have srec : (excess E A M (b*D):ℝ) ≤ (b:ℝ)*m*D +
          ∑ S ∈ P.parts, (excess E (B S) M (b*D) : ℝ) := by
        rw [hm] at hrec; exact_mod_cast hrec
      have hemi : (m:ℝ) ≤ (m:ℝ)^(1+ε) := by
        calc _ = (m:ℝ)^(1:ℝ) := (Real.rpow_one _).symm
             _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm0) (by linarith)
      calc
        _ ≤ _ := srec
        _ ≤ (b:ℝ)*m*D + ∑ _S ∈ P.parts, 2*(b:ℝ)*D*((m:ℝ)*ρ)^(1+ε) := add_le_add_right (sum_le_sum step) _
        _ = (b:ℝ)*m*D + (2*(b:ℝ)*D*(m:ℝ)^(1+ε))*((b:ℝ)*ρ^(1+ε)) := by
          rw [sum_const, hP, nsmul_eq_mul, Real.mul_rpow hpos.le hr0]; ring
        _ ≤ (b:ℝ)*(m:ℝ)^(1+ε)*D + (2*(b:ℝ)*D*(m:ℝ)^(1+ε))*(1/2) := by gcongr
        _ = _ := by ring
  exact aux _ U Subset.rfl rfl
open Filter
theorem exists_blockCount (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : ℕ, 2*K < b ∧
      (b : ℝ) * ((2 * (K:ℝ))/(b:ℝ))^(1+ε) ≤ 1/2 := by
  let t : ℝ := 2 * (2 * (K:ℝ))^(1+ε)
  have h : ∀ᶠ b : ℕ in atTop, t ≤ (b:ℝ)^ε :=
    ((tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop t
  obtain ⟨b,hb,h'⟩ := ((eventually_gt_atTop (2*K)).and h).exists
  have hb0 : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hbε := Real.rpow_pos_of_pos hb0 ε
  refine ⟨b,hb,?_⟩
  rw [Real.div_rpow (by positivity) hb0.le, Real.rpow_add hb0 1 ε, Real.rpow_one]
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).2
  dsimp [t] at h'
  field_simp
  nlinarith
noncomputable def tail (E : α → β → Prop) (U : Finset α) (M : Finset β) (cut : ℕ) : ℕ := by
  classical exact ∑ g ∈ M.filter (fun g ↦ cut < deg E U g), deg E U g
lemma tail_le_twice_excess (E : α → β → Prop) (U : Finset α) (M : Finset β) (cut : ℕ) :
    tail E U M (2*cut) ≤ 2*excess E U M cut := by
  classical
  calc
    _ ≤ ∑ g ∈ M.filter (fun g ↦ 2*cut < deg E U g), 2*(deg E U g - cut) := by
      apply sum_le_sum; intro g hg; have := (mem_filter.mp hg).2; omega
    _ ≤ ∑ g ∈ M, 2*(deg E U g - cut) := sum_le_sum_of_subset (filter_subset _ _)
    _ = _ := (mul_sum ..).symm
theorem bound_tail (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : ℕ, 2*K < b ∧ ∀ (E : α → β → Prop) (U : Finset α) (M : Finset β) (D : ℕ),
      0 < D → HasClosure E U M K D →
      (tail E U M (2*b*D) : ℝ) ≤ 4*(b:ℝ)*D*(U.card : ℝ)^(1+ε) := by
  classical
  obtain ⟨b,hb,hs⟩ := exists_blockCount K hε
  refine ⟨b,hb,?_⟩
  intro E U M D hD hc
  have hr : (tail E U M (2*(b*D)) : ℝ) ≤ (2:ℝ)*excess E U M (b*D) := by
    exact_mod_cast tail_le_twice_excess E U M (b*D)
  rw [Nat.mul_assoc]
  exact hr.trans <| by nlinarith only [bound_explicit hε hD hb hs hc]
end Erdos1083.ClosureCount
end File_ClosureCount

section File_StudyCounting
/-  # Closure counting for the actual quaternion motion match relation -/
noncomputable section
open scoped Quaternion
attribute [local instance low] Classical.propDecidable
namespace Erdos1083.StudyPackets
open ClosureCount
theorem hasClosure_iff {α β : Type*} (a b : α→ℍ) (f:β→ℍ→ℍ) (U:Finset α) (M:Finset β) (k T:ℕ) :
    HasClosure (fun z g => b z=f g (a z)) U M k T ↔
      Erdos1083.StudyPackets.HasStudyClosure a b f U M k T := by
  classical
  let E := fun z g => b z=f g (a z)
  have hd (S:Finset α) (g:β) : deg E S g = (Erdos1083.StudyPackets.matchSet a b (f g) S).card := by
    apply congrArg Finset.card; ext; simp [E,Erdos1083.StudyPackets.matchSet]
  have ht (S:Finset α) (z:α) : deg (fun g w => T < deg E S g ∧ E w g) M z = (Erdos1083.StudyPackets.triggered a b f S M T z).card := by
    apply congrArg Finset.card
    ext g
    simp only [Erdos1083.StudyPackets.triggered, Finset.mem_filter, hd, E]
  change HasClosure E U M k T ↔ _
  constructor
  · intro h Y hY S hS
    obtain ⟨B,hB,hc,hz⟩ := h Y hY S hS
    exact ⟨B,hB,hc,fun z hZi hZo => (ht S z) ▸ hz z hZi hZo⟩
  · intro h Y hY S hS
    obtain ⟨B,hB,hc,hz⟩ := h Y hY S hS
    exact ⟨B,hB,hc,fun z hZi hZo => (ht S z).symm ▸ hz z hZi hZo⟩
end Erdos1083.StudyPackets
end
end File_StudyCounting

section File_QuaternionFrames
/-  # Actual real rotation frames for the quaternion interpolation and counting estimates -/
noncomputable section
open scoped Quaternion Matrix RealInnerProductSpace
attribute [local instance low] Classical.propDecidable
open Matrix WithLp
namespace Erdos1083.StudyPackets
def pureOf (x : Fin 3 → ℝ) : ℍ := ⟨0,x 0,x 1,x 2⟩
@[simp] lemma xyz_pureOf (x : Fin 3 → ℝ) : xyz (pureOf x) = x := by
  funext i; fin_cases i <;> rfl
@[simp] lemma pureOf_xyz (q : ℍ) : pureOf (xyz q) = q.im := rfl
lemma col_triple_det (M : Matrix (Fin 3) (Fin 3) ℝ) :
    (pureOf (M.col 0)*pureOf (M.col 1)*pureOf (M.col 2)).re = -M.det := by
  rw [det_fin_three]
  simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
  dsimp [pureOf, Matrix.col]
  ring
lemma conjugates_mul (r x y : ℍ) (hr : r ≠ 0) :
    (r*x*r⁻¹)*(r*y*r⁻¹) = r*(x*y)*r⁻¹ := by
  simp [mul_assoc, inv_mul_cancel_left₀ hr]
def orthogonalAction {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : Mᵀ*M=1) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (M.toEuclideanLin.isometryOfInner fun x y => by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    change (M *ᵥ y.ofLp) ⬝ᵥ (M *ᵥ x.ofLp) = _
    rw [← Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, hM, one_mulVec,
      dotProduct_comm]).toLinearIsometryEquiv rfl
@[simp] lemma orthogonalAction_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : Mᵀ*M=1)
    (v : Fin n → ℝ) : orthogonalAction M hM (toLp 2 v) = toLp 2 (M *ᵥ v) := rfl
theorem exists_quat_conjugating (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : Mᵀ*M=1) (hdet : M.det=1) :
    ∃ r : ℍ, r ≠ 0 ∧ ∀ x : Fin 3 → ℝ, pureOf (M *ᵥ x) = r*pureOf x*r⁻¹ := by
  obtain ⟨r,hr,hp|hn⟩ := euclidean3_motion_repr (orthogonalAction M hM)
  · exact ⟨r,hr,fun x => hp (toLp 2 x)⟩
  · exfalso
    let e := fun i : Fin 3 => pureOf (Pi.single i (1:ℝ))
    have he (i : Fin 3) : pureOf (M.col i) = -(r*(e i)*r⁻¹) := by
      have hi : pureOf (M *ᵥ Pi.single i 1) = -(r*e i*r⁻¹) := hn (toLp 2 (Pi.single i (1:ℝ)))
      simpa only [Matrix.mulVec_single, MulOpposite.op_one, one_smul] using hi
    have he₃ : (e 0 * e 1 * e 2).re = -1 := by
      have e_col (i : Fin 3) : e i = pureOf ((1 : Matrix (Fin 3) (Fin 3) ℝ).col i) := by
        apply congrArg pureOf; ext j; simp [Matrix.col,Pi.single_apply,Matrix.one_apply]
      rw [e_col 0,e_col 1,e_col 2,col_triple_det,det_one]
    have hw : (pureOf (M.col 0)*pureOf (M.col 1)*pureOf (M.col 2)).re = 1 := by
      rw [he 0, he 1, he 2, neg_mul_neg, mul_neg, conjugates_mul _ _ _ hr, conjugates_mul _ _ _ hr,
        Quaternion.re_neg, re_mul_comm _ r⁻¹, inv_mul_cancel_left₀ hr, he₃, neg_neg]
    rw [col_triple_det, hdet] at hw
    norm_num at hw
theorem exists_quat_frame (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : Mᵀ*M=1) (hdet : M.det=1) :
    ∃ r : ℍ, r ≠ 0 ∧ ∀ a b : ℍ, xyz (b-r*a*r⁻¹) = xyz b - M *ᵥ xyz a := by
  obtain ⟨r,hr,hf⟩ := exists_quat_conjugating M hM hdet
  refine ⟨r,hr,fun a b => ?_⟩
  rw [map_sub]; congr 1
  have him : r*a.im*r⁻¹ = pureOf (M *ᵥ xyz a) := by simpa using (hf (xyz a)).symm
  have ha : a = (↑a.re : ℍ) + a.im := (Quaternion.re_add_im a).symm
  nth_rw 1 [ha]
  rw [mul_add, add_mul, him, Quaternion.mul_coe_eq_smul, smul_mul_assoc, mul_inv_cancel₀ hr,
     map_add, xyz_pureOf]
  suffices xyz (a.re • (1:ℍ)) = 0 by rw [this,zero_add]
  have h1 : xyz (1:ℍ) = 0 := by ext i; fin_cases i <;> rfl
  rw [map_smul,h1,smul_zero]
def MatrixTranslatedSplit {Z : Type*} (a b : Z → Fin 3 → ℝ) (U : Finset Z) (k D : ℕ) : Prop :=
  ∀ C ⊆ U, ∃ A ⊆ C, C.card ≤ k*A.card ∧
    ∃ M : Matrix (Fin 3) (Fin 3) ℝ, Mᵀ*M=1 ∧ M.det=1 ∧ ∃ P : A → MvPolynomial (Fin 3) ℝ,
    (∀ i, (P i).totalDegree ≤ D) ∧ ∀ i j : A,
      MvPolynomial.eval (b i-M *ᵥ a i) (P j) = if i.val=j.val then 1 else 0
theorem translatedSplit_of_matrix {Z : Type*} {a b : Z → ℍ} {U : Finset Z} {k D : ℕ}
    (h : MatrixTranslatedSplit (xyz ∘ a) (xyz ∘ b) U k D) : TranslatedSplit a b U k D := by
  intro S hS
  obtain ⟨A,hA,hk,M,hM,hdet,P,hP,hδ⟩ := h S hS
  obtain ⟨r,hr,hf⟩ := exists_quat_frame M hM hdet
  exact ⟨A,hA,hk,r,hr,P,hP,fun i j => by rw [hf]; exact hδ i j⟩
end Erdos1083.StudyPackets
end
end File_QuaternionFrames

section File_MotionBatches
/-  # Joining the two quaternion motion parities and changing physical coordinates -/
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
def euSource (s : Bool) (x : ℍ) : ℍ := if s then -x else x
lemma euSource_inj (s : Bool) : Function.Injective (euSource s) := by
  cases s <;> simp [euSource,Function.Injective]
lemma vecQ_injective : Function.Injective vecQ := fun _ _ h => pureEuclideanEquiv.injective (Subtype.ext h)
lemma vecQ_add (x y : Euclidean3) : vecQ (x+y) = vecQ x + vecQ y :=
  congrArg Subtype.val (pureEuclideanEquiv.map_add x y)
theorem eu_affine_rep (g : Euclidean3 ≃ᵃⁱ[ℝ] Euclidean3) :
    ∃ (r t : ℍ) (s : Bool), r ≠ 0 ∧ ∀ x, vecQ (g x) = antiEu r t (euSource s (vecQ x)) := by
  obtain ⟨r,hr,hp|hn⟩ := euclidean3_motion_repr g.linearIsometryEquiv
  all_goals have htrans (x : Euclidean3) : g x = g.linearIsometryEquiv x + g 0 := by
              simpa only [vadd_eq_add,add_zero] using g.map_vadd (0:Euclidean3) x
  · refine ⟨r,vecQ (g 0),true,hr,fun x => ?_⟩
    rw [htrans,vecQ_add,hp]; simp [euSource,antiEu,add_comm]
  · refine ⟨r,vecQ (g 0),false,hr,fun x => ?_⟩
    rw [htrans,vecQ_add,hn]; simp [euSource,antiEu,sub_eq_add_neg,add_comm]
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
theorem sph_linear_rep (L R : V ≃ₗᵢ[ℝ] ℍ) (g : V ≃ₗᵢ[ℝ] V) :
    ∃ (l r : ℍ) (s : Bool), r ≠ 0 ∧ ∀ x : V, R (g x) = antiSph l r (sphSource s (L x)) := by
  let G := (L.symm.trans g).trans R
  obtain ⟨l,r,_,hr,hp|hn⟩ := spherical_motion_repr G
  · exact ⟨l,r,true,hr,fun x => by simpa [antiSph,sphSource,G] using hp (L x)⟩
  · exact ⟨l,r,false,hr,fun x => by simpa [antiSph,sphSource,G] using hn (L x)⟩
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
end
end File_MotionBatches

section File_FatOverlay
/-  Bounded overlap of two fat spatial partitions. The constants are not intended to be sharp. -/
namespace Erdos1083.FatOverlay
open Set Metric Finset
open scoped BigOperators
noncomputable section
universe u v
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem packing (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (C : ℝ) : ∃ K : ℕ, ∀ {ι : Type v} (s : Finset ι) (p : ι → E) (a : E) (r : ℝ),
    0 < r → (∀ i ∈ s, dist (p i) a ≤ C * r) →
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → r ≤ dist (p i) (p j)) → s.card ≤ K := by
  classical
  obtain ⟨V, hv, hV⟩ := Metric.totallyBounded_iff.mp
    (isCompact_closedBall (0 : E) C).totallyBounded (1/2) (by norm_num)
  refine ⟨hv.toFinset.card, ?_⟩
  intro ι s p a r hr hdiam hsep
  let q (i : ι) : E := r⁻¹ • (p i - a)
  have hq (i) (hi : i ∈ s) : q i ∈ Metric.closedBall (0 : E) C := by
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp [q]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), ← dist_eq_norm_sub]
    calc
      r⁻¹ * dist (p i) a ≤ r⁻¹ * (C*r) := mul_le_mul_of_nonneg_left (hdiam _ hi) (by positivity)
      _ = C := by field_simp
  have hex (i : ι) (hi : i ∈ s) : ∃ v ∈ V, dist (q i) v < 1/2 := by
    obtain ⟨y,hy'⟩ := Set.mem_iUnion.mp (hV (hq i hi))
    obtain ⟨hy,hh⟩ := Set.mem_iUnion.mp hy'
    exact ⟨y, hy, hh⟩
  choose f hf using (fun i : s => hex i i.2)
  by_cases hs : s.Nonempty
  · let f' (i : ι) : E := if hi : i ∈ s then f ⟨i,hi⟩ else 0
    apply Finset.card_le_card_of_injOn f'
    · intro i hi
      change i ∈ s at hi
      change f' i ∈ hv.toFinset
      simp only [f', dif_pos hi, Set.Finite.mem_toFinset]
      exact (hf ⟨i,hi⟩).1
    · intro i hi j hj hf'
      simp only [Finset.mem_coe] at hi hj
      simp only [f', dif_pos hi, dif_pos hj] at hf'
      by_contra hij
      have hqdist : dist (q i) (q j) < 1 := by
        calc dist (q i) (q j) ≤ dist (q i) (f ⟨i,hi⟩) + dist (q j) (f ⟨i,hi⟩) :=
              dist_triangle_right ..
             _ < 1 := by
               have h₁ := (hf ⟨i,hi⟩).2
               have h₂ := (hf ⟨j,hj⟩).2
               rw [←hf'] at h₂
               linarith
      dsimp [q] at hqdist
      rw [dist_smul₀, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
        dist_sub_right] at hqdist
      have := mul_le_mul_of_nonneg_left (hsep _ hi _ hj hij) (inv_nonneg.mpr hr.le)
      field_simp at this hqdist
      linarith
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]
private def unitVec (v : E) : E := ‖v‖⁻¹ • v
private lemma norm_unitVec_le (v : E) : ‖unitVec v‖ ≤ 1 := by
  by_cases h : ‖v‖ = 0
  · simp [unitVec, h]
  · rw [unitVec, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ h]
private lemma smul_unitVec (v : E) : ‖v‖ • unitVec v = v := by
  by_cases h : v = 0
  · simp [h, unitVec]
  · rw [unitVec, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h), one_smul]
private lemma estimate (v w : E) (h : ‖w‖ ≤ ‖v‖) :
    ‖v - w‖ ≤ ‖v‖ - ‖w‖ + ‖w‖ * dist (unitVec v) (unitVec w) := by
  have he : v-w = (‖v‖-‖w‖) • unitVec v + ‖w‖ • (unitVec v-unitVec w) := by
    rw [sub_smul, smul_sub, smul_unitVec, smul_unitVec]; abel
  calc ‖v-w‖ = ‖(‖v‖-‖w‖) • unitVec v + ‖w‖ • (unitVec v-unitVec w)‖ := congrArg norm he
       _ ≤ ‖(‖v‖-‖w‖) • unitVec v‖ + ‖‖w‖ • (unitVec v-unitVec w)‖ := norm_add_le ..
       _ ≤ _ := by
         rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ ‖w‖),
           Real.norm_of_nonneg (sub_nonneg.mpr h), dist_eq_norm_sub]
         gcongr
         exact (mul_le_mul_of_nonneg_left (norm_unitVec_le v) (sub_nonneg.mpr h)).trans_eq (mul_one _)
private lemma sep_unit_aux (v w : E) (R : ℝ) (_hrv : 2*R < ‖v‖) (hrw : 2*R < ‖w‖)
    (hwv : ‖w‖ ≤ ‖v‖) (hsep : ‖v‖ ≤ ‖v-w‖+R) : (1/2 : ℝ) ≤ dist (unitVec v) (unitVec w) := by
  by_contra! hn
  have h₁ := estimate v w hwv
  have h₂ := mul_le_mul_of_nonneg_left hn.le (norm_nonneg w)
  linarith
private lemma sep_unit (v w : E) (R : ℝ) (hrv : 2*R < ‖v‖) (hrw : 2*R < ‖w‖)
    (hsep : max ‖v‖ ‖w‖ ≤ ‖v-w‖+R) : (1/2 : ℝ) ≤ dist (unitVec v) (unitVec w) := by
  by_cases h : ‖w‖ ≤ ‖v‖
  · exact sep_unit_aux _ _ _ hrv hrw h ((le_max_left ..).trans hsep)
  · rw [dist_comm]
    apply sep_unit_aux _ _ _ hrw hrv (le_of_not_ge h)
    rw [norm_sub_rev]
    exact (le_max_right ..).trans hsep
theorem larger_balls (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] :
    ∃ K : ℕ, ∀ {ι : Type v} (s : Finset ι) (p : ι → E) (r : ι → ℝ) (a : E) (R : ℝ),
    0 < R → (∀ i ∈ s, R ≤ r i ∧ dist (p i) a ≤ R + r i) →
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → max (r i) (r j) ≤ dist (p i) (p j)) → s.card ≤ K := by
  classical
  obtain ⟨K,pack⟩ := packing E 2
  refine ⟨K+K, ?_⟩
  intro ι s p r a R hR hs hd
  let near := s.filter fun i => dist (p i) a ≤ 2*R
  let far := s.filter fun i => ¬ dist (p i) a ≤ 2*R
  have hn : near.card ≤ K := by
    apply pack near p a R hR
    · intro i hi; exact (Finset.mem_filter.mp hi).2
    · intro i hi j hj hij
      have h := hd i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hij
      exact (hs i (Finset.mem_filter.mp hi).1).1.trans ((le_max_left ..).trans h)
  have hf : far.card ≤ K := by
    apply pack far (fun i => unitVec (p i - a)) 0 (1/2) (by norm_num)
    · intro i hi; rw [dist_zero_right]; norm_num; exact norm_unitVec_le _
    · intro i hi j hj hij
      obtain ⟨hi₁, hi₂⟩ := Finset.mem_filter.mp hi
      obtain ⟨hj₁, hj₂⟩ := Finset.mem_filter.mp hj
      apply sep_unit _ _ R
      · exact lt_of_not_ge (by rwa [← dist_eq_norm_sub])
      · exact lt_of_not_ge (by rwa [← dist_eq_norm_sub])
      · rw [←dist_eq_norm_sub, ←dist_eq_norm_sub, ←dist_eq_norm_sub, dist_sub_right]
        have hp := hd i hi₁ j hj₁ hij
        obtain ⟨_, hi'⟩ := hs i hi₁
        obtain ⟨_, hj'⟩ := hs j hj₁
        exact max_le (by linarith [le_max_left (r i) (r j)])
          (by linarith [le_max_right (r i) (r j)])
  simpa only [near, far, Finset.card_filter_add_card_filter_not] using add_le_add hn hf
private lemma nearest {X : Type*} [MetricSpace X] (S : Finset X) (a : X) (L : ℕ)
    (hL : 2 ≤ L) (hLS : L ≤ S.card) :
    ∃ W : Finset X, ∃ r : ℝ, W ⊆ S ∧ W.card = L ∧ 0 < r ∧
      (∀ b ∈ W, dist b a ≤ r) ∧ ∀ b ∈ S, dist b a < r → b ∈ W := by
  classical
  obtain ⟨W, hW, hm⟩ := Finset.exists_min_image (S.powersetCard L)
    (fun T => ∑ p ∈ T, dist p a) (Finset.powersetCard_nonempty.mpr hLS)
  obtain ⟨hWS,hcard⟩ := Finset.mem_powersetCard.mp hW
  have hw : W.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x,hx,hmax⟩ := W.exists_max_image (fun p => dist p a) hw
  have hr : 0 < dist x a := by
    by_contra! hn
    have hle : W.card ≤ 1 := Finset.card_le_one.mpr fun b hb c hc => by
      have hb' : dist b a = 0 := le_antisymm ((hmax b hb).trans hn) dist_nonneg
      have hc' : dist c a = 0 := le_antisymm ((hmax c hc).trans hn) dist_nonneg
      exact (dist_eq_zero.mp hb').trans (dist_eq_zero.mp hc').symm
    omega
  refine ⟨W, dist x a, hWS, hcard, hr, hmax, ?_⟩
  intro b hb hba
  by_contra hn
  let T := insert b (W.erase x)
  have hbnot : b ∉ W.erase x := fun h => hn (Finset.mem_of_mem_erase h)
  have hT : T ∈ S.powersetCard L := by
    refine Finset.mem_powersetCard.mpr ⟨Finset.insert_subset hb ((Finset.erase_subset ..).trans hWS), ?_⟩
    change (insert b (W.erase x)).card = L
    rw [Finset.card_insert_of_notMem hbnot, Finset.card_erase_of_mem hx]; omega
  have hsum := hm T hT
  rw [show T = insert b (W.erase x) from rfl, Finset.sum_insert hbnot,
    ← W.sum_erase_add (fun p => dist p a) hx] at hsum
  linarith
private lemma cover_greedy {X : Type*} [MetricSpace X] (P : Finset X)
    (W : X → Finset X) (r : X → ℝ) (hr : ∀ a ∈ P, 0 < r a)
    (hnear : ∀ a ∈ P, ∀ b ∈ P, dist b a < r a → b ∈ W a) (S : Finset X) (hSP : S ⊆ P) :
    ∃ Q : Finset X, Q ⊆ S ∧ (∀ b ∈ S, ∃ a ∈ Q, b ∈ W a) ∧
      ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → max (r a) (r b) ≤ dist a b := by
  classical
  induction S using Finset.strongInductionOn
  rename_i S ih
  by_cases hs : S.Nonempty
  · obtain ⟨a,has,ham⟩ := S.exists_max_image r hs
    have hap := hSP has
    have hself : a ∈ W a := hnear a hap a hap (by simpa using hr a hap)
    let T := S \ W a
    have hT : T ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun he => by
      have ha : a ∈ T := he ▸ has
      exact (Finset.mem_sdiff.mp ha).2 hself⟩
    obtain ⟨Q,hQT,hcov,hsep⟩ := ih T hT (Finset.sdiff_subset.trans hSP)
    have hQS : Q ⊆ S := hQT.trans Finset.sdiff_subset
    refine ⟨insert a Q, Finset.insert_subset has hQS, ?_, ?_⟩
    · intro b hb
      by_cases h : b ∈ W a
      · exact ⟨a, Finset.mem_insert_self .., h⟩
      · obtain ⟨u, hu, hwu⟩ := hcov b (Finset.mem_sdiff.mpr ⟨hb,h⟩)
        exact ⟨u,Finset.mem_insert_of_mem hu,hwu⟩
    · have hax (b : X) (hb : b ∈ Q) : max (r a) (r b) ≤ dist a b := by
        rw [max_eq_left (ham _ (hQS hb)), dist_comm]
        exact le_of_not_gt fun h => (Finset.mem_sdiff.mp (hQT hb)).2 (hnear _ hap _ (hSP (hQS hb)) h)
      intro i hi j hj hij
      rcases Finset.mem_insert.mp hi with rfl|hiQ <;> rcases Finset.mem_insert.mp hj with rfl|hjQ
      · contradiction
      · exact hax _ hjQ
      · simpa only [max_comm (r i), dist_comm i] using hax _ hiQ
      · exact hsep _ hiQ _ hjQ hij
  · exact ⟨∅, by simp, by simp [Finset.not_nonempty_iff_eq_empty.mp hs], by simp⟩
structure Partition (P : Finset E) (L : ℕ) where
  centers : Finset E
  radius : E → ℝ
  owner : E → E
  centers_sub : centers ⊆ P
  owner_mem : ∀ p ∈ P, owner p ∈ centers
  radius_pos : ∀ c ∈ centers, 0 < radius c
  within : ∀ p ∈ P, dist p (owner p) ≤ radius (owner p)
  separated : ∀ c ∈ centers, ∀ c' ∈ centers, c ≠ c' →
    max (radius c) (radius c') ≤ dist c c'
  cell_card : by classical exact ∀ c ∈ centers, (P.filter (fun p => owner p = c)).card ≤ L
theorem partitions (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] :
    ∃ K : ℕ, ∀ (P : Finset E) (L : ℕ), 2 ≤ L → L ≤ P.card →
    ∃ A : Partition P L, A.centers.card * L ≤ K * P.card := by
  classical
  obtain ⟨K, area⟩ := larger_balls.{u,u} E
  refine ⟨K, ?_⟩
  intro P L hL hPL
  choose W r hw hc hr hfar hnear using fun a : E => nearest P a L hL hPL
  obtain ⟨Q,hQP,hcov,hsep⟩ := cover_greedy P W r (fun a _ => hr a) (fun a _ => hnear a) P Finset.Subset.rfl
  choose owner hQown hWown using fun p : P => hcov p p.2
  let o (p : E) := if hp : p ∈ P then owner ⟨p,hp⟩ else p
  have ho (p : E) (hp : p ∈ P) : o p = owner ⟨p,hp⟩ := dif_pos hp
  let A : Partition P L := {
    centers := Q
    radius := r
    owner := o
    centers_sub := hQP
    owner_mem := fun p hp => (ho _ hp) ▸ hQown _
    radius_pos := fun c _ => hr c
    within := fun p hp => (ho _ hp) ▸ hfar _ _ (hWown ⟨p,hp⟩)
    separated := hsep
    cell_card := by
      intro c _
      apply (Finset.card_le_card (t := W c) ?_).trans_eq (hc c)
      intro p hp
      obtain ⟨hpp,hpc⟩ := Finset.mem_filter.mp hp
      obtain rfl := hpc
      rw [ho p hpp]
      exact hWown ⟨p,hpp⟩ }
  refine ⟨A, ?_⟩
  change Q.card * L ≤ K * P.card
  have hsum : Q.card * L = ∑ b ∈ P, (Q.filter fun a => b ∈ W a).card := by
    calc
      _ = ∑ a ∈ Q, (P.filter fun b => b ∈ W a).card := by
        have hf (a : E) : (P.filter fun b => b ∈ W a) = W a := by
          ext b; simp only [Finset.mem_filter]; exact ⟨And.right, fun h => ⟨hw _ h,h⟩⟩
        simp [hf,hc]
      _ = _ := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun a b => b ∈ W a)
  rw [hsum]
  calc _ ≤ ∑ b ∈ P, K := Finset.sum_le_sum (fun b hb => ?_)
       _ = _ := by simp [Nat.mul_comm]
  let T := Q.filter fun a => b ∈ W a
  by_cases ht : T.Nonempty
  · obtain ⟨z,hz,hm⟩ := T.exists_min_image r ht
    apply area T id r b (r z) (hr _)
    · intro i hi
      obtain ⟨hiQ, hbw⟩ := Finset.mem_filter.mp hi
      obtain hfar' := hfar i b hbw
      simp only [id_eq, dist_comm i b]
      exact ⟨hm i hi, by linarith [hr z]⟩
    · intro i hi j hj hij
      exact hsep i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hij
  · change T.card ≤ K
    simp [Finset.not_nonempty_iff_eq_empty.mp ht]
theorem partition_overlay (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] :
    ∃ K : ℕ, ∀ {P P' : Finset E} {L L' : ℕ} (A : Partition P L) (B : Partition P' L')
      (g : E → E), Isometry g → ∀ H : Finset (E × E),
      (∀ h ∈ H, ∃ x ∈ P, g x ∈ P' ∧ A.owner x = h.1 ∧ B.owner (g x) = h.2) →
      H.card ≤ K * (A.centers.card + B.centers.card) := by
  classical
  obtain ⟨K, hK⟩ := larger_balls.{u,u} E
  refine ⟨K, ?_⟩
  intro P P' L L' A B g hg H hex
  have hbase {a b : E} (h : (a,b) ∈ H) : a ∈ A.centers ∧ b ∈ B.centers ∧
      dist (g a) b ≤ A.radius a + B.radius b := by
    obtain ⟨x,hx,hx',rfl,rfl⟩ := hex _ h
    refine ⟨A.owner_mem x hx,B.owner_mem _ hx', ?_⟩
    calc
      _ ≤ dist (g (A.owner x)) (g x) + dist (g x) (B.owner (g x)) := dist_triangle ..
      _ ≤ _ := by rw [hg.dist_eq, dist_comm (A.owner x)]; gcongr
                  · exact A.within _ hx
                  · exact B.within _ hx'
  let Left := H.filter fun p => A.radius p.1 ≤ B.radius p.2
  let Right := H.filter fun p => ¬ A.radius p.1 ≤ B.radius p.2
  have hL : Left.card ≤ A.centers.card * K := by
    rw [Finset.card_eq_sum_card_fiberwise (t := A.centers) (f := Prod.fst)
      (fun p hp => (hbase (Finset.mem_filter.mp hp).1).1)]
    calc
      _ ≤ ∑ _ ∈ A.centers, K := Finset.sum_le_sum (fun i hi => ?_)
      _ = _ := by simp
    let F := Left.filter fun p => p.1 = i
    have hF : Set.InjOn Prod.snd (F : Set (E × E)) := by
      rintro ⟨a,b⟩ hp ⟨a',b'⟩ hp' hb
      exact Prod.ext ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hp').2.symm) hb
    rw [← Finset.card_image_of_injOn hF]
    have hh (j : E) (hj : j ∈ F.image Prod.snd) : (i,j) ∈ H ∧ A.radius i ≤ B.radius j := by
      obtain ⟨⟨i',j⟩,hp,rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨hp',rfl⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mp hp'
    apply hK (F.image Prod.snd) id B.radius (g i) (A.radius i) (A.radius_pos _ hi)
    · intro j hj
      obtain ⟨hp,hr⟩ := hh _ hj
      exact ⟨hr, (dist_comm j (g i)) ▸ (hbase hp).2.2⟩
    · intro j hj k hk hne
      exact B.separated _ (hbase (hh _ hj).1).2.1 _ (hbase (hh _ hk).1).2.1 hne
  have hR : Right.card ≤ B.centers.card * K := by
    rw [Finset.card_eq_sum_card_fiberwise (t := B.centers) (f := Prod.snd)
      (fun p hp => (hbase (Finset.mem_filter.mp hp).1).2.1)]
    calc
      _ ≤ ∑ _ ∈ B.centers, K := Finset.sum_le_sum (fun i hi => ?_)
      _ = _ := by simp
    let F := Right.filter fun p => p.2 = i
    have hF : Set.InjOn Prod.fst (F : Set (E × E)) := by
      rintro ⟨a,b⟩ hp ⟨a',b'⟩ hp' ha
      exact Prod.ext ha ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hp').2.symm)
    rw [← Finset.card_image_of_injOn hF]
    have hh (j : E) (hj : j ∈ F.image Prod.fst) : (j,i) ∈ H ∧ ¬ A.radius j ≤ B.radius i := by
      obtain ⟨⟨j,i'⟩,hp,rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨hp',rfl⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mp hp'
    apply hK (F.image Prod.fst) g A.radius i (B.radius i) (B.radius_pos _ hi)
    · intro j hj
      obtain ⟨hp,hr⟩ := hh _ hj
      exact ⟨le_of_not_ge hr, (hbase hp).2.2.trans_eq (add_comm ..)⟩
    · intro j hj k hk hne
      rw [hg.dist_eq]
      exact A.separated _ (hbase (hh _ hj).1).1 _ (hbase (hh _ hk).1).1 hne
  have hsum : Left.card + Right.card = H.card := Finset.card_filter_add_card_filter_not ..
  rw [← hsum, Nat.mul_add, Nat.mul_comm K, Nat.mul_comm K]
  exact add_le_add hL hR
end
end Erdos1083.FatOverlay
end File_FatOverlay

section File_ColoredLocalization
/-  # Geometry-compatible coloring of finite point clouds and localization of motion estimates -/
namespace Erdos1083.ColoredLocalization
open Finset
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E : Type*} [NormedAddCommGroup E]
def mass (f : E → E) (S T : Finset E) : ℕ := (S.filter fun x => f x ∈ T).card
variable {P : Finset E} {L : ℕ}
def cell (A : FatOverlay.Partition P L) (c : E) : Finset E := P.filter (fun x => A.owner x = c)
def pieces (A : FatOverlay.Partition P L) (F : ∀ c, Finpartition (cell A c)) :
    Finset (E × Finset E) := A.centers.biUnion fun c => (F c).parts.image (Prod.mk c)
lemma mem_pieces {A : FatOverlay.Partition P L} {F : ∀ c, Finpartition (cell A c)} {i : E × Finset E} :
    i ∈ pieces A F ↔ i.1 ∈ A.centers ∧ i.2 ∈ (F i.1).parts := by
  rcases i with ⟨c,T⟩
  simp [pieces]
private def index (A : FatOverlay.Partition P L) (F : ∀ c, Finpartition (cell A c)) (x : E) : E × Finset E :=
  (A.owner x,(F (A.owner x)).part x)
private lemma index_mem {A : FatOverlay.Partition P L} {F : ∀ c, Finpartition (cell A c)}
    {x : E} (hx : x ∈ P) : index A F x ∈ pieces A F :=
  mem_pieces.mpr ⟨A.owner_mem _ hx,(F _).part_mem.mpr (mem_filter.mpr ⟨hx,rfl⟩)⟩
private lemma mem_part_index {A : FatOverlay.Partition P L} {F : ∀ c, Finpartition (cell A c)}
    {x : E} (hx : x ∈ P) : x ∈ (index A F x).2 := (F _).mem_part (mem_filter.mpr ⟨hx,rfl⟩)
private lemma mem_piece_iff {A : FatOverlay.Partition P L} {F : ∀ c, Finpartition (cell A c)}
    {i : E × Finset E} (hi : i ∈ pieces A F) (x : E) :
    x ∈ i.2 ↔ x ∈ P ∧ index A F x = i := by
  rcases i with ⟨c,T⟩
  obtain ⟨_,hi'⟩ := mem_pieces.mp hi
  constructor
  · intro hx
    obtain ⟨hxP,he⟩ := mem_filter.mp ((F c).le hi' hx)
    exact ⟨hxP, by dsimp only [index]; rw [he, (F c).part_eq_of_mem hi' hx]⟩
  · rintro ⟨hP,he⟩
    rw [← he]
    exact mem_part_index hP
theorem sum_piece_card (A : FatOverlay.Partition P L) (F : ∀ c, Finpartition (cell A c)) :
    ∑ i ∈ pieces A F, i.2.card = P.card := by
  rw [card_eq_sum_card_fiberwise (s:=P) (t:=pieces A F) (f:=index A F) (fun x hx => index_mem hx)]
  apply sum_congr rfl
  intro i hi
  congr 1
  ext x
  simp only [mem_filter, mem_piece_iff hi]
theorem sum_matches (A : FatOverlay.Partition P L) (F : ∀ c, Finpartition (cell A c)) (f : E → E) :
    ∑ k ∈ (pieces A F) ×ˢ (pieces A F), mass f k.1.2 k.2.2 = mass f P P := by
  let R := P.filter (fun x => f x ∈ P)
  let J := pieces A F ×ˢ pieces A F
  let j (x : E) := (index A F x, index A F (f x))
  have hm : ∀ x ∈ R, j x ∈ J := fun x hx =>
    mem_product.mpr ⟨index_mem (mem_filter.mp hx).1,index_mem (mem_filter.mp hx).2⟩
  change _ = R.card
  rw [card_eq_sum_card_fiberwise (s:=R) (t:=J) (f:=j) hm]
  apply sum_congr rfl
  intro k hk
  obtain ⟨h₁,h₂⟩ := mem_product.mp hk
  dsimp only [mass]
  congr 1
  ext x
  simp only [R, j, mem_filter, mem_piece_iff h₁, mem_piece_iff h₂]
  aesop
theorem active_bound [NormedSpace ℝ E] [ProperSpace E] : ∃ K : ℕ, ∀ {S : Finset E} {l q : ℕ}
    (A : FatOverlay.Partition S l) (F : ∀ c, Finpartition (cell A c)),
    (∀ c ∈ A.centers, (F c).parts.card ≤ q) → ∀ f : E → E, Isometry f →
    (((pieces A F) ×ˢ (pieces A F)).filter (fun k => 0 < mass f k.1.2 k.2.2)).card ≤
      K * A.centers.card * q^2 := by
  obtain ⟨K,hK⟩ := FatOverlay.partition_overlay E
  refine ⟨2*K,?_⟩
  intro S l q A F hq f hf
  let I := pieces A F
  let J := (I ×ˢ I).filter (fun k => 0 < mass f k.1.2 k.2.2)
  let p (k : (E × Finset E) × (E × Finset E)) := (k.1.1,k.2.1)
  have hmem {k} (hk : k ∈ J) : k.1.1 ∈ A.centers ∧ k.2.1 ∈ A.centers ∧
      k.1.2 ∈ (F k.1.1).parts ∧ k.2.2 ∈ (F k.2.1).parts := by
    obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp hk).1
    exact ⟨(mem_pieces.mp h₁).1,(mem_pieces.mp h₂).1,(mem_pieces.mp h₁).2,(mem_pieces.mp h₂).2⟩
  have ho : (J.image p).card ≤ K * (A.centers.card+A.centers.card) := by
    apply hK A A f hf
    intro i hi
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
    obtain ⟨x,hx⟩ := card_pos.mp (mem_filter.mp hk).2
    obtain ⟨_,_,h₁,h₂⟩ := hmem hk
    obtain ⟨hx₁,he₁⟩ := mem_filter.mp ((F _).le h₁ (mem_filter.mp hx).1)
    obtain ⟨hx₂,he₂⟩ := mem_filter.mp ((F _).le h₂ (mem_filter.mp hx).2)
    exact ⟨x,hx₁,hx₂,he₁,he₂⟩
  have hsingle (i : E × E) (hi : i ∈ J.image p) : (J.filter fun k => p k = i).card ≤ q^2 := by
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
    obtain ⟨ha,hb,_,_⟩ := hmem hk
    let S' := J.filter fun k' => p k' = p k
    let g (k' : (E × Finset E) × (E × Finset E)) := (k'.1.2,k'.2.2)
    have hsub : S'.image g ⊆ (F k.1.1).parts ×ˢ (F k.2.1).parts := by
      intro w hw
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hw
      obtain ⟨ha,he⟩ := mem_filter.mp ha
      obtain ⟨_,_,h₁,h₂⟩ := hmem ha
      obtain ⟨he₁,he₂⟩ := Prod.mk.inj he
      rw [← he₁,← he₂]
      exact mem_product.mpr ⟨h₁,h₂⟩
    have hinj : Set.InjOn g S' := by
      intro a ha b hb he
      have hp := (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
      obtain ⟨he₁,he₂⟩ := Prod.mk.inj he
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj hp
      exact Prod.ext (Prod.ext h₁ he₁) (Prod.ext h₂ he₂)
    change S'.card ≤ _
    rw [←card_image_of_injOn hinj]
    exact (card_le_card hsub).trans (by rw [card_product, sq]; gcongr <;> apply hq <;> assumption)
  change J.card ≤ _
  calc J.card = _ := card_eq_sum_card_image p J
       _ ≤ ∑ _ ∈ J.image p, q^2 := sum_le_sum hsingle
       _ ≤ _ := by simp only [sum_const,nsmul_eq_mul]; nlinarith [Nat.mul_le_mul_right (q^2) ho]
def richMass {γ : Type*} (G : Finset γ) (f : γ → E → E) (S T : Finset E) (u : ℝ) : ℝ :=
  ∑ g ∈ G with u ≤ (mass (f g) S T : ℝ), (mass (f g) S T : ℝ)
theorem transpose {γ : Type*} (G : Finset γ) (f : γ → E → E) (A : FatOverlay.Partition P L)
    (F : ∀ c, Finpartition (cell A c)) {r J u z : ℝ} (hu : 0 ≤ u)
    (hrich : ∀ g ∈ G, r ≤ (mass (f g) P P : ℝ))
    (hactive : ∀ g ∈ G,
      ((((pieces A F) ×ˢ (pieces A F)).filter fun k => 0 < mass (f g) k.1.2 k.2.2).card : ℝ) ≤ J)
    (hlight : 2*J*u ≤ r)
    (hlocal : ∀ i ∈ pieces A F, ∀ j ∈ pieces A F, richMass G f i.2 j.2 u ≤ z*(i.2.card*j.2.card)) :
    (G.card:ℝ)*r ≤ 2*z*(P.card:ℝ)^2 := by
  let I := pieces A F
  let C := I ×ˢ I
  let w (g : γ) (k : (E × Finset E) × (E × Finset E)) := mass (f g) k.1.2 k.2.2
  let h (g : γ) (k : (E × Finset E) × (E × Finset E)) : ℝ := if u ≤ (w g k : ℝ) then (w g k : ℝ) else 0
  have hlow (g) (hg : g ∈ G) : r ≤ 2 * ∑ k ∈ C, h g k := by
    have hs : ∑ k ∈ C, (w g k : ℝ) ≤ (∑ k ∈ C,h g k) + ∑ k ∈ C, if 0 < w g k then u else 0 := by
      rw [←sum_add_distrib]
      apply sum_le_sum
      intro i _
      dsimp only [h]
      by_cases hz : w g i = 0
      · simp [hz]
      · simp only [Nat.pos_of_ne_zero hz, if_true]
        split_ifs <;> linarith
    have hsum : ∑ k ∈ C, (w g k : ℝ) = mass (f g) P P := by exact_mod_cast sum_matches A F (f g)
    rw [hsum, ← sum_filter (fun k => 0 < w g k), sum_const, nsmul_eq_mul] at hs
    have hJ := mul_le_mul_of_nonneg_right (hactive g hg) hu
    change (((C.filter fun k => 0 < w g k).card:ℝ)*u) ≤ J*u at hJ
    linarith [hrich g hg]
  have hsize : (∑ i ∈ I, (i.2.card:ℝ)) = P.card := by exact_mod_cast sum_piece_card A F
  calc
    _ = ∑ _ ∈ G, r := by simp
    _ ≤ ∑ g ∈ G, 2 * ∑ k ∈ C,h g k := sum_le_sum hlow
    _ = 2 * ∑ k ∈ C, ∑ g ∈ G,h g k := by rw [←mul_sum, sum_comm]
    _ ≤ 2 * ∑ k ∈ C, z*((k.1.2.card:ℝ)*k.2.2.card) := by
      gcongr 1
      apply sum_le_sum
      intro k hk
      obtain ⟨hi,hj⟩ := mem_product.mp hk
      simpa only [richMass,h,w,sum_filter] using hlocal _ hi _ hj
    _ = _ := by
      rw [←mul_sum, sum_product]; dsimp only
      rw [←sum_mul_sum, hsize]; ring
theorem localize (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] :
    ∃ H : ℕ, 1 ≤ H ∧ ∀ {γ : Type*} (G : Finset γ) (f : γ → E → E) (P : Finset E) (l q : ℕ)
      (Good : Finset E → Prop) (u z r : ℝ), 2 ≤ l → l ≤ P.card → 0 ≤ u →
      (∀ g ∈ G, Isometry (f g)) → (∀ g ∈ G, r ≤ (mass (f g) P P:ℝ)) →
      (∀ S ⊆ P, S.card ≤ l → ∃ π : Finpartition S, π.parts.card ≤ q ∧ ∀ X ∈ π.parts, Good X) →
      (∀ X ⊆ P, Good X → ∀ Y ⊆ P, Good Y → richMass G f X Y u ≤ z*(X.card*Y.card)) →
      2*(H:ℝ)*(P.card:ℝ)*(q:ℝ)^2*u ≤ r*l →
      (G.card:ℝ)*r ≤ 2*z*(P.card:ℝ)^2 := by
  obtain ⟨K₁,hpart⟩ := FatOverlay.partitions E
  obtain ⟨K₂,hover⟩ := active_bound (E:=E)
  refine ⟨max 1 (K₂*K₁),le_max_left ..,?_⟩
  intro γ G f P l q Good u z r hl hlP hu hf hrich hcolor hlocal hlight
  obtain ⟨A,hA⟩ := hpart P l hl hlP
  have hcell (c : E) : (cell A c).card ≤ l := by
    by_cases hc : c ∈ A.centers
    · exact A.cell_card _ hc
    · have : cell A c = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => by
        obtain ⟨hxP,he⟩ := mem_filter.mp hx
        exact hc (he ▸ A.owner_mem x hxP)
      simp [this]
  choose F hq hgood using fun c => hcolor (cell A c) (filter_subset ..) (hcell c)
  apply transpose G f A F hu hrich (J:=(K₂:ℝ)*A.centers.card*(q:ℝ)^2)
  · intro g hg
    exact_mod_cast hover A F (fun c _ => hq c) (f g) (hf g hg)
  · have hlpos : (0:ℝ)<l := by exact_mod_cast (show 0<l by omega)
    have ha : (A.centers.card:ℝ)*l ≤ K₁*P.card := by exact_mod_cast hA
    have hK : (K₂:ℝ)*K₁ ≤ (max 1 (K₂*K₁):ℕ) := by exact_mod_cast (le_max_right 1 _)
    apply (le_of_mul_le_mul_right _ hlpos)
    calc 2 * ((K₂:ℝ)*A.centers.card*(q:ℝ)^2)*u*l = 2*(K₂:ℝ)*(A.centers.card*l)*q^2*u := by ring
         _ ≤ 2*(K₂:ℝ)*(K₁*P.card)*q^2*u := by gcongr
         _ = 2*((K₂:ℝ)*K₁)*P.card*q^2*u := by ring
         _ ≤ 2*(max 1 (K₂*K₁):ℕ)*P.card*q^2*u := by gcongr
         _ ≤ _ := hlight
  · intro i hi j hj
    obtain ⟨_,hi'⟩ := mem_pieces.mp hi
    obtain ⟨_,hj'⟩ := mem_pieces.mp hj
    exact hlocal i.2 (((F _).le hi').trans (filter_subset ..)) (hgood _ _ hi')
      j.2 (((F _).le hj').trans (filter_subset ..)) (hgood _ _ hj')
end
end Erdos1083.ColoredLocalization
end File_ColoredLocalization

section File_MotionOverlayCount
/-  # Finite aggregation of local incidence bounds for rich motions -/
namespace Erdos1083.Overlay
structure ScaleBounds (n r K L b D : ℝ) : Prop where
  one_le_b : 1 ≤ b
  one_le_D : 1 ≤ D
  one_le_local_size : 1 ≤ L / b
  cap_le_n : L ≤ n
  local_degree : (L / b)^2 = D^3
  curve_budget : K^2 * n ^ ((1 : ℝ)/2) ≤ b * D
  threshold : r * L = K * n * b^2 * D
  global_budget : n^2 * r * D ≤ K^2 * n ^ ((10 : ℝ)/3)
private theorem scales_aux {p K r : ℝ} (hp : 1 ≤ p) (hK : 1 ≤ K) (hKp : K ≤ p)
    (hlo : K * p^8 ≤ r) (hhi : r ≤ p^12) :
    ∃ L b y : ℝ, 1 ≤ b ∧ 1 ≤ y ∧ L = b * y^3 ∧ L ≤ p^12 ∧
      K^2 * p^6 ≤ b * y^2 ∧ r * L = K * p^12 * b^2 * y^2 ∧
      (p^12)^2 * r * y^2 ≤ K^2 * p^40 := by
  have hp0 : 0 < p := by linarith
  have hK0 : 0 < K := by linarith
  have hr0 : 0 < r := (show 0 < K * p^8 by positivity).trans_le hlo
  have hp12 : 0 < p^12 := by positivity
  let q := max (p^3) (p^12 / r)
  have hqp : p^3 ≤ q := le_max_left _ _
  have hqr : p^12 / r ≤ q := le_max_right _ _
  have hq0 : 0 < q := (by positivity : 0 < p^3).trans_le hqp
  have hqquad : K * q ≤ p^4 := by
    rcases max_choice (p^3) (p^12/r) with e | e
    · change q = p^3 at e
      rw [e, pow_succ _ 3, mul_comm]
      gcongr
    · change q = p^12/r at e
      rw [e, ← mul_div_assoc]
      apply (div_le_iff₀ hr0).2
      calc
        K * p^12 = p^4 * (K * p^8) := by ring
        _ ≤ p^4 * r := by gcongr
  let v := r * q / p^12
  have hv : 1 ≤ v := by
    apply (one_le_div hp12).2
    simpa [mul_comm] using (div_le_iff₀ hr0).mp hqr
  have hvpos : 0 < v := by linarith
  let t := v ^ ((1:ℝ)/3)
  have ht : 1 ≤ t := Real.one_le_rpow hv (by norm_num)
  have htpos : 0 < t := by linarith
  have ht3 : t^3 = v := by
    dsimp only [t]; rw [← Real.rpow_mul_natCast hvpos.le]; norm_num
  have htupper : t ≤ p := by
    apply le_of_pow_le_pow_left₀ (by norm_num : (3:ℕ) ≠ 0) hp0.le
    rw [ht3]
    rcases max_choice (p^3) (p^12/r) with e | e
    · change q = p^3 at e
      change r * q / p^12 ≤ p^3
      apply (div_le_iff₀ hp12).2
      rw [e, mul_comm r]
      gcongr
    · change q = p^12/r at e
      change r * q / p^12 ≤ p^3
      rw [e, mul_div_cancel₀ _ hr0.ne', div_self hp12.ne']
      exact one_le_pow₀ hp
  have hqt : q * t ≤ p^4 := by
    rcases max_choice (p^3) (p^12/r) with e | e
    · change q = p^3 at e
      rw [e, pow_succ _ 3]
      gcongr
    · change q = p^12/r at e
      have ht1 : t = 1 := by
        dsimp [t, v]
        rw [e, mul_div_cancel₀ _ hr0.ne', div_self hp12.ne', Real.one_rpow]
      rw [ht1, mul_one]
      exact (le_mul_of_one_le_left hq0.le hK).trans hqquad
  let y := K * q / t
  have hy : 1 ≤ y := by
    apply (one_le_div htpos).2
    have hppow : p ≤ p^3 := by simpa only [pow_one] using pow_le_pow_right₀ hp (by decide : 1 ≤ 3)
    exact htupper.trans (hppow.trans (hqp.trans (le_mul_of_one_le_left hq0.le hK)))
  have hL : t^2 * y^3 = (K*q)^3 / t := by dsimp only [y]; field_simp
  have hD : t^2 * y^2 = K^2 * q^2 := by dsimp only [y]; field_simp
  have hvr : r * q = p^12 * t^3 := by
    rw [ht3]; dsimp [v]; field_simp
  refine ⟨t^2 * y^3, t^2, y, one_le_pow₀ ht, hy, rfl, ?_, ?_, ?_, ?_⟩
  · rw [hL]
    calc (K*q)^3 / t ≤ (K*q)^3 := div_le_self (by positivity) ht
         _ ≤ (p^4)^3 := pow_le_pow_left₀ (by positivity) hqquad 3
         _ = p^12 := by ring
  · rw [hD]
    calc K^2 * p^6 = K^2 * (p^3)^2 := by ring
         _ ≤ K^2 * q^2 := by gcongr
  · rw [hL]
    dsimp only [y]
    field_simp
    simpa only [mul_comm (p^12)] using hvr
  · calc
      (p^12)^2 * r * y^2 = K^2 * (p^12)^3 * (q*t) := by
        dsimp only [y]
        field_simp
        exact hvr
      _ ≤ K^2 * (p^12)^3 * p^4 := by gcongr
      _ = K^2 * p^40 := by ring
theorem exists_scales {n r K : ℝ} (hn : 1 ≤ n) (hK : 1 ≤ K)
    (hKhi : K ≤ n ^ ((1:ℝ)/12)) (hrlo : K * n ^ ((2:ℝ)/3) ≤ r) (hrhi : r ≤ n) :
    ∃ L b D : ℝ, ScaleBounds n r K L b D := by
  let p := n ^ ((1:ℝ)/12)
  have hn0 : 0 ≤ n := by linarith
  have hp : 1 ≤ p := Real.one_le_rpow hn (by norm_num)
  have he (j : ℕ) : p^j = n ^ (((1:ℝ)/12) * j) :=
    (Real.rpow_mul_natCast hn0 _ _).symm
  have h12 : p^12 = n := by norm_num [he]
  have h8 : p^8 = n ^ ((2:ℝ)/3) := by norm_num [he]
  have h6 : p^6 = n ^ ((1:ℝ)/2) := by norm_num [he]
  have h40 : p^40 = n ^ ((10:ℝ)/3) := by norm_num [he]
  obtain ⟨L,b,y,hb,hy,hyL,hLn,hBD,hthreshold,hbudget⟩ := scales_aux (r := r) hp hK hKhi
    (by simpa only [h8] using hrlo) (by simpa only [h12] using hrhi)
  have hbpos : 0 < b := by linarith
  have hLdiv : L/b = y^3 := by rw [hyL]; field_simp
  refine ⟨L,b,y^2,hb,one_le_pow₀ hy,?_,?_,?_,?_,?_,?_⟩
  · rw [hLdiv]; exact one_le_pow₀ hy
  · simpa only [h12] using hLn
  · rw [hLdiv]; ring
  · simpa only [h6] using hBD
  · simpa only [h12] using hthreshold
  · simpa only [h12, h40] using hbudget
theorem ScaleBounds.surface_budget {n r K L b D : ℝ} (h : ScaleBounds n r K L b D) :
    L ≤ b * D^2 := by
  have hb : 0 < b := lt_of_lt_of_le zero_lt_one h.one_le_b
  have hD : 0 ≤ D := zero_le_one.trans h.one_le_D
  have hy : (L/b)^2 ≤ (D^2)^2 := by
    rw [h.local_degree, ← pow_mul]
    exact pow_le_pow_right₀ h.one_le_D (by decide)
  have hdiv := le_of_pow_le_pow_left₀ (by norm_num : (2:ℕ) ≠ 0) (sq_nonneg D) hy
  simpa only [mul_comm] using (div_le_iff₀ hb).1 hdiv
end Erdos1083.Overlay
end File_MotionOverlayCount

section File_MomentDyadic
/-  Converting a weak quadratic bound at all richnesses into the corresponding -/
namespace Erdos1083.MomentDyadic
open Finset
open scoped BigOperators
theorem sum_sq_le {γ : Type*} (G : Finset γ) (w : γ → ℕ) (n : ℕ) (t M : ℝ)
    (ht : 0 < t) (hM : 0 ≤ M) (hw : ∀ g ∈ G, w g ≤ n)
    (hweak : ∀ S ⊆ G, ∀ r : ℝ, t ≤ r → r ≤ n → (∀ g ∈ S, r ≤ (w g:ℝ)) →
      (S.card:ℝ)*r^2 ≤ M) :
    (∑ g ∈ G with t ≤ (w g:ℝ), (w g:ℝ)^2) ≤ (n.log2+1:ℝ)*(4*M) := by
  classical
  let S := G.filter fun g => t ≤ (w g:ℝ)
  let f (g : γ) := (w g).log2
  let J := range (n.log2+1)
  have hpos (g) (hg : g ∈ S) : 0 < w g := by
    have h := ht.trans_le (mem_filter.mp hg).2
    exact_mod_cast h
  have him : ∀ g ∈ S, f g ∈ J := by
    intro g hg
    have hg0 := hpos g hg
    have hgn := hw _ (mem_filter.mp hg).1
    have hpow := Nat.log2_self_le hg0.ne'
    have := (Nat.le_log2 (show n ≠ 0 by omega)).mpr (hpow.trans hgn)
    exact mem_range.mpr (Nat.lt_succ_of_le this)
  have hb (i : ℕ) (_hi : i ∈ J) : (∑ g ∈ S with f g = i, (w g:ℝ)^2) ≤ 4*M := by
    let U := S.filter fun g => f g = i
    change (∑ g ∈ U, _) ≤ _
    by_cases hU : U.Nonempty
    · let r := max t ((2:ℝ)^i)
      have hr (g) (hg : g ∈ U) : r ≤ (w g:ℝ) := by
        obtain ⟨hg',hi'⟩ := mem_filter.mp hg
        apply max_le (mem_filter.mp hg').2
        simpa only [←hi',f,Nat.cast_pow,Nat.cast_ofNat] using
          (show ((2^(w g).log2 : ℕ):ℝ) ≤ w g by exact_mod_cast Nat.log2_self_le (hpos _ hg').ne')
      have hhi (g) (hg : g ∈ U) : (w g:ℝ) ≤ 2*r := by
        obtain ⟨_,hi'⟩ := mem_filter.mp hg
        have hp : (w g:ℝ) < 2*((2:ℝ)^i) := by
          rw [←hi', mul_comm (2:ℝ),←pow_succ]
          exact_mod_cast (Nat.lt_log2_self (n:=w g))
        linarith [le_max_right t ((2:ℝ)^i)]
      obtain ⟨g₀,h₀⟩ := hU
      have hsub : U ⊆ G := (filter_subset ..).trans (filter_subset ..)
      have hrn := (hr _ h₀).trans (by exact_mod_cast hw _ (hsub h₀) : (w g₀:ℝ) ≤ n)
      have hbound := hweak U hsub r (le_max_left ..) hrn hr
      calc _ ≤ ∑ _ ∈ U, (2*r)^2 := sum_le_sum (fun g hg => by
              apply pow_le_pow_left₀ (by positivity) (hhi _ hg))
           _ = 4*((U.card:ℝ)*r^2) := by simp; ring
           _ ≤ _ := by linarith
    · rw [not_nonempty_iff_eq_empty.mp hU]; simp [hM]
  change (∑ g ∈ S, _) ≤ _
  calc
    _ = ∑ i ∈ J, ∑ g ∈ S with f g = i,(w g:ℝ)^2 := (sum_fiberwise_of_maps_to him _).symm
    _ ≤ ∑ _ ∈ J,4*M := sum_le_sum hb
    _ = _ := by simp [J]
end Erdos1083.MomentDyadic
end File_MomentDyadic

section File_MotionMoment3
/-  # Quadratic moment of rich motions after physical-curve clipping -/
namespace Erdos1083.MotionMoment3
open Finset ColoredLocalization
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E γ : Type*}
def Packets (P : Finset E) (I : ℕ → Finset E → Prop) (B : ℝ) (c : ℕ) : Prop :=
  ∀ (D k m : ℕ), 0 < D → 0 < k → 0 < m → B ≤ (k:ℝ)*D →
    ∀ S ⊆ P, S.card ≤ 2*k*D^2 → ∃ π : Finpartition S,
      π.parts.card ≤ c*k + S.card/m ∧ ∀ X ∈ π.parts, X.card ≤ m ∧ I D X
def LocalEstimate (P : Finset E) (I : ℕ → Finset E → Prop) (G : Finset γ) (f : γ → E → E)
    (a z : ℝ) : Prop := ∀ (D : ℕ), 0 < D → ∀ X ⊆ P, I D X → X.card^2 ≤ D^3 →
    ∀ Y ⊆ P, I D Y → Y.card^2 ≤ D^3 → richMass G f X Y (a*D) ≤ (z*D)*(X.card*Y.card)
private theorem localEstimate_mono {P : Finset E} {I : ℕ → Finset E → Prop}
    {G S : Finset γ} {f : γ → E → E} {a z : ℝ} (h : LocalEstimate P I G f a z) (hs : S ⊆ G) :
    LocalEstimate P I S f a z := by
  intro D hD X hXP hiX hcX Y hYP hiY hcY
  apply le_trans _ (h D hD X hXP hiX hcX Y hYP hiY hcY)
  exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hs) (fun _ _ _ => Nat.cast_nonneg _)
theorem high_moment (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] :
    ∃ H : ℕ, 1 ≤ H ∧ ∀ {γ : Type*} (G : Finset γ) (f : γ → E → E) (P : Finset E)
      (I : ℕ → Finset E → Prop) (c : ℕ) (B K a z : ℝ),
      2 ≤ P.card → (∀ g ∈ G, Isometry (f g)) →
      0 ≤ a → 0 ≤ z → 1 ≤ K → 4*(H:ℝ)*a*(2*(c:ℝ)+4)^2 ≤ K →
      K ≤ (P.card:ℝ)^((1:ℝ)/12) → B ≤ K^2*(P.card:ℝ)^((1:ℝ)/2) →
      Packets P I B c → LocalEstimate P I G f a z →
      (∑ g ∈ G with K*(P.card:ℝ)^((2:ℝ)/3) ≤ (mass (f g) P P:ℝ), (mass (f g) P P:ℝ)^2) ≤
        (P.card.log2+1:ℝ)*(16*z*K^2*(P.card:ℝ)^((10:ℝ)/3)) := by
  obtain ⟨H,hH,hglobal⟩ := localize E
  refine ⟨H,hH,?_⟩
  intro γ G f P I c B K a z hn hf ha hz hK hKc hKhi hB hP hM
  let n := (P.card:ℝ)
  have hn1 : 1 ≤ n := by dsimp only [n]; exact_mod_cast (show 1≤P.card by omega)
  have hn0 : 0 < n := by linarith
  have hK0 : 0 < K := by linarith
  have ht : 0 < K*n^((2:ℝ)/3) := by positivity
  let M := 4*z*K^2*n^((10:ℝ)/3)
  have hbound := MomentDyadic.sum_sq_le G (fun g => mass (f g) P P) P.card (K*n^((2:ℝ)/3)) M ht
    (by dsimp only [M]; positivity) (fun _ _ => card_le_card (filter_subset ..))
  have hweak (S : Finset γ) (hS : S ⊆ G) (r : ℝ) (hr : K*n^((2:ℝ)/3) ≤ r) (hrn : r ≤ n)
      (hrich : ∀ g ∈ S, r ≤ (mass (f g) P P:ℝ)) : (S.card:ℝ)*r^2 ≤ M := by
    have hr0 := ht.trans_le hr
    obtain ⟨L,b,D,h⟩ := Overlay.exists_scales hn1 hK hKhi hr hrn
    have hD := h.one_le_D
    have hb := h.one_le_b
    have hb0 : 0 < b := by linarith
    have hD0 : 0 < D := by linarith
    have ht1 : 1 ≤ L/b := h.one_le_local_size
    have hbL : b ≤ L := (one_le_div hb0).mp ht1
    have hL1 := hb.trans hbL
    let l := max 2 ⌈L⌉₊
    let k := ⌈b⌉₊
    let d := ⌈D⌉₊
    let m := ⌊L/b⌋₊
    let q := c*k + l/m
    have hl : 2 ≤ l := le_max_left ..
    have hln : l ≤ P.card := max_le hn (Nat.ceil_le.mpr h.cap_le_n)
    have hL : L ≤ (l:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 ⌈L⌉₊)
    have hlL : (l:ℝ) ≤ 2*L := by
      dsimp only [l]; rw [Nat.cast_max]; apply max_le
      · norm_num; linarith
      · exact Nat.ceil_le_two_mul (by linarith)
    have hk : b ≤ (k:ℝ) := Nat.le_ceil _
    have hk' : (k:ℝ) ≤ 2*b := Nat.ceil_le_two_mul (by linarith)
    have hd : D ≤ (d:ℝ) := Nat.le_ceil _
    have hd' : (d:ℝ) ≤ 2*D := Nat.ceil_le_two_mul (by linarith)
    have hm0 : 0 < m := Nat.floor_pos.mpr ht1
    have hm : (m:ℝ) ≤ L/b := Nat.floor_le (zero_le_one.trans ht1)
    have hm' : L/b/2 < (m:ℝ) := Nat.div_two_lt_floor ht1
    have hk0 : 0 < k := by exact_mod_cast (hb0.trans_le hk)
    have hd0 : 0 < d := by exact_mod_cast (hD0.trans_le hd)
    have hmdeg : m^2 ≤ d^3 := by
      have h₁ : (m:ℝ)^2 ≤ (L/b)^2 := by gcongr
      have h₂ : D^3 ≤ (d:ℝ)^3 := by gcongr
      exact_mod_cast h₁.trans (h.local_degree.le.trans h₂)
    have hB' : B ≤ (k:ℝ)*d := (hB.trans h.curve_budget).trans (by gcongr)
    have hcap : l ≤ 2*k*d^2 := by
      have h₁ : 2*L ≤ 2*(k:ℝ)*d^2 := calc
        _ ≤ 2*(b*D^2) := by gcongr; exact h.surface_budget
        _ ≤ 2*(k:ℝ)*d^2 := by rw [←mul_assoc]; gcongr
      exact_mod_cast hlL.trans h₁
    have hql : (q:ℝ) ≤ (2*c+4)*b := by
      have hmreal : 0 < (m:ℝ) := by exact_mod_cast hm0
      have hh : L < (2*(m:ℝ))*b := (div_lt_iff₀ hb0).mp (by linarith)
      have hld : (l/m:ℕ) ≤ (4*b:ℝ) := Nat.cast_div_le.trans <| (div_le_iff₀ hmreal).mpr (by nlinarith)
      dsimp only [q]; push_cast
      calc _ ≤ (c:ℝ)*(2*b)+4*b := by gcongr
           _ = _ := by ring
    let J (X : Finset E) := X.card ≤ m ∧ I d X
    have hres := hglobal S f P l q J (a*d) (z*d) r hl hln (by positivity)
      (fun g hg => hf g (hS hg)) hrich
      (fun X hx hXL => by
        obtain ⟨π,hπ,hp⟩ := hP d k m hd0 hk0 hm0 hB' X hx (hXL.trans hcap)
        exact ⟨π,hπ.trans (Nat.add_le_add_left (Nat.div_le_div_right hXL) _),hp⟩)
      (fun X hx hX Y hy hY => localEstimate_mono hM hS d hd0 X hx hX.2
        ((Nat.pow_le_pow_left hX.1 2).trans hmdeg) Y hy hY.2 ((Nat.pow_le_pow_left hY.1 2).trans hmdeg))
    have hlit : 2*(H:ℝ)*n*(q:ℝ)^2*(a*d) ≤ r*l := calc
      _ ≤ 2*(H:ℝ)*n*((2*(c:ℝ)+4)*b)^2*(a*(2*D)) := by gcongr
      _ = (4*(H:ℝ)*a*(2*(c:ℝ)+4)^2)*n*b^2*D := by ring
      _ ≤ K*n*b^2*D := by gcongr
      _ = r*L := h.threshold.symm
      _ ≤ _ := by gcongr
    have hweak' := hres hlit
    calc
      (S.card:ℝ)*r^2 = ((S.card:ℝ)*r)*r := by ring
      _ ≤ (2*(z*d)*n^2)*r := mul_le_mul_of_nonneg_right hweak' hr0.le
      _ ≤ (2*(z*(2*D))*n^2)*r := by gcongr
      _ = (4*z)*(n^2*r*D) := by ring
      _ ≤ M := by dsimp only [M]; rw [mul_assoc (4*z)]; exact mul_le_mul_of_nonneg_left h.global_budget (by positivity)
  refine (hbound hweak).trans_eq ?_
  dsimp only [M,n]; ring
end
end Erdos1083.MotionMoment3
end File_MotionMoment3

section File_StudyMoment
/-  # From real quaternion rank certificates to the physical local estimate in the moment bound -/
noncomputable section
open scoped Quaternion
attribute [local instance low] Classical.propDecidable
namespace Erdos1083.MotionMoment3
open ClosureCount ColoredLocalization StudyPackets
variable {V G : Type*}
def matched (f : G → V → V) (u : V×V) (g : G) := u.2=f g u.1
lemma product_degree (f : G → V → V) (X Y : Finset V) (g : G) :
    deg (matched f) (X×ˢY) g = mass (f g) X Y := by
  apply Finset.card_bij (fun u _ => u.1)
  · intro u hu
    obtain ⟨hxy,he⟩ := Finset.mem_filter.mp hu
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
    exact Finset.mem_filter.mpr ⟨hx,(show u.2=f g u.1 from he) ▸ hy⟩
  · intro x hx y hy he
    apply Prod.ext he
    exact (Finset.mem_filter.mp hx).2.trans ((congrArg (f g) he).trans (Finset.mem_filter.mp hy).2.symm)
  · intro x hx
    obtain ⟨hX,hY⟩ := Finset.mem_filter.mp hx
    exact ⟨(x,f g x),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hX,hY⟩,rfl⟩,rfl⟩
def PhysicalClosure (P : Finset V) (I : ℕ → Finset V → Prop) (M : Finset G) (f : G → V → V)
    (k p : ℕ) := ∀ (D : ℕ), 0<D → ∀ X ⊆ P, I D X → X.card^2 ≤ D^3 →
      ∀ Y ⊆ P, I D Y → Y.card^2 ≤ D^3 → HasClosure (matched f) (X×ˢY) M k (p*D)
theorem localEstimate_of_physicalClosure (k p : ℕ) (hp : 0 < p) {ε : ℝ} (hε : 0<ε) :
    ∃ a : ℕ, 1≤a ∧ ∀ (P : Finset V) (I : ℕ→Finset V→Prop) (M : Finset G) (f:G→V→V),
      PhysicalClosure P I M f k p → LocalEstimate P I M f a ((a:ℝ)*(P.card:ℝ)^(2*ε)) := by
  classical
  obtain ⟨b,_,h⟩ := bound_tail (α := V×V) (β := G) k hε
  let a := 4*b*p+1
  refine ⟨a,by dsimp [a]; omega,?_⟩
  intro P I M f hc D hD X hX hiX hnX Y hY hiY hnY
  have hT := h (matched f) (X×ˢY) M (p*D) (Nat.mul_pos hp hD) (hc D hD X hX hiX hnX Y hY hiY hnY)
  have hlow : 2*b*(p*D)< a*D := by
    rw [← Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_right
      ((Nat.mul_le_mul_right p (Nat.mul_le_mul_right b (by decide : 2≤4))).trans_lt (Nat.lt_succ_self _)) hD
  have hsub : M.filter (fun g => (a:ℝ)*D ≤ (mass (f g) X Y : ℝ)) ⊆
      M.filter (fun g => 2*b*(p*D) < mass (f g) X Y) := by
    intro g hg
    obtain ⟨hg,hgt⟩ := Finset.mem_filter.mp hg
    exact Finset.mem_filter.mpr ⟨hg,hlow.trans_le (by exact_mod_cast hgt)⟩
  have hR : richMass M f X Y ((a:ℝ)*D) ≤ (tail (matched f) (X×ˢY) M (2*b*(p*D)):ℝ) := by
    unfold richMass tail
    simp only [product_degree,Nat.cast_sum]
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro _ _ _; positivity
  have hxy : (X.card:ℝ)*Y.card ≤ (P.card:ℝ)^(2:ℝ) := by
    rw [Real.rpow_two,pow_two]; gcongr
  have hbnd : ((X.card:ℝ)*Y.card)^(1+ε) ≤ ((X.card:ℝ)*Y.card)*(P.card:ℝ)^(2*ε) := by
    rw [Real.rpow_add_of_nonneg (by positivity) zero_le_one hε.le,Real.rpow_one,Real.rpow_mul (by positivity)]
    gcongr
  apply (hR.trans hT).trans
  simp only [Finset.card_product,Nat.cast_mul]
  calc 4*(b:ℝ)*(p*D)*((X.card:ℝ)*Y.card)^(1+ε)
      ≤ 4*(b:ℝ)*(p*D)*(((X.card:ℝ)*Y.card)*(P.card:ℝ)^(2*ε)) := by gcongr
    _ ≤ ((a:ℝ)*(P.card:ℝ)^(2*ε)*D)*(X.card*Y.card) := by
      have ha : 4*(b:ℝ)*p ≤ a := by exact_mod_cast (show 4*b*p≤a by dsimp [a]; omega)
      calc _ = (4*(b:ℝ)*p)*((P.card:ℝ)^(2*ε)*D*(X.card*Y.card)) := by ring
           _ ≤ (a:ℝ)*((P.card:ℝ)^(2*ε)*D*(X.card*Y.card)) := by gcongr
           _ = _ := by ring
end Erdos1083.MotionMoment3
namespace Erdos1083.StudyPackets
open scoped Matrix
def signedThree (s : Bool) (x : Fin 3 → ℝ) : Fin 3 → ℝ := if s then -x else x
@[simp] lemma xyz_vecQ (x : Euclidean3) : xyz (vecQ x) = x.ofLp := by
  ext i; fin_cases i <;> rfl
@[simp] lemma xyz_euSource_vecQ (s : Bool) (x : Euclidean3) :
    xyz (euSource s (vecQ x)) = signedThree s x.ofLp := by cases s <;> simp [euSource,signedThree]
def SignedSplit {Z : Type*} (a b : Z → Fin 3 → ℝ) (U : Finset Z) (sign : Bool) (k D : ℕ) :=
  ∀ C ⊆ U, ∃ A ⊆ C, C.card ≤ k*A.card ∧ ∃ M : Matrix (Fin 3) (Fin 3) ℝ,
    Mᵀ*M=1 ∧ M.det=(if sign then -1 else 1) ∧ ∃ P : A → MvPolynomial (Fin 3) ℝ,
    (∀ i, (P i).totalDegree ≤ D) ∧ ∀ i j : A,
      MvPolynomial.eval (b i-M *ᵥ a i) (P j) = if i.val=j.val then 1 else 0
theorem matrixTranslatedSplit_signed {Z : Type*} {a b : Z → Fin 3 → ℝ} {U : Finset Z} {k D : ℕ}
    (s : Bool) (h : SignedSplit a b U s k D) : MatrixTranslatedSplit (signedThree s ∘ a) b U k D := by
  intro C hC
  obtain ⟨A,hA,hc,M,hM,hdet,P,hP,hδ⟩ := h C hC
  cases s
  · exact ⟨A,hA,hc,M,hM,hdet,P,hP,hδ⟩
  · refine ⟨A,hA,hc,-M,?_,?_,P,hP,?_⟩
    · simpa using hM
    · simp only [if_true] at hdet; rw [Matrix.det_neg,hdet]; norm_num
    · intro i j; simpa [signedThree,Matrix.neg_mulVec,Matrix.mulVec_neg] using hδ i j
end Erdos1083.StudyPackets
namespace Erdos1083.MotionMoment3
open ClosureCount ColoredLocalization StudyPackets
def EuLocalRank (P : Finset Euclidean3) (I : ℕ → Finset Euclidean3 → Prop) (k q : ℕ) :=
  ∀ (D : ℕ), 0<D → ∀ X ⊆ P, I D X → X.card^2 ≤ D^3 → ∀ Y ⊆ P, I D Y → Y.card^2 ≤ D^3 →
    ∀ s : Bool, SignedSplit (fun z : Euclidean3×Euclidean3 => z.1.ofLp) (fun z => z.2.ofLp) (X×ˢY) s k (q*D)
theorem euPhysicalClosure (P : Finset Euclidean3) (I : ℕ → Finset Euclidean3 → Prop)
    (M : Finset (Euclidean3 ≃ᵃⁱ[ℝ] Euclidean3)) {k q : ℕ} (h : EuLocalRank P I k q) :
    PhysicalClosure P I M (fun g => g) (2*(k*14641)) (4*q) := by
  intro D hD X hX hiX hnX Y hY hiY hnY
  have hs := h D hD X hX hiX hnX Y hY hiY hnY
  have hc := eu_affine_hasClosure (a:=Prod.fst) (b:=Prod.snd) (X×ˢY) M (k:=k) (D:=q*D)
    (fun _ _ _ _ hh => hh) (fun s => by
       simpa only [Function.comp_def,xyz_vecQ,xyz_euSource_vecQ] using matrixTranslatedSplit_signed s (hs s))
  rw [show 4*q*D = 2*(2*(q*D)) by ring]; exact hc
def wittSource (L R : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4) (z : Euclidean4×Euclidean4) : Fin 3 → ℝ :=
  fun j => (L z.1 0+R z.2 0)⁻¹ * L z.1 j.succ
def wittTarget (L R : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4) (z : Euclidean4×Euclidean4) : Fin 3 → ℝ :=
  fun j => (L z.1 0+R z.2 0)⁻¹ * R z.2 j.succ
def SphLocalRank (P : Finset Euclidean4) (I : ℕ → Finset Euclidean4 → Prop) (k q : ℕ) :=
  ∀ (D : ℕ), 0<D → ∀ X ⊆ P, I D X → X.card^2 ≤ D^3 → ∀ Y ⊆ P, I D Y → Y.card^2 ≤ D^3 →
    ∃ L R : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4, (∀ x ∈ X, ∀ y ∈ Y, L x 0+R y 0 ≠ 0) ∧
      ∀ s : Bool, SignedSplit (wittSource L R) (wittTarget L R) (X×ˢY) s k (q*D)
theorem sphPhysicalClosure (P : Finset Euclidean4) (I : ℕ → Finset Euclidean4 → Prop)
    (M : Finset (Euclidean4 ≃ₗᵢ[ℝ] Euclidean4)) {k q : ℕ}
    (hu : ∀ z ∈ P, ‖z‖=1) (hn : ∀ x ∈ P, ∀ y ∈ P, x ≠ -y) (h : SphLocalRank P I k q) :
    PhysicalClosure P I M (fun g => g) (2*(k*14641)) (4*q) := by
  intro D hD X hX hiX hnX Y hY hiY hnY
  obtain ⟨L,R,hden,hs⟩ := h D hD X hX hiX hnX Y hY hiY hnY
  have hc := sph_linear_hasClosure (a:=Prod.fst) (b:=Prod.snd) (X×ˢY) M (k:=k) (D:=q*D)
    (L.trans quatFour) (R.trans quatFour) (fun _ _ _ _ hh => hh)
    (fun i hi => hu i.1 (hX (Finset.mem_product.mp hi).1))
    (fun i hi => hu i.2 (hY (Finset.mem_product.mp hi).2))
    (fun i hi j hj => hn i.1 (hX (Finset.mem_product.mp hi).1) j.1 (hX (Finset.mem_product.mp hj).1))
    (fun i hi => hden i.1 (Finset.mem_product.mp hi).1 i.2 (Finset.mem_product.mp hi).2) (fun s => by
      have heq : (fun z : Euclidean4×Euclidean4 => xyz (chartSrc (sphSource s (quatFour (L z.1))) (quatFour (R z.2)))) = signedThree s ∘ wittSource L R := by
        funext z j; rw [xyz_chartSrc_frame]; cases s <;> simp [signedThree,wittSource]
      simp only [LinearIsometryEquiv.trans_apply,heq,xyz_chartTgt_frame]
      exact matrixTranslatedSplit_signed s (hs s))
  rw [show 4*q*D = 2*(2*(q*D)) by ring]; exact hc
end Erdos1083.MotionMoment3
namespace Erdos1083.MotionMoment3
open ClosureCount ColoredLocalization StudyPackets
theorem euLocalEstimate (k q : ℕ) (hq : 0 < q) {ε : ℝ} (hε : 0<ε) :
    ∃ a : ℕ, 1≤a ∧ ∀ (P : Finset Euclidean3) (I : ℕ→Finset Euclidean3→Prop)
      (M : Finset (Euclidean3 ≃ᵃⁱ[ℝ] Euclidean3)), EuLocalRank P I k q →
      LocalEstimate P I M (fun g => g) a ((a:ℝ)*(P.card:ℝ)^(2*ε)) := by
  obtain ⟨a,ha,H⟩ := localEstimate_of_physicalClosure (V:=Euclidean3) (G:=Euclidean3 ≃ᵃⁱ[ℝ] Euclidean3)
    (2*(k*14641)) (4*q) (by positivity) hε
  exact ⟨a,ha,fun P I M h => H P I M _ (euPhysicalClosure P I M h)⟩
theorem sphLocalEstimate (k q : ℕ) (hq : 0 < q) {ε : ℝ} (hε : 0<ε) :
    ∃ a : ℕ, 1≤a ∧ ∀ (P : Finset Euclidean4) (I : ℕ→Finset Euclidean4→Prop)
      (M : Finset (Euclidean4 ≃ₗᵢ[ℝ] Euclidean4)), (∀ z ∈ P, ‖z‖=1) →
      (∀ x ∈ P, ∀ y ∈ P, x ≠ -y) → SphLocalRank P I k q →
      LocalEstimate P I M (fun g => g) a ((a:ℝ)*(P.card:ℝ)^(2*ε)) := by
  obtain ⟨a,ha,H⟩ := localEstimate_of_physicalClosure (V:=Euclidean4) (G:=Euclidean4 ≃ₗᵢ[ℝ] Euclidean4)
    (2*(k*14641)) (4*q) (by positivity) hε
  exact ⟨a,ha,fun P I M hu hn h => H P I M _ (sphPhysicalClosure P I M hu hn h)⟩
end Erdos1083.MotionMoment3
end
end File_StudyMoment

