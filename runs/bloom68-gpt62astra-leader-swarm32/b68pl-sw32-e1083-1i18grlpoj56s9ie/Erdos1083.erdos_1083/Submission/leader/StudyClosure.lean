import Submission.QuaternionMotions
import Submission.PacketClosure
/-! # Transfer of the generic projected-label interpolation estimate to actual Study walls -/
noncomputable section
open scoped Quaternion RealInnerProductSpace
open MvPolynomial
namespace Erdos1083.StudyPackets
open PacketForcing PacketClosure

/-- Coordinate polynomials of a linear map. -/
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

/-- The last three real coordinates of a quaternion (scalar part forgotten). -/
def xyz : ℍ →ₗ[ℝ] (Fin 3 → ℝ) := LinearMap.pi fun i =>
  (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i.succ).comp qCoord.toLinearMap

/-- Coordinates of `q ↦ b*q-q*a`, i.e. the lower block in `euPacket`. -/
def packetEntries (a b : ℍ) : Fin 4 → MvPolynomial (Fin 4) ℝ :=
  linearEntries (qCoord.toLinearMap.comp
    ((LinearMap.mulLeft ℝ b - LinearMap.mulRight ℝ a).comp qCoord.symm.toLinearMap))

lemma packetEntries_deg (a b : ℍ) (j : Fin 4) : (packetEntries a b j).totalDegree ≤ 1 :=
  degree_linearEntries _ _

lemma packetEntries_eval (a b q : ℍ) (j : Fin 4) :
    eval (qCoord q) (packetEntries a b j) = qCoord (b*q-q*a) j := by
  unfold packetEntries; rw [eval_linearEntries]
  simp

/-- The projected rank estimate in the natural three visible coordinates.  For every subset,
a constant fraction can be interpolated at one rotation frame. -/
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

/-- Actual degree-bounded wall, not just functions sampled at one frame. -/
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

/-- Full bounded wall separation on the Euclidean Study chart from projected-site interpolation. -/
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

/-- Wall separation on the three-sphere follows by a fixed linear change of coordinates. -/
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
