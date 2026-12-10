import Submission.OrdinaryRows25
import Submission.FlexResidual
import Submission.RosterSelect1
import Submission.Scratch.FrozenIdent20
import Submission.Scratch.PairOrdinary20
/-!
# Successful finite-window rows on the four actual compact lanes
-/
noncomputable section
open Set MeasureTheory
namespace Erdos101.StageRows20
open PairAperture.Ordinary E101RosterSelect1
abbrev Coord (k : ℕ) := Fin k → ℝ
abbrev Tag (lo hi : ℝ) (k : ℕ) := Icc lo hi × (Fin k → Icc (-1 : ℝ) 1)
abbrev Z (lo hi : ℝ) (k : ℕ) (D : ℝ) := (Tag lo hi k × Icc (-1 : ℝ) 1) × (Cell D × Cell D)
variable {k : ℕ} {D : ℝ}
def laneSlope (lo hi : ℝ) (k : ℕ) : C(Tag lo hi k, ℝ) :=
  ⟨fun a ↦ a.1.val, by fun_prop⟩
def lanePlug (lo hi : ℝ) (k : ℕ) : C(Tag lo hi k, Coord k) :=
  ⟨fun a p ↦ (a.2 p).val, by fun_prop⟩
section Tests
variable (lo hi : Fin 4 → ℝ) (k : ℕ) (D : ℝ)
abbrev LZ (j : Fin 4) := Z (lo j) (hi j) k D
def velU (j : Fin 4) : C(LZ lo hi k D j, ℝ) := ⟨fun z ↦ z.2.1.val, by fun_prop⟩
def velV (j : Fin 4) : C(LZ lo hi k D j, ℝ) := ⟨fun z ↦ z.2.2.val, by fun_prop⟩
def model (θ : FlexResidual.Coeff (Coord k)) (j : Fin 4) : C(LZ lo hi k D j, ℝ × ℝ) :=
  FlexResidual.projectiveTests
    ⟨fun z ↦ (laneSlope _ _ k) z.1.1, by fun_prop⟩
    ⟨fun z ↦ (lanePlug _ _ k) z.1.1, by fun_prop⟩
    ⟨fun z ↦ z.1.2.val, by fun_prop⟩ θ
def modelU (θ : FlexResidual.Coeff (Coord k)) (j : Fin 4) : C(LZ lo hi k D j, ℝ) :=
  ContinuousMap.fst.comp (model lo hi k D θ j)
def modelV (θ : FlexResidual.Coeff (Coord k)) (j : Fin 4) : C(LZ lo hi k D j, ℝ) :=
  ContinuousMap.snd.comp (model lo hi k D θ j)
end Tests
def unitClip (s : ℝ) : Icc (-1 : ℝ) 1 := projIcc (-1) 1 (by norm_num) s
theorem clip_div {b R : ℝ} (hR : 0 < R) (hb : |b| ≤ R) : (unitClip (b/R) : ℝ) = b/R := by
  have h : b/R ∈ Icc (-1:ℝ) 1 := ⟨(le_div_iff₀ hR).2 (by linarith [(abs_le.mp hb).1]),
    (div_le_iff₀ hR).2 (by linarith [(abs_le.mp hb).2])⟩
  exact congrArg Subtype.val (projIcc_of_mem (by norm_num) h)
def payload {lo hi : Fin 4 → ℝ} (lab : ∀ j, ℕ → Tag (lo j) (hi j) k)
    (b : ℕ → ℝ) (R : ℝ) (r : Mark ℕ D) (j : Fin 4) (i : ℕ) : LZ lo hi k D j :=
  ((lab j i, unitClip (b i / R)), r i)
section Raw
variable {I J G : Type*} [AddCommGroup G] [Module ℝ G]
def testParams (R : ℝ) (gRead : (J → ℝ) →ₗ[ℝ] G) (bRead : Module.Dual ℝ (J → ℝ)) :
    FlexResidual.Coeff G → WindowClip25.Params (J → ℝ)
  | ⟨L,N,H,a,d⟩ => (L.comp gRead + (a/R) • bRead, H.comp gRead, N.comp gRead + (d/R) • bRead)
theorem testParams_apply (m b : I → ℝ) (q : I → J → ℝ) (R : ℝ)
    (gRead : (J → ℝ) →ₗ[ℝ] G) (bRead : Module.Dual ℝ (J → ℝ)) (i : I)
    (g : G) (hg : gRead (q i) = g) (hb : bRead (q i) = b i) (θ : FlexResidual.Coeff G) :
    ModelRows25.testRow m b q R (testParams R gRead bRead θ) i =
      FlexResidual.projectiveAt (m i) g (b i/R) θ := by
  rcases θ with ⟨L,N,H,a,d⟩
  ext <;> simp [testParams, ModelRows25.testRow, hg, hb] <;> ring
theorem dot_of_rowsZero {W : Finset I} {z : I → ℝ × ℝ} {m b : I → ℝ}
    {q : I → J → ℝ} {R : ℝ} {g : I → G} (hz : ModelRows25.RowsZero W z m b q R)
    (gRead : (J → ℝ) →ₗ[ℝ] G) (bRead : Module.Dual ℝ (J → ℝ))
    (hg : ∀ i ∈ W, gRead (q i) = g i) (hb : ∀ i ∈ W, bRead (q i) = b i) (θ : FlexResidual.Coeff G) :
    ∑ i ∈ W, FlexResidual.dot (z i) (FlexResidual.projectiveAt (m i) (g i) (b i/R) θ) = 0 := by
  let p := testParams R gRead bRead θ
  have h := (ModelRows25.rowsZero_iff_test W z m b q R LinearMap.id Function.injective_id).mp hz p
  refine Eq.trans (b := ModelRows25.rowSum W z (ModelRows25.testRow m b q R p)) ?_ h
  apply Finset.sum_congr rfl; intro i hi
  rw [show ModelRows25.testRow m b q R p i = _ from testParams_apply m b q R gRead bRead i _ (hg i hi) (hb i hi) θ]
  rfl
variable {Ω : Type*} [MeasurableSpace Ω]
theorem moments_of_fit {S : Ordinary29.Layout Ω} {W : Ω → Finset ℕ} {q : Ω → ℕ → J → ℝ}
    {R : Ω → ℝ} {ω : Ω} {r : Mark ℕ D} (hf : Fits W (OrdinaryRows25.row S W q R) R ω r)
    {g : ℕ → G} (gRead : (J → ℝ) →ₗ[ℝ] G) (bRead : Module.Dual ℝ (J → ℝ))
    (hg : ∀ i ∈ W ω, gRead (q ω i) = g i) (hb : ∀ i ∈ W ω, bRead (q ω i) = S.b ω i) :
    (∑ i ∈ W ω, ((read r i).1 ^ 2 + (read r i).2 ^ 2)) = R ω ∧
    ∀ θ : FlexResidual.Coeff G, ∑ i ∈ W ω, FlexResidual.dot (read r i)
      (FlexResidual.projectiveAt (S.m ω i) (g i) (S.b ω i / R ω) θ) = 0 := by
  constructor
  · simpa only [pow_two, E101RosterSelect1.energy, dprod] using hf.2.1
  · have hz := (ModelRows25.rowRead_iff_rowsZero W S.m S.b q R (read r) ω).mp
      (fun t ↦ hf.2.2 (Sum.inr t))
    exact dot_of_rowsZero hz gRead bRead hg hb
theorem moments_snoc {S : Ordinary29.Layout Ω} {W : Ω → Finset ℕ} {R : Ω → ℝ}
    {g : Ω → ℕ → Coord k} {ω : Ω} {r : Mark ℕ D}
    (hf : Fits W (OrdinaryRows25.row S W (fun x i ↦ Fin.snoc (g x i) (S.b x i)) R) R ω r) :
    (∑ i ∈ W ω, ((read r i).1 ^ 2 + (read r i).2 ^ 2)) = R ω ∧
    ∀ θ : FlexResidual.Coeff (Coord k), ∑ i ∈ W ω, FlexResidual.dot (read r i)
      (FlexResidual.projectiveAt (S.m ω i) (g ω i) (S.b ω i / R ω) θ) = 0 := by
  apply moments_of_fit hf (LinearMap.funLeft ℝ ℝ Fin.castSucc) (LinearMap.proj (Fin.last k))
  · intro i _; ext j
    exact Fin.snoc_castSucc (α := fun _ ↦ ℝ) (S.b ω i) (g ω i) j
  · intro i _
    exact Fin.snoc_last (α := fun _ ↦ ℝ) (S.b ω i) (g ω i)
end Raw
section Split
open Ordinary29 (OrdinaryModel Plane)
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [AddAction Plane Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] (O : OrdinaryModel (AddMonoidHom.id Plane) P)
  {ω : Ω} {R : ℝ} {W : Finset ℕ}
theorem kept_eq_filter (hW : W ⊆ O.layout.slab ω R) (j : Fin 4) :
    slotSlab O j R ω ∩ W = W.filter (fun i ↦ O.layout.slot ω i = j) := by
  ext i
  simp only [slotSlab, Finset.mem_inter, Finset.mem_filter]
  exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hW h.1, h.2⟩, h.1⟩⟩
theorem sum_kept {B : Type*} [AddCommMonoid B] (hW : W ⊆ O.layout.slab ω R) (f : ℕ → B) :
    (∑ j, ∑ i ∈ slotSlab O j R ω ∩ W, f i) = ∑ i ∈ W, f i := by
  simp_rw [kept_eq_filter O hW]
  exact Finset.sum_fiberwise W (O.layout.slot ω) f
variable {lo hi : Fin 4 → ℝ}
  (L : ∀ j, Lane O j (laneSlope (lo j) (hi j) k))
def actualPlug (ω : Ω) (i : ℕ) : Coord k :=
  lanePlug _ _ k ((L (O.layout.slot ω i)).lab ω i)
def ScoresAt (ω : Ω) (W : Finset ℕ) (R : ℝ) (r : Mark ℕ D) : Prop :=
    let z := payload (fun j ↦ (L j).lab ω) (O.layout.b ω) R r
    let u := velU lo hi k D
    let v := velV lo hi k D
    R⁻¹ * (∑ j, ∑ i ∈ slotSlab O j R ω ∩ W, FrozenIdent.scoreNorm u v j (z j i)) = 1 ∧
    ∀ θ, R⁻¹ * (∑ j, ∑ i ∈ slotSlab O j R ω ∩ W,
      FrozenIdent.scoreDot u v (modelU lo hi k D) (modelV lo hi k D) θ j (z j i)) = 0
theorem scores_of_moments (r : Mark ℕ D) (hR : 0 < R) (hW : W ⊆ O.layout.slab ω R)
    (he : ∑ i ∈ W, ((read r i).1 ^ 2 + (read r i).2 ^ 2) = R)
    (ht : ∀ θ : FlexResidual.Coeff (Coord k),
      ∑ i ∈ W, FlexResidual.dot (read r i)
        (FlexResidual.projectiveAt (O.layout.m ω i) (actualPlug O L ω i) (O.layout.b ω i / R) θ) = 0) :
    ScoresAt O L ω W R r := by
  unfold ScoresAt
  dsimp only
  constructor
  · change R⁻¹ * (∑ j, ∑ i ∈ slotSlab O j R ω ∩ W, ((read r i).1^2+(read r i).2^2)) = 1
    rw [sum_kept O hW, he, inv_mul_cancel₀ hR.ne']
  · intro θ
    let f (i : ℕ) := FlexResidual.dot (read r i)
      (FlexResidual.projectiveAt (O.layout.m ω i) (actualPlug O L ω i) (O.layout.b ω i/R) θ)
    have h (j : Fin 4) : (∑ i ∈ slotSlab O j R ω ∩ W,
        FrozenIdent.scoreDot (velU lo hi k D) (velV lo hi k D) (modelU lo hi k D) (modelV lo hi k D)
          θ j (payload (fun l ↦ (L l).lab ω) (O.layout.b ω) R r j i)) =
        ∑ i ∈ slotSlab O j R ω ∩ W, f i := by
      apply Finset.sum_congr rfl
      intro i hi'
      obtain ⟨hsi,_⟩ := Finset.mem_inter.mp hi'
      obtain ⟨hs,hj⟩ := Finset.mem_filter.mp hsi
      obtain ⟨hl,hb⟩ := (Ordinary29.Layout.mem_slab O.layout).mp hs
      change FlexResidual.dot (read r i)
        (FlexResidual.projectiveAt ((laneSlope _ _ k) ((L j).lab ω i))
          ((lanePlug _ _ k) ((L j).lab ω i)) (unitClip (O.layout.b ω i/R) : ℝ) θ) = f i
      subst j
      simp only [f, actualPlug, (L _).slope ω i hl rfl, clip_div hR hb]
    rw [Finset.sum_congr rfl (fun j _ ↦ h j), sum_kept O hW, show (∑ i ∈ W, f i) = 0 from ht θ, mul_zero]
theorem names_keep_subset_slab {a C ρ : ℝ}
    (S : WindowClip25.Strip (OrdinaryRows25.geometry O ω) R a C ρ) :
    OrdinaryRows25.names O S.keep ⊆ O.layout.slab ω R := by
  intro i hi
  obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp hi
  exact (Ordinary29.Layout.mem_slab O.layout).mpr ⟨p.property, (S.in_slab p).mpr (S.sub hp)⟩
theorem scores_of_fit {J : Type*} {W : Ω → Finset ℕ} {R : Ω → ℝ} {q : Ω → ℕ → J → ℝ}
    {r : Mark ℕ D} (hf : Fits W (OrdinaryRows25.row O.layout W q R) R ω r)
    (hR : 0 < R ω) (hW : W ω ⊆ O.layout.slab ω (R ω))
    (gRead : (J → ℝ) →ₗ[ℝ] Coord k) (bRead : Module.Dual ℝ (J → ℝ))
    (hg : ∀ i ∈ W ω, gRead (q ω i) = actualPlug O L ω i)
    (hb : ∀ i ∈ W ω, bRead (q ω i) = O.layout.b ω i) :
    ScoresAt O L ω (W ω) (R ω) r := by
  obtain ⟨he,hd⟩ := moments_of_fit hf gRead bRead hg hb
  exact scores_of_moments O L r hR hW he hd
theorem strip_scores_snoc {W : Ω → Finset ℕ} {R : Ω → ℝ} {a C ρ : ℝ} {r : Mark ℕ D}
    (S : WindowClip25.Strip (OrdinaryRows25.geometry O ω) (R ω) a C ρ)
    (hW : W ω = OrdinaryRows25.names O S.keep) (hR : 0 < R ω)
    (hf : Fits W (OrdinaryRows25.row O.layout W
      (fun x i ↦ Fin.snoc (actualPlug O L x i) (O.layout.b x i)) R) R ω r) :
    ScoresAt O L ω (W ω) (R ω) r := by
  obtain ⟨he,hd⟩ := moments_snoc (g := actualPlug O L) hf
  exact scores_of_moments O L r hR (hW ▸ names_keep_subset_slab O S) he hd
end Split
end Erdos101.StageRows20
