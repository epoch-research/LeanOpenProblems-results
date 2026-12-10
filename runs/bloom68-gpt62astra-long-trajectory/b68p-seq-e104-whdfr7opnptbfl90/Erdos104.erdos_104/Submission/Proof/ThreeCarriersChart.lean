import Submission.Proof.ThreeCarriersGeometry
import Submission.Proof.RectangleIncidenceCarrier

/-! # The genuine continuum presentation
Eleven slots: three readings, six Cartesian pin coordinates and the two
coordinates of a single physical center. Even the disequalities removing
entire circle components have bounded format. -/
namespace Audit104.ThreeCarriers
noncomputable section
open MesoPack Finset MvPolynomial RectangleIncidence IntermediateField
open scoped Classical

abbrev Slot := Fin 3 ⊕ (Fin 3 × Fin 2) ⊕ Fin 2
abbrev readSlot (i : Fin 3) : Slot := .inl i
abbrev pinSlot (i : Fin 3) (q : Fin 2) : Slot := .inr (.inl (i,q))
abbrev hubSlot (q : Fin 2) : Slot := .inr (.inr q)
abbrev point (t : Slot → ℝ) (v : Fin 2 → Slot) : ℂ := ⟨t (v 0),t (v 1)⟩
abbrev pin (t : Slot → ℝ) (i : Fin 3) := point t (pinSlot i)
abbrev hub (t : Slot → ℝ) := point t hubSlot

def pack (u : Fin 3 → ℝ) (p : Fin 3 → ℂ) (h : ℂ) : Slot → ℝ :=
  Sum.elim u (Sum.elim (fun a ↦ coord (p a.1) a.2) (coord h))

def Physical (W : Walls) (m : Fin 3 → ℝ) (t : Slot → ℝ) :=
  Genuine W (pin t) (hub t) ∧ ∀ i, scalar (m i) (pin t i) = t (readSlot i)

abbrev Atom (E : Finset ℂ) := Fin 3 ⊕ Fin 3 ⊕ Fin 3 ⊕ (Fin 3 × Fin 3) ⊕ ↥E
private abbrev Pol := MvPolynomial Slot ℝ
private def normTest (x y : Pol) := x^2+y^2
private def test (W : Walls) (m : Fin 3 → ℝ) (E : Finset ℂ) : Atom E → Pol :=
  Sum.elim (fun i ↦ rename (pinSlot i) (W i)) <| Sum.elim
    (fun i ↦ X (pinSlot i 1) - C (m i)*X (pinSlot i 0) - X (readSlot i)) <| Sum.elim
    (fun i ↦ normTest (X (pinSlot i 0)-X (hubSlot 0)) (X (pinSlot i 1)-X (hubSlot 1))-1) <| Sum.elim
    (fun a ↦ normTest (X (pinSlot a.1 0)-X (pinSlot a.2 0)) (X (pinSlot a.1 1)-X (pinSlot a.2 1)))
    (fun b ↦ normTest (X (hubSlot 0)-C (b:ℂ).re) (X (hubSlot 1)-C (b:ℂ).im))

private theorem normTest_degree {x y : Pol} (hx : x.totalDegree ≤ 1) (hy : y.totalDegree ≤ 1) :
    (normTest x y).totalDegree ≤ 2 := (totalDegree_add ..).trans (max_le
      ((totalDegree_pow ..).trans (by omega)) ((totalDegree_pow ..).trans (by omega)))

private theorem test_degree (W : Walls) (m : Fin 3 → ℝ) (E : Finset ℂ) {d : ℕ}
    (hd : ∀ i, (W i).totalDegree ≤ d) (a : Atom E) : (test W m E a).totalDegree ≤ max d 2 := by
  have sub (v w : Slot) : (X v-X w : Pol).totalDegree ≤ 1 := (totalDegree_sub ..).trans (by simp)
  rcases a with i | i | i | a | b
  · exact (totalDegree_rename_le ..).trans ((hd i).trans (le_max_left ..))
  all_goals apply le_trans _ (le_max_right d 2)
  · apply (totalDegree_sub ..).trans; apply max_le _ (by simp); apply (totalDegree_sub ..).trans
    exact max_le (by simp) ((totalDegree_mul ..).trans (by simp))
  · apply (totalDegree_sub ..).trans; exact max_le (normTest_degree (sub ..) (sub ..)) (by simp)
  · exact normTest_degree (sub ..) (sub ..)
  · exact normTest_degree ((totalDegree_sub_C_le ..).trans (by simp)) ((totalDegree_sub_C_le ..).trans (by simp))

private theorem sqDiff (a b : ℂ) : (a.re-b.re)^2+(a.im-b.im)^2=0 ↔ a=b := by
  constructor
  · intro e; apply Complex.ext <;> nlinarith only [e,sq_nonneg (a.re-b.re),sq_nonneg (a.im-b.im)]
  · rintro rfl; simp

private theorem physical_stable (W : Walls) (nw : ∀ i, W i ≠ 0) (m : Fin 3 → ℝ) (t u : Slot → ℝ)
    (ht : Physical W m t) (h : ∀ a, eval u (test W m (excluded W nw) a)=0 ↔ eval t (test W m (excluded W nw) a)=0) : Physical W m u := by
  have on (v : Slot → ℝ) (i : Fin 3) : eval v (test W m (excluded W nw) (.inl i)) = eval (coord (pin v i)) (W i) := by
    rw [test,Sum.elim_inl,eval_rename]; congr 2; funext q; fin_cases q <;> rfl
  have sc (v : Slot → ℝ) (i : Fin 3) : eval v (test W m (excluded W nw) (.inr (.inl i)))=0 ↔ scalar (m i) (pin v i) = v (readSlot i) := by simp [test,scalar,sub_eq_zero]
  have un (v : Slot → ℝ) (i : Fin 3) : eval v (test W m (excluded W nw) (.inr (.inr (.inl i))))=0 ↔ dist (pin v i) (hub v) = 1 := by rw [MesoPack.dist_one_iff]; simp [test,normTest,sub_eq_zero]
  have ap (v : Slot → ℝ) (i j : Fin 3) : eval v (test W m (excluded W nw) (.inr (.inr (.inr (.inl (i,j))))))=0 ↔ pin v i = pin v j := by simpa [test,normTest] using sqDiff (pin v i) (pin v j)
  have bd (v : Slot → ℝ) (b : ↥(excluded W nw)) : eval v (test W m (excluded W nw) (.inr (.inr (.inr (.inr b)))))=0 ↔ hub v = b := by simpa [test,normTest] using sqDiff (hub v) b
  refine ⟨⟨fun i ↦ ?_,fun i ↦ (un u i).mp ((h _).mpr ((un t i).mpr (ht.1.unit i))),fun {i j} e ↦ ht.1.distinct ((ap t i j).mp ((h _).mp ((ap u i j).mpr e))),?_⟩,
    fun i ↦ (sc u i).mp ((h _).mpr ((sc t i).mpr (ht.2 i)))⟩
  · change eval _ _ = 0; rw [← on]; apply (h _).mpr; rw [on]; exact ht.1.onWall i
  · intro i e
    let b : ↥(excluded W nw) := ⟨hub u,mem_biUnion.mpr ⟨i,mem_univ i,(mem_bad ..).mpr e⟩⟩
    have eq := (bd t b).mp ((h _).mp ((bd u b).mpr rfl)); exact ht.1.clean i (eq ▸ e)

theorem physical_presents (W : Walls) (m : Fin 3 → ℝ) (x y z : ℝ) : Success W m x y z ↔
    ∃ t, Physical W m t ∧ t (readSlot 0)=x ∧ t (readSlot 1)=y ∧ t (readSlot 2)=z := by
  constructor
  · rintro ⟨p,h,g,s⟩; exact ⟨pack ![x,y,z] p h,⟨g,s⟩,rfl,rfl,rfl⟩
  · rintro ⟨t,ht,hx,hy,hz⟩; exact ⟨pin t,hub t,ht.1,fun i ↦ (ht.2 i).trans (by fin_cases i <;> assumption)⟩

theorem finitePairs (W : Walls) (m : Fin 3 → ℝ) (hm : ∀ i, (CarrierLift.directionPoly (W i) (W i).totalDegree).eval (m i) ≠ 0) :
    FinitePairs (Success W m) where
  out x y := (pair_readings W m hm (i := 0) (j := 1) (by decide) x y 2).subset fun _ ⟨p,h,g,e⟩ ↦ ⟨p,h,g,e 0,e 1,e 2⟩
  left y z := (pair_readings W m hm (i := 1) (j := 2) (by decide) y z 0).subset fun _ ⟨p,h,g,e⟩ ↦ ⟨p,h,g,e 1,e 2,e 0⟩
  right x z := (pair_readings W m hm (i := 0) (j := 2) (by decide) x z 1).subset fun _ ⟨p,h,g,e⟩ ↦ ⟨p,h,g,e 0,e 2,e 1⟩

/-- Choose only countably many real constants, even with arbitrary coefficients
and list-dependent projection directions. No change of the physical lift. -/
theorem small_chart (W : Walls) (nw : ∀ i, W i ≠ 0) (m : Fin 3 → ℝ) {d : ℕ} (deg : ∀ i, (W i).totalDegree ≤ d) :
    ∃ (k : IntermediateField ℚ ℝ) (_ : Countable k) (P : Presentation k Slot (Success W m)),
      P.Lift = Physical W m ∧ P.tests.card ≤ 18+3*d ∧ ∀ f ∈ P.tests, f.totalDegree ≤ max d 2 := by
  let E := excluded W nw
  let f := test W m E
  let c := univ.biUnion fun a ↦ (f a).coeffs
  let k := adjoin ℚ (c : Set ℝ)
  have cnt : Countable k := Cardinal.mk_le_aleph0_iff.mp ((cardinalMk_adjoin_le ℚ _).trans
    (sup_le (sup_le Cardinal.mk_le_aleph0 (Cardinal.le_aleph0_iff_set_countable.mpr c.countable_toSet)) le_rfl))
  have lower (a) : f a ∈ Set.range (MvPolynomial.map (algebraMap k ℝ)) := mem_range_map_iff_coeffs_subset.mpr
    (fun z hz ↦ ⟨⟨z,subset_adjoin ℚ _ (mem_biUnion.mpr ⟨a,mem_univ _,hz⟩)⟩,rfl⟩)
  choose g eg using lower
  let P : Presentation k Slot (Success W m) := {
    tests := univ.image g
    Lift := Physical W m
    stable := by
      intro t u ht s; apply physical_stable W nw m t u ht; intro a
      have hh := s _ (mem_image_of_mem g (mem_univ a)); rw [← sign_eq_zero_iff,← sign_eq_zero_iff (a := eval t _)]
      change SignType.sign (aeval u (f a)) = 0 ↔ SignType.sign (aeval t (f a)) = 0
      rw [← eg,aeval_map_algebraMap,aeval_map_algebraMap,hh]
    X := readSlot 0
    Y := readSlot 1
    Z := readSlot 2
    presents := physical_presents W m }
  refine ⟨k,cnt,P,rfl,card_image_le.trans ?_,?_⟩
  · have := excluded_card W nw deg
    simp only [card_univ,Atom,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,E]; omega
  · intro p hp; obtain ⟨a,_,rfl⟩ := mem_image.mp hp
    have h := test_degree W m E deg a; change (f a).totalDegree ≤ _ at h
    rwa [← eg,totalDegree,support_map_of_injective _ (algebraMap k ℝ).injective] at h

end
end Audit104.ThreeCarriers
