import Submission.Scratch28.SlopeChart
import Submission.Scratch28.SpecBridge

/-!
# Physical realization of the separated-slope chart

The common chart selects both events and a coordinate system. We keep only the actual names
used by the selected slots, so every transformed name is a graph line, and the entire new
roster lies in the four grid cells. The incidence equivalence holds on the *whole plane*;
in particular the cap is not merely a bound at the selected sites.
-/

noncomputable section

open Finset E101SpecBridge E101SlopeChart

namespace E101Reframe

/-- Coarse interface independent of the chosen grid or chart. -/
def UniformBands (g : ℝ) (D : OrderedDual) : Prop :=
  (∀ l ∈ D.S, |l.1| ≤ 2) ∧
    ∀ z ∈ D.P, ∀ w ∈ D.P, ∀ i j : Fin 4, i < j → D.x z i + g ≤ D.x w j

/-- Left endpoint of a closed cell of the fixed slope grid. -/
def bandLo (η : ℝ) (k : Fin (gridSize η + 1)) : ℝ := (k : ℝ) / gridSize η - 1

/-- Right endpoint of the cell. -/
def bandHi (η : ℝ) (k : Fin (gridSize η + 1)) : ℝ := bandLo η k + 1 / gridSize η

/-- The full certificate. Not just the marked incidences, but every roster line has an
active slot. All cells, including their endpoints, are contained in `[-1,0]`. -/
structure QuantizedBands (η : ℝ) (q : Fin 4 → Fin (gridSize η + 1)) (D : OrderedDual) : Prop where
  compact : ∀ i, -1 ≤ bandLo η (q i) ∧ bandHi η (q i) ≤ 0
  slot : ∀ z ∈ D.P, ∀ i, bandLo η (q i) ≤ D.x z i ∧ D.x z i ≤ bandHi η (q i)
  gap : ∀ i j, i < j → bandHi η (q i) + aperture η / 2 ≤ bandLo η (q j)
  active : ∀ l ∈ D.S, ∃ z ∈ D.P, ∃ i, D.l z i = l
  cuts : D.t = bandHi η (q 0) + aperture η/4 ∧ D.u = bandHi η (q 1) + aperture η/4 ∧
    D.v = bandHi η (q 2) + aperture η/4

/-- The four explicit intervals cover the whole roster, including its intercept-bearing names. -/
theorem QuantizedBands.roster_covered {η q D} (B : QuantizedBands η q D) :
    ∀ l ∈ D.S, ∃ i, l.1 ∈ Set.Icc (bandLo η (q i)) (bandHi η (q i)) := by
  intro l hl
  obtain ⟨z,hz,i,rfl⟩ := B.active l hl
  exact ⟨i,B.slot z hz i⟩

/-- In particular the **whole** roster has absolute slopes at most one. -/
theorem QuantizedBands.roster_bound {η q D} (B : QuantizedBands η q D) : ∀ l ∈ D.S, |l.1| ≤ 1 := by
  intro l hl
  obtain ⟨z,hz,i,rfl⟩ := B.active l hl
  change |D.x z i| ≤ 1
  exact abs_le.mpr ⟨(B.compact i).1.trans (B.slot z hz i).1,
    ((B.slot z hz i).2.trans (B.compact i).2).trans zero_le_one⟩

theorem QuantizedBands.uniform {η q D} (B : QuantizedBands η q D) : UniformBands (aperture η/2) D := by
  refine ⟨fun l hl => (B.roster_bound l hl).trans (by norm_num),?_⟩
  intro z hz w hw i j hij
  exact ((add_le_add_left (B.slot z hz i).2 _).trans (B.gap i j hij)).trans (B.slot w hw j).1

/-- Physical incidence of a site with the graph line of coefficients `l`. -/
def On (z l : Pt) : Prop := z.2 = l.1 * z.1 + l.2

/-- The plane map for either orientation. The applications below use `χ = 1` or `χ = -1`.
The inverse is global, even though the induced *slope* chart has a pole. -/
def planeMap (h t R χ : ℝ) (hR : R ≠ 0) (hχ : χ ≠ 0) : Pt ≃ₗ[ℝ] Pt where
  toFun z := (((1+1/h^2)*R-t)*z.1 + χ*z.2, -R*z.1)
  invFun w := (w.2/(-R), (w.1-((1+1/h^2)*R-t)*(w.2/(-R)))/χ)
  left_inv z := by
    ext <;> simp only [mul_div_cancel_left₀ _ (neg_ne_zero.mpr hR), add_sub_cancel_left,
      mul_div_cancel_left₀ _ hχ]
  right_inv w := by
    ext <;> simp only [mul_div_cancel₀ _ hχ, mul_div_cancel₀ _ (neg_ne_zero.mpr hR),
      add_sub_cancel]
  map_add' z w := by ext <;> simp [mul_add]; ring
  map_smul' c z := by ext <;> simp <;> ring

/-- Coefficients of the transformed graph on its chart. -/
def lineMap (h t R χ : ℝ) (l : Pt) : Pt :=
  let m := E101SlopeChart.chart h t R (χ*l.1)
  (m, -m*χ*l.2)

private theorem chart_inj {h t R χ : ℝ} (hR : R ≠ 0) (hχ : χ ≠ 0) :
    Function.Injective (fun m : ℝ => E101SlopeChart.chart h t R (χ*m)) := by
  intro m n he
  change -1 / (1 + 1/h^2 + (χ*m-t)/R) = -1 / (1 + 1/h^2 + (χ*n-t)/R) at he
  simp only [div_eq_mul_inv (-1 : ℝ)] at he
  rwa [mul_right_inj' (by norm_num : (-1:ℝ) ≠ 0),
    inv_inj, add_right_inj, div_left_inj' hR, sub_left_inj, mul_right_inj' hχ] at he

private theorem chart_neg {h t R m : ℝ} (hd : 0 < 1+1/h^2+(m-t)/R) :
    E101SlopeChart.chart h t R m < 0 := div_neg_of_neg_of_pos (by norm_num) hd

/-- Forward *and backward* incidence, including at all unmarked sites. -/
theorem lineMap_on {h t R χ : ℝ} (hR : 0 < R) (hχ : χ ≠ 0) (l : Pt)
    (hd : 0 < 1+1/h^2+(χ*l.1-t)/R) (z : Pt) :
    On (planeMap h t R χ hR.ne' hχ z) (lineMap h t R χ l) ↔ On z l := by
  let M := E101SlopeChart.chart h t R (χ*l.1)
  let A := (1+1/h^2)*R-t
  have hc : M * (χ*l.1+A) = -R := by
    simpa only [mul_one, add_zero, mul_zero, sub_zero] using
      (chart_linear (x := 1) (b := 0) hR hd).symm
  have hres : -R*z.1 - (M*(A*z.1+χ*z.2) + -M*χ*l.2) = -M*χ*(z.2-(l.1*z.1+l.2)) := by
    linear_combination -z.1*hc
  have hn : -M*χ ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (chart_neg hd).ne) hχ
  change -R*z.1 = M*(A*z.1+χ*z.2) + -M*χ*l.2 ↔ z.2 = l.1*z.1+l.2
  rw [← sub_eq_zero, hres, mul_eq_zero, or_iff_right hn, sub_eq_zero]

/-- Provenance in the original physical plane: a single linear equivalence for *all* sites,
a restricted original roster, a single permutation of slots, and an all-plane incidence iff. -/
def PhysicalReframe (D : OrderedDual) (T : Finset Pt) (D' : OrderedDual) : Prop :=
  ∃ (F : Pt ≃ₗ[ℝ] Pt) (H : Pt → Pt) (σ : Equiv.Perm (Fin 4)) (U : Finset Pt),
    U ⊆ D.S ∧ D'.P = T.image F ∧ D'.S = U.image H ∧
    (∀ l : Pt, l ∈ U ↔ ∃ z ∈ T, ∃ i, D.l z (σ i) = l) ∧
    (∀ z ∈ T, ∀ i, D.l z (σ i) ∈ U ∧ D'.l (F z) i = H (D.l z (σ i))) ∧
    (∀ l ∈ U, ∀ z : Pt, On (F z) (H l) ↔ On z l)

/-- Realize pole-free cell data using just the names appearing in the retained slots. -/
theorem build_reframe (D : OrderedDual) (T : Finset Pt) (hTP : T ⊆ D.P) (hne : T.Nonempty)
    {η t R χ : ℝ} (hη : 0 < η) (hR : 0 < R) (hχ : χ ≠ 0)
    (σ : Equiv.Perm (Fin 4)) (q : Fin 4 → Fin (gridSize η+1))
    (hcell : ∀ z ∈ T, ∀ i, let x := χ*D.x z (σ i)
      0 < 1+1/(η/2)^2+(x-t)/R ∧ bandLo η (q i) ≤ E101SlopeChart.chart (η/2) t R x ∧
        E101SlopeChart.chart (η/2) t R x ≤ bandHi η (q i))
    (hgap : ∀ i j, i < j → bandHi η (q i) + aperture η/2 ≤ bandLo η (q j)) :
    ∃ D' : OrderedDual, D'.S.card ≤ D.S.card ∧ D'.P.card = T.card ∧
      QuantizedBands η q D' ∧ PhysicalReframe D T D' := by
  classical
  let F := planeMap (η/2) t R χ hR.ne' hχ
  let H := lineMap (η/2) t R χ
  let U := (T.product (univ : Finset (Fin 4))).image (fun p => D.l p.1 (σ p.2))
  have memU (p : Pt) : p ∈ U ↔ ∃ z ∈ T, ∃ i, D.l z (σ i) = p := by
    constructor
    · intro hp
      obtain ⟨⟨z,i⟩,hz,rfl⟩ := mem_image.mp hp
      exact ⟨z,(mem_product.mp hz).1,i,rfl⟩
    · rintro ⟨z,hz,i,rfl⟩
      exact mem_image_of_mem _ (show (z,i) ∈ T.product (univ : Finset (Fin 4)) from
        mem_product.mpr ⟨hz,mem_univ _⟩)
  have hUS : U ⊆ D.S := by
    intro p hp
    obtain ⟨z,hz,i,rfl⟩ := (memU p).1 hp
    exact (D.on_slot z (hTP hz) _).1
  have hinc (p : Pt) (hp : p ∈ U) (z : Pt) : On (F z) (H p) ↔ On z p := by
    obtain ⟨w,hw,i,rfl⟩ := (memU p).1 hp
    exact lineMap_on hR hχ _ (hcell w hw i).1 z
  let P := T.image F
  let S := U.image H
  let l (w : Pt) (i : Fin 4) := H (D.l (F.symm w) (σ i))
  have hpull (w : Pt) (hw : w ∈ P) : F.symm w ∈ T := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
    simpa only [LinearEquiv.symm_apply_apply] using hz
  have hslot (w : Pt) (hw : w ∈ P) (i : Fin 4) :
      bandLo η (q i) ≤ (l w i).1 ∧ (l w i).1 ≤ bandHi η (q i) := (hcell _ (hpull w hw) i).2
  let cut (i : Fin 4) := bandHi η (q i) + aperture η/4
  have hcut (w : Pt) (hw : w ∈ P) (i j : Fin 4) (hij : i < j) :
      (l w i).1 < cut i ∧ cut i < (l w j).1 := by
    dsimp only [cut]
    have hg := aperture_pos hη
    constructor
    · linarith only [(hslot w hw i).2, hg]
    · linarith only [hgap i j hij, (hslot w hw j).1, hg]
  let D' : OrderedDual := {
    P := P, S := S, l := l, t := cut 0, u := cut 1, v := cut 2
    slope_inj := by
      intro p hp r hr he
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hr
      apply congrArg H
      apply D.slope_inj (hUS ha) (hUS hb)
      exact chart_inj (h := η/2) (t := t) hR.ne' hχ he
    on_slot := by
      intro w hw i
      have hz := hpull w hw
      have hu := (memU _).2 ⟨F.symm w,hz,i,rfl⟩
      refine ⟨mem_image_of_mem H hu,?_⟩
      have h := (hinc _ hu (F.symm w)).2 (D.on_slot _ (hTP hz) _).2
      simpa only [LinearEquiv.apply_symm_apply, On, l] using h
    cap := by
      intro w
      have hsub : S.filter (fun a => w.2 = a.1*w.1+a.2) ⊆
          (D.S.filter (fun a => (F.symm w).2 = a.1*(F.symm w).1+a.2)).image H := by
        intro p hp
        obtain ⟨hp,hon⟩ := mem_filter.mp hp
        obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
        apply mem_image_of_mem H
        refine mem_filter.mpr ⟨hUS ha,(hinc a ha (F.symm w)).1 ?_⟩
        simpa only [LinearEquiv.apply_symm_apply, On] using hon
      exact (card_le_card hsub).trans (card_image_le.trans (D.cap (F.symm w)))
    separated := by
      intro w hw
      have h₀ := hcut w hw 0 1 (by decide)
      have h₁ := hcut w hw 1 2 (by decide)
      have h₂ := hcut w hw 2 3 (by decide)
      exact ⟨h₀.1,h₀.2,h₁.1,h₁.2,h₂.1,h₂.2⟩ }
  have hactive : ∀ p ∈ S, ∃ w ∈ P, ∃ i, l w i = p := by
    intro p hp
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
    obtain ⟨z,hz,i,rfl⟩ := (memU a).1 ha
    exact ⟨F z,mem_image_of_mem F hz,i,by simp only [l, LinearEquiv.symm_apply_apply]⟩
  have hcompact (i : Fin 4) : -1 ≤ bandLo η (q i) ∧ bandHi η (q i) ≤ 0 := by
    have hM : (0 : ℝ) < gridSize η := Nat.cast_pos.mpr (gridSize_pos hη)
    obtain ⟨z,hz⟩ := hne
    have hh := hcell z hz i
    have hlt : (q i : ℝ)/gridSize η - 1 < 0 := lt_of_le_of_lt hh.2.1 (chart_neg hh.1)
    have hqr : (q i : ℝ) < gridSize η := (div_lt_one hM).mp (by linarith only [hlt])
    have hn : (q i).val < gridSize η := by exact_mod_cast hqr
    have hn' : (q i : ℝ)+1 ≤ gridSize η := by exact_mod_cast Nat.succ_le_of_lt hn
    constructor
    · unfold bandLo
      have : 0 ≤ (q i : ℝ)/gridSize η := by positivity
      linarith only [this]
    · have h := (div_le_one hM).mpr hn'
      unfold bandHi bandLo
      rw [add_div] at h
      linarith only [h]
  refine ⟨D',card_image_le.trans (card_le_card hUS),card_image_of_injective T F.injective,
    ⟨hcompact,hslot,hgap,hactive,rfl,rfl,rfl⟩,F,H,σ,U,hUS,rfl,rfl,memU,?_,hinc⟩
  intro z hz i
  exact ⟨(memU _).2 ⟨z,hz,i,rfl⟩,by change l (F z) i = _; simp only [l, LinearEquiv.symm_apply_apply]⟩

/-- Four explicit separated closed cells for a genuine subconfiguration, with cardinalities
and a witness identifying the new geometry with a linear image of the retained old geometry. -/
theorem exists_quantized_reframe (D : OrderedDual) {s : Finset Pt} (hsub : s ⊆ D.P)
    (hs : s.Nonempty) {η : ℝ} (hη : 0 < η)
    (hshape : ∀ z ∈ s, η ≤ shape (D.x z 0) (D.x z 1) (D.x z 2) (D.x z 3) ∧
      shape (D.x z 0) (D.x z 1) (D.x z 2) (D.x z 3) ≤ 1-η) :
    ∃ D' : OrderedDual, D'.S.card ≤ D.S.card ∧
      s.card^2 ≤ 4*D.S.card^2*(gridSize η+1)^4*D'.P.card ∧
      (∃ q : Fin 4 → Fin (gridSize η+1), QuantizedBands η q D') ∧
      ∃ T ⊆ s, PhysicalReframe D T D' := by
  classical
  have hN (i : Fin 4) : (s.image (fun z => D.x z i)).card ≤ D.S.card :=
    (card_le_card (image_subset_image hsub)).trans (D.slot_card_le i)
  obtain ⟨T,hTs,hsize,R,hR,B⟩ := exists_common_chart s hs (fun z => D.x z 0)
    (fun z => D.x z 1) (fun z => D.x z 2) (fun z => D.x z 3)
    ((D.pair_inj 0 2 (by decide)).mono hsub) ((D.pair_inj 1 3 (by decide)).mono hsub)
    hη (fun z hz => D.separated z (hsub hz)) hshape (hN 0) (hN 1) (hN 2) (hN 3)
  have hne : T.Nonempty := by
    by_contra! ht
    simp [ht] at hsize
    exact hs.ne_empty hsize
  have orient : ∃ t χ : ℝ, χ ≠ 0 ∧ ∃ σ : Equiv.Perm (Fin 4), InBands η t R T
      (fun z => χ*D.x z (σ 0)) (fun z => χ*D.x z (σ 1))
      (fun z => χ*D.x z (σ 2)) (fun z => χ*D.x z (σ 3)) := by
    rcases B with B | B
    · exact ⟨D.t,1,one_ne_zero,Equiv.refl _,by simpa only [one_mul, Equiv.refl_apply] using B⟩
    · refine ⟨-D.v,-1,by norm_num,Fin.revPerm,?_⟩
      simp only [neg_one_mul, show Fin.revPerm (0 : Fin 4) = 3 by decide,
        show Fin.revPerm (1 : Fin 4) = 2 by decide, show Fin.revPerm (2 : Fin 4) = 1 by decide,
        show Fin.revPerm (3 : Fin 4) = 0 by decide]
      exact B
  obtain ⟨t,χ,hχ,σ,q,hcell,hgap⟩ := orient
  obtain ⟨D',hS,hP,B',hf⟩ := build_reframe D T (hTs.trans hsub) hne hη hR hχ σ q
    (t := t) (fun z hz i => by
      have hfi : ![χ*D.x z (σ 0),χ*D.x z (σ 1),χ*D.x z (σ 2),χ*D.x z (σ 3)] i =
          χ*D.x z (σ i) := by fin_cases i <;> rfl
      simpa only [hfi, bandHi, bandLo] using hcell z hz i)
    (fun i j hij => by unfold bandHi bandLo; linarith only [hgap i j hij])
  exact ⟨D',hS,by rwa [hP],⟨q,B'⟩,T,hTs,hf⟩

/-- Uniform-band interface, without the optional grid and provenance certificate. -/
theorem exists_uniform_reframe (D : OrderedDual) {s : Finset Pt} (hsub : s ⊆ D.P)
    (hs : s.Nonempty) {η : ℝ} (hη : 0 < η)
    (hshape : ∀ z ∈ s, η ≤ shape (D.x z 0) (D.x z 1) (D.x z 2) (D.x z 3) ∧
      shape (D.x z 0) (D.x z 1) (D.x z 2) (D.x z 3) ≤ 1-η) :
    ∃ D' : OrderedDual, D'.S.card ≤ D.S.card ∧
      s.card^2 ≤ 4*D.S.card^2*(gridSize η+1)^4*D'.P.card ∧ UniformBands (aperture η/2) D' := by
  obtain ⟨D',hS,hP,⟨q,B⟩,_⟩ := exists_quantized_reframe D hsub hs hη hshape
  exact ⟨D',hS,hP,B.uniform⟩

#print axioms planeMap
#print axioms lineMap_on
#print axioms QuantizedBands.roster_bound
#print axioms build_reframe
#print axioms exists_quantized_reframe
#print axioms exists_uniform_reframe

end E101Reframe
