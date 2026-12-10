import Submission.ArithmeticCut

/-! Finite rational menus of named rays: after removing finitely many places, every
full-rank subroster stays full rank on reduction. This is uniform in the listing,
its multiplicities and the subroster, and gives one binary separating cut simultaneously
valid at every good frame. -/
namespace E101GoodReduction
open E101ArithmeticCut Finset Set Filter Function NumberField
open scoped NNReal
noncomputable section

variable {P K Γ ι : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] [Fintype ι]

def placeVal {K : Type*} [Field K] [NumberField K] (p : FinitePlace K) : Valuation K ℝ≥0 where
  toFun x := ⟨p x,apply_nonneg p x⟩
  map_one' := NNReal.eq (map_one p)
  map_zero' := NNReal.eq (map_zero p)
  map_mul' a b := NNReal.eq (map_mul p a b)
  map_add_le_max' a b := by exact_mod_cast (FinitePlace.add_le p a b)

theorem cofinite_integral {K : Type*} [Field K] [NumberField K] (x : K) :
    ∀ᶠ p : FinitePlace K in cofinite, placeVal p x ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  have ev : ∀ᶠ p : FinitePlace K in cofinite, p x = 1 :=
    mem_cofinite.mpr (FinitePlace.hasFiniteMulSupport hx)
  filter_upwards [ev] with p hp
  exact_mod_cast (show (placeVal p x : ℝ) ≤ ((1:ℝ≥0):ℝ) from hp.le)

def copy (v : Valuation K Γ) (a : K) : O v :=
  if h : v a ≤ 1 then ⟨a,(v.mem_valuationSubring_iff _).mpr h⟩ else 0

lemma copy_eq {v : Valuation K Γ} {a : K} (h : v a ≤ 1) : (copy v a : K) = a := by simp [copy,h]

def rv (v : Valuation K Γ) (x : ι → K) : ι → k v := fun i ↦ red v (copy v (x i))

def MenuOK (v : Valuation K Γ) (M : Finset (ι → K)) : Prop :=
  (∀ x ∈ M, ∀ i, v (x i) ≤ 1) ∧ ∀ s : Finset (ι → K), s ⊆ M →
    Submodule.span K (s:Set (ι → K)) = ⊤ → Submodule.span (k v) (rv v '' (s : Set (ι → K))) = ⊤

variable (v : P → Valuation K Γ) (units : ∀ x : K, ∀ᶠ p : P in cofinite, v p x ≤ 1)
include units

private theorem ev_coords (s : Finset (ι → K)) : ∀ᶠ p : P in cofinite, ∀ x ∈ s, ∀ i, v p (x i) ≤ 1 :=
  (eventually_all_finset _).mpr fun x _ ↦ eventually_all.mpr fun i ↦ units (x i)

private theorem ev_span (s : Finset (ι → K)) (hfull : Submodule.span K (s:Set (ι → K)) = ⊤) :
    ∀ᶠ p : P in cofinite, Submodule.span (k (v p)) (rv (v p) '' (s : Set (ι → K))) = ⊤ := by
  classical
  choose a ha using (show ∀ i : ι, ∃ a : (ι → K) → K, ∑ x ∈ s, a x • x = Pi.single i 1 from by
    intro i
    obtain ⟨a,_,ha⟩ := Submodule.mem_span_finset.mp (show Pi.single i (1:K) ∈ Submodule.span K (s:Set (ι→K)) by rw [hfull]; simp)
    exact ⟨a,ha⟩)
  have ea : ∀ᶠ p : P in cofinite, ∀ i, ∀ x ∈ s, v p (a i x) ≤ 1 :=
    eventually_all.mpr fun i ↦ (eventually_all_finset _).mpr fun x _ ↦ units _
  filter_upwards [ev_coords v units s,ea] with p hx hcoeff
  let R := k (v p)
  let W := Submodule.span R (rv (v p) '' (s:Set (ι→K)))
  have basis (i : ι) : Pi.single i (1:R) ∈ W := by
    let C x := copy (v p) (a i x)
    let Q (x : ι → K) (j : ι) := copy (v p) (x j)
    have H (j : ι) : ∑ x ∈ s, C x * Q x j = Pi.single (M:=fun _ : ι ↦ O (v p)) i 1 j := by
      apply Subtype.ext
      push_cast
      have e := congrFun (ha i) j
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply] at e
      rw [Pi.single_apply]; split_ifs at * <;> push_cast <;> refine (Finset.sum_congr rfl (fun x hxs ↦ ?_)).trans e <;>
        rw [copy_eq (hcoeff i x hxs),copy_eq (hx x hxs j)]
    have hr : ∑ x ∈ s, (red (v p) (C x)) • (rv (v p) x) = Pi.single i (1:R) := by
      ext j
      simpa only [red,rv,Q,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_sum,map_mul,Pi.single_apply,
        apply_ite,map_one,map_zero] using congrArg (IsLocalRing.residue _) (H j)
    rw [←hr]
    exact W.sum_mem (fun x hxs ↦ W.smul_mem _ (Submodule.subset_span ⟨x,hxs,rfl⟩))
  change W = ⊤
  rw [←(Pi.basisFun R ι).span_eq]
  exact le_antisymm (by rw [(Pi.basisFun R ι).span_eq]; exact le_top) (Submodule.span_le.mpr (by
    rintro _ ⟨i,rfl⟩; change Pi.basisFun R ι i ∈ W; rw [Pi.basisFun_apply]; exact basis i))

theorem menu_cofinite (M : Finset (ι → K)) : ∀ᶠ p : P in cofinite, MenuOK (v p) M := by
  classical
  have allS : ∀ᶠ p : P in cofinite, ∀ s ∈ M.powerset,
      Submodule.span K (s:Set (ι → K)) = ⊤ → Submodule.span (k (v p)) (rv (v p) '' (s:Set (ι → K))) = ⊤ := by
    apply (eventually_all_finset _).mpr
    intro s _
    by_cases hs : Submodule.span K (s:Set (ι → K)) = ⊤
    · filter_upwards [ev_span v units s hs] with p hp using fun _ ↦ hp
    · simp [hs]
  filter_upwards [ev_coords v units M,allS] with p hp hs
  exact ⟨hp,fun s hsub ↦ hs s (mem_powerset.mpr hsub)⟩

theorem exists_good_tail (M : Finset (ι → K)) : ∃ S : Finset P, ∀ p ∉ S, MenuOK (v p) M := by
  have h := mem_cofinite.mp (menu_cofinite v units M)
  exact ⟨h.toFinset,fun p hp ↦ by simpa using hp⟩

omit units
variable {α V U : Type*} [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]

def RosterCap (A : Finset α) (X : α → V) (b : ℕ) : Prop :=
  ∀ W : Submodule K V, W ≠ ⊤ → (by classical exact (A.filter fun a ↦ X a ∈ W).card) ≤ b

theorem cap_of_equiv {A : Finset α} {X : α → V} {Y : α → U} {b : ℕ}
    (e : V ≃ₗ[K] U) (h : RosterCap (K:=K) A X b)
    (hy : ∀ a ∈ A, ∃ u : Kˣ, Y a = (u:K) • e (X a)) : RosterCap (K:=K) A Y b := by
  classical
  intro W hW
  have ne : W.comap e.toLinearMap ≠ ⊤ := fun he ↦ hW ((Submodule.comap_injective_of_surjective e.surjective)
    (he.trans (Submodule.comap_top _).symm))
  apply le_trans (Finset.card_le_card (t:=A.filter fun a ↦ X a ∈ W.comap e.toLinearMap) ?_) (h _ ne)
  intro a ha
  obtain ⟨ha,hw⟩ := mem_filter.mp ha
  obtain ⟨u,hu⟩ := hy a ha
  exact mem_filter.mpr ⟨ha,(W.smul_mem_iff u.ne_zero).mp (hu ▸ hw)⟩

private def dot {F : Type*} [Field F] (r : ι → F) : (ι → F) →ₗ[F] F :=
  ∑ i, r i • LinearMap.proj i

private lemma dot_apply {F : Type*} [Field F] (r y : ι → F) : dot r y = ∑ i, r i*y i := by simp [dot]

private lemma dot_ne_zero {F : Type*} [Field F] {r : ι → F} (hr : r ≠ 0) : dot r ≠ 0 := by
  classical
  intro h
  apply hr
  ext j
  have hh := DFunLike.congr_fun h (Pi.single j (1:F))
  simpa [dot_apply,Pi.single_apply,mul_ite] using hh

theorem reduced_cap {A : Finset α} {X : α → ι → K} {b : ℕ}
    {w : Valuation K Γ} {M : Finset (ι → K)} (h : MenuOK w M) (hM : ∀ a ∈ A, X a ∈ M)
    (hcap : RosterCap (K:=K) A X b) {r : ι → k w} (hr : r ≠ 0) :
    (by classical exact (A.filter fun a ↦ residueEval w r (fun j ↦ copy w (X a j)) = 0).card) ≤ b := by
  classical
  let B := A.filter fun a ↦ residueEval w r (fun j ↦ copy w (X a j)) = 0
  let s := B.image X
  let W := Submodule.span K (s:Set (ι → K))
  have ne : W ≠ ⊤ := by
    intro he
    have incl : s ⊆ M := by
      intro x hx; obtain ⟨a,ha,rfl⟩ := mem_image.mp hx; exact hM _ (mem_filter.mp ha).1
    have hsp := h.2 s incl he
    have le : Submodule.span (k w) (rv w '' (s:Set (ι → K))) ≤ (dot r).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x,hx,rfl⟩
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      exact (dot_apply _ _).trans (mem_filter.mp ha).2
    exact dot_ne_zero hr (LinearMap.ker_eq_top.mp (top_unique (hsp ▸ le)))
  apply le_trans (Finset.card_le_card (t:=A.filter fun a ↦ X a ∈ W) ?_) (hcap W ne)
  intro a ha
  exact mem_filter.mpr ⟨(mem_filter.mp ha).1,Submodule.subset_span (mem_image_of_mem _ (show a ∈ B from ha))⟩

def Same (w : Valuation K Γ) (B C : Module.Basis ι K V) : Prop :=
  ∃ u : Kˣ, ∀ x, InLattice w B x ↔ InLattice w C ((u:K) • x)

def Away (S : Finset P) (B C : Module.Basis ι K V) := ∀ p ∉ S, Same (v p) B C

section Sep
variable [Nonempty ι]

theorem separating_menu_cut {S : Finset P} {M : Finset (ι → K)}
    (tailOK : ∀ p ∉ S, MenuOK (v p) M) (B C : Module.Basis ι K V) (ne : ¬Away v S B C) :
    ∃ p ∉ S, ∃ (f g : V →ₗ[K] K) (c : Γ), f ≠ 0 ∧ g ≠ 0 ∧
      (¬(dualCapacity (v p) B f ≤ c*dualCapacity (v p) B g ↔
         dualCapacity (v p) C f ≤ c*dualCapacity (v p) C g)) ∧
      ∀ (D : Module.Basis ι K V) (A : Finset α) (q : α → V) (X : α → ι → K) (b : ℕ),
        RosterCap (K:=K) A q b → (∀ a ∈ A, X a ∈ M) →
        (∀ a ∈ A, ∃ u : Kˣ, X a = (u:K) • D.equivFun (q a)) →
        (by classical exact (A.filter fun a ↦
          ¬ (v p (f (q a)) ≤ c*v p (g (q a)) ↔ dualCapacity (v p) D f ≤ c*dualCapacity (v p) D g)).card) ≤ 2*b := by
  classical
  unfold Away at ne; push Not at ne
  obtain ⟨p,hp,hBC⟩ := ne
  obtain ⟨f,g,hf,hg,c,cut⟩ := separating_dual_cut (v p) B C hBC
  refine ⟨p,hp,f,g,c,hf,hg,cut,?_⟩
  intro D A q X b cap menu coords
  have loc := cap_of_equiv D.equivFun cap coords
  apply label_mismatch_card_le (v p) A q D (fun a j ↦ copy (v p) (X a j)) ?_ b f g hf hg c
    (fun _ ↦ reduced_cap (tailOK _ hp) menu loc)
  intro a ha
  obtain ⟨u,hu⟩ := coords a ha
  use u
  calc (u:K) • q a = D.equivFun.symm (X a) := by rw [hu,map_smul,D.equivFun.symm_apply_apply]
       _ = _ := by
         rw [Module.Basis.equivFun_symm_apply]
         exact sum_congr rfl fun j _ ↦ by rw [copy_eq ((tailOK _ hp).1 _ (menu _ ha) j)]

end Sep

theorem high_menu {Ω X : Type*} [MeasurableSpace Ω] [Countable X] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsFiniteMeasure μ] (L : Ω → Finset X) (hL : ∀ s, MeasurableSet {ω | L ω ⊆ s})
    {ε : ENNReal} (hε : 0<ε) : ∃ M : Finset X, μ {ω | ¬ L ω ⊆ M} < ε := by
  classical
  let E (M : Finset X) := {ω | ¬ L ω ⊆ M}
  have hE : (⋂ M, E M) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro ω hi
    exact (mem_iInter.mp hi (L ω)) (Finset.Subset.rfl)
  have cv := MeasureTheory.tendsto_measure_iInter_atTop (μ:=μ) (s:=E)
    (fun M ↦ (hL M).compl.nullMeasurableSet) (fun i j hij _ hn hle ↦ hn (hle.trans hij))
    ⟨∅, MeasureTheory.measure_ne_top _ _⟩
  rw [hE,MeasureTheory.measure_empty] at cv
  exact (cv.eventually_lt_const hε).exists

omit [Fintype ι] in
theorem same_equiv (w : Valuation K Γ) : Equivalence (Same (ι:=ι) (V:=V) w) where
  refl B := ⟨1,by simp⟩
  symm := by
      rintro B C ⟨u,hu⟩
      exact ⟨u⁻¹,fun x ↦ by simpa using (hu ((↑(u⁻¹) : K) • x)).symm⟩
  trans := by
    rintro B C D ⟨u,hu⟩ ⟨t,ht⟩
    exact ⟨t*u, fun x ↦ by simpa only [Units.val_mul,mul_smul] using (hu x).trans (ht ((u:K) • x))⟩

omit [Fintype ι] in
theorem same_map (w : Valuation K Γ) (e : V ≃ₗ[K] U) (B C : Module.Basis ι K V) :
    Same w (B.map e) (C.map e) ↔ Same w B C := by
  have he (D : Module.Basis ι K V) (z : U) : InLattice w (D.map e) z ↔ InLattice w D (e.symm z) := by
    rfl
  constructor <;> rintro ⟨u,hu⟩ <;> refine ⟨u,fun x ↦ ?_⟩
  · simpa only [he,map_smul,e.symm_apply_apply] using hu (e x)
  · simpa only [he,map_smul] using hu (e.symm x)

def awaySetoid (S : Finset P) : Setoid (Module.Basis ι K V) where
  r := Away v S
  iseqv := ⟨fun B _p _ ↦ (same_equiv _).refl B,fun h p hp ↦ (same_equiv _).symm (h p hp),
    fun h h' p hp ↦ (same_equiv _).trans (h p hp) (h' p hp)⟩

omit [Fintype ι] in
theorem away_map (S : Finset P) (e : V ≃ₗ[K] U) (B C : Module.Basis ι K V) :
    Away v S (B.map e) (C.map e) ↔ Away v S B C := by
  exact ⟨fun h p hp ↦ (same_map _ _ _ _).mp (h p hp), fun h p hp ↦ (same_map _ _ _ _).mpr (h p hp)⟩

end
end E101GoodReduction
