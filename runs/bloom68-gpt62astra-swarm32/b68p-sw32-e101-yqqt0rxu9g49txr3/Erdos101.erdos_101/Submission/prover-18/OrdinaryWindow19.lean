import Submission.StationaryTailUI19
import Submission.PulledFrame19
import Submission.OrdinaryClip19

/-! A rooted lattice observation of the *actual names* in an ordinary model gives
all sites of the strip interlock simultaneously, including proper-flat multiplicities
and the half-width count. Projective scalars and row permutations may depend on
the translate and sample. No measurable choice of the scalars. -/

namespace E101OrdinaryWindow19
noncomputable section
open scoped Classical Topology ENNReal
open Filter MeasureTheory Set Erdos101.Ordinary29 Erdos101.Ordinary29.OrdinaryClip19
open Erdos101.StripMix (Roster Transverse tolerance)
open Erdos101.StripLattice (hits minWidth)
open E101StationaryTail E101GoodReduction E101PulledFrame19 E101CrossUI24
variable {Ω K ι : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [AddAction Site Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (O : OrdinaryModel lattice μ)
    [Field K]

abbrev Col (ι K : Type*) := ι → K
abbrev Iso (ι K : Type*) [Field K] := (ι→K) ≃ₗ[K] (ι→K)

def count (P : Ω → ℕ → Prop) (l : ℕ) (ω : Ω) : ℕ := ((clip O l ω).filter (P ω)).card

theorem measurable_count {P : Ω → ℕ → Prop} (h : ∀ i, MeasurableSet {ω | P ω i}) (l : ℕ) :
    Measurable (count O P l) :=
  Measurable.of_discrete.comp (measurable_filter_clip O l (fun ω ↦ {i | P ω i})
    (fun i ↦ (O.layout.hline i).inter (h i)))

def roster (q : Ω → ℕ → Col ι K) (l : ℕ) (ω : Ω) : Roster ℕ l where
  slope := O.layout.m ω
  offset := O.layout.b ω
  active := {i | i ∈ O.layout.line ω ∧ q ω i ≠ 0}
  near x := (oldClip O l x ω).filter (fun i ↦ q ω i ≠ 0)
  mem_near x i := by
    simp only [Finset.mem_filter, mem_oldClip,hits,mem_ofPred_eq]; tauto

def mask (P : Ω → ℕ → Prop) (ω : Ω) : Set ℕ := {i | P ω i}

def RayAt (q : Ω → ℕ → Col ι K) (A : Site → Ω → Iso ι K) (ω : Ω) : Prop :=
  ∀ x i, i ∈ O.layout.line ω → ∃ u : Kˣ,
    q (x +ᵥ ω) (O.lineMove.perm x ω i) = (u:K) • A x ω (q ω i)

def MaskAt (P : Ω → ℕ → Prop) (ω : Ω) : Prop :=
  ∀ x i, i ∈ O.layout.line ω → (P (x +ᵥ ω) (O.lineMove.perm x ω i) ↔ P ω i)

variable {q : Ω → ℕ → Col ι K} {A : Site → Ω → Iso ι K} {ω : Ω}

lemma nz_iff (ray : RayAt O q A ω) (x : Site) {i : ℕ} (hi : i ∈ O.layout.line ω) :
    q (x +ᵥ ω) (O.lineMove.perm x ω i) ≠ 0 ↔ q ω i ≠ 0 := by
  obtain ⟨u,hu⟩ := ray x i hi
  simp [hu]

lemma pick_count (l : ℕ) {P : Ω → ℕ → Prop} (p : MaskAt O P ω)
    (sub : ∀ i ∈ O.layout.line ω, P ω i → q ω i ≠ 0) (x : Site) :
    ((roster O q l ω).pick (mask P ω)).count x = (count O P l (x +ᵥ ω) : ℝ) := by
  have h : ((roster O q l ω).pick (mask P ω)).near x = (oldClip O l x ω).filter (P ω) := by
    ext i
    change (i ∈ ((oldClip O l x ω).filter fun i ↦ q ω i ≠ 0).filter (P ω)) ↔ i ∈ (oldClip O l x ω).filter (P ω)
    simp only [Finset.mem_filter,mem_oldClip]
    exact ⟨fun hh ↦ ⟨hh.1.1,hh.2⟩,fun hh ↦ ⟨⟨hh.1,sub i hh.1.1 hh.2⟩,hh.2⟩⟩
  have e := congrArg Finset.card (map_filter_oldClip O l x ω (mask P ω) (mask P (x +ᵥ ω)) (p x))
  rw [Finset.card_map] at e
  rw [Roster.count,h]; exact_mod_cast e

lemma pick_half (l : ℕ) {P : Ω → ℕ → Prop} (p : MaskAt O P ω)
    (sub : ∀ i ∈ O.layout.line ω, P ω i → q ω i ≠ 0) (x : Site) :
    ((((roster O q l ω).pick (mask P ω)).half x).card : ℝ) = (count O P (l/2) (x +ᵥ ω) : ℝ) := by
  have e : ((roster O q l ω).pick (mask P ω)).half x = ((roster O q (l/2) ω).pick (mask P ω)).near x := by
    ext i
    rw [Erdos101.StripMix.half_mem,Roster.mem_near]
    rfl
  rw [e]; exact pick_count O _ p sub x

def menu (q : Ω → ℕ → Col ι K) (l : ℕ) (ω : Ω) : Finset (Col ι K) :=
  (clip O l ω).image (q ω)

omit [Field K] in
lemma mem_menu (q : Ω → ℕ → Col ι K) {l : ℕ} {ω : Ω} {j : ℕ} (hj : j ∈ clip O l ω) : q ω j ∈ menu O q l ω :=
  Finset.mem_image.mpr ⟨j,hj,rfl⟩

omit [Field K] in
theorem measurableSet_menu [Countable K] [Fintype ι] (hq : ∀ i v, MeasurableSet {ω | i ∈ O.layout.line ω ∧ q ω i = v})
    (l : ℕ) (M : Finset (Col ι K)) : MeasurableSet {ω | menu O q l ω ⊆ M} := by
  have hm : ∀ i, MeasurableSet {ω | i ∈ O.layout.line ω ∧ q ω i ∈ M} := by
    intro i
    rw [show {ω | i ∈ O.layout.line ω ∧ q ω i ∈ M} = ⋃ v : M, {ω | i ∈ O.layout.line ω ∧ q ω i = v.1} by ext; simp]
    exact .iUnion (fun v ↦ hq i v)
  have eq : {ω | menu O q l ω ⊆ M} = ⋂ i, {ω | i ∉ clip O l ω ∨ (i ∈ O.layout.line ω ∧ q ω i ∈ M)} := by
    ext z
    simp only [menu,Finset.image_subset_iff,mem_iInter,mem_ofPred_eq]
    exact ⟨fun h i ↦ or_iff_not_imp_left.mpr fun hi ↦ ⟨((mem_clip O).1 (not_not.mp hi)).1,h i (not_not.mp hi)⟩,
      fun h i hi ↦ ((h i).resolve_left (not_not_intro hi)).2⟩
  rw [eq]; exact .iInter fun i ↦ (measurableSet_setOfPred.mpr (measurable_finset_iff.mp (measurable_clip O l) i)).compl.union (hm i)

def flatBad (q : Ω → ℕ → Col ι K) (t R : ℝ) : Set Ω :=
  {ω | ∃ W : Submodule K (Col ι K), W ≠ ⊤ ∧ t*R ≤ (((O.layout.slab ω R).filter (fun i ↦ q ω i ≠ 0 ∧ q ω i ∈ W)).card : ℝ)}

lemma rosterCap (ray : RayAt O q A ω) (l : ℕ) {t : ℝ} (x : Site)
    (h : x +ᵥ ω ∉ flatBad O q t l) : RosterCap (K:=K) ((roster O q l ω).near x) (q ω) ⌊t*l⌋₊ := by
  intro W hW
  let z := x +ᵥ ω
  let e := O.lineMove.perm x ω
  let W' := Submodule.orderIsoMapComap (A x ω) W
  have ne : W' ≠ ⊤ := by simpa [W'] using hW
  have hl : (((O.layout.slab z l).filter fun i ↦ q z i ≠ 0 ∧ q z i ∈ W').card:ℝ) < t*l :=
    lt_of_not_ge fun hh ↦ h ⟨W',ne,hh⟩
  apply Nat.le_floor
  apply le_trans _ hl.le
  exact_mod_cast (show (((roster O q l ω).near x).filter fun i ↦ q ω i ∈ W).card ≤ _ from by
    rw [← Finset.card_map e.toEmbedding]
    apply Finset.card_le_card
    intro j hj; obtain ⟨i,hi,rfl⟩ := Finset.mem_map.1 hj
    obtain ⟨hi,hWmem⟩ := Finset.mem_filter.1 hi
    have ho : i ∈ O.layout.line ω := (((roster O q l ω).mem_near x i).mp hi).1.1
    have hn := (mem_oldClip_iff_move O).mp (Finset.mem_filter.mp hi).1
    have nz := (nz_iff O ray x ho).mpr (Finset.mem_filter.mp hi).2
    obtain ⟨u,he⟩ := ray x i ho
    exact Finset.mem_filter.mpr ⟨hn,nz,by
      change q (x +ᵥ ω) (O.lineMove.perm x ω i) ∈ W'
      rw [he,W'.smul_mem_iff u.ne_zero]
      exact ⟨q ω i,hWmem,rfl⟩⟩)

variable [Fintype ι]

theorem measurableSet_flatBad [Countable K] (hq : ∀ i v, MeasurableSet {ω | i ∈ O.layout.line ω ∧ q ω i = v})
    (t R : ℝ) : MeasurableSet (flatBad O q t R) := by
  have : Countable (Submodule K (ι→K)) :=
    Function.Surjective.countable (f := fun I : Finset (ι→K) ↦ Submodule.span K (I:Set (ι→K))) IsNoetherian.noetherian
  have hm (W : Submodule K (ι→K)) : Measurable fun ω ↦ (O.layout.slab ω R).filter (fun i ↦ q ω i ≠ 0 ∧ q ω i ∈ W) := by
    apply measurable_finset_iff.mpr; intro i
    have he : {ω | i ∈ (O.layout.slab ω R).filter (fun i ↦ q ω i ≠ 0 ∧ q ω i ∈ W)} =
        {ω | |O.layout.b ω i| ≤ R} ∩ ⋃ v : {v : ι→K // v ≠ 0 ∧ v ∈ W}, {ω | i ∈ O.layout.line ω ∧ q ω i = v.1} := by
      ext z
      simp only [Finset.mem_filter,Layout.mem_slab,mem_inter_iff,mem_iUnion,mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨h.1.2,⟨q z i,h.2⟩,h.1.1,rfl⟩,fun ⟨hb,⟨v,hv⟩,hl,hv'⟩ ↦ ⟨⟨hl,hb⟩,hv' ▸ hv⟩⟩
    apply measurableSet_setOfPred.mp; rw [he]
    exact (measurableSet_le (O.layout.hb i).abs measurable_const).inter (.iUnion fun v ↦ hq i v)
  rw [show flatBad O q t R = ⋃ W : {W : Submodule K (ι→K) // W ≠ ⊤}, {ω | t*R ≤ (((O.layout.slab ω R).filter (fun i ↦ q ω i ≠ 0 ∧ q ω i ∈ W.1)).card : ℝ)} by
    ext; simp [flatBad]]
  exact .iUnion fun W ↦ measurableSet_le measurable_const ((Measurable.of_discrete (f := fun s : Finset ℕ ↦ (s.card:ℝ))).comp (hm W.1))

def cert {P Q : Ω → ℕ → Prop} {a Λ δ : ℝ} (ray : RayAt O q A ω)
    (selP : MaskAt O P ω) (selQ : MaskAt O Q ω)
    (incP : ∀ i ∈ O.layout.line ω, P ω i → q ω i ≠ 0)
    (incQ : ∀ i ∈ O.layout.line ω, Q ω i → q ω i ≠ 0)
    (cross : ∀ i ∈ O.layout.line ω, P ω i → ∀ j ∈ O.layout.line ω, Q ω j → δ ≤ |O.layout.m ω i - O.layout.m ω j|)
    (ha : 0<a) (hΛ : 0≤Λ) (n : ℕ) :
    let l := 2*n+2
    let τ := tolerance O.M δ (2*minWidth O.M) a Λ
    let C := count O P
    let D := count O Q
    Window ℕ (fun x o ↦ x +ᵥ o) ω l O.M δ a Λ (pulled (Pi.basisFun K ι) A ω)
      (crossBad C D a Λ (fun k ↦ flatBad O q (τ/2) (2*k+2:ℕ)) n)
      (menu O q l) (fun o ↦ ENNReal.ofReal (normProduct C D l o)) := by
  dsimp only
  let l := 2*n+2
  let F := roster O q l ω
  let τ := tolerance O.M δ (2*minWidth O.M) a Λ
  let b := ⌊(τ/2)*l⌋₊
  let C := count O P
  let D := count O Q
  let Bad := crossBad C D a Λ (fun k ↦ flatBad O q (τ/2) (2*k+2:ℕ)) n
  have eqC (x : Site) : (F.pick (mask P ω)).count x = (C l (x +ᵥ ω) : ℝ) := pick_count O _ selP incP x
  have eqD (x : Site) : (F.pick (mask Q ω)).count x = (D l (x +ᵥ ω) : ℝ) := pick_count O _ selQ incQ x
  have eqH (x : Site) : (((F.pick (mask P ω)).half x).card:ℝ) = (C (n+1) (x +ᵥ ω):ℝ) := by
    have e := pick_half O l selP incP x
    rwa [show l/2=n+1 by dsimp only [l];omega] at e
  have good {x : Site} (h : x +ᵥ ω ∉ Bad) := notMem_crossBad.mp h
  refine { F := F, I := mask P ω, J := mask Q ω, q := q ω, X := fun x i ↦ q (x +ᵥ ω) (O.lineMove.perm x ω i),
           budget := fun _ ↦ b, trans := ?_, weight := ?_, counts := ?_, half := ?_, cap := ?_, small := ?_, roster := ?_, coords := ?_ }
  · exact ⟨fun i hi ↦ O.bound ω i hi.1.1,fun i hi ↦ O.bound ω i hi.1.1,fun i hi j hj ↦ cross i hi.1.1 hi.2 j hj.1.1 hj.2⟩
  · intro x; simp only [eqC,eqD,normProduct]; rfl
  · intro x hx; rw [eqC,eqD]; obtain ⟨h1,h2,h3,h4,_⟩ := (good hx).1; exact ⟨⟨h1,h2⟩,h3,h4⟩
  · intro x hx; rw [eqH]; exact (good hx).1.2.2.2.2
  · intro x hx; exact rosterCap O ray l x (good hx).2
  · intro x _
    have hτ := Erdos101.StripMix.tolerance_pos O.M δ (2*minWidth O.M) a Λ ha hΛ
    have e := Nat.floor_le (show 0≤(τ/2)*(l:ℝ) by exact mul_nonneg (by linarith only [hτ] : 0 ≤ τ/2) (Nat.cast_nonneg _))
    change (2:ℝ)*b ≤ τ*(l:ℝ)
    dsimp only [b]; linarith
  · intro x i hi
    apply mem_menu O
    apply (mem_oldClip_iff_move O).mp; apply (mem_oldClip O).mpr
    have bnd := (F.mem_near x i).mp hi
    exact ⟨bnd.1.1,bnd.2⟩
  · intro x i hi; rw [standard_coords]; exact ray x i ((F.mem_near x i).mp hi).1.1

theorem chart_of_dust_cut [NumberField K] [Nonempty ι] [MeasurableSpace K] [MeasurableSingletonClass K]
    [MeasurableSpace (Module.Basis ι K (ι→K))]
    {P Q : Ω → ℕ → Prop} {δ : ℝ} (hδ : 0<δ)
    (mP : ∀ i, MeasurableSet {ω | P ω i}) (mQ : ∀ i, MeasurableSet {ω | Q ω i})
    (cP : ∀ g : Site, ∀ᵐ ω ∂μ, ∀ i ∈ O.layout.line ω, P (g +ᵥ ω) (O.lineMove.perm g ω i) ↔ P ω i)
    (cQ : ∀ g : Site, ∀ᵐ ω ∂μ, ∀ i ∈ O.layout.line ω, Q (g +ᵥ ω) (O.lineMove.perm g ω i) ↔ Q ω i)
    (incP : ∀ᵐ ω ∂μ, ∀ i ∈ O.layout.line ω, P ω i → q ω i ≠ 0)
    (incQ : ∀ᵐ ω ∂μ, ∀ i ∈ O.layout.line ω, Q ω i → q ω i ≠ 0)
    (cross : ∀ᵐ ω ∂μ, ∀ i ∈ O.layout.line ω, P ω i → ∀ j ∈ O.layout.line ω, Q ω j → δ ≤ |O.layout.m ω i - O.layout.m ω j|)
    (hq : ∀ i v, MeasurableSet {ω | i ∈ O.layout.line ω ∧ q ω i = v})
    (ray : ∀ g : Site, ∀ᵐ ω ∂μ, ∀ i ∈ O.layout.line ω, ∃ u : Kˣ,
       q (g +ᵥ ω) (O.lineMove.perm g ω i) = (u:K) • A g ω (q ω i))
    (mA : ∀ g i j, Measurable fun ω ↦ A g ω (Pi.basisFun K ι j) i)
    (comp : ∀ g e : Site, ∀ᵐ ω ∂μ, ∃ u : Kˣ, ∀ v, A e (g +ᵥ ω) (A g ω v) = (u:K) • A (e+g) ω v)
    (cut : ∃ a Λ : ℝ, 0<a ∧ 0<Λ ∧ Tendsto (fun n ↦ μ.real {ω | ¬ Good (count O P) (count O Q) a Λ n ω}) atTop (𝓝 0) ∧
      ∀ E : ℕ → Set Ω, (∀ n, MeasurableSet (E n)) → Tendsto (fun n ↦ μ.real (E n)) atTop (𝓝 0) →
        Tendsto (fun n ↦ ∫⁻ ω in E n, 1+ENNReal.ofReal (normProduct (count O P) (count O Q) (2*n+2) ω) ∂μ) atTop (𝓝 0))
    (dust : ∀ t : ℝ, 0<t → Tendsto (fun R : ℝ ↦ μ.real (flatBad O q t R)) atTop (𝓝 0))
    {ε : ℝ≥0∞} (hε : 0<ε) : ChartResult μ (fun g o ↦ g +ᵥ o) (pulled (Pi.basisFun K ι) A) A ε := by
  obtain ⟨a,Λ,ha,hΛ,gr,ui⟩ := cut
  let τ := tolerance O.M δ (2*minWidth O.M) a Λ
  let : Countable K := Finsupp.Countable.of_moduleFinite (R:=ℚ)
  have ht : 0<τ/2 := half_pos (Erdos101.StripMix.tolerance_pos _ _ _ _ _ ha hΛ.le)
  have hwide : Tendsto (fun n : ℕ ↦ ((2*n+2:ℕ):ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n ↦ show n ≤ 2*n+2 by omega) tendsto_id)
  refine exists_chart_of_crossUI (α:=ℕ) (H:=O.M) (fun o ↦ zero_vadd _ o) (fun e s o ↦ (add_vadd e s o).symm) O.preserving hδ ha hΛ.le
    (pulled (Pi.basisFun K ι) A) (fun e ↦ measurable_of_coords _ (mA e)) A (move_ae _ comp)
    (fun n ↦ menu O q (2*n+2)) (fun n M ↦ measurableSet_menu O hq _ M) (count O P) (count O Q)
    (measurable_count O mP) (measurable_count O mQ) gr ui (fun n ↦ measurableSet_flatBad O hq (τ/2) (2*n+2:ℕ)) ((dust _ ht).comp hwide) ?_ hε
  exact Eventually.of_forall fun n ↦ by
    filter_upwards [ae_all_iff.mpr cP,ae_all_iff.mpr cQ,ae_all_iff.mpr ray,incP,incQ,cross] with o p c r ip iq cr
    exact ⟨cert O r p c ip iq cr ha hΛ.le n⟩

omit [StandardBorelSpace Ω] [Fintype ι] in
theorem global_of_ergodic [ErgodicVAdd Site Ω μ] [NumberField K]
    [MeasurableSpace (Module.Basis ι K (ι→K))] {A : Site → Ω → Iso ι K}
    {B : Ω → Site → Module.Basis ι K (ι→K)} (h : ChartResult μ (fun g o ↦ g +ᵥ o) B A 1) :
    ∃ S : Finset (NumberField.FinitePlace K), ∃ chart : Ω → Module.Basis ι K (ι→K),
      Measurable chart ∧ ∀ g : Site, ∀ᵐ ω ∂μ, Away placeVal S ((chart ω).map (A g ω)) (chart (g +ᵥ ω)) := by
  obtain ⟨S,R,X,hR,hX,small,sub,inv,b,mb,_,cov⟩ := h
  have c := ErgodicVAdd.aeconst_of_forall_preimage_vadd_ae_eq (G:=Site) (μ:=μ) hX fun g ↦ .of_eq (Set.ext (inv g))
  have con : ∀ᵐ ω ∂μ, ω ∈ X := by
    apply (Filter.eventuallyConst_set.mp c).resolve_right
    intro hn
    have hzero : μ R = 0 := measure_mono_null sub (measure_eq_zero_iff_ae_notMem.mpr hn)
    simp [measure_compl hR,hzero] at small
  exact ⟨S,b,mb,fun g ↦ con.mp ((cov g).mono fun _ h₀ h₁ ↦ h₀ h₁)⟩

end
end E101OrdinaryWindow19
