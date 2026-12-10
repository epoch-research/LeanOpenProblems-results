import Submission.SuspensionRoster24
import Submission.OrdinaryRosterMotion29

/-! Unit-square suspension of the actual ordinary layout. The numerical records move along with
its phase. Integer translation ergodicity suffices for real translation ergodicity upstairs. -/
noncomputable section
namespace E101Ord24
open Set Filter Function MeasureTheory Erdos101.Ordinary29 E101MaxFlat24
open E101Susp24 (Phase phase point point_rot jump step emb lifted)
open scoped ENNReal Topology

variable {X : Type*} [MeasurableSpace X] [AddAction Site X]

abbrev T (g : Site) (x : X) := g +ᵥ x

scoped instance (priority := 2000) action : AddAction Plane (Phase × X) where
  vadd := step T
  zero_vadd := E101Susp24.step_zero (zero_vadd Site)
  add_vadd t u z := (E101Susp24.step_add (fun n h x => (add_vadd n h x).symm) t u z).symm

variable [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
variable (O : OrdinaryModel lattice μ)

include O in
lemma joint : Measurable (fun z : Plane × (Phase × X) => z.1 +ᵥ z.2) :=
  E101Susp24.step_measurable fun n => (O.preserving n).measurable

include O in
lemma preserving (t : Plane) : MeasurePreserving (t +ᵥ · : Phase × X → _) (phase.prod μ) (phase.prod μ) :=
  E101Susp24.step_preserving O.preserving t

include O in
lemma measurableVAdd : MeasurableVAdd₂ Plane (Phase × X) := ⟨joint O⟩

include O in
lemma ergodic_of_joint (h : JointErgodic μ T) : ErgodicVAdd Plane (Phase × X) (phase.prod μ) where
  measure_preimage_vadd := fun t _ hs => (preserving O t).measure_preimage hs.nullMeasurableSet
  aeconst_of_forall_preimage_vadd_ae_eq := fun hs hi => eventuallyConst_set.mpr
    (E101Susp24.step_ergodic O.preserving h _ hs hi)

include O in
lemma ergodic [ErgodicVAdd Site X μ] : ErgodicVAdd Plane (Phase × X) (phase.prod μ) :=
  ergodic_of_joint O fun _ hs hi => eventuallyConst_set.mp
    (ErgodicVAdd.aeconst_of_forall_preimage_vadd_ae_eq (G := Site) hs hi)

lemma intercept_err (z : Phase × X) {i : ℕ} (hi : i ∈ O.layout.line z.2) :
    |E101SuspRoster24.intercept O.layout.m O.layout.b z i - O.layout.b z.2 i| ≤ O.M+1 := by
  have h := O.bound z.2 i hi
  change |O.layout.b z.2 i + O.layout.m z.2 i * _ - _ - O.layout.b z.2 i| ≤ _
  rw [show O.layout.b z.2 i + O.layout.m z.2 i * (point z.1).1 - (point z.1).2 - O.layout.b z.2 i =
      O.layout.m z.2 i * (point z.1).1 - (point z.1).2 by ring]
  refine (abs_sub ..).trans (add_le_add ?_ (E101SuspRoster24.abs_phase _))
  rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (E101SuspRoster24.abs_phase _) (abs_nonneg _)).trans (by simpa using h)

lemma bound_old {a b B R : ℝ} (h : |a-b| ≤ B) (ha : |a| ≤ R) : |b| ≤ R+B := by
  calc |b| = |a - (a-b)| := by congr 1; ring
       _ ≤ _ := (abs_sub ..).trans (add_le_add ha h)

/-- Same names as downstairs. Neither invariant labels nor events are reselected. -/
def layout : Layout (Phase × X) where
  line z := O.layout.line z.2
  event z := O.layout.event z.2
  m z := O.layout.m z.2
  b := E101SuspRoster24.intercept O.layout.m O.layout.b
  u z := O.layout.u z.2
  slot z := O.layout.slot z.2
  edge z := O.layout.edge z.2
  pos := E101SuspRoster24.eventPos O.layout.pos
  hline i := measurable_snd (O.layout.hline i)
  hevent i := measurable_snd (O.layout.hevent i)
  hm i := (O.layout.hm i).comp measurable_snd
  hb := E101SuspRoster24.intercept_measurable O.layout.hm O.layout.hb
  hu i := (O.layout.hu i).comp measurable_snd
  hslot i := (O.layout.hslot i).comp measurable_snd
  hedge e k := (O.layout.hedge e k).comp measurable_snd
  hpos e := ((O.layout.hpos e).comp measurable_snd).sub (E101Susp24.point_measurable.comp measurable_fst)
  live z := O.layout.live z.2
  finiteLines z R := (O.layout.finiteLines z.2 (R+(O.M+1))).subset (fun _ h => ⟨h.1,bound_old (intercept_err O z h.1) h.2⟩)
  finiteEvents z R := (O.layout.finiteEvents z.2 (R+1)).subset (fun _ h => ⟨h.1,
    bound_old (by simpa [E101SuspRoster24.eventPos,point] using E101SuspRoster24.abs_phase z.1.1) h.2.1,
    bound_old (by simpa [E101SuspRoster24.eventPos,point] using E101SuspRoster24.abs_phase z.1.2) h.2.2⟩)

@[simp] theorem sample_eq (z : Phase × X) : (layout O).sample z = (O.layout.sample z.2).reroot (point z.1) := rfl

def nameMove {A : X → Set ℕ} (N : NameMove (Γ := Site) A) : NameMove (Γ := Plane) (fun z : Phase × X => A z.2) where
  perm := lifted N.perm
  joint i := E101Susp24.lifted_measurable (f := fun g x => N.perm g x i) (fun g => (N.joint i).comp (measurable_const.prodMk measurable_id))
  zero z i := by
    change N.perm (jump 0 z.1) z.2 i = i
    rw [show (0:Plane)=emb 0 by ext <;> simp [emb],E101Susp24.jump_emb]; exact N.zero _ _
  add t s z i := by
    change N.perm (jump (t+s) z.1) z.2 i = N.perm (jump t (E101Susp24.rot s z.1)) (jump s z.1 +ᵥ z.2) (N.perm (jump s z.1) z.2 i)
    rw [← E101Susp24.jump_add,N.add]
  live t z := N.live (jump t z.1) z.2

lemma pos_cov (t : Plane) (z : Phase × X) (e : ℕ) (he : e ∈ O.layout.event z.2) :
    (layout O).pos (t +ᵥ z) (nameMove O.eventMove |>.perm t z e) = (layout O).pos z e - t := by
  change O.layout.pos (jump t z.1 +ᵥ z.2) (O.eventMove.perm (jump t z.1) z.2 e) - point (E101Susp24.rot t z.1) = _
  rw [O.pos_cov _ _ _ he,point_rot]
  change _ - emb (jump t z.1) - (point z.1 + t - emb (jump t z.1)) = _ - point z.1 - t
  abel

lemma b_cov (t : Plane) (z : Phase × X) (i : ℕ) (hi : i ∈ O.layout.line z.2) :
    (layout O).b (t +ᵥ z) (nameMove O.lineMove |>.perm t z i) = (layout O).b z i + O.layout.m z.2 i*t.1 - t.2 := by
  change O.layout.b (jump t z.1 +ᵥ z.2) _ + O.layout.m (jump t z.1 +ᵥ z.2) _ * (point (E101Susp24.rot t z.1)).1 - (point (E101Susp24.rot t z.1)).2 = _
  rw [show (nameMove O.lineMove).perm t z i = O.lineMove.perm (jump t z.1) z.2 i from rfl,O.b_cov _ _ _ hi,O.m_cov _ _ _ hi,point_rot]
  change (_ + _ * (emb (jump t z.1)).1 - (emb (jump t z.1)).2) + _ * ((point z.1).1 + t.1 - (emb (jump t z.1)).1) -
    ((point z.1).2 + t.2 - (emb (jump t z.1)).2) = (O.layout.b z.2 i + _ * (point z.1).1 - (point z.1).2) + _ * t.1 - t.2
  ring

lemma lo_slab (R : ℝ) (z : Phase × X) : O.layout.slab z.2 R ⊆ (layout O).slab z (R+(O.M+1)) := by
  intro i hi; obtain ⟨hi,hr⟩ := (Layout.mem_slab _).mp hi
  refine (Layout.mem_slab _).mpr ⟨hi, bound_old ?_ hr⟩
  rw [abs_sub_comm]; exact intercept_err O z hi
lemma hi_slab (R : ℝ) (z : Phase × X) : (layout O).slab z R ⊆ O.layout.slab z.2 (R+(O.M+1)) := by
  intro i hi; obtain ⟨hi,hr⟩ := (Layout.mem_slab _).mp hi
  exact (Layout.mem_slab _).mpr ⟨hi, bound_old (intercept_err O z hi) hr⟩
lemma mono_slab {Y : Type*} [MeasurableSpace Y] (D : Layout Y) (y : Y) {R R' : ℝ} (h : R≤R') : D.slab y R ⊆ D.slab y R' := by
  intro i hi; exact (Layout.mem_slab _).mpr (((Layout.mem_slab _).mp hi).imp_right (·.trans h))
lemma finite_first (n : ℕ) : Integrable (fun z => (((layout O).slab z n).card : ℝ)) (phase.prod μ) := by
  let k := ⌈(n:ℝ)+(O.M+1)⌉₊
  apply ((measurePreserving_snd (μ := phase)).integrable_comp_of_integrable (O.finite_first k)).mono'
  · exact ((measurable_of_countable (fun s : Finset ℕ => (s.card:ℝ))).comp ((layout O).measurable_slab n)).aestronglyMeasurable
  · exact ae_of_all _ fun z => by
      simp only [Real.norm_eq_abs,Nat.abs_cast,comp_apply]
      exact_mod_cast Finset.card_le_card ((hi_slab O n z).trans (mono_slab O.layout _ (Nat.le_ceil _)))


/-- Every unit cell seen from any phase is covered by finitely many old cells, and conversely.
This works with half-open squares even when the old process is supported on integer sites. -/
def near : Finset Site := Finset.Icc (-2 : ℤ) 2 ×ˢ Finset.Icc (-2 : ℤ) 2

def floorSite (p : Plane) : Site := (⌊p.1⌋,⌊p.2⌋)
lemma floor_mem {p : Plane} (a : |p.1| ≤ 2) (b : |p.2| ≤ 2) : floorSite p ∈ near := by
  have h {a : ℝ} (ha : |a| ≤ 2) : ⌊a⌋ ∈ Finset.Icc (-2 : ℤ) 2 := by
    have := abs_le.mp ha
    exact Finset.mem_Icc.mpr ⟨Int.le_floor.mpr (by simpa using this.1),by simpa using Int.floor_le_floor this.2⟩
  exact Finset.mem_product.mpr ⟨h a,h b⟩
lemma floor_remainder (p : Plane) : p - emb (floorSite p) ∈ Ico (0:ℝ) 1 ×ˢ Ico 0 1 :=
  ⟨⟨Int.fract_nonneg _,Int.fract_lt_one _⟩, ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩⟩

lemma cover_card (I : Finset ℕ) (C : Site → Finset ℕ) (e : Site → Equiv.Perm ℕ)
    (h : ∀ i ∈ I, ∃ g ∈ near, e g i ∈ C g) : I.card ≤ ∑ g ∈ near, (C g).card := by
  let s g := (C g).map (e g).symm.toEmbedding
  have hh : I ⊆ near.biUnion s := by
    intro i hi; obtain ⟨g,hg,hm⟩ := h i hi
    exact Finset.mem_biUnion.mpr ⟨g,hg,Finset.mem_map.mpr ⟨_,hm,(e g).symm_apply_apply i⟩⟩
  simpa [s] using (Finset.card_le_card hh).trans Finset.card_biUnion_le

private lemma old_small {a p : ℝ} (ha : a-p ∈ Ico (0:ℝ) 1) (hp : p ∈ Ico (0:ℝ) 1) : |a| ≤ 2 := by
  rcases ha with ⟨h₁,h₂⟩; rcases hp with ⟨h₃,h₄⟩; rw [abs_le]; constructor <;> linarith
private lemma new_small {a p : ℝ} (ha : a ∈ Ico (0:ℝ) 1) (hp : p ∈ Ico (0:ℝ) 1) : |a-p| ≤ 2 := by
  rcases ha with ⟨h₁,h₂⟩; rcases hp with ⟨h₃,h₄⟩; rw [abs_le]; constructor <;> linarith

lemma cell_upper (z : Phase × X) : ((layout O).cell z).card ≤ ∑ g ∈ near, (O.layout.cell (g +ᵥ z.2)).card := by
  apply cover_card _ _ (fun g => O.eventMove.perm g z.2)
  intro i hi; obtain ⟨hl,hpos⟩ := ((layout O).mem_cell).mp hi
  let p := O.layout.pos z.2 i
  change p.1 - (point z.1).1 ∈ Ico 0 1 ∧ p.2 - (point z.1).2 ∈ Ico 0 1 at hpos
  refine ⟨floorSite p,floor_mem (old_small hpos.1 (E101Susp24.cell_mem _)) (old_small hpos.2 (E101Susp24.cell_mem _)),?_⟩
  apply O.layout.mem_cell.mpr; refine ⟨(O.eventMove.live _ _ _).mpr hl,?_⟩
  rw [O.pos_cov _ _ _ hl]; exact floor_remainder p

lemma cell_lower (z : Phase × X) : (O.layout.cell z.2).card ≤ ∑ g ∈ near, ((layout O).cell (emb g +ᵥ z)).card := by
  apply cover_card _ _ (fun g => (nameMove O.eventMove).perm (emb g) z)
  intro i hi; obtain ⟨hl,hpos⟩ := O.layout.mem_cell.mp hi
  let p := (layout O).pos z i
  have hf : floorSite p ∈ near := floor_mem (new_small hpos.1 (E101Susp24.cell_mem _)) (new_small hpos.2 (E101Susp24.cell_mem _))
  refine ⟨floorSite p,hf,(layout O).mem_cell.mpr ⟨((nameMove O.eventMove).live _ _ _).mpr hl,?_⟩⟩
  rw [pos_cov O _ _ _ hl]; exact floor_remainder p

private lemma integral_comp_pmp {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {P : Measure A} {Q : Measure B}
    {f : A → B} (h : MeasurePreserving f P Q) {g : B → ℝ} (hg : Integrable g Q) :
    (∫ a, g (f a) ∂P) = ∫ b, g b ∂Q := by
  have hh := integral_map h.measurable.aemeasurable (h.map_eq.symm ▸ hg.aestronglyMeasurable)
  rw [h.map_eq] at hh; exact hh.symm

lemma integrable_cell : Integrable (fun z => (((layout O).cell z).card:ℝ)) (phase.prod μ) := by
  have hi (g : Site) : Integrable (fun z : Phase × X => ((O.layout.cell (g +ᵥ z.2)).card : ℝ)) (phase.prod μ) :=
    ((O.preserving g).comp measurePreserving_snd).integrable_comp_of_integrable O.integrable_cell
  apply (integrable_finsetSum near fun g _ => hi g).mono'
  · exact ((measurable_of_countable (fun s : Finset ℕ => (s.card:ℝ))).comp (layout O).measurable_cell).aestronglyMeasurable
  · exact ae_of_all _ fun z => by simp only [Real.norm_eq_abs,Nat.abs_cast]; exact_mod_cast cell_upper O z

lemma positive_cell : 0 < ∫ z, (((layout O).cell z).card:ℝ) ∂(phase.prod μ) := by
  let newC (z : Phase × X) := (((layout O).cell z).card:ℝ)
  have hi := integrable_cell O
  have hI (g : Site) : Integrable (fun z => newC (emb g +ᵥ z)) (phase.prod μ) := (preserving O (emb g)).integrable_comp_of_integrable hi
  have H := integral_mono ((measurePreserving_snd (μ := phase)).integrable_comp_of_integrable O.integrable_cell)
    (integrable_finsetSum near fun g _ => hI g) (show ∀ z : Phase × X, ((O.layout.cell z.2).card:ℝ) ≤ ∑ g ∈ near, newC (emb g +ᵥ z) from
      fun z => by dsimp [newC]; exact_mod_cast cell_lower O z)
  change (∫ z : Phase × X, ((O.layout.cell z.2).card:ℝ) ∂(phase.prod μ)) ≤ _ at H
  rw [integral_comp_pmp (measurePreserving_snd (μ := phase)) O.integrable_cell,integral_finsetSum near (fun g _ => hI g)] at H
  have hp (g : Site) : (∫ z, newC (emb g +ᵥ z) ∂(phase.prod μ)) = ∫ z, newC z ∂(phase.prod μ) := integral_comp_pmp (preserving O _) hi
  simp only [hp,Finset.sum_const,nsmul_eq_mul] at H
  exact pos_of_mul_pos_right (O.positive_cell.trans_le H) (Nat.cast_nonneg _)

/-- Full real-plane ordinary process made from a possibly lattice-only process. -/
def model : OrdinaryModel (AddMonoidHom.id Plane) (phase.prod μ) where
  layout := layout O
  joint := joint O
  preserving := preserving O
  lineMove := nameMove O.lineMove
  eventMove := nameMove O.eventMove
  m_cov t z := O.m_cov (jump t z.1) z.2
  b_cov := b_cov O
  u_cov t z := O.u_cov (jump t z.1) z.2
  slot_cov t z := O.slot_cov (jump t z.1) z.2
  pos_cov := pos_cov O
  edge_cov t z := O.edge_cov (jump t z.1) z.2
  M := O.M
  Δ := O.Δ
  gap_pos := O.gap_pos
  bound z := O.bound z.2
  gap z := O.gap z.2
  simple z := fun _ hi _ hj h => O.simple z.2 hi hj (shiftLine_injective (point z.1) h)
  distinct_sites z := fun _ hi _ hj h => O.distinct_sites z.2 hi hj (sub_left_inj.mp h)
  types z := O.types z.2
  meet z e he k := (onLine_shift (point z.1) _ _).mpr (O.meet z.2 e he k)
  finite_first := finite_first O
  integrable_cell := integrable_cell O
  positive_cell := positive_cell O
  cap_liftable := by
    filter_upwards [(measurePreserving_snd (μ := phase)).quasiMeasurePreserving.ae O.cap_liftable] with z hz
    exact hz.reroot (point z.1)

#print axioms model
#print axioms ergodic
end E101Ord24
