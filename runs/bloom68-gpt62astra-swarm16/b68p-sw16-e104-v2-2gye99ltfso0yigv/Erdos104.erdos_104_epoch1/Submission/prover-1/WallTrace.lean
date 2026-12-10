import Submission.WallScene
import Submission.SweepMeetings
import Submission.SweepBlocks
noncomputable section
namespace WallTrace
open WallStrands WallCuts QuadStrands WallCircles WallScene Finset
open Erdos104.RankSweep
attribute [local instance low] Classical.propDecidable
structure ID where
  site : Pt
  J : Set ℝ
  h : ℝ → ℝ
  deriving Inhabited
private def label {c : Chart} (z : Pt) (b : Branch c) : ID := ⟨z,b.J,b.h⟩
def ids {c : Chart} {D : ℕ} (S : Scene c D) (V : Finset Pt) : Finset ID :=
  V.biUnion fun z => (S.labels z).branches.image (label z)
private theorem mem_ids {c : Chart} {D : ℕ} {S : Scene c D} {V : Finset Pt} {i : ID} :
    i ∈ ids S V ↔ ∃ z ∈ V, ∃ b ∈ (S.labels z).branches, label z b = i := by simp [ids]
def perSite (D : ℕ) := 8*cutBound D 4 + 2
theorem card_ids {c : Chart} {D : ℕ} (S : Scene c D) (V : Finset Pt) :
    (ids S V).card ≤ V.card*perSite D := card_biUnion_le_card_mul _ _ _ fun z _ =>
  card_image_le.trans (S.labels z).card_le
def sampleAt (T : Finset ℝ) (j : ℕ) : ℝ := if h : j<T.card then ((T.orderIsoOfFin rfl) ⟨j,h⟩).val else 0
def level (T : Finset ℝ) (t : ℝ) : ℕ := if h : t∈T then ((T.orderIsoOfFin rfl).symm ⟨t,h⟩).val else 0
theorem sampleAt_strict (T : Finset ℝ) : StrictMonoOn (sampleAt T) (Set.Iio T.card) := by
  intro i hi j hj h; change i < T.card at hi; change j < T.card at hj
  rw [sampleAt, sampleAt, dif_pos hi, dif_pos hj]
  exact (T.orderIsoOfFin rfl).strictMono (a:=⟨i,hi⟩) (b:=⟨j,hj⟩) h
theorem level_lt {T : Finset ℝ} {t : ℝ} (ht : t ∈ T) : level T t < T.card := by
  simpa only [level,dif_pos ht] using ((T.orderIsoOfFin rfl).symm ⟨t,ht⟩).isLt
theorem sampleAt_level {T : Finset ℝ} {t : ℝ} (ht : t ∈ T) : sampleAt T (level T t) = t := by
  rw [sampleAt, dif_pos (level_lt ht)]
  have hj : (⟨level T t, level_lt ht⟩ : Fin T.card) = (T.orderIsoOfFin rfl).symm ⟨t,ht⟩ :=
    Fin.ext (dif_pos ht)
  rw [hj,OrderIso.apply_symm_apply]
def sample {c : Chart} {D : ℕ} (S : Scene c D) (V : Finset Pt) (T : Finset ℝ) :
    Sample ID T.card (2*cutBound D 2) where
  ids := ids S V
  x := sampleAt T
  order := sampleAt_strict T
  dom := ID.J
  ord := by intro i hi; obtain ⟨z,_,b,_,rfl⟩ := mem_ids.mp hi; exact b.ordConnected
  h := ID.h
  cont := by intro i hi; obtain ⟨z,_,b,_,rfl⟩ := mem_ids.mp hi; exact b.continuousOn
  ties := by
    intro i hi j hj hij
    obtain ⟨z,_,b,hb,rfl⟩ := mem_ids.mp hi; obtain ⟨w,_,d,hd,rfl⟩ := mem_ids.mp hj
    by_cases hw : z = w
    · subst w
      refine ⟨∅,by simp, fun t ht ht' hh => ?_⟩
      exact (hij (congrArg (label z) ((S.labels z).no_repeat b hb d hd t (b.h t) ⟨ht,rfl⟩ ⟨ht',hh.symm⟩))).elim
    · obtain ⟨Q,hQ,h⟩ := S.ties z w hw
      exact ⟨Q,hQ,h b hb d hd⟩
theorem active_bound {c : Chart} {D : ℕ} (S : Scene c D) (V : Finset Pt) (T : Finset ℝ) (j : ℕ) :
    ((sample S V T).active j).card ≤ 2*V.card := by
  let F z := (((S.labels z).branches.filter fun b => sampleAt T j ∈ b.J).image (label z))
  refine (card_le_card (show (sample S V T).active j ⊆ V.biUnion F from ?_)).trans
    ((card_biUnion_le_card_mul _ _ 2 (fun z _ => card_image_le.trans ((S.labels z).active_le _))).trans_eq (Nat.mul_comm ..))
  intro i hi
  obtain ⟨hi,ht⟩ := (sample S V T).mem_active.mp hi
  obtain ⟨z,hz,b,hb,rfl⟩ := mem_ids.mp hi
  exact mem_biUnion.mpr ⟨z,hz,mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,ht⟩,rfl⟩⟩
structure Input {c : Chart} {D : ℕ} (S : Scene c D) (μ : Type*) where
  V : Finset Pt
  T : Finset ℝ
  E : Finset μ
  t : μ → ℝ
  b : μ → Pt
  w : μ → Pt
  q : μ → Pt
  at_sample : ∀ e ∈ E, t e ∈ T
  in_chart : ∀ e ∈ E, t e ∈ c.I
  sites : ∀ e ∈ E, b e ∈ V ∧ w e ∈ V
  proper : ∀ e ∈ E, c.γ (t e) ≠ b e ∧ c.γ (t e) ≠ w e ∧ b e ≠ w e
  bars : ∀ e ∈ E, On (c.γ (t e)) (q e) ∧ On (b e) (q e) ∧ On (w e) (q e)
  good : ∀ e ∈ E, q e ∉ S.excl.bad ∧ NotPole (c.γ (t e)) (q e)
  inj : Set.InjOn q E
namespace Input
variable {c : Chart} {D : ℕ} {S : Scene c D} {μ : Type*} (A : Input S μ)
private theorem endpoints (z : μ → Pt) (hz : ∀e∈A.E,z e∈A.V) (hne : ∀e∈A.E,c.γ (A.t e) ≠ z e)
    (hu : ∀e∈A.E,On (z e) (A.q e)) : ∃ a : μ → ID, ∀ e ∈ A.E, (a e).site = z e ∧
    a e ∈ (sample S A.V A.T).active (level A.T (A.t e)) ∧
    (a e).h (A.t e) = height (c.γ (A.t e)) (A.q e) := by
  have pick (e : μ) (he : e ∈ A.E) := (S.labels (z e)).covers (A.t e) (A.in_chart e he)
    (hne e he) (A.q e) (A.good e he).1 (A.bars e he).1 (hu e he) (A.good e he).2
  refine ⟨fun e => if he : e∈A.E then label (z e) (pick e he).choose else default, fun e he => ?_⟩
  simp only [dif_pos he]
  let b := (pick e he).choose
  obtain ⟨hb,ht,hy⟩ := (pick e he).choose_spec
  refine ⟨rfl,(sample S A.V A.T).mem_active.mpr ⟨mem_ids.mpr ⟨z e,hz e he,b,hb,rfl⟩,?_⟩,hy⟩
  change sampleAt A.T (level A.T (A.t e)) ∈ b.J
  rwa [sampleAt_level (A.at_sample e he)]
theorem exists_meetings : ∃ g : (sample S A.V A.T).Meetings μ,
    g.marks = A.E ∧ g.time = (level A.T ∘ A.t) ∧
    ∀ e ∈ A.E, (g.left e).site = A.b e ∧ (g.right e).site = A.w e := by
  obtain ⟨L,hL⟩ := A.endpoints A.b (fun e he => (A.sites e he).1) (fun e he => (A.proper e he).1)
    (fun e he => (A.bars e he).2.1)
  obtain ⟨R,hR⟩ := A.endpoints A.w (fun e he => (A.sites e he).2) (fun e he => (A.proper e he).2.1)
    (fun e he => (A.bars e he).2.2)
  refine ⟨⟨A.E,level A.T ∘ A.t,L,R,fun e he => level_lt (A.at_sample e he),fun e he => (hL e he).2.1,
      fun e he => (hR e he).2.1,?_,?_,?_⟩,rfl,rfl,fun e he => ⟨(hL e he).1,(hR e he).1⟩⟩
  · intro e he hh
    exact (A.proper e he).2.2 ((hL e he).1.symm.trans ((congrArg ID.site hh).trans (hR e he).1))
  · intro e he
    change (L e).h (sampleAt A.T (level A.T (A.t e))) = (R e).h (sampleAt A.T (level A.T (A.t e)))
    rw [sampleAt_level (A.at_sample e he)]
    exact (hL e he).2.2.trans (hR e he).2.2.symm
  · intro j e he f hf hh
    obtain ⟨he,hje⟩ := he; obtain ⟨hf,hjf⟩ := hf
    have je : sampleAt A.T j = A.t e := hje ▸ sampleAt_level (A.at_sample e he)
    have jf : sampleAt A.T j = A.t f := hjf ▸ sampleAt_level (A.at_sample f hf)
    have eqt := je.symm.trans jf
    change (L e).h (sampleAt A.T j) = (L f).h (sampleAt A.T j) at hh
    replace hh : (L e).h (A.t e) = (L f).h (A.t f) := (congrArg (L e).h je).symm.trans
      (hh.trans (congrArg (L f).h jf))
    have hs := (hL e he).2.2.symm.trans (hh.trans (hL f hf).2.2)
    rw [eqt] at hs
    apply A.inj he hf
    rw [←center_height (A.bars e he).1 (A.good e he).2, eqt, hs, center_height (A.bars f hf).1 (A.good f hf).2]
structure Output where
  tr : Trace ID A.T.card (2*A.V.card)
  m : Marks tr μ
  all_eq : m.all = A.E
  time_eq : m.time = level A.T ∘ A.t
  cap : m.RankCap 1
  entries : ∀ e ∈ A.E,
    ((tr.row (m.time e))[m.rank e]?).map ID.site = some (A.b e) ∧
    ((tr.row (m.time e))[m.rank e+1]?).map ID.site = some (A.w e)
  swaps : tr.S ≤ 2*(2*cutBound D 2)*(A.V.card*perSite D)^2
  changes : tr.C ≤ 2*(A.V.card*perSite D)
theorem exists_output : Nonempty A.Output := by
  obtain ⟨g,hgm,hgt,hnames⟩ := A.exists_meetings
  let cap := 2*A.V.card
  have hcap t (_ : t < A.T.card) := active_bound S A.V A.T t
  let tr := g.trace cap hcap
  let m := g.marksOut cap hcap
  have hb := g.trace_bounds cap hcap
  have hids := card_ids S A.V
  refine ⟨⟨tr,m,hgm,hgt,g.rankCap cap hcap,?_,hb.1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hids 2)),
    hb.2.trans (Nat.mul_le_mul_left _ hids)⟩⟩
  intro e he
  obtain ⟨h₁,h₂⟩ := g.marked_getElem? cap hcap (hgm ▸ he)
  change _[m.rank e]?.map ID.site = _ ∧ _[(m.rank e)+1]?.map ID.site = _
  rw [h₁,h₂,Option.map_some,Option.map_some, (hnames e he).1,(hnames e he).2]
  exact ⟨rfl,rfl⟩
end Input
end WallTrace
