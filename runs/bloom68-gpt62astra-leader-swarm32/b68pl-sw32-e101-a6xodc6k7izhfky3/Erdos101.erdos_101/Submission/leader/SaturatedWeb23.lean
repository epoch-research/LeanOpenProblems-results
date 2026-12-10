import Submission.OrdinalSeed21

/-! Restrict the dynamics **after** selecting an entire component. Since whole rows
rather than individual clocks are selected, every old clock on a live label is
retained without any time reparametrization, and spatial bad counts only decrease. -/
namespace Erdos101.SaturatedWeb23
open Filter Finset Erdos101.Seed Erdos101.Seed.Ordinal
open scoped Classical
noncomputable section
variable {L E : Type*} (W : Web L E) (Q : Set E)

def Support : Set L := {l | ∃ e ∈ Q, l∈W.rows e}

/-- Exactly the row-closure implication used by f477's `Web.Saturated`. -/
def Closed : Prop := ∀ ⦃e f l⦄, e∈Q → l∈W.rows e → l∈W.rows f → f∈Q

variable (sat : Closed W Q)

/-- We totalize irrelevant non-inciding clocks at their supplied base. -/
def tick (l : Support W Q) (e : Q) (k : ℤ) : Q :=
  if h : l.val ∈ W.rows e.val then ⟨W.clock l.val e.val k, sat e.prop h (W.clock_mem h k)⟩ else e

@[simp] theorem tick_val (l : Support W Q) (e : Q) (h : l.val ∈ W.rows e.val) (k : ℤ) :
    (tick W Q sat l e k).val = W.clock l.val e.val k := by simp [tick,h]

def web : Web (Support W Q) Q where
  pos e := W.pos e.val
  inside r := (W.inside r).subtype (·∈Q)
  mem_inside e r := by simp [W.mem_inside]
  rows e := (W.rows e.val).subtype (· ∈ Support W Q)
  card_rows e := by
    rw [Finset.card_subtype, filter_true_of_mem (fun l hl => (show l ∈ Support W Q from ⟨e.val,e.prop,hl⟩))]
    exact W.card_rows e.val
  drift l := W.drift l.val
  clock := tick W Q sat
  clock_mem {l e} h k := by
    simp only [mem_subtype] at h ⊢
    rw [tick_val W Q sat l e h k]
    exact W.clock_mem h k
  clock_inj {l e} h k j eq := by
    simp only [mem_subtype] at h
    apply W.clock_inj h
    simpa only [tick_val W Q sat l e h] using congrArg Subtype.val eq
  clock_surj {l e f} he hf := by
    simp only [mem_subtype] at he hf
    obtain ⟨k,hk⟩ := W.clock_surj he hf
    exact ⟨k,Subtype.ext ((tick_val W Q sat l e he k).trans hk)⟩
  clock_spread {l e} h k := by
    simp only [mem_subtype] at h
    simpa only [tick_val W Q sat l e h] using W.clock_spread h k
  active l := by obtain ⟨e,he,hl⟩ := l.prop; exact ⟨⟨e,he⟩,mem_subtype.mpr hl⟩

@[simp] lemma pos (e : Q) : (web W Q sat).pos e = W.pos e.val := rfl
@[simp] lemma rows {l : Support W Q} {e : Q} : l ∈ (web W Q sat).rows e ↔ l.val ∈ W.rows e.val := mem_subtype
@[simp] lemma drift (l : Support W Q) : (web W Q sat).drift l = W.drift l.val := rfl
@[simp] lemma clock_val {l : Support W Q} {e : Q} (h : l.val ∈ W.rows e.val) (k : ℤ) :
    ((web W Q sat).clock l e k).val = W.clock l.val e.val k := tick_val W Q sat l e h k

/-- Actual restricted drift parameters, unchanged including ε, η and σ. -/
def params (P : W.Params) : (web W Q sat).Params where
  η := P.η
  σ := P.σ
  ε := P.ε
  K := P.K
  ηpos := P.ηpos
  ηle := P.ηle
  σpos := P.σpos
  σle := P.σle
  εpos := P.εpos
  room := P.room
  min_speed l := P.min_speed l.val
  max_speed l := P.max_speed l.val
  gap e l hl m hm hd := P.gap e.val l.val ((rows W Q sat).mp hl) m.val ((rows W Q sat).mp hm)
    (fun he => hd (Subtype.ext he))

lemma good_iff (ε R : ℝ) (e : Q) : (web W Q sat).Good ε R e ↔ W.Good ε R e.val := by
  constructor
  · intro h l hl k hk
    let a : Support W Q := ⟨l,e.val,e.prop,hl⟩
    have ha : a ∈ (web W Q sat).rows e := (rows W Q sat).mpr hl
    simpa only [pos,drift,clock_val W Q sat (l:=a) (e:=e) hl] using h a ha k hk
  · intro h a ha k hk
    have hl := (rows W Q sat).mp ha
    simpa only [pos,drift,clock_val W Q sat hl] using h a.val hl k hk

lemma deep_iff (ε : ℝ) (N : ℕ) (e : Q) : (web W Q sat).DeepBad ε N e ↔ W.DeepBad ε N e.val := by
  simp only [Web.DeepBad,good_iff]

/-- The existing global bad-count bound directly controls the restricted count;
there is no ergodic argument in the selected component. -/
theorem tails {ε : ℝ} (T : W.Tails ε) : (web W Q sat).Tails ε where
  affine e l hl δ hδ := by
    have ha := (rows W Q sat).mp hl
    simpa only [pos,drift,clock_val W Q sat ha] using T.affine e.val l.val ha δ hδ
  spatial δ hδ := by
    obtain ⟨N,hN⟩ := T.spatial δ hδ
    refine ⟨N,?_⟩
    filter_upwards [hN] with m hm
    apply le_trans _ hm
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
    intro e he
    obtain ⟨he,hd⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨mem_subtype.mp he,(deep_iff W Q sat ε N e).mp hd⟩
  leaf l := by
    obtain ⟨e,hel,he⟩ := T.leaf l.val
    obtain ⟨o,ho,hlo⟩ := l.prop
    let u : Q := ⟨e,sat ho hlo hel⟩
    refine ⟨u,(rows W Q sat).mpr hel,?_⟩
    simpa only [deep_iff,clock_val W Q sat (l:=l) (e:=u) hel] using he

lemma simple (hs : PairLinear (fun l e => l ∈ W.rows e)) : PairLinear (fun l e => l ∈ (web W Q sat).rows e) := by
  intro l m e f hne hl hm hl' hm'
  exact Subtype.ext (hs (fun h => hne (Subtype.ext h)) ((rows W Q sat).mp hl) ((rows W Q sat).mp hm)
    ((rows W Q sat).mp hl') ((rows W Q sat).mp hm'))

/-- Enumerate restricted rows by the **original ordered slots**, not a random
choice of an equivalence with `Fin 4`. Pairwise distinctness follows from the
listed names covering four rows. -/
def enum (name : E×Fin 4→L) (listed : ∀l e, l∈W.rows e ↔ ∃i,name (e,i)=l)
    (e : Q) : Fin 4 ≃ ((web W Q sat).rows e) := by
  let f (i : Fin 4) : Support W Q := ⟨name (e.val,i),e.val,e.prop,(listed ..).mpr ⟨i,rfl⟩⟩
  let g (i : Fin 4) : (web W Q sat).rows e := ⟨f i,(rows W Q sat).mpr ((listed ..).mpr ⟨i,rfl⟩)⟩
  refine Equiv.ofBijective g ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_,?_⟩)
  · intro l
    obtain ⟨i,hi⟩ := (listed ..).mp ((rows W Q sat).mp l.prop)
    exact ⟨i,Subtype.ext (Subtype.ext hi)⟩
  · simp [(web W Q sat).card_rows]

@[simp] lemma enum_val (name : E×Fin 4→L) (listed : ∀l e, l∈W.rows e ↔ ∃i,name (e,i)=l)
    (e : Q) (i : Fin 4) : ((enum W Q sat name listed e i).val).val = name (e.val,i) := rfl

#print axioms tails
#print axioms enum

end
end Erdos101.SaturatedWeb23
