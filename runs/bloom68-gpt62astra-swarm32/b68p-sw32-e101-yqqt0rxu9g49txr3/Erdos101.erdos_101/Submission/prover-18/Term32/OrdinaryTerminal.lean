import Submission.OrdinaryRosterAPI29
import Submission.Term32.GaugeRoster

/-!
# From integer-stationary arithmetic charts on an ordinary layout to a contradiction
-/

open MeasureTheory Filter Set NumberField Classical
open Erdos101.TerminalCells Erdos101.GainObstruction Erdos101.GaugeTransport
open Erdos101.Ordinary29 (OrdinaryModel lattice)

noncomputable section
namespace Erdos101.OrdinaryTerminal

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [AddAction Site Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
variable (D : OrdinaryModel (Ω := Ω) lattice μ)

def roster (outside : Ω → ℕ → Prop) : Roster Ω ℕ where
  T := (· +ᵥ ·)
  parent z x := (D.lineMove.perm z x).symm
  active x i := i ∈ D.layout.line x ∧ outside x i
  m := D.layout.m
  b := D.layout.b
  slopeBound := ⌈D.M⌉₊
  unit x := (D.layout.slab x 1).filter (outside x)

def MaskCov (outside : Ω → ℕ → Prop) : Prop := ∀ z : Site, ∀ᵐ x ∂μ, ∀ i ∈ D.layout.line x,
    outside (z +ᵥ x) (D.lineMove.perm z x i) ↔ outside x i

theorem valid_roster {outside : Ω → ℕ → Prop} (ho : MaskCov D outside) :
    ∀ᵐ x ∂μ, (roster D outside).Valid x := by
  filter_upwards [ae_all_iff.mpr ho] with x hx
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro z i
    obtain ⟨j,rfl⟩ := (D.lineMove.perm z x).surjective i
    simp only [roster,Equiv.symm_apply_apply,D.lineMove.live]
    exact and_congr_right fun hj => hx z j hj
  · intro z i
    obtain ⟨j,rfl⟩ := (D.lineMove.perm z x).surjective i
    rintro ⟨hj,_⟩
    simpa only [roster, Equiv.symm_apply_apply] using D.m_cov z x j ((D.lineMove.live z x j).mp hj)
  · intro z i
    obtain ⟨j,rfl⟩ := (D.lineMove.perm z x).surjective i
    rintro ⟨hj,_⟩
    simpa only [roster,lattice,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Equiv.symm_apply_apply] using
      D.b_cov z x j ((D.lineMove.live z x j).mp hj)
  · intro z i
    simp only [roster, Finset.mem_filter, Ordinary29.Layout.mem_slab]; tauto
  · rintro i ⟨hi,_⟩
    exact (D.bound x i hi).trans (Nat.le_ceil _)

theorem integrable_unit {outside : Ω → ℕ → Prop} (ho : ∀ i, MeasurableSet {x | outside x i}) :
    Integrable (fun x => (((roster D outside).unit x).card:ℝ)) μ := by
  classical
  have hm : Measurable ((roster D outside).unit) := by
    apply measurable_finset_iff.mpr; intro i
    apply measurableSet_setOfPred.mp
    simp only [roster,Finset.mem_filter]
    exact ((measurableSet_setOfPred.mpr ((measurable_finset_iff.mp (D.layout.measurable_slab 1)) i)).inter (ho i))
  have hcard : Measurable (fun s : Finset ℕ => (s.card:ℝ)) := measurable_of_countable _
  refine (D.finite_first 1).mono' ((hcard.comp hm).aestronglyMeasurable) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast (Finset.card_le_card (Finset.filter_subset (outside x) (D.layout.slab x 1)))

def ThreeAt (outside : Ω → ℕ → Prop) (x : Ω) (e : ℕ) : Prop :=
  ∃ s : Fin 3 → Fin 4, Function.Injective s ∧ ∀ k, outside x (D.layout.edge x e (s k))

theorem threeAt_shift {outside : Ω → ℕ → Prop} (ho : MaskCov D outside) : ∀ᵐ x ∂μ,
    ∀ z : Site, ∀ e ∈ D.layout.event x, ThreeAt D outside x e →
      ThreeAt D outside (z +ᵥ x) (D.eventMove.perm z x e) := by
  filter_upwards [ae_all_iff.mpr ho] with x hx z e he h
  obtain ⟨s,hs,hout⟩ := h
  refine ⟨s,hs,fun k => ?_⟩
  simpa only [D.edge_cov z x e he] using (hx z _ (D.layout.live x e he _)).mpr (hout k)

theorem moves_to_cell {x : Ω} {e : ℕ} (he : e ∈ D.layout.event x) :
    let z := Roster.site (D.layout.pos x e)
    D.eventMove.perm z x e ∈ D.layout.cell (z +ᵥ x) := by
  dsimp only
  apply D.layout.mem_cell.mpr
  refine ⟨(D.eventMove.live _ x e).mpr he,?_⟩
  rw [D.pos_cov _ x e he]
  apply Set.mk_mem_prod <;> constructor <;>
    dsimp [Roster.site, lattice,Set.mem_Ico] <;>
    first | exact Int.fract_nonneg _ | exact Int.fract_lt_one _

theorem triple_of_cell {outside : Ω → ℕ → Prop} {x : Ω} {e : ℕ} (he : e ∈ D.layout.cell x)
    {s : Fin 3 → Fin 4} (hs : Function.Injective s) (hout : ∀ k, outside x (D.layout.edge x e (s k))) :
    (roster D outside).Triple x 0 (D.layout.edge x e (s 0)) (D.layout.edge x e (s 1))
      (D.layout.edge x e (s 2)) := by
  obtain ⟨hE,hp⟩ := D.layout.mem_cell.mp he
  have han (j : Fin 3) : (roster D outside).active x (D.layout.edge x e (s j)) :=
    ⟨D.layout.live x e hE _,hout j⟩
  refine ⟨han 0,han 1,han 2,?_,D.layout.pos x e,?_,(D.meet x e hE _).symm,(D.meet x e hE _).symm,
    (D.meet x e hE _).symm⟩
  · have H {i j : Fin 4} (hij : i < j) : D.layout.m x (D.layout.edge x e i) < D.layout.m x (D.layout.edge x e j) := by
      have hh := D.gap x _ (D.layout.live _ _ hE i) _ (D.layout.live _ _ hE j) (by simpa [D.types x e hE] using hij)
      linarith only [hh,D.gap_pos]
    rcases lt_or_gt_of_ne (hs.ne (show (0:Fin 3) ≠ 1 by decide)) with hh|hh
    exacts [(H hh).ne,(H hh).ne']
  · exact Prod.ext (Int.floor_eq_iff.mpr (by simpa using! hp.1))
      (Int.floor_eq_iff.mpr (by simpa using! hp.2))

section Array
variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

def Rows (q : ℕ → V) (x : Ω) : Prop := ∀ e ∈ D.layout.event x, ∀ i j k : Fin 4,
  i ≠ j → i ≠ k → j ≠ k → ∃ a b : Kˣ, q (D.layout.edge x e k) =
    (a:K) • q (D.layout.edge x e i) + (b:K) • q (D.layout.edge x e j)

omit [CharZero K] in
/-- Coefficients of the actual full vectors after arbitrary unary unit scalings. -/
theorem Rows.smul {x : Ω} {q : ℕ → V} (hq : Rows (K := K) D q x) (u : ℕ → Kˣ) :
    Rows (K := K) D (fun i => (u i:K) • q i) x := by
  intro e he i j k hij hik hjk
  obtain ⟨a,b,hr⟩ := hq e he i j k hij hik hjk
  let h := D.layout.edge x e
  refine ⟨(u (h k)*a)*(u (h i))⁻¹,(u (h k)*b)*(u (h j))⁻¹,?_⟩
  dsimp only
  rw [hr,smul_add,smul_smul,smul_smul,smul_smul,smul_smul]
  simp only [h,Units.val_mul, mul_assoc, Units.inv_mul, mul_one]

theorem no_three_anywhere [Countable K] {outside : Ω → ℕ → Prop} (hcov : MaskCov D outside)
    (hm : ∀ i, MeasurableSet {x | outside x i}) (w : Ω → ℕ → V)
    (hw : ∀ (a b : Kˣ) i j k, MeasurableSet {x | w x k = (a:K) • w x i + (b:K) • w x j})
    {r : ℕ} (hcap : ∀ᵐ x ∂μ, ∀ I : Finset ℕ, (∀ i ∈ I, (roster D outside).active x i) →
      InjOn (w x) ↑I ∧ ProjectiveCap K r I (w x))
    (S : Finset K) (hs : 0 ∉ S)
    (htr : ∀ z : Site, ∀ᵐ x ∂μ, ∀ i j k, (roster D outside).Triple (z +ᵥ x) 0 i j k → ∀ a b : Kˣ,
      w (z +ᵥ x) k = (a:K) • w (z +ᵥ x) i + (b:K) • w (z +ᵥ x) j →
      ∃ s ∈ S, ∃ t ∈ S, w x ((D.lineMove.perm z x).symm k) = ((a:K)*s) • w x ((D.lineMove.perm z x).symm i) +
        ((b:K)*t) • w x ((D.lineMove.perm z x).symm j))
    (hr : ∀ᵐ x ∂μ, Rows (K := K) D (w x) x) :
    ∀ᵐ x ∂μ, ∀ e ∈ D.layout.event x, ¬ ThreeAt D outside x e := by
  let L := roster D outside
  have hme (a b : Kˣ) : MeasurableSet (L.event w (a:K) (b:K)) := L.measurableSet_event w _ _
    (fun i => (D.layout.hline i).inter (hm i)) D.layout.hm D.layout.hb (hw a b)
  have nullSet := L.no_triples D.preserving (integrable_unit D hm) (valid_roster D hcov) w hcap hme S hs htr
  have hmiss := measure_eq_zero_iff_ae_notMem.mp nullSet
  have hzmiss := ae_all_iff.mpr fun z : Site => (D.preserving z).quasiMeasurePreserving.ae (hmiss.and hr)
  filter_upwards [hzmiss,threeAt_shift D hcov] with x hx hmove e he h
  let z := Roster.site (D.layout.pos x e)
  let e' := D.eventMove.perm z x e
  have hc : e' ∈ D.layout.cell (z +ᵥ x) := moves_to_cell D he
  obtain ⟨s,hsi,hout⟩ := hmove z e he h
  obtain ⟨a,b,hh⟩ := (hx z).2 e' (D.layout.mem_cell.mp hc).1 (s 0) (s 1) (s 2)
    (hsi.ne (by decide)) (hsi.ne (by decide)) (hsi.ne (by decide))
  apply (hx z).1
  exact mem_iUnion.mpr ⟨a,mem_iUnion.mpr ⟨b,_,_,_,triple_of_cell D hc hsi hout,hh⟩⟩

end Array

section Chart
variable {K d V : Type*} [Field K] [NumberField K] [Fintype d] [DecidableEq d]
  [AddCommGroup V] [Module K V] {P : Finset (FinitePlace K)}

def outside (C : Ω → Chart K d V ℕ P) (x : Ω) (i : ℕ) : Prop := (C x).column i ≠ 0

def Forward (C : Ω → Chart K d V ℕ P) : Prop := ∀ z : Site, ∀ᵐ x ∂μ,
    ∃ r : Rechart (C x) (C (z +ᵥ x)) (D.lineMove.perm z x) (· ∈ D.layout.line x), Function.Bijective r.full

theorem mask_of_forward {C : Ω → Chart K d V ℕ P} (hf : Forward D C) :
    MaskCov D (outside C) := by
  intro z; filter_upwards [hf z] with x hr i hi
  obtain ⟨r,_⟩ := hr
  simp [outside, r.column_eq hi, (r.unit i).ne_zero]

theorem transport_of_forward {C : Ω → Chart K d V ℕ P} (hf : Forward D C)
    (g : Gauge K d P) (hs : g.Sound V V ℕ ℕ)
    (hn : ∀ᵐ x ∂μ, ∀ i ∈ D.layout.line x, outside C x i → (C x).Genuine i) :
    RosterTransport (roster D (outside C)) μ g C := by
  let L := roster D (outside C)
  apply hs.roster_transport_of_forward L C _ (valid_roster D (mask_of_forward D hf))
    (hn.mono fun x hx i hi => hx i hi.1 hi.2)
  intro z
  filter_upwards [hf z] with x h
  obtain ⟨r,hbij⟩ := h
  let rr : Rechart (C x) (C (z +ᵥ x)) (D.lineMove.perm z x) (L.active x) :=
    {r with raw_eq := fun i hi => r.raw_eq i hi.1}
  exact ⟨rr,hbij⟩

theorem three_or_none {C : Ω → Chart K d V ℕ P} {x : Ω} (hr : Rows (K := K) D (C x).raw x)
    {e : ℕ} (he : e ∈ D.layout.event x) {k : Fin 4} (hk : outside C x (D.layout.edge x e k)) : ThreeAt D (outside C) x e := by
  let u := D.layout.edge x e
  let alive := Finset.univ.filter fun j => outside C x (u j)
  have alive_mem (j) : j ∈ alive ↔ outside C x (u j) := by simp [alive]
  have hcount : 3 ≤ alive.card := by
    by_contra! h₂
    have hdead : 1 < aliveᶜ.card := by simp only [Finset.card_compl,Fintype.card_fin]; omega
    obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hdead
    have HI : ¬outside C x (u i) := fun h => Finset.mem_compl.mp hi ((alive_mem i).mpr h)
    have HJ : ¬outside C x (u j) := fun h => Finset.mem_compl.mp hj ((alive_mem j).mpr h)
    obtain ⟨a,b,hrel⟩ := hr e he i j k hij (fun h => HI (h ▸ hk)) (fun h => HJ (h ▸ hk))
    apply hk; change (C x).proj ((C x).raw (u k)) = 0
    change (C x).raw (u k) = (a:K) • (C x).raw (u i) + (b:K) • (C x).raw (u j) at hrel
    rw [hrel,map_add,map_smul,map_smul]
    change (a:K) • (C x).column (u i) + (b:K) • (C x).column (u j) = 0
    rw [not_not.mp HI,not_not.mp HJ,smul_zero,smul_zero,zero_add]
  have hs : 3 ≤ Fintype.card alive := by simpa using hcount
  let s := (Fin.castLEEmb hs).trans (Fintype.equivFin alive).symm.toEmbedding
  exact ⟨fun j => (s j).val,Subtype.val_injective.comp s.injective,fun j => (alive_mem _).mp (s j).property⟩

variable [MeasurableSpace K] [MeasurableSingletonClass K] [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V]

theorem kills_every_marked (g : Gauge K d P) (hs : g.Sound V V ℕ ℕ) (C : Ω → Chart K d V ℕ P)
    (hC : MeasurableCharts C) (hf : Forward D C)
    (hn : ∀ᵐ x ∂μ, ∀ i ∈ D.layout.line x, outside C x i → (C x).Genuine i)
    (hr : ∀ᵐ x ∂μ, Rows (K := K) D (C x).raw x)
    (hd : ∀ᵐ x ∂μ, InjOn (fun i => Submodule.span K {(C x).raw i}) (D.layout.line x))
    {r : ℕ} (hc : ∀ᵐ x ∂μ, ∀ I : Finset ℕ, ↑I ⊆ D.layout.line x → ProjectiveCap K r I (C x).raw) :
    ∀ᵐ x ∂μ, ∀ e ∈ D.layout.event x, ∀ k, (C x).column (D.layout.edge x e k) = 0 := by
  let : Countable K := E101Fiber24.countable_numberField K
  have hm (i) : MeasurableSet {x | outside C x i} := (measurableSet_eq_fun (hC.column i) measurable_const).compl
  have tr := transport_of_forward D hf g hs hn
  let w (x : Ω) := g.localNorm (C x)
  have hcap : ∀ᵐ x ∂μ, ∀ I : Finset ℕ, (∀ i ∈ I, (roster D (outside C)).active x i) → InjOn (w x) ↑I ∧
      ProjectiveCap K r I (w x) := by
    filter_upwards [hd,hc] with x hx hr I hI
    have hi : ↑I ⊆ D.layout.line x := fun i h => (hI i h).1
    constructor
    · intro i hii j hjj hij
      apply hx (hi hii) (hi hjj)
      change Submodule.span K {(C x).raw i} = Submodule.span K {(C x).raw j}
      change g.localNorm (C x) i = g.localNorm (C x) j at hij
      rw [← g.span_localNorm (C x) i,← g.span_localNorm (C x) j,hij]
    · exact (hr I hi).smul (fun i => (g.scale (C x).pack ((C x).column i):K)) (fun i _ => (g.scale _ _).ne_zero)
  have hrows := hr.mono fun x hx => Rows.smul D hx (fun i => g.scale (C x).pack ((C x).column i))
  have hall := no_three_anywhere D (mask_of_forward D hf) hm w
    (fun a b i j k => g.measurableSet_relation_countable hC i j k a b) hcap g.menu g.zero_notMem tr hrows
  filter_upwards [hr,hall] with x hx hno e he k
  by_contra hnz
  exact hno e he (three_or_none D hx he hnz)

theorem kills_every_marked_of_chart (P₀ : Finset (FinitePlace K)) : ∃ P, P₀ ⊆ P ∧
    ∀ C : Ω → Chart K d V ℕ P, MeasurableCharts C → Forward D C →
    (∀ᵐ x ∂μ, ∀ i ∈ D.layout.line x, outside C x i → (C x).Genuine i) →
    (∀ᵐ x ∂μ, Rows (K := K) D (C x).raw x) →
    (∀ᵐ x ∂μ, InjOn (fun i => Submodule.span K {(C x).raw i}) (D.layout.line x)) →
    ∀ r : ℕ, (∀ᵐ x ∂μ, ∀ I : Finset ℕ, ↑I ⊆ D.layout.line x → ProjectiveCap K r I (C x).raw) →
    ∀ᵐ x ∂μ, ∀ e ∈ D.layout.event x, ∀ k, (C x).column (D.layout.edge x e k) = 0 := by
  obtain ⟨P,hP,g,hg⟩ := exists_gauge (d := d) P₀
  exact ⟨P,hP,fun C hm hf hn hr hd _ hc => kills_every_marked D g hg C hm hf hn hr hd hc⟩

omit [MeasurableSpace K] [MeasurableSingletonClass K] [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V] in
/-- On a connected/rate-pruned incidence process all full participating columns span;
annihilating all marked columns therefore precludes a nonzero quotient. This formulation
does not require measurably choosing any label that survives projection. -/
theorem projection_zero_of_kills_every_marked {C : Ω → Chart K d V ℕ P}
    (hkill : ∀ᵐ x ∂μ, ∀ e ∈ D.layout.event x, ∀ k, (C x).column (D.layout.edge x e k) = 0)
    (hpart : ∀ᵐ x ∂μ, ∀ i ∈ D.layout.line x, ∃ e ∈ D.layout.event x, ∃ k, D.layout.edge x e k = i)
    (hspan : ∀ᵐ x ∂μ, Submodule.span K ((C x).raw '' D.layout.line x) = ⊤) :
    ∀ᵐ x ∂μ, (C x).proj = 0 := by
  filter_upwards [hkill,hpart,hspan] with x hx hp hs
  apply LinearMap.ker_eq_top.mp
  apply top_unique
  rw [← hs]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  obtain ⟨e,he,k,rfl⟩ := hp i hi
  exact hx e he k

theorem no_spanning_chart (P₀ : Finset (FinitePlace K))
    (hpart : ∀ᵐ x ∂μ, ∀ i ∈ D.layout.line x, ∃ e ∈ D.layout.event x, ∃ k, D.layout.edge x e k = i) :
    ∃ P, P₀ ⊆ P ∧ ∀ C : Ω → Chart K d V ℕ P, MeasurableCharts C → Forward D C →
    (∀ᵐ x ∂μ, ∀ i ∈ D.layout.line x, outside C x i → (C x).Genuine i) →
    (∀ᵐ x ∂μ, Rows (K := K) D (C x).raw x) →
    (∀ᵐ x ∂μ, InjOn (fun i => Submodule.span K {(C x).raw i}) (D.layout.line x)) →
    (∀ᵐ x ∂μ, Submodule.span K ((C x).raw '' D.layout.line x) = ⊤) → (∃ᵐ x ∂μ, (C x).proj ≠ 0) →
    ∀ r : ℕ, (∀ᵐ x ∂μ, ∀ I : Finset ℕ, ↑I ⊆ D.layout.line x → ProjectiveCap K r I (C x).raw) → False := by
  obtain ⟨P,hP,h⟩ := kills_every_marked_of_chart (d := d) (V := V) D P₀
  refine ⟨P,hP,fun C hm hf hn hr hd hspan hpos r hc => ?_⟩
  exact hpos ((projection_zero_of_kills_every_marked D (h C hm hf hn hr hd r hc) hpart hspan).mono fun _ hx => not_not.mpr hx)

end Chart
end Erdos101.OrdinaryTerminal
end
