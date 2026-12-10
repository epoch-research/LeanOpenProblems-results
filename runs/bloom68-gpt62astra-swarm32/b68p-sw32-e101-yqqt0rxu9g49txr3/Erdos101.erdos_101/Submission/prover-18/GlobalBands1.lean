import Submission.OrdinaryRosterAPI29

/-! # Deterministic separated slope bands from the f558 ergodic layout

The within-sample gap in an ordinary model by itself says nothing about transverse
pairs drawn from two different samples. On the ergodic law, there is a common rational
palette covering the slopes of every active sample line a.e. The successful predicate
is strictly invariant, even for an uncountable group. Thus genuine separated compact
lane spaces may be used for continuous all-pair crossing maps.
-/

noncomputable section
open Set Filter MeasureTheory Function
open scoped Topology ENNReal
namespace E101GlobalBands1
open Erdos101.Ordinary29

abbrev Cuts := (Fin 4 → ℚ) × (Fin 4 → ℚ)

def Ordered (c : Cuts) : Prop := (∀ j, c.1 j ≤ c.2 j) ∧ ∀ j k, j < k → c.2 j < c.1 k

structure Palette where
  cuts : Cuts
  ord : Ordered cuts

instance : Countable Palette := (show Injective Palette.cuts from fun ⟨c,_⟩ ⟨d,_⟩ h => by congr).countable

abbrev Palette.band (p : Palette) (j : Fin 4) : Set ℝ := Icc (p.cuts.1 j : ℝ) (p.cuts.2 j : ℝ)

theorem Palette.lower_le_upper (p : Palette) (j : Fin 4) : (p.cuts.1 j : ℝ) ≤ p.cuts.2 j := by
  exact_mod_cast p.ord.1 j

theorem Palette.separated (p : Palette) {i j : Fin 4} (hij : i < j) {a b : ℝ}
    (ha : a ∈ p.band i) (hb : b ∈ p.band j) : a < b := by
  exact lt_of_le_of_lt ha.2 (lt_of_lt_of_le (by exact_mod_cast p.ord.2 i j hij) hb.1)

/-- Construct a possibly sample-dependent rational choice from the local gap, provided
there is a line from each of the four slots. Entries need not be extremal sample values. -/
theorem exists_palette {α : Type*} (S : Set α) (f : α → ℝ) (j : α → Fin 4) {M d : ℝ}
    (hb : ∀ i ∈ S, |f i| ≤ M) (hd : 0 < d)
    (hgap : ∀ i ∈ S, ∀ k ∈ S, j i < j k → d ≤ f k - f i)
    (hj : ∀ r, ∃ i ∈ S, j i = r) : ∃ p : Palette, ∀ i ∈ S, f i ∈ p.band (j i) := by
  let T r := f '' {i ∈ S | j i = r}
  have ht r : (T r).Nonempty := by obtain ⟨i,hi,hir⟩ := hj r; exact ⟨_,i,⟨hi,hir⟩,rfl⟩
  have ha r : BddAbove (T r) := ⟨M,by rintro _ ⟨_,h,rfl⟩; exact (abs_le.mp (hb _ h.1)).2⟩
  have hl r : BddBelow (T r) := ⟨-M,by rintro _ ⟨_,h,rfl⟩; exact (abs_le.mp (hb _ h.1)).1⟩
  have hsep r s (hrs : r < s) : sSup (T r)+d ≤ sInf (T s) := by
    apply le_csInf (ht s); rintro _ ⟨b,⟨hbS,hbJ⟩,rfl⟩
    apply (le_sub_iff_add_le).mp; apply csSup_le (ht r)
    rintro _ ⟨a,⟨haS,haJ⟩,rfl⟩
    have HH := hgap a haS b hbS (haJ ▸ hbJ ▸ hrs)
    linarith
  choose lo hlo using fun r => exists_rat_btwn (show sInf (T r)-d/4 < sInf (T r) by linarith)
  choose hi hhi using fun r => exists_rat_btwn (show sSup (T r) < sSup (T r)+d/4 by linarith)
  refine ⟨⟨(lo,hi),funjs T lo hi ht hl ha hsep hlo hhi⟩,?_⟩
  intro i hiS
  have hiT : f i ∈ T (j i) := ⟨i,⟨hiS,rfl⟩,rfl⟩
  exact ⟨(hlo _).2.le.trans (csInf_le (hl _) hiT), (le_csSup (ha _) hiT).trans (hhi _).1.le⟩
where
  funjs (T : Fin 4 → Set ℝ) (lo hi : Fin 4 → ℚ)
      (ht : ∀j, (T j).Nonempty) (hl : ∀j, BddBelow (T j)) (ha : ∀j, BddAbove (T j))
      (sep : ∀ r s, r < s → sSup (T r)+d ≤ sInf (T s))
      (hlo : ∀r, sInf (T r)-d/4 < lo r ∧ (lo r : ℝ) < sInf (T r))
      (hhi : ∀r, sSup (T r) < (hi r : ℝ) ∧ (hi r:ℝ) < sSup (T r)+d/4) : Ordered (lo,hi) := by
    constructor
    · intro j
      have hh := csInf_le_csSup (ht j) (hl j) (ha j)
      exact_mod_cast ((hlo j).2.le.trans (hh.trans (hhi j).1.le))
    · intro r s hrs
      have hg := sep _ _ hrs; have hz := (hhi r).2; have hw := (hlo s).1
      have hh : (hi r : ℝ) < lo s := by linarith
      exact_mod_cast hh

variable {Γ Ω : Type*} [AddGroup Γ] [MeasurableSpace Γ] [MeasurableSpace Ω]

def accepts (L : Layout Ω) (p : Palette) : Set Ω :=
  {x | ∀ i ∈ L.line x, L.m x i ∈ p.band (L.slot x i)}

theorem measurableSet_accepts (L : Layout Ω) (p : Palette) : MeasurableSet (accepts L p) := by
  classical
  have he : accepts L p = ⋂ i, {x | i ∈ L.line x}ᶜ ∪
      {x | ((p.cuts.1 (L.slot x i) : ℚ) : ℝ) ≤ L.m x i ∧ L.m x i ≤ ((p.cuts.2 (L.slot x i) : ℚ) : ℝ)} := by
    ext x; simp [accepts,Palette.band,or_iff_not_imp_left]
  rw [he]
  apply MeasurableSet.iInter; intro i; apply (L.hline i).compl.union
  exact (measurableSet_le ((measurable_of_countable fun j : Fin 4 => ((p.cuts.1 j : ℚ):ℝ)).comp (L.hslot i)) (L.hm i)).inter
    (measurableSet_le (L.hm i) ((measurable_of_countable fun j : Fin 4 => ((p.cuts.2 j : ℚ):ℝ)).comp (L.hslot i)))

variable [AddAction Γ Ω] [StandardBorelSpace Ω] {v : Γ →+ Plane} {P : Measure Ω} [IsProbabilityMeasure P]

theorem accepts_move (O : OrdinaryModel v P) (p : Palette) (g : Γ) (x : Ω) :
    g +ᵥ x ∈ accepts O.layout p ↔ x ∈ accepts O.layout p := by
  constructor
  · intro hf i hi
    simpa only [O.m_cov g x i hi,O.slot_cov g x i hi] using hf (O.lineMove.perm g x i) ((O.lineMove.live g x i).mpr hi)
  · intro hx j hj
    let i := (O.lineMove.perm g x).symm j
    have hi' : O.lineMove.perm g x i = j := Equiv.apply_symm_apply ..
    have hi : i ∈ O.layout.line x := (O.lineMove.live g x i).mp (hi' ▸ hj)
    have hc := hx i hi; rwa [← hi', O.m_cov g x i hi,O.slot_cov g x i hi]

/-- A common strictly separated compact slope range for each lane, without retaining the
initial palette as an additional invariant of all the constructions. -/
theorem exists_common_palette (O : OrdinaryModel v P) [ErgodicVAdd Γ Ω P] :
    ∃ p : Palette, ∀ᵐ x ∂P, x ∈ accepts O.layout p := by
  by_contra! h
  have hzero p : ∀ᵐ x ∂P, x ∉ accepts O.layout p := by
    have hn := ErgodicVAdd.aeconst_of_forall_preimage_vadd_ae_eq (G := Γ) (μ := P) (measurableSet_accepts O.layout p)
      (fun g => ae_of_all _ (fun x => propext (accepts_move O p g x)))
    rcases eventuallyConst_set'.mp hn with hz|hu
    · exact hz.mono fun x hx hi => Eq.mp hx hi
    · exact ((h p) (hu.mono fun x hx => not_not_intro (Eq.mpr hx trivial))).elim
  have hsum : (fun x => ((O.layout.cell x).card:ℝ)) =ᵐ[P] 0 := by
    filter_upwards [ae_all_iff.mpr hzero] with x hx
    suffices O.layout.cell x = ∅ by simp [this]
    apply Finset.eq_empty_iff_forall_notMem.mpr; intro e he
    have hel := (O.layout.mem_cell.mp he).1
    obtain ⟨p,hp⟩ := exists_palette _ _ _ (O.bound x) O.gap_pos (O.gap x) (fun j =>
      ⟨O.layout.edge x e j,O.layout.live x e hel _,O.types x e hel j⟩)
    exact hx p hp
  have hx := (integral_congr_ae hsum).trans (integral_zero Ω ℝ)
  exact O.positive_cell.ne' hx

end E101GlobalBands1
