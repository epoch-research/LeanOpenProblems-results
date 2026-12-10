import Submission.NearMass
import Submission.GlobalRaw

/-! # Whole-tile near ranges for the raw context layout

The lower cutoff on a frame is imposed on the **start** of its top tile and
hence is constant on the whole frame, as required by the cloud of near edges.
The full range of epochs preceding the dyadic maximum may be used: empty
band pairs impose no normalized-period hypotheses.
-/

namespace Erdos66.NearBands

open Finset Erdos66.NearMass Erdos66.Window Erdos66.Density

/-- The least multiple of the period above a prescribed cutoff. -/
def ceilTile (t p : ℕ) : ℕ := (t ⌈/⌉ p) * p

lemma ceilTile_le {p : ℕ} (hp : 0 < p) (t x : ℕ) :
    ceilTile t p ≤ x ↔ t ≤ x/p*p := by
  dsimp [ceilTile]
  rw [← Nat.le_div_iff_mul_le hp, ceilDiv_le_iff_le_mul hp, mul_comm p]

lemma le_ceilTile {p : ℕ} (hp : 0 < p) (t : ℕ) : t ≤ ceilTile t p := by
  dsimp [ceilTile]; rw [mul_comm]; exact le_smul_ceilDiv hp

/-- Effective lower operand threshold on each epoch, after whole-tile rounding. -/
noncomputable def band (S : Layout) (t i : ℕ) : Band where
  lo := max (S.radix.period i) (ceilTile t (S.U i))
  hi := S.radix.period (i+1)
  period := S.U i

noncomputable def eras (S : Layout) (M : ℕ) : Finset ℕ := range (S.radix.era S.big M+1)

def hit (S : Layout) (t : ℕ) (v : Raw) : Prop := t ≤ v.top * S.U v.era

/-- A literal near integer. `hit` alone is the decision on raw frames. -/
def near (S : Layout) (t x : ℕ) : Prop := 0<x ∧ hit S t (S.ctx x)

lemma era_mono (S : Layout) {x M : ℕ} (hx : 0<x) (hM : x≤M) :
    S.radix.era S.big x ≤ S.radix.era S.big M := by
  by_contra! h
  exact (S.radix.right_era S.big M).not_ge
    ((S.radix.period_mono h).trans ((S.radix.left_era S.big hx).trans hM))

lemma mem_band {S : Layout} {t i x : ℕ} : x ∈ (band S t i).support ↔
    0<x ∧ (S.ctx x).era=i ∧ hit S t (S.ctx x) := by
  dsimp only [band,Band.support]; rw [mem_Ico, max_le_iff, ceilTile_le (S.radix.width_pos ..)]
  change (_ ∧ t ≤ x/S.U i*S.U i) ∧ _ ↔ 0<x ∧ S.radix.era S.big x=i ∧ t ≤ x/S.U _*S.U _
  constructor
  · rintro ⟨⟨hl,hh⟩,hr⟩
    have e := S.radix.era_eq_of_mem S.big hl hr
    exact ⟨(S.radix.width_pos ..).trans_le hl,e,by dsimp only [Layout.ctx]; rwa [e]⟩
  · rintro ⟨hx,e,hh⟩; subst i
    exact ⟨⟨S.radix.left_era S.big hx,hh⟩,S.radix.right_era S.big _⟩

lemma exists_band {S : Layout} {M t x : ℕ} (hxM : x≤M) :
    (∃ i∈eras S M, x∈(band S t i).support) ↔ near S t x := by
  constructor
  · rintro ⟨i,_,hi⟩
    obtain ⟨hx,e,hi'⟩ := mem_band.mp hi
    exact ⟨hx,hi'⟩
  · rintro ⟨hpos,hv⟩
    exact ⟨_,mem_range.mpr (Nat.lt_succ_of_le (era_mono S hpos hxM)),mem_band.mpr ⟨hpos,rfl,hv⟩⟩

lemma disjoint (S : Layout) (t M : ℕ) : (eras S M:Set ℕ).PairwiseDisjoint (fun i ↦ (band S t i).support) := by
  intro i _ j _ hij
  exact Finset.disjoint_left.mpr (fun x hx hy ↦ hij ((mem_band.mp hx).2.1.symm.trans (mem_band.mp hy).2.1))

lemma scales {S : Layout} {A Q M : ℕ} {z : ℝ} (bound : ∀ i∈eras S M, S.U i≤Q) (hQ : (Q:ℝ)≤z*A) :
    Scales (eras S M) (band S (A+Q)) A Q z where
  nonzero _ _ :=  S.radix.width_pos ..
  bounded := bound
  away _ _ := (le_ceilTile (S.radix.width_pos ..) (A+Q)).trans (le_max_right ..)
  short := hQ

lemma covered {S : Layout} {k n M A Q : ℕ} (hn : n≤M)
    (hnk : A+2*Q ≤ n/k) (bound : ∀ i∈eras S M, S.U i ≤ Q) :
    ∀ x≤n, n/k < x → n/k < n-x → ∃i∈eras S M, x∈(band S (A+Q) i).support := by
  intro x hxn hxa _
  have hx : 0<x := by omega
  apply (exists_band (hxn.trans hn)).mpr
  have hb := bound (S.radix.era S.big x)
    (mem_range.mpr (Nat.lt_succ_of_le (era_mono S hx (hxn.trans hn))))
  have hf := Nat.lt_div_mul_add (a:=x) (S.radix.width_pos 0 (S.lo (S.radix.era S.big x)+S.len (S.radix.era S.big x)))
  change x < x / S.U (S.radix.era S.big x)*S.U (S.radix.era S.big x) + S.U (S.radix.era S.big x) at hf
  exact ⟨hx,show A+Q ≤ x/S.U (S.radix.era S.big x)*S.U (S.radix.era S.big x) by omega⟩

open scoped Classical in
/-- Raw-frame near operands, indexed by one summand. -/
noncomputable def set (S : Layout) (n t : ℕ) : Finset ℕ := (range (n+1)).filter (fun x ↦ near S t x ∧ near S t (n-x))

lemma mem_set {S : Layout} {n t x : ℕ} : x∈set S n t ↔ x≤n ∧ near S t x ∧ near S t (n-x) := by
  simp [set]

private lemma set_eq {S : Layout} {n M t : ℕ} (hn : n≤M) : set S n t =
    (range (n+1)).filter (fun x ↦ (∃i∈eras S M, x∈(band S t i).support) ∧ (∃i∈eras S M, n-x∈(band S t i).support)) := by
  ext x
  rw [mem_set, mem_filter, mem_range, Nat.lt_succ_iff]
  by_cases h : x≤n
  · rw [exists_band (h.trans hn), exists_band ((Nat.sub_le n x).trans hn)]
  · simp [h]

noncomputable def inds (S : Layout) (n M t : ℕ) (ρ : ℕ → ℕ → ℕ → ℝ) := pairIndex n (eras S M) (band S t) ρ

def activePair (S : Layout) (n M t : ℕ) (i j : ℕ) : Prop :=
  ∃ x ∈ set S n t, (S.ctx x).era = i ∧ (S.ctx (n-x)).era = j ∧ x ≤ M

lemma active_iff {S : Layout} {n M t : ℕ} (hn : n≤M) (ρ : ℕ → ℕ → ℕ → ℝ) (ij : ℕ×ℕ) :
    ij∈inds S n M t ρ ↔ activePair S n M t ij.1 ij.2 := by
  rw [inds, mem_pairIndex]
  constructor
  · rintro ⟨hi,hj,x,hxn,hx,hy⟩
    obtain ⟨hx0,he,hv⟩ := mem_band.mp hx
    obtain ⟨hy0,he',hv'⟩ := mem_band.mp hy
    exact ⟨x,mem_set.mpr ⟨hxn,⟨hx0,hv⟩,⟨hy0,hv'⟩⟩,he,he',hxn.trans hn⟩
  · rintro ⟨x,hxs,he,he',hxM⟩
    obtain ⟨hxn,⟨hx0,hv⟩,⟨hy0,hv'⟩⟩ := mem_set.mp hxs
    exact ⟨he ▸ mem_range.mpr (Nat.lt_succ_of_le (era_mono S hx0 hxM)),
      he' ▸ mem_range.mpr (Nat.lt_succ_of_le (era_mono S hy0 ((Nat.sub_le ..).trans hn))),
      x,hxn,mem_band.mpr ⟨hx0,he,hv⟩,mem_band.mpr ⟨hy0,he',hv'⟩⟩

/-- Each literal weight equals the cyclic model table times both independent
activation weights. `f` can already include full normalized graph indicators. -/
def Fit (S : Layout) (n t : ℕ) (f : ℕ → ℝ) (ρ : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ x∈set S n t, let i := (S.ctx x).era; let j := (S.ctx (n-x)).era;
    f x = ρ i j (x % max (S.U i) (S.U j)) *
      (weight ((S.ctx x).top*S.U i) * weight ((S.ctx (n-x)).top*S.U j))

lemma sum_fit {S : Layout} {n M t : ℕ} (hn : n≤M) {f : ℕ → ℝ} {ρ : ℕ → ℕ → ℕ → ℝ}
    (hfit : Fit S n t f ρ) :
    (∑ij∈inds S n M t ρ, (pc n (band S t) ρ ij).model arcsine n) = ∑x∈set S n t, f x := by
  rw [set_eq (S:=S) (t:=t) hn]
  apply sum_models_eq n (eras S M) (band S t) ρ f (disjoint ..)
  intro i _ j _ x hxn hxi hyj
  obtain ⟨hx0,e,hv⟩ := mem_band.mp hxi
  obtain ⟨hy0,e',hv'⟩ := mem_band.mp hyj
  have H := hfit x (mem_set.mpr ⟨hxn,⟨hx0,hv⟩,⟨hy0,hv'⟩⟩)
  change f x = ρ (S.ctx x).era (S.ctx (n-x)).era _ * _ at H
  simp only [Layout.ctx] at e e' H
  rw [e, e'] at H
  exact H

/-- Finite hypotheses on the slab parameters; independent of local primitive
or probability-space choices. -/
structure Params (S : Layout) (n M A Q k : ℕ) (z : ℝ) : Prop where
  top : n≤M
  denom : 2≤k
  sized : k≤n
  smallTail : A+2*Q ≤ n/k
  amin : 3≤A
  bounded : ∀ i∈eras S M, S.U i ≤ Q
  short : (Q:ℝ)≤ z*A
  nonneg : 0≤z
  one : z≤1

theorem near_mean {S : Layout} {n M A Q k : ℕ} {z d : ℝ} (par : Params S n M A Q k z)
    (hd : 0≤d) (hd1 : d≤1) {f : ℕ → ℝ} {ρ : ℕ → ℕ → ℕ → ℝ} (hfit : Fit S n (A+Q) f ρ)
    (hr : ∀ i j, activePair S n M (A+Q) i j → ∀ x < max (S.U i) (S.U j), 0≤ρ i j x)
    (hp : ∀ i j, activePair S n M (A+Q) i j → let u := max (S.U i) (S.U j);
      |(∑ x∈range u, ρ i j x) - (u:ℝ)| ≤ d*u) :
    |(∑ x∈set S n (A+Q), f x)/Real.log n - 1| ≤ |conv n/Real.log n-1|+8/Real.sqrt k+d+16*z+
      ((S.radix.era S.big M+1:ℕ):ℝ)^2*(18*z) := by
  rw [← sum_fit par.top hfit]
  simpa only [inds, eras, Finset.card_range] using band_comparison n (eras S M) (band S (A+Q)) ρ par.denom par.sized par.amin
    par.nonneg par.one hd hd1 (scales par.bounded par.short) (disjoint ..)
    (covered par.top par.smallTail par.bounded) (fun bc hbc ↦ hr _ _ ((active_iff par.top ρ bc).mp hbc))
    (fun bc hbc ↦ hp _ _ ((active_iff par.top ρ bc).mp hbc))

theorem rare_mean {S : Layout} {n M A Q k : ℕ} {z η : ℝ} (par : Params S n M A Q k z)
    (hη : 0<η) {f : ℕ → ℝ} {ρ : ℕ → ℕ → ℕ → ℝ} (hfit : Fit S n (A+Q) f ρ)
    (hr : ∀ i j, activePair S n M (A+Q) i j → ∀ x < max (S.U i) (S.U j), 0≤ρ i j x)
    (hp : ∀ i j, activePair S n M (A+Q) i j → let u := max (S.U i) (S.U j);
      (∑ x∈range u, ρ i j x) ≤ η*u) :
    (∑ x∈set S n (A+Q), f x) ≤ η*(2+16*z+((S.radix.era S.big M+1:ℕ):ℝ)^2*(18*z))*Real.log n := by
  rw [← sum_fit par.top hfit]
  simpa only [inds, eras, Finset.card_range] using band_rare n (eras S M) (band S (A+Q)) ρ par.amin hη par.nonneg par.one
    (scales par.bounded par.short) (disjoint ..) (covered par.top par.smallTail par.bounded)
    (fun bc hbc ↦ hr _ _ ((active_iff par.top ρ bc).mp hbc))
    (fun bc hbc ↦ hp _ _ ((active_iff par.top ρ bc).mp hbc))

end Erdos66.NearBands
