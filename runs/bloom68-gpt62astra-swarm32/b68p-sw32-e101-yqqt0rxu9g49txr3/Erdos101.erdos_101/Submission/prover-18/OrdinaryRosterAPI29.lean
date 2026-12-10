import Mathlib

/-! # Ordinary named physical layouts

Contract between finite-window extraction, pruning and finite chart replay.  The motion is a
change of observer, not an active translation.  `OrdinaryModel` is an INPUT to pruning, NOT a
construction from weak convergence.  No Palm law, ergodicity, positive rates, ruler trees,
postulated independence, or arithmetic rigidity is hidden in its fields. -/

namespace Erdos101.Ordinary29

open Set MeasureTheory Function Classical
open scoped ENNReal
noncomputable section

abbrev Plane := ℝ × ℝ
abbrev Site := ℤ × ℤ

def lattice : Site →+ Plane where
  toFun z := (z.1, z.2)
  map_zero' := by simp
  map_add' := by intro a b; ext <;> simp

/-- `(slope, intercept)` in the new chart whose origin is the old `v`. -/
def shiftLine (v l : Plane) : Plane := (l.1, l.2 + l.1 * v.1 - v.2)

def OnLine (l p : Plane) : Prop := l.1 * p.1 + l.2 = p.2

@[simp] theorem onLine_shift (v l p : Plane) : OnLine (shiftLine v l) (p-v) ↔ OnLine l p := by
  dsimp [OnLine, shiftLine]; constructor <;> intro h <;> linarith

/-- A single sample; both index types may be infinite or empty. Not a list of all pair crossings. -/
structure Sample (I J : Type*) where
  coeff : I → Plane
  pos : J → Plane
  edge : J → Fin 4 → I

/-- Card is over line *names*, including concurrency at infinity (i.e. five parallel graphs).
The covector `(a,b)` is in the affine coefficient plane. -/
def DualCap {I : Type*} (S : Finset I) (z : I → Plane) : Prop :=
  ∀ a b d : ℝ, a ≠ 0 ∨ b ≠ 0 → (S.filter (fun i => a*(z i).1 + b*(z i).2 = d)).card ≤ 4

theorem dualCap_iff {I : Type*} (S : Finset I) (z : I → Plane) :
    DualCap S z ↔ (∀ p : Plane, (S.filter (fun i => OnLine (z i) p)).card ≤ 4) ∧
      ∀ c : ℝ, (S.filter (fun i => (z i).1 = c)).card ≤ 4 := by
  classical
  constructor
  · intro h
    constructor
    · intro p
      apply (Finset.card_le_card (t := S.filter (fun i => p.1*(z i).1 + 1*(z i).2 = p.2)) ?_).trans (h p.1 1 p.2 (Or.inr one_ne_zero))
      intro i hi; obtain ⟨hi,hi2⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨hi, by simpa [OnLine, mul_comm] using hi2⟩
    · intro c; simpa using h 1 0 c (Or.inl one_ne_zero)
  · rintro ⟨hp, hv⟩ a b d hab
    by_cases hb : b = 0
    · subst b
      have ha := hab.resolve_right (not_not_intro rfl)
      apply (Finset.card_le_card (t := S.filter (fun i => (z i).1 = d/a)) ?_).trans (hv _)
      intro i hi
      obtain ⟨hi, he⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨hi, (eq_div_iff ha).2 (by simpa [mul_comm] using he)⟩
    · apply (Finset.card_le_card (t := S.filter (fun i => OnLine (z i) (a/b,d/b))) ?_).trans (hp _)
      intro i hi
      obtain ⟨hi, he⟩ := Finset.mem_filter.mp hi
      apply Finset.mem_filter.mpr ⟨hi,?_⟩
      change (z i).1*(a/b)+(z i).2=d/b
      field_simp; linarith

private theorem collinear_covector {s : Set Plane} (hc : Collinear ℝ s) :
    ∃ a b d : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ p ∈ s, a*p.1 + b*p.2 = d := by
  obtain ⟨p₀,v,hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd (k := ℝ) s).mp hc
  by_cases h : v.1 = 0
  · refine ⟨1,0,p₀.1,Or.inl one_ne_zero,?_⟩
    intro p hp; obtain ⟨r,rfl⟩ := hv p hp
    change 1*(r*v.1+p₀.1)+0*(r*v.2+p₀.2)=p₀.1
    simp [h]
  · refine ⟨v.2,-v.1,v.2*p₀.1 + (-v.1)*p₀.2,Or.inr (neg_ne_zero.mpr h),?_⟩
    intro p hp; obtain ⟨r,rfl⟩ := hv p hp
    change v.2*(r*v.1+p₀.1) + -v.1*(r*v.2+p₀.2)=_
    ring

theorem DualCap.not_collinear {I : Type*} {S : Finset I} {z : I → Plane} (h : DualCap S z)
    (f : Fin 5 ↪ I) (hf : ∀ i, f i ∈ S) : ¬ Collinear ℝ (range (z ∘ f)) := by
  classical
  intro hc
  obtain ⟨a,b,d,hab,hd⟩ := collinear_covector hc
  have hsub : Finset.univ.map f ⊆ S.filter (fun i => a*(z i).1 + b*(z i).2 = d) := by
    intro i hi; obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
    exact Finset.mem_filter.mpr ⟨hf j, hd _ ⟨j,rfl⟩⟩
  simpa using (Finset.card_le_card hsub).trans (h a b d hab)

/-- One honest drawing of a finite union of slots, ancestors and arbitrary extra target labels.
The two functions are total only to simplify indexing. There are *no* requirements outside S,F.
There is no countability/measurability/uniform choice of approximants in this predicate. -/
def Sample.CapLift {I J : Type*} (D : Sample I J) : Prop :=
  ∀ (S : Finset I) (F : Finset J), (∀ e ∈ F, ∀ k, D.edge e k ∈ S) → ∀ ε : ℝ, 0 < ε →
    ∃ (z : I → Plane) (w : J → Plane), (∀ i ∈ S, dist (z i) (D.coeff i) < ε) ∧
      (∀ e ∈ F, dist (w e) (D.pos e) < ε) ∧ InjOn z S ∧ InjOn w F ∧
      (∀ e ∈ F, ∀ k, OnLine (z (D.edge e k)) (w e)) ∧ DualCap S z

variable {I J I' J' A : Type*} {D : Sample I J}

/-- Transport through deleting lines/events and changing their names. No extrapolation of a limit
pencil cap or recomputation of a weak limit. -/
theorem Sample.CapLift.of_embedding (h : D.CapLift) {D' : Sample I' J'}
    (f : I' ↪ I) (g : J' ↪ J) (hc : ∀ i, D'.coeff i = D.coeff (f i))
    (hp : ∀ e, D'.pos e = D.pos (g e)) (he : ∀ e k, f (D'.edge e k) = D.edge (g e) k) :
    D'.CapLift := by
  classical
  intro S F hclosed ε hε
  have cl : ∀ e ∈ F.map g, ∀ k, D.edge e k ∈ S.map f := by
    intro e hE k; obtain ⟨j,hJ,rfl⟩ := Finset.mem_map.mp hE
    rw [← he]; exact Finset.mem_map.mpr ⟨_, hclosed j hJ k, rfl⟩
  obtain ⟨z,w,hz,hw,hzi,hwi,hi,hcap⟩ := h _ _ cl ε hε
  have hmem {i} (hi : i ∈ S) : f i ∈ S.map f := Finset.mem_map.mpr ⟨i,hi,rfl⟩
  have hemem {e} (hi : e ∈ F) : g e ∈ F.map g := Finset.mem_map.mpr ⟨e,hi,rfl⟩
  refine ⟨z ∘ f,w ∘ g,fun i hS => (hc i) ▸ hz _ (hmem hS), fun e hF => (hp e) ▸ hw _ (hemem hF),
    fun _ h₁ _ h₂ hij => f.injective (hzi (hmem h₁) (hmem h₂) hij),
    fun _ h₁ _ h₂ hij => g.injective (hwi (hemem h₁) (hemem h₂) hij), ?_, ?_⟩
  · intro e hF k; simpa only [comp_apply,he] using hi _ (hemem hF) k
  · intro a b d hab
    rw [← Finset.card_map f]
    refine (Finset.card_le_card ?_).trans (hcap a b d hab)
    intro i hS; obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hS
    exact Finset.mem_filter.mpr ⟨hmem (Finset.mem_filter.mp hj).1,(Finset.mem_filter.mp hj).2⟩

/-- Declaration shape of both f437 approximant hypotheses, combined with an arbitrary finite
roster (seeds need not be distinct, no dependence on their number). -/
theorem Sample.CapLift.replay_inputs [Fintype A] (h : D.CapLift) (s : A → I)
    (T : Finset I) (E : Finset J) (δ : ℝ) (hδ : 0 < δ) : ∃ z : I → Plane,
    dist (z ∘ s) (D.coeff ∘ s) < δ ∧
    (∀ e ∈ E, ∃ x y : ℝ, ∀ k, (z (D.edge e k)).1*x+(z (D.edge e k)).2=y) ∧
    InjOn z T ∧ ∀ f : Fin 5 ↪ I, (∀ j, f j ∈ T) → ¬ Collinear ℝ (range (z ∘ f)) := by
  classical
  let S := (T ∪ Finset.univ.image s) ∪ E.biUnion (fun e => Finset.univ.image (D.edge e))
  have ht {i} (hi : i ∈ T) : i ∈ S := by simp [S,hi]
  have hseed (i : A) : s i ∈ S := by simp [S]
  have hedge (e) (he : e ∈ E) (k) : D.edge e k ∈ S := by
    apply Finset.mem_union_right; apply Finset.mem_biUnion.mpr
    exact ⟨e,he,Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩⟩
  obtain ⟨z,w,hz,_,hinj,_,hi,hcap⟩ := h S E hedge δ hδ
  exact ⟨z,(dist_pi_lt_iff hδ).2 (fun i => hz _ (hseed i)),
    fun e he => ⟨(w e).1,(w e).2,hi e he⟩, hinj.mono (fun _ hi => ht hi),
    fun f hf => hcap.not_collinear f (fun i => ht (hf i))⟩

/-- Borel array with possibly finite or empty active parts. Numeric identifiers may change under
motion. The original unit-interval record key is NOT a later arithmetic or scalar-flex tag. -/
structure Layout (Ω : Type*) [MeasurableSpace Ω] where
  line : Ω → Set ℕ
  event : Ω → Set ℕ
  m : Ω → ℕ → ℝ
  b : Ω → ℕ → ℝ
  u : Ω → ℕ → unitInterval
  slot : Ω → ℕ → Fin 4
  pos : Ω → ℕ → Plane
  edge : Ω → ℕ → Fin 4 → ℕ
  hline : ∀ i, MeasurableSet {x | i ∈ line x}
  hevent : ∀ e, MeasurableSet {x | e ∈ event x}
  hm : ∀ i, Measurable (m · i)
  hb : ∀ i, Measurable (b · i)
  hu : ∀ i, Measurable (u · i)
  hslot : ∀ i, Measurable (slot · i)
  hpos : ∀ e, Measurable (pos · e)
  hedge : ∀ e k, Measurable (edge · e k)
  live : ∀ x, ∀ e ∈ event x, ∀ k, edge x e k ∈ line x
  finiteLines : ∀ x R, {i | i ∈ line x ∧ |b x i| ≤ R}.Finite
  finiteEvents : ∀ x R, {e | e ∈ event x ∧ |(pos x e).1| ≤ R ∧ |(pos x e).2| ≤ R}.Finite

variable {Ω Γ : Type*} [MeasurableSpace Ω]

namespace Layout
variable (D : Layout Ω)

def sample (x : Ω) : Sample (D.line x) (D.event x) where
  coeff i := (D.m x i, D.b x i)
  pos e := D.pos x e
  edge e k := ⟨D.edge x e k,D.live x e e.property k⟩

def slab (x : Ω) (R : ℝ) : Finset ℕ := (D.finiteLines x R).toFinset

def box (x : Ω) (R : ℝ) : Finset ℕ := (D.finiteEvents x R).toFinset

@[simp] theorem mem_slab {x : Ω} {R : ℝ} {i : ℕ} : i ∈ D.slab x R ↔ i ∈ D.line x ∧ |D.b x i| ≤ R :=
  Set.Finite.mem_toFinset _

@[simp] theorem mem_box {x : Ω} {R : ℝ} {e : ℕ} : e ∈ D.box x R ↔ e ∈ D.event x ∧
    |(D.pos x e).1| ≤ R ∧ |(D.pos x e).2| ≤ R := Set.Finite.mem_toFinset _

theorem measurable_slab (R : ℝ) : Measurable (D.slab · R) := by
  apply measurable_finset_iff.mpr; intro i; simp only [mem_slab]
  exact measurableSet_setOfPred.mp <| (D.hline i).inter (measurableSet_le (D.hb i).abs measurable_const)

theorem measurable_box (R : ℝ) : Measurable (D.box · R) := by
  apply measurable_finset_iff.mpr; intro e; simp only [mem_box]
  exact measurableSet_setOfPred.mp <| (D.hevent e).inter <|
    (measurableSet_le (D.hpos e).fst.abs measurable_const).inter (measurableSet_le (D.hpos e).snd.abs measurable_const)

def cell (x : Ω) : Finset ℕ := (D.box x 1).filter (fun e => D.pos x e ∈ Ico 0 1 ×ˢ Ico 0 1)

@[simp] theorem mem_cell {x : Ω} {e : ℕ} : e ∈ D.cell x ↔ e ∈ D.event x ∧ D.pos x e ∈ Ico 0 1 ×ˢ Ico 0 1 := by
  simp only [cell, Finset.mem_filter, mem_box, mem_prod, mem_Ico]
  constructor
  · rintro ⟨⟨he,_,_⟩,h⟩; exact ⟨he,h⟩
  · rintro ⟨he,h⟩; exact ⟨⟨he, by simpa [abs_of_nonneg h.1.1] using h.1.2.le, by simpa [abs_of_nonneg h.2.1] using h.2.2.le⟩,h⟩

theorem measurable_cell : Measurable D.cell := by
  apply measurable_finset_iff.mpr; intro e; simp only [mem_cell]
  exact measurableSet_setOfPred.mp ((D.hevent e).inter ((D.hpos e) (measurableSet_Ico.prod measurableSet_Ico)))

end Layout

/-- OLD → NEW total permutations. Genuine geometric readouts are only covariant on the active set.
`perm.symm`, not `perm`, is the pullback used for array decorations. The inactive complement can
be padded before applying this contract; a dummy must never be counted. -/
structure NameMove [AddGroup Γ] [MeasurableSpace Γ] [AddAction Γ Ω] (L : Ω → Set ℕ) where
  perm : Γ → Ω → Equiv.Perm ℕ
  joint : ∀ i, Measurable (fun z : Γ × Ω => perm z.1 z.2 i)
  zero : ∀ x i, perm 0 x i = i
  add : ∀ g h x i, perm (g+h) x i = perm g (h +ᵥ x) (perm h x i)
  live : ∀ g x i, perm g x i ∈ L (g +ᵥ x) ↔ i ∈ L x

/-- All fields except finite liftability are strict on this realization or per-shift pmp.
Use a strict invariant conull domain, e.g. under the countable lattice. Strictness of layout
data under a full real action is a separate producer obligation, not countable AE intersection.
For the stationary full plane set `v := AddMonoidHom.id Plane`; for integer pruning use `lattice`.
Supply ergodicity separately for the SAME action when required. -/
structure OrdinaryModel [AddGroup Γ] [MeasurableSpace Γ] [StandardBorelSpace Ω] [AddAction Γ Ω]
    (v : Γ →+ Plane) (P : Measure Ω) [IsProbabilityMeasure P] where
  layout : Layout Ω
  joint : Measurable (fun z : Γ × Ω => z.1 +ᵥ z.2)
  preserving : ∀ g : Γ, MeasurePreserving (fun x : Ω => g +ᵥ x) P P
  lineMove : NameMove (Γ := Γ) layout.line
  eventMove : NameMove (Γ := Γ) layout.event
  m_cov : ∀ g x i, i ∈ layout.line x → layout.m (g +ᵥ x) (lineMove.perm g x i) = layout.m x i
  b_cov : ∀ g x i, i ∈ layout.line x → layout.b (g +ᵥ x) (lineMove.perm g x i) =
    layout.b x i + layout.m x i * (v g).1 - (v g).2
  u_cov : ∀ g x i, i ∈ layout.line x → layout.u (g +ᵥ x) (lineMove.perm g x i) = layout.u x i
  slot_cov : ∀ g x i, i ∈ layout.line x → layout.slot (g +ᵥ x) (lineMove.perm g x i) = layout.slot x i
  pos_cov : ∀ g x e, e ∈ layout.event x → layout.pos (g +ᵥ x) (eventMove.perm g x e) = layout.pos x e - v g
  edge_cov : ∀ g x e, e ∈ layout.event x → ∀ k,
    layout.edge (g +ᵥ x) (eventMove.perm g x e) k = lineMove.perm g x (layout.edge x e k)
  M : ℝ
  Δ : ℝ
  gap_pos : 0 < Δ
  bound : ∀ x i, i ∈ layout.line x → |layout.m x i| ≤ M
  gap : ∀ x i, i ∈ layout.line x → ∀ j, j ∈ layout.line x →
    layout.slot x i < layout.slot x j → Δ ≤ layout.m x j - layout.m x i
  simple : ∀ x, InjOn (fun i => (layout.m x i,layout.b x i)) (layout.line x)
  distinct_sites : ∀ x, InjOn (layout.pos x) (layout.event x)
  types : ∀ x e, e ∈ layout.event x → ∀ k, layout.slot x (layout.edge x e k) = k
  meet : ∀ x e, e ∈ layout.event x → ∀ k,
    OnLine (layout.m x (layout.edge x e k),layout.b x (layout.edge x e k)) (layout.pos x e)
  finite_first : ∀ n : ℕ, Integrable (fun x => ((layout.slab x n).card : ℝ)) P
  integrable_cell : Integrable (fun x => ((layout.cell x).card : ℝ)) P
  positive_cell : 0 < ∫ x, ((layout.cell x).card : ℝ) ∂P
  cap_liftable : ∀ᵐ x ∂P, (layout.sample x).CapLift

end
end Erdos101.Ordinary29
