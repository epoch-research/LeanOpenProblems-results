import Mathlib

/-! Borel completion of partial line labels to true permutations of all naturals.
Beside each possible real name, reserve countably many slots for fake horizontal
lines with integer intercept. No infinite-cardinality assumption on active names. -/
noncomputable section
namespace E101Names24
open Set Function MeasureTheory
abbrev Site := ℤ × ℤ
abbrev Raw := ℕ ⊕ (ℕ × ℤ)
local instance : MeasurableSingletonClass Raw := ⟨fun _ => measurableSet_sum_iff.mpr ⟨(to_countable _).measurableSet,(to_countable _).measurableSet⟩⟩
variable {X : Type*} [MeasurableSpace X]

/-- A globally sparse padding: ONE synthetic horizontal line per integer height.
We do not ask Palm processes that count all slots to ignore infinitely many dummies. -/
def height : ℕ × ℤ ≃ ℤ := ((Equiv.prodCongr (Equiv.refl ℕ) Equiv.intEquivNat).trans Nat.pairEquiv).trans Equiv.intEquivNat.symm

/-- `parent` pulls new names back to old ones, constrained only on active inputs. -/
structure Source (X : Type*) [MeasurableSpace X] where
  T : Site → X → X
  A : X → ℕ → Prop
  parent : Site → X → ℕ → ℕ
  hT : ∀ g, Measurable (T g)
  hA : ∀ i, MeasurableSet {x | A x i}
  hparent : ∀ g i, Measurable (parent g · i)
  Tzero : ∀ x, T 0 x = x
  Tadd : ∀ g h x, T g (T h x) = T (g+h) x
  prior : ∀ g x i, A (T g x) i → A x (parent g x i)
  pzero : ∀ x i, A x i → parent 0 x i = i
  padd : ∀ g h x i, A (T (g+h) x) i → parent h x (parent g (T h x) i) = parent (g+h) x i

variable (L : Source X)


/-- The true copy of an active input name `i` always has the same public slot. -/
def trueId (i : ℕ) := Nat.pair i 0
lemma trueId_injective : Injective trueId := fun i j h => congrArg Prod.fst ((show (i,0) = (j,0) from Nat.pairEquiv.injective h))

def encode (x : X) : Raw → ℕ := by
  classical
  exact Sum.elim trueId (fun p => Nat.pair p.1 (if L.A x p.1 then (Equiv.intEquivNat p.2).succ else Equiv.intEquivNat p.2))

def decode (x : X) (z : ℕ) : Raw := by
  classical
  let p := z.unpair
  exact if L.A x p.1 then p.2.casesOn (Sum.inl p.1) (fun n => .inr (p.1,Equiv.intEquivNat.symm n)) else .inr (p.1,Equiv.intEquivNat.symm p.2)

def valid (x : X) : Raw → Prop := Sum.elim (L.A x) (fun _ => True)
lemma encode_decode (x : X) (z : ℕ) : encode L x (decode L x z) = z := by
  obtain ⟨⟨i,r⟩, rfl⟩ := Nat.pairEquiv.surjective z
  change encode L x (decode L x (Nat.pair i r)) = Nat.pair i r
  cases r <;> by_cases h : L.A x i <;> simp [encode,decode,trueId,h]
lemma valid_decode (x : X) (z : ℕ) : valid L x (decode L x z) := by
  obtain ⟨⟨i,r⟩, rfl⟩ := Nat.pairEquiv.surjective z
  change valid L x (decode L x (Nat.pair i r))
  cases r <;> by_cases h : L.A x i <;> simp [valid,decode,h]
lemma decode_encode (x : X) {a : Raw} (h : valid L x a) : decode L x (encode L x a) = a := by
  cases a with
  | inl i => change L.A x i at h; simp [decode,encode,trueId,h]
  | inr u => rcases u with ⟨i,z⟩; by_cases H : L.A x i <;> simp [decode,encode,H]

lemma decode_true (x : X) {i : ℕ} (h : L.A x i) : decode L x (trueId i) = .inl i := decode_encode L x (a := Sum.inl i) h
lemma true_of_decode (x : X) {i z : ℕ} (h : decode L x z = .inl i) : z = trueId i ∧ L.A x i := by
  have H := valid_decode L x z
  rw [h] at H
  exact ⟨((encode_decode L x z).symm.trans (congrArg (encode L x) h)), H⟩

lemma decode_measurable (i : ℕ) : Measurable (decode L · i) := by
  classical exact Measurable.ite (L.hA i.unpair.1) measurable_const measurable_const
lemma encode_measurable (a : Raw) : Measurable (encode L · a) := by
  classical
  cases a with
  | inl i => exact measurable_const
  | inr u => exact (measurable_of_countable (Nat.pair u.1)).comp (Measurable.ite (L.hA u.1) measurable_const measurable_const)

def rawParent (g : Site) (x : X) : Raw → Raw := Sum.map (L.parent g x) (fun p => height.symm (height p + g.2))
lemma valid_raw (g : Site) (x : X) {a : Raw} (ha : valid L (L.T g x) a) : valid L x (rawParent L g x a) := by
  cases a with
  | inl i => exact L.prior g x i ha
  | inr _ => trivial
lemma raw_add (g h : Site) (x : X) {a : Raw} (ha : valid L (L.T (g+h) x) a) :
    rawParent L h x (rawParent L g (L.T h x) a) = rawParent L (g+h) x a := by
  cases a with
  | inl i => exact congrArg Sum.inl (L.padd g h x i ha)
  | inr u => simp [rawParent,add_assoc]
lemma raw_zero (x : X) {a : Raw} (h : valid L x a) : rawParent L 0 x a = a := by
  cases a with
  | inl i => exact congrArg Sum.inl (L.pzero x i h)
  | inr u => simp [rawParent]
lemma raw_measurable (g : Site) (a : Raw) : Measurable (rawParent L g · a) := by
  cases a with
  | inl i => exact measurable_inl.comp (L.hparent g i)
  | inr _ => exact measurable_const

def back (g : Site) (x : X) (i : ℕ) := encode L x (rawParent L g x (decode L (L.T g x) i))
lemma decode_back (g : Site) (x : X) (i : ℕ) : decode L x (back L g x i) = rawParent L g x (decode L (L.T g x) i) :=
  decode_encode L x (valid_raw L g x (valid_decode ..))
lemma back_add (g h : Site) (x : X) (i : ℕ) : back L h x (back L g (L.T h x) i) = back L (g+h) x i := by
  unfold back
  rw [decode_encode L _ (valid_raw _ _ _ (valid_decode ..)), L.Tadd, raw_add L _ _ _ (valid_decode ..)]
lemma back_zero (x : X) (i : ℕ) : back L 0 x i = i := by rw [back,L.Tzero,raw_zero L x (valid_decode ..),encode_decode]

def idx (g : Site) (x : X) : Equiv.Perm ℕ where
  toFun := back L g x
  invFun := back L (-g) (L.T g x)
  left_inv i := by
    have hh : L.T (-g) (L.T g x) = x := by rw [L.Tadd,neg_add_cancel,L.Tzero]
    have h := back_add L g (-g) (L.T g x) i
    rwa [hh,add_neg_cancel,back_zero] at h
  right_inv i := by rw [back_add,neg_add_cancel,back_zero]

@[simp] lemma idx_add (g h : Site) (x : X) (i : ℕ) : idx L h x (idx L g (L.T h x) i) = idx L (g+h) x i := back_add ..
@[simp] lemma idx_zero (x : X) (i : ℕ) : idx L 0 x i = i := back_zero ..
lemma idx_true (g : Site) (x : X) {i : ℕ} (ha : L.A (L.T g x) i) : idx L g x (trueId i) = trueId (L.parent g x i) := by
  change back .. = _; rw [back,decode_true L _ ha]; rfl

lemma idx_measurable (g : Site) (i : ℕ) : Measurable (idx L g · i) := by
  have hD := (decode_measurable L i).comp (L.hT g)
  have hu : Measurable (uncurry (rawParent L g)) := measurable_from_prod_countable_left (raw_measurable L g)
  have hv : Measurable (uncurry (encode L)) := measurable_from_prod_countable_left (encode_measurable L)
  exact hv.comp (measurable_id.prodMk (hu.comp (measurable_id.prodMk hD)))

/-- For old-to-new indexing such as discrete line Palm, use `idx.symm`; its coordinate
is exactly the opposite-time test at the shifted sample, so it too is measurable. -/
lemma idx_symm_measurable (g : Site) (i : ℕ) : Measurable (fun x => (idx L g x).symm i) :=
  (idx_measurable L (-g) i).comp (L.hT g)
@[simp] lemma idx_symm_add (g h : Site) (x : X) (i : ℕ) :
    (idx L g (L.T h x)).symm ((idx L h x).symm i) = (idx L (g+h) x).symm i := by
  apply (idx L (g+h) x).injective
  rw [← idx_add L g h x, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Readout with any deterministic fake type, evaluated only after decoding. -/
def values {A : Type*} (f : X → ℕ → A) (fake : ℕ × ℤ → A) (x : X) (i : ℕ) := Sum.elim (f x) fake (decode L x i)
lemma values_measurable {A : Type*} [MeasurableSpace A] {f : X → ℕ → A} (h : ∀ i, Measurable (f · i)) (fake : ℕ × ℤ → A) (i : ℕ) :
    Measurable (values L f fake · i) := by
  have hS : Measurable (fun z : X × Raw => Sum.elim (f z.1) fake z.2) := measurable_from_prod_countable_left fun a => by
    cases a with
    | inl j => exact h j
    | inr _ => exact measurable_const
  exact hS.comp (measurable_id.prodMk (decode_measurable L i))
lemma values_true {A : Type*} (f : X → ℕ → A) (fake : ℕ × ℤ → A) {x : X} {i : ℕ} (h : L.A x i) : values L f fake x (trueId i) = f x i := by rw [values, decode_true L _ h]; rfl

/-- Choose physical data for ALL hidden slots. Fake labels are masked away in
real rosters, but their slopes and intercepts genuinely satisfy the same shift identity. -/
def slope (m : X → ℕ → ℝ) := values L m (fun _ => 0)
def intercept (b : X → ℕ → ℝ) := values L b (fun u => (height u : ℝ))
def ray {V : Type*} [Zero V] (q : X → ℕ → V) := values L q (fun _ => 0)

lemma transported {A : Type*} (f : X → ℕ → A) (c : A) (h : ∀ g x i, L.A (L.T g x) i → f (L.T g x) i = f x (L.parent g x i))
    (g : Site) (x : X) (i : ℕ) : values L f (fun _ => c) (L.T g x) i = values L f (fun _ => c) x (idx L g x i) := by
  simp only [values]; change _ = Sum.elim (f x) _ (decode L x (back L g x i))
  rw [decode_back]
  have hz := valid_decode L (L.T g x) i
  cases e : decode L (L.T g x) i with
  | inl j => rw [e] at hz; exact h _ _ _ hz
  | inr u => rfl

lemma intercept_cov (m b : X → ℕ → ℝ)
    (hb : ∀ g x i, L.A (L.T g x) i → b (L.T g x) i = b x (L.parent g x i) + m x (L.parent g x i) * g.1 - g.2)
    (g : Site) (x : X) (i : ℕ) : intercept L b (L.T g x) i = intercept L b x (idx L g x i) + slope L m x (idx L g x i) * g.1 - g.2 := by
  dsimp only [slope,intercept,values,idx,Equiv.coe_fn_mk]
  rw [decode_back]
  have hz := valid_decode L (L.T g x) i
  cases e : decode L (L.T g x) i with
  | inl j => rw [e] at hz; exact hb _ _ _ hz
  | inr u => simp [rawParent]

/-- The inserted line at integer height `k` in this sample. -/
def fakeId (x : X) (k : ℤ) := encode L x (.inr (height.symm k))
lemma decode_fake (x : X) (k : ℤ) : decode L x (fakeId L x k) = .inr (height.symm k) := decode_encode L _ trivial
lemma fakeId_injective (x : X) : Injective (fakeId L x) := by
  intro a b hab
  have h := congrArg (decode L x) hab
  rw [decode_fake,decode_fake] at h
  exact height.symm.injective (Sum.inr.inj h)
lemma true_ne_fake (x : X) {i : ℕ} (h : L.A x i) (k : ℤ) : trueId i ≠ fakeId L x k := by
  intro h1
  have h2 := congrArg (decode L x) h1
  rw [decode_true L _ h,decode_fake] at h2
  contradiction
lemma fake_intercept (b : X → ℕ → ℝ) (x : X) (k : ℤ) : intercept L b x (fakeId L x k) = (k:ℝ) := by
  simp [intercept,values,decode_fake]

/-- In an unmasked count of ALL names with intercept in `[0,1)`, there is
exactly one extra name. This permits total-permutation Palm APIs using counting measure. -/
lemma unit_ids (b : X → ℕ → ℝ) (s : X → Finset ℕ) (x : X)
    (hs : ∀ j, j ∈ s x ↔ L.A x j ∧ b x j ∈ Ico (0:ℝ) 1) (i : ℕ) :
    intercept L b x i ∈ Ico (0:ℝ) 1 ↔ (∃ j ∈ s x, trueId j = i) ∨ i = fakeId L x 0 := by
  constructor
  · intro h
    have := encode_decode L x i
    cases e : decode L x i with
    | inl j =>
      obtain ⟨rfl,hj⟩ := true_of_decode L x e
      exact Or.inl ⟨j,(hs j).mpr ⟨hj,by simpa only [intercept,values_true L _ _ hj] using h⟩,rfl⟩
    | inr u =>
      right
      change Sum.elim (b x) _ (decode L x i) ∈ Ico (0:ℝ) 1 at h
      rw [e] at h
      change (height u : ℝ) ∈ Ico (0:ℝ) 1 at h
      obtain ⟨h0,h1⟩ := h
      have h0' : 0 ≤ height u := by exact_mod_cast h0
      have h1' : height u < 1 := by exact_mod_cast h1
      have hu : u = height.symm 0 := height.eq_symm_apply.mpr (by omega)
      rw [e,hu] at this; exact this.symm
  · rintro (⟨j,hj,rfl⟩ | rfl)
    · obtain ⟨ha,hb⟩ := (hs j).mp hj
      simpa only [intercept,values_true L _ _ ha] using hb
    · simp [fake_intercept]

theorem slope_bound (m : X → ℕ → ℝ) {M : ℝ} (hM : 0 ≤ M) (hm : ∀ x i, L.A x i → |m x i| ≤ M) (x : X) (i : ℕ) : |slope L m x i| ≤ M := by
  dsimp only [slope,values]
  have hv := valid_decode L x i
  cases e : decode L x i with
  | inl j => rw [e] at hv; exact hm _ _ hv
  | inr _ => simpa using hM

/-- Total ray transport. Even when the arithmetic chart changes, zero dummy
columns have the same true membership answers for old and new flats. -/
theorem ray_cov {V F : Type*} [Zero V] (q : X → ℕ → V) (Q : F → V → Prop)
    (hz : ∀ w, Q w 0) (φ : Site → X → F → F)
    (h : ∀ g x i, L.A (L.T g x) i → ∀ w,
      Q (φ g x w) (q (L.T g x) i) ↔ Q w (q x (L.parent g x i)))
    (g : Site) (x : X) (i : ℕ) (w : F) : Q (φ g x w) (ray L q (L.T g x) i) ↔ Q w (ray L q x (idx L g x i)) := by
  dsimp only [ray,values,idx,Equiv.coe_fn_mk]
  rw [decode_back]
  have hv := valid_decode L (L.T g x) i
  cases e : decode L (L.T g x) i with
  | inl j => rw [e] at hv; exact h _ _ _ hv w
  | inr _ => exact iff_of_true (hz _) (hz _)

/-- Copy a finite set of old labels into its true slots. -/
def copy (s : Finset ℕ) := s.map ⟨trueId,trueId_injective⟩
@[simp] lemma mem_copy {i : ℕ} {s : Finset ℕ} : i ∈ copy s ↔ ∃ j ∈ s, trueId j = i := Finset.mem_map
@[simp] lemma card_copy (s : Finset ℕ) : (copy s).card = s.card := Finset.card_map _
lemma measurable_copy {s : X → Finset ℕ} (hs : Measurable s) : Measurable (fun x => copy (s x)) := (measurable_of_countable copy).comp hs

def ids {V : Type*} [Zero V] (q : X → ℕ → V) (s : X → Finset ℕ) (x : X) : Finset ℕ := by
  classical exact copy ((s x).filter (fun i => q x i ≠ 0))

theorem mem_ids {V : Type*} [Zero V] {q : X → ℕ → V} {s : X → Finset ℕ} {b : X → ℕ → ℝ} {R : ℝ}
    (hs : ∀ x i, i ∈ s x ↔ L.A x i ∧ |b x i| ≤ R) (x : X) (i : ℕ) :
    i ∈ ids q s x ↔ ray L q x i ≠ 0 ∧ |intercept L b x i| ≤ R := by
  classical
  simp only [ids,mem_copy,Finset.mem_filter,hs]
  constructor
  · rintro ⟨j,⟨⟨ha,hb⟩,hq⟩,rfl⟩
    simpa only [ray,intercept,values_true L _ _ ha] using And.intro hq hb
  · rintro ⟨hq,hb⟩
    dsimp only [ray,intercept,values] at hq hb
    cases e : decode L x i with
    | inl j =>
      obtain ⟨heq,ha⟩ := true_of_decode L x e
      rw [e] at hq hb
      exact ⟨j,⟨⟨ha,hb⟩,hq⟩,heq.symm⟩
    | inr u => rw [e] at hq; exact (hq rfl).elim

theorem measurable_ids {V : Type*} [Zero V] {q : X → ℕ → V} {s : X → Finset ℕ}
    (hq : ∀ i, MeasurableSet {x | q x i ≠ 0}) (hs : Measurable s) : Measurable (ids q s) := by
  classical
  apply measurable_copy
  apply measurable_finset_iff.mpr
  intro i; apply measurableSet_setOfPred.mp
  simp only [Finset.mem_filter]
  exact (hs (measurableSet_mem_finset i)).inter (hq i)

omit [MeasurableSpace X] in
theorem card_ids_le {V : Type*} [Zero V] (q : X → ℕ → V) (s : X → Finset ℕ) (x : X) :
    (ids q s x).card ≤ (s x).card := by classical exact (card_copy _).le.trans (Finset.card_filter_le ..)

#print axioms idx_add
#print axioms mem_ids
#print axioms idx_measurable
#print axioms ray_cov
#print axioms intercept_cov
end E101Names24
