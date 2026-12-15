import Mathlib

/-!
# Uniform polynomial packing

Use additive finite differences, first packing maps into an arbitrary abelian
additive group. This lets us pack all the integer polynomial tuples at once,
and also lets the induction use polynomial-valued shifts.
-/

namespace Erdos172.Pack

noncomputable def bits (v : Finset ℕ) (i : ℕ) : ℤ := if i ∈ v then 1 else 0

namespace PackingAux

private abbrev X := ℕ → ℤ

variable {Y : Type} [AddCommGroup Y] {d e : ℕ}

private def diff (f : X → Y) (y : X) (x : X) := f (x + y) - f x

private def Bound : ℕ → (X → Y) → Prop
  | 0, f => ∀ x y, f x = f y
  | d + 1, f => ∀ y, Bound d (diff f y)

variable {f g : X → Y}

private lemma Bound.const (d : ℕ) (c : Y) : Bound d (fun _ => c) := by
  induction d generalizing c with
  | zero => exact fun _ _ => rfl
  | succ d ih =>
    intro y
    exact ih (c - c)

private lemma Bound.up (hf : Bound d f) : Bound (d + 1) f := by
  induction d generalizing f with
  | zero =>
    intro y x z
    exact congrArg₂ (· - ·) (hf (x + y) (z + y)) (hf x z)
  | succ d ih => exact fun y => ih (hf y)

private lemma Bound.mono (hf : Bound d f) (h : d ≤ e) : Bound e f := by
  induction h with
  | refl => exact hf
  | step _ ih => exact ih.up

private lemma Bound.add (hf : Bound d f) (hg : Bound d g) : Bound d (f + g) := by
  induction d generalizing f g with
  | zero => exact fun x y => congrArg₂ (· + ·) (hf x y) (hg x y)
  | succ d ih =>
    intro y
    have he : diff (f + g) y = diff f y + diff g y := by
      funext x
      exact add_sub_add_comm (f (x + y)) (g (x + y)) (f x) (g x)
    rw [he]
    exact ih (hf y) (hg y)

private lemma Bound.sub (hf : Bound d f) (hg : Bound d g) : Bound d (f - g) := by
  induction d generalizing f g with
  | zero => exact fun x y => congrArg₂ (· - ·) (hf x y) (hg x y)
  | succ d ih =>
    intro y
    have he : diff (f - g) y = diff f y - diff g y := by
      funext x
      simp only [diff, Pi.sub_apply]
      abel
    rw [he]
    exact ih (hf y) (hg y)

private lemma Bound.shift (hf : Bound d f) (y : X) : Bound d (fun x => f (y + x)) := by
  induction d generalizing f with
  | zero => exact fun x z => hf (y + x) (y + z)
  | succ d ih =>
    intro z
    have h : diff (fun x => f (y + x)) z = fun x => diff f z (y + x) := by
      funext x
      simp only [diff, add_assoc]
    rw [h]
    exact ih (hf z)

private lemma Bound.pi {I : Type} {F : X → I → Y}
    (h : ∀ i, Bound d (fun x => F x i)) : Bound d F := by
  induction d generalizing F with
  | zero => exact fun x y => funext (fun i => h i x y)
  | succ d ih => exact fun y => ih (fun i => h i y)

private lemma Bound.subgroup {H : AddSubgroup Y} {F : X → H}
    (h : Bound d (fun x => (F x).val)) : Bound d F := by
  induction d generalizing F with
  | zero => exact fun x y => Subtype.ext (h x y)
  | succ d ih => exact fun y => ih (h y)

/-- The codomain for the first, lower degree application of packing. -/
private def low (d : ℕ) (Y : Type) [AddCommGroup Y] : AddSubgroup (X → Y) where
  carrier := {f | Bound d f}
  zero_mem' := Bound.const d 0
  add_mem' := fun {f g} hf hg => Bound.add hf hg
  neg_mem' := by
    intro f hf
    change Bound d (-f)
    rw [← zero_sub]
    exact Bound.sub (Bound.const d 0) hf

private def kernel (f : X → Y) (hf : Bound d f) (y : X) : low d Y :=
  ⟨diff f y, hf.up y⟩

private lemma Bound.kernel (hf : Bound d f) : Bound d (kernel f hf) := by
  apply Bound.subgroup
  apply Bound.pi
  intro x
  exact (hf.shift x).sub (Bound.const d (f x))

private lemma Bound.mul {f g : X → ℤ} (hf : Bound d f) (hg : Bound e g) :
    Bound (d + e) (fun x => f x * g x) := by
  induction d generalizing f e g with
  | zero =>
    rw [zero_add]
    induction e generalizing g with
    | zero => exact fun x y => congrArg₂ (· * ·) (hf x y) (hg x y)
    | succ e ih =>
      intro y
      have h : diff (fun x => f x * g x) y = fun x => f x * diff g y x := by
        funext x
        simp only [diff, hf (x + y) x, mul_sub]
      rw [h]
      exact ih (hg y)
  | succ d ih =>
    induction e generalizing g with
    | zero =>
      intro y
      have h : diff (fun x => f x * g x) y = fun x => diff f y x * g x := by
        funext x
        simp only [diff, hg (x + y) x, sub_mul]
      rw [h]
      exact ih (hf y) hg
    | succ e ihe =>
      rw [Nat.add_succ]
      intro y
      have h : diff (fun x => f x * g x) y =
          (fun x => diff f y x * g (y + x)) + (fun x => f x * diff g y x) := by
        funext x
        simp only [diff, Pi.add_apply, add_comm y x]
        ring
      rw [h]
      apply Bound.add _ (ihe (hg y))
      rw [Nat.succ_add]
      exact ih (hf y) (hg.shift y)

end PackingAux

open PackingAux in
/-- The additive finite differences of order `d + 1` vanish. -/
def Deg (d : ℕ) (f : (ℕ → ℤ) → ℤ) : Prop := Bound d f

section Degree

open PackingAux

variable {f g : (ℕ → ℤ) → ℤ} {d e : ℕ}

lemma Deg.const (c : ℤ) : Deg 0 (fun _ ↦ c) := Bound.const 0 c

lemma Deg.var (i : ℕ) : Deg 1 (fun x ↦ x i) := by
  intro y x z
  simp [diff]

lemma Deg.mono (hf : Deg d f) (h : d ≤ e) : Deg e f := Bound.mono hf h

lemma Deg.add (hf : Deg d f) (hg : Deg d g) : Deg d (fun x ↦ f x + g x) :=
  Bound.add hf hg

lemma Deg.mul (hf : Deg d f) (hg : Deg e g) : Deg (d + e) (fun x ↦ f x * g x) :=
  Bound.mul hf hg

end Degree

namespace PackingAux

variable {I J A B T : Type} {d m N : ℕ}

/-- Instead of counting a range, label the fibres using at most `card I / (m+1)`
labels. The extra one avoids any special case for `m = 0`. -/
private def Few {Z : Type} [Fintype I] (m : ℕ) (f : I → Z) : Prop :=
  ∃ p : I → Fin (Fintype.card I / (m + 1)), ∀ i j, p i = p j → f i = f j

private lemma Few.labels {Z : Type} [Fintype I] [Fintype J] {f : I → Z} (p : I → J)
    (hc : Fintype.card J * (m + 1) ≤ Fintype.card I)
    (hp : ∀ i j, p i = p j → f i = f j) : Few m f := by
  have h := (Nat.le_div_iff_mul_le (Nat.succ_pos m)).mpr hc
  refine ⟨fun i => Fin.castLE h (Fintype.equivFin J (p i)), fun i j e => hp i j ?_⟩
  exact (Fintype.equivFin J).injective (Fin.castLE_injective h e)

private lemma Few.mono {Z Z' : Type} [Fintype I] {f : I → Z} {g : I → Z'}
    (hf : Few m f) (h : ∀ i j, f i = f j → g i = g j) : Few m g := by
  obtain ⟨p, hp⟩ := hf
  exact ⟨p, fun i j e => h i j (hp i j e)⟩

private lemma Few.byRows {Z : Type} [Fintype A] [Fintype B] {f : A × B → Z}
    (h : ∀ a, Few m (fun b => f (a,b))) : Few m f := by
  unfold Few at h
  choose p hp using h
  refine Few.labels (fun q => (q.1, p q.1 q.2)) ?_ ?_
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_prod, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
  · rintro ⟨a,b⟩ ⟨a',b'⟩ e
    obtain ⟨rfl, e⟩ := Prod.mk.inj e
    exact hp a b b' e

private lemma Few.byCols {Z : Type} [Fintype A] [Fintype B] {f : A × B → Z}
    (h : ∀ b, Few m (fun a => f (a,b))) : Few m f := by
  unfold Few at h
  choose p hp using h
  refine Few.labels (fun q => (p q.2 q.1, q.2)) ?_ ?_
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_prod, mul_right_comm]
    exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
  · rintro ⟨a,b⟩ ⟨a',b'⟩ e
    obtain ⟨e, rfl⟩ := Prod.mk.inj e
    exact hp b a a' e

variable {Y : Type} [AddCommGroup Y]

/-- A packing on distinct supports using positions `≥ N`, indexed by a finite type.
The index type is kept flexible so the inductive step can just take products. -/
private def Packed (F : T → X → Y) (m N : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (v : I → Finset ℕ) (W : I → Y),
    Function.Injective v ∧ (∀ i n, n ∈ v i → N ≤ n) ∧
    ∀ t, Few m (fun i => W i + F t (bits (v i)))

private lemma packConst (F : T → X → Y) (hF : ∀ t, Bound 0 (F t)) (m N : ℕ) :
    Packed F m N := by
  refine ⟨Fin (m + 1), inferInstance, inferInstance, fun i => {N + i.val}, fun _ => 0,
    ?_, ?_, ?_⟩
  · intro i j h
    exact Fin.ext (Nat.add_left_cancel (Finset.singleton_inj.mp h))
  · intro i n hn
    rw [Finset.mem_singleton.mp hn]
    exact Nat.le_add_right _ _
  · intro t
    refine Few.labels (fun _ => ()) (by simp) ?_
    exact fun i j _ => congrArg (0 + ·) (hF t _ _)

/-- Representatives for the degree-`d+1` classes, including the zero class if needed. -/
private def Covers (d : ℕ) (S : Finset (X → Y)) (F : X → Y) : Prop :=
  ∃ R ∈ S, Bound d (F - R)

private noncomputable def adjusted (F G u : X → Y) (b : Finset ℕ) :=
  F + (u + diff (F - G) (bits b))

/-- After omitting the class of `G`, the maps modified by lower-degree terms still
use only representatives in the smaller set. -/
private lemma Covers.remove [DecidableEq (X → Y)] {S : Finset (X → Y)} {F G u : X → Y}
    (h : Covers d (insert G S) F) (hS : ∀ R ∈ insert G S, Bound (d + 1) R)
    (ht : ¬ Bound d (F - G)) (hu : Bound d u) (b : Finset ℕ) :
    Covers d S (adjusted F G u b) := by
  obtain ⟨R, hR, hFR⟩ := h
  have hF : Bound (d + 1) F := by simpa using hFR.up.add (hS R hR)
  have hG := hS G (Finset.mem_insert_self ..)
  have hd : Bound d (diff (F - G) (bits b)) := (hF.sub hG) (bits b)
  refine ⟨R, (Finset.mem_insert.mp hR).resolve_left ?_, ?_⟩
  · exact fun hRG => ht (hRG ▸ hFR)
  · rw [adjusted, add_comm, add_sub_assoc]
    exact (hu.add hd).add hFR

private lemma fresh [Fintype B] (b : B → Finset ℕ) (N : ℕ) :
    ∃ M, N ≤ M ∧ ∀ j n, n ∈ b j → n < M := by
  let s := Finset.univ.biUnion b
  refine ⟨max N (s.sup id + 1), le_max_left .., ?_⟩
  intro j n hn
  have hs : n ∈ s := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hn⟩
  have hl : n ≤ s.sup id := Finset.le_sup (f := id) hs
  exact lt_of_lt_of_le (Nat.lt_succ_of_le hl) (le_max_right ..)

private lemma joinInjective {M : ℕ} {a : A → Finset ℕ} {b : B → Finset ℕ}
    (hai : Function.Injective a) (hbi : Function.Injective b)
    (ha : ∀ i n, n ∈ a i → M ≤ n) (hb : ∀ j n, n ∈ b j → n < M) :
    Function.Injective (fun p : A × B => a p.1 ∪ b p.2) := by
  have left (i j n) : n ∈ a i ∪ b j ∧ M ≤ n ↔ n ∈ a i := by
    constructor
    · rintro ⟨h, hn⟩
      exact (Finset.mem_union.mp h).resolve_right (fun e => (not_lt_of_ge hn) (hb j n e))
    · exact fun h => ⟨Finset.mem_union_left _ h, ha i n h⟩
  have right (i j n) : n ∈ a i ∪ b j ∧ n < M ↔ n ∈ b j := by
    constructor
    · rintro ⟨h, hn⟩
      exact (Finset.mem_union.mp h).resolve_left (fun e => (not_lt_of_ge (ha i n e)) hn)
    · exact fun h => ⟨Finset.mem_union_right _ h, hb j n h⟩
  rintro ⟨i,j⟩ ⟨i',j'⟩ h
  change a i ∪ b j = a i' ∪ b j' at h
  refine Prod.ext (hai ?_) (hbi ?_)
  · change a i = a i'
    ext n
    rw [← left i j n, ← left i' j' n, h]
  · change b j = b j'
    ext n
    rw [← right i j n, ← right i' j' n, h]

private lemma joinBits {M : ℕ} {a b : Finset ℕ}
    (ha : ∀ n ∈ a, M ≤ n) (hb : ∀ n ∈ b, n < M) :
    bits (a ∪ b) = bits a + bits b := by
  funext n
  by_cases hn : n ∈ a
  · have hn' : n ∉ b := fun h => (not_lt_of_ge (ha n hn)) (hb n h)
    simp [bits, hn, hn']
  · simp [bits, hn]

/-- Combine the packing for the chosen class `C` with the packing for all the
other maps, on supports strictly beyond the first set of positions. -/
private lemma assemble {F : T → X → Y} {G : X → Y} {C : T → Prop}
    [Fintype B] [Nonempty B] {b : B → Finset ℕ} (hbi : Function.Injective b)
    (hb : ∀ j n, n ∈ b j → N ≤ n) (U : B → X → Y)
    (hu : ∀ t, C t → Few m (fun j => U j + diff (F t - G) (bits (b j))))
    (hv : ∀ M, Packed (fun q : {t // ¬ C t} × B =>
      adjusted (F q.1.val) G (U q.2) (b q.2)) m M) :
    Packed F m N := by
  obtain ⟨M, hNM, hlt⟩ := fresh b N
  obtain ⟨A, iA, nA, a, W, hai, ha, hW⟩ := hv M
  let v (p : A × B) := a p.1 ∪ b p.2
  let w (p : A × B) := W p.1 + U p.2 (bits (a p.1)) -
    G (bits (a p.1) + bits (b p.2)) + G (bits (a p.1))
  refine ⟨A × B, inferInstance, inferInstance, v, w, joinInjective hai hbi ha hlt, ?_, ?_⟩
  · rintro ⟨i,j⟩ n hn
    exact (Finset.mem_union.mp hn).elim (fun h => hNM.trans (ha i n h)) (hb j n)
  · intro t
    have key : (fun p => w p + F t (bits (v p))) = fun p : A × B =>
        W p.1 + adjusted (F t) G (U p.2) (b p.2) (bits (a p.1)) := by
      funext ⟨i,j⟩
      dsimp only [w, v]
      rw [joinBits (ha i) (hlt j)]
      simp only [adjusted, diff, Pi.add_apply, Pi.sub_apply]
      abel
    rw [key]
    by_cases ht : C t
    · apply Few.byRows
      intro i
      apply (hu t ht).mono
      intro j k e
      exact congrArg (fun f : X → Y => W i + (F t (bits (a i)) + f (bits (a i)))) e
    · apply Few.byCols
      intro j
      exact hW (⟨t,ht⟩, j)

private def Stage (d m : ℕ) : Prop :=
  ∀ {Z T : Type} [AddCommGroup Z] [Fintype T] (F : T → X → Z),
    (∀ t, Bound d (F t)) → ∀ N, Packed F m N

/-- The inner induction is on the set of representatives, not the number of maps:
the family can grow when we pair the remaining maps with first-stage supports. -/
private lemma packTop (prev : Stage d m) (S : Finset (X → Y))
    (hS : ∀ R ∈ S, Bound (d + 1) R) :
    ∀ {T : Type} [Fintype T] (F : T → X → Y),
      (∀ t, Covers d S (F t)) → ∀ N, Packed F m N := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro T _ F hc N
    refine packConst F ?_ m N
    intro t
    obtain ⟨R, hR, _⟩ := hc t
    exact (Finset.notMem_empty _ hR).elim
  | @insert G S _ ih =>
    intro T _ F hc N
    let C (t : T) := Bound d (F t - G)
    let K (t : {t // C t}) := kernel (F t.val - G) t.property
    have hK (t : {t // C t}) : Bound d (K t) := Bound.kernel t.property
    obtain ⟨B, iB, nB, b, U, hbi, hb, hU⟩ := prev K hK N
    refine assemble (C := C) (G := G) hbi hb (fun j => (U j).val) ?_ ?_
    · intro t ht
      exact (hU ⟨t, ht⟩).mono (fun j k e => congrArg Subtype.val e)
    · intro M
      have hS' : ∀ R ∈ S, Bound (d + 1) R :=
        fun R hR => hS R (Finset.mem_insert_of_mem hR)
      refine ih hS' _ ?_ M
      intro q
      exact (hc q.1.val).remove hS q.1.property (U q.2).property _

private lemma packStage (d m : ℕ) : Stage d m := by
  classical
  induction d with
  | zero =>
    intro Z T _ _ F hF N
    exact packConst F hF m N
  | succ d ih =>
    intro Z T _ _ F hF N
    refine packTop ih (Finset.univ.image F) ?_ F ?_ N
    · intro R hR
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hR
      exact hF t
    · intro t
      refine ⟨F t, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
      rw [sub_self]
      exact Bound.const d 0

/-- Reindex the shifts and labels by the finite set of supports. -/
private lemma packedValues [Fintype T] (F : T → X → Y) (hF : ∀ t, Bound d (F t)) (m : ℕ) :
    ∃ (V : Finset (Finset ℕ)) (_ : V.Nonempty) (L : ℕ) (p : T → V → Fin L)
      (W : V → Y), m * L ≤ V.card ∧
      ∀ (t : T) (u v : V), p t u = p t v →
        W u + F t (bits u.val) = W v + F t (bits v.val) := by
  obtain ⟨I, iI, nI, v, W, vi, _, hw⟩ := packStage d m F hF 0
  let V := Finset.univ.image v
  have hn : V.Nonempty := Finset.univ_nonempty.image v
  have hc : V.card = Fintype.card I := by
    rw [show V = Finset.univ.image v from rfl, Finset.card_image_of_injective _ vi,
      Finset.card_univ]
  have hinv (x : V) : ∃ i, v i = x.val := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp x.property
    exact ⟨i, hi⟩
  choose r hr using hinv
  unfold Few at hw
  choose π hπ using hw
  refine ⟨V, hn, _, fun t x => π t (r x), fun x => W (r x), ?_, ?_⟩
  · rw [hc]
    exact (Nat.mul_le_mul_right _ (Nat.le_succ m)).trans (Nat.mul_div_le _ _)
  · intro t x y e
    simpa only [hr] using hπ t (r x) (r y) e

/-- Normalize the common shifts modulo the integer span of the evaluation vectors.
If two translated evaluations agree, the shifts differ by a difference of two
basis evaluations, so the same representative can be subtracted at both ends. -/
private lemma linearize {P : Type} [Fintype T] [Fintype I] [Nonempty I]
    (E : P → T → I → ℤ) (W : I → P → ℤ) {L : ℕ} (p : T → I → Fin L)
    (he : ∀ (a : P) (t : T) (u v : I), p t u = p t v →
      W u a + E a t u = W v a + E a t v) :
    ∃ A : I → T → I → ℤ, ∀ (a : P) (t : T) (u v : I), p t u = p t v →
      (∑ j : T, ∑ i : I, A u j i * E a j i) + E a t u =
      (∑ j : T, ∑ i : I, A v j i * E a j i) + E a t v := by
  classical
  let single (t : T) (x : I) (j : T) (i : I) : ℤ :=
    if i = x then if j = t then 1 else 0 else 0
  have unit (a : P) (t : T) (x : I) :
      (∑ j : T, ∑ i : I, single t x j i * E a j i) = E a t x := by
    simp [single, ite_mul]
  let R (x z : I) := ∃ w : T → I → ℤ, ∀ a : P,
    (∑ j : T, ∑ i : I, w j i * E a j i) = W x a - W z a
  have move (t : T) (x y : I) (h : p t x = p t y) (z : I) : R x z → R y z := by
    rintro ⟨w, hw⟩
    refine ⟨fun j i => w j i + single t x j i - single t y j i, fun a => ?_⟩
    simp only [sub_mul, add_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, hw, unit]
    rw [sub_add_eq_add_sub, he a t x y h]
    abel
  let r (x : I) := Classical.epsilon (R x)
  have hr (x : I) : R x (r x) := by
    apply Classical.epsilon_spec
    refine ⟨x, fun _ _ => 0, fun a => ?_⟩
    simp
  unfold R at hr
  choose A hA using hr
  refine ⟨A, ?_⟩
  intro a t x y h
  have hR : R x = R y := funext fun z =>
    propext ⟨move t x y h z, move t y x h.symm z⟩
  have er : r x = r y := congrArg Classical.epsilon hR
  rw [hA x a, hA y a, er, sub_add_eq_add_sub, sub_add_eq_add_sub, he a t x y h]

end PackingAux

open PackingAux in
/-- A single collection of supports, labels and integer-linear shift recipes works
for every tuple of integer-valued maps of degree at most `d`. -/
theorem uniform (T : Type) [Fintype T] (d m : ℕ) :
    ∃ (V : Finset (Finset ℕ)) (_ : V.Nonempty) (L : ℕ) (p : T → V → Fin L)
      (W : V → T → V → ℤ), m * L ≤ V.card ∧
      ∀ (P : T → (ℕ → ℤ) → ℤ), (∀ t, Deg d (P t)) →
      ∀ (t : T) (u v : V), p t u = p t v →
        (∑ j : T, ∑ i : V, W u j i * P j (bits i.val)) + P t (bits u.val) =
        (∑ j : T, ∑ i : V, W v j i * P j (bits i.val)) + P t (bits v.val) := by
  let S := {P : T → (ℕ → ℤ) → ℤ // ∀ t, Deg d (P t)}
  let F (t : T) (x : X) (P : S) := P.val t x
  have hF (t : T) : Bound d (F t) := Bound.pi (fun P => P.property t)
  obtain ⟨V, hV, L, p, W, hc, hw⟩ := packedValues F hF m
  have : Nonempty V := Finset.nonempty_coe_sort.mpr hV
  let E (P : S) (t : T) (v : V) := P.val t (bits v.val)
  obtain ⟨A, hA⟩ := linearize E W p (fun P t u v h => congrFun (hw t u v h) P)
  exact ⟨V, hV, L, p, A, hc, fun P hP => hA ⟨P,hP⟩⟩

end Erdos172.Pack
