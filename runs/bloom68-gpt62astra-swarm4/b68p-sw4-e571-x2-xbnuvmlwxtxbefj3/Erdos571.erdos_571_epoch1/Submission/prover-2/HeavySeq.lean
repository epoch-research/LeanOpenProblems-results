import Submission.CorridorDefs

/-!
# Pinned families of finite vertex sequences

The interior-pin estimates are combinatorial: the sequences need not be walks or
injective. Degree bounds are used only for counting walks with a prescribed start.
-/

namespace Erdos571.Corridor

open Finset SimpleGraph Function

variable {V : Type*} {j M : ℕ}

/-- A member of `pin P x y` with an additional pin at position `i`. -/
noncomputable def pinAt [Fintype V] (P : Finset (Seq V j)) (x y : V)
    (i : Fin (j+1)) (z : V) : Finset (Seq V j) := open Classical in
  (pin P x y).filter (fun p => p i = z)

@[simp] theorem mem_pinAt [Fintype V] {P : Finset (Seq V j)} {x y z : V}
    {i : Fin (j+1)} {p : Seq V j} : p ∈ pinAt P x y i z ↔ p ∈ pin P x y ∧ p i = z := by
  classical
  simp [pinAt]

namespace HeavySeq

/-- The initial part of `p`, including the vertex at `i`. -/
def leftSlice (p : Seq V j) (i : Fin (j+1)) : Seq V i.val :=
  slice p 0 i.val (by have := i.isLt; omega)

/-- The terminal part of `p`, including the vertex at `i`. -/
def rightSlice (p : Seq V j) (i : Fin (j+1)) : Seq V (j-i.val) :=
  slice p i.val (j-i.val) (by have := i.isLt; omega)

/-- Equality of slices gives equality at each position of the interval. -/
theorem eq_at_of_slice_eq {p q : Seq V j} {s h : ℕ} {hs : s+h ≤ j}
    (e : slice p s h hs = slice q s h hs) (u : Fin (j+1))
    (hu₀ : s ≤ u.val) (hu₁ : u.val ≤ s+h) : p u = q u := by
  let t : Fin (h+1) := ⟨u.val-s, by omega⟩
  have eu : (⟨s+t.val, by have := t.isLt; omega⟩ : Fin (j+1)) = u := by
    apply Fin.ext
    dsimp [t]
    omega
  simpa only [slice, eu] using congrFun e t

/-- The slices at a cut recover the whole sequence, even if vertices repeat. -/
theorem eq_of_left_right_eq {p q : Seq V j} {i : Fin (j+1)}
    (el : leftSlice p i = leftSlice q i) (er : rightSlice p i = rightSlice q i) : p = q := by
  funext u
  have := i.isLt
  have := u.isLt
  by_cases hu : u.val ≤ i.val
  · exact eq_at_of_slice_eq el u (by omega) (by omega)
  · exact eq_at_of_slice_eq er u (by omega) (by omega)

/-- The endpoints determine every sequence of length one. -/
theorem card_pin_length_one_le [Fintype V] {h : ℕ} (Q : Finset (Seq V h)) (a b : V)
    (hh : h = 1) : (pin Q a b).card ≤ 1 := by
  subst h
  classical
  refine Finset.card_le_one.mpr ?_
  intro p hp q hq
  obtain ⟨_, hp₀, hp₁⟩ := mem_filter.mp hp
  obtain ⟨_, hq₀, hq₁⟩ := mem_filter.mp hq
  funext i
  fin_cases i
  · exact hp₀.trans hq₀.symm
  · exact hp₁.trans hq₁.symm

end HeavySeq

open HeavySeq

open Classical in
/-- A triple pin injects into the product of its two pinned slice families. -/
theorem card_pinAt_le_mul_sliceCards [Fintype V] {P : Finset (Seq V j)} (x y z : V)
    (i : Fin (j+1)) :
    (pinAt P x y i z).card ≤
      (pin (P.image (fun p => leftSlice p i)) x z).card *
      (pin (P.image (fun p => rightSlice p i)) z y).card := by
  classical
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun p => (leftSlice p i, rightSlice p i))
  · intro p hp
    obtain ⟨hp, hz⟩ := mem_pinAt.mp hp
    obtain ⟨hP, hx, hy⟩ := mem_filter.mp hp
    apply mem_product.mpr
    constructor
    · refine mem_filter.mpr ⟨mem_image_of_mem _ hP, ?_, ?_⟩
      · simpa [leftSlice, slice] using hx
      · simpa [leftSlice, slice] using hz
    · refine mem_filter.mpr ⟨mem_image_of_mem _ hP, ?_, ?_⟩
      · simpa [rightSlice, slice] using hz
      · simpa [rightSlice, slice, Fin.last, Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)] using hy
  · intro p _ q _ he
    exact eq_of_left_right_eq (congrArg Prod.fst he) (congrArg Prod.snd he)

/-- At a strictly interior position, at most `M²` paths hit a fixed vertex. -/
theorem card_pinAt_le_sq [Fintype V] {P : Finset (Seq V j)} (hsub : SliceBound P (j-1) M)
    (x y z : V) (i : Fin (j+1)) (hi₀ : 0 < i.val) (hij : i.val < j) :
    (pinAt P x y i z).card ≤ M^2 := by
  classical
  rw [pow_two]
  exact (card_pinAt_le_mul_sliceCards x y z i).trans <| Nat.mul_le_mul
    (hsub 0 i.val (by omega) hi₀ (by omega) x z)
    (hsub i.val (j-i.val) (by omega) (by omega) (by omega) z y)

/-- At the first or last interior position only one of the two slices is needed. -/
theorem card_pinAt_le_boundary [Fintype V] {P : Finset (Seq V j)} (hsub : SliceBound P (j-1) M)
    (x y z : V) (i : Fin (j+1)) (hi₀ : 0 < i.val) (hij : i.val < j)
    (hb : i.val = 1 ∨ i.val = j-1) : (pinAt P x y i z).card ≤ M := by
  classical
  apply (card_pinAt_le_mul_sliceCards x y z i).trans
  rcases hb with hb | hb
  · simpa only [leftSlice, rightSlice, one_mul, mul_one] using Nat.mul_le_mul (card_pin_length_one_le _ x z hb)
      (hsub i.val (j-i.val) (by omega) (by omega) (by omega) z y)
  · simpa only [leftSlice, rightSlice, one_mul, mul_one] using Nat.mul_le_mul (hsub 0 i.val (by omega) hi₀ (by omega) x z)
      (card_pin_length_one_le (P.image (fun p => rightSlice p i)) z y (by omega))

/-- A rich pin contains a path whose *interior* avoids the finite set `S`.
The endpoints are allowed to belong to `S`. -/
theorem exists_pin_avoiding [Fintype V] {P : Finset (Seq V j)} (hsub : SliceBound P (j-1) M)
    (x y : V) (S : Finset V) (hrich : (j+1)*S.card*M^2 < (pin P x y).card) :
    ∃ p ∈ pin P x y, ∀ i : Fin (j+1), 0 < i.val → i.val < j → p i ∉ S := by
  classical
  let I : Finset (Fin (j+1)) := univ.filter (fun i => 0 < i.val ∧ i.val < j)
  let T := I ×ˢ S
  let F (a : Fin (j+1) × V) := pinAt P x y a.1 a.2
  by_contra! hn
  have hcov : pin P x y ⊆ T.biUnion F := by
    intro p hp
    obtain ⟨i, hi₀, hij, hiS⟩ := hn p hp
    exact mem_biUnion.mpr ⟨(i, p i), mem_product.mpr ⟨mem_filter.mpr
      ⟨mem_univ _, hi₀, hij⟩, hiS⟩, mem_pinAt.mpr ⟨hp, rfl⟩⟩
  have hcard := card_biUnion_le_card_mul T F (M^2) (by
    intro a ha
    obtain ⟨hi, _⟩ := mem_product.mp ha
    obtain ⟨_, hi₀, hij⟩ := mem_filter.mp hi
    exact card_pinAt_le_sq hsub x y a.2 a.1 hi₀ hij)
  have hI : I.card ≤ j+1 := by simpa using card_le_univ I
  exact hrich.not_ge <| (card_le_card hcov).trans <| hcard.trans (by
    dsimp only [T]
    rw [card_product]
    gcongr)

/-- All walks of length `l` starting in `X`, with no end condition and no
simplicity or avoidance condition. In particular they may end where they start. -/
noncomputable def startWalks [Fintype V] (G : SimpleGraph V) (X : Finset V) (l : ℕ) :
    Finset (Seq V l) := open Classical in
  univ.filter (fun p => IsWalk G p ∧ p 0 ∈ X)

@[simp] theorem mem_startWalks [Fintype V] {G : SimpleGraph V} {X : Finset V}
    {p : Seq V j} : p ∈ startWalks G X j ↔ IsWalk G p ∧ p 0 ∈ X := by
  classical
  simp [startWalks]

namespace HeavySeq

theorem isWalk_slice {G : SimpleGraph V} {p : Seq V j} (hp : IsWalk G p)
    (s h : ℕ) (hsh : s+h ≤ j) : IsWalk G (slice p s h hsh) := by
  intro t
  exact hp ⟨s+t.val, by have := t.isLt; omega⟩

end HeavySeq

section WalkCounting

variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ}

/-- Each extension of a fixed prefix is determined by the choice of its last
vertex among at most `Δ` neighbors. The estimate also holds for length zero. -/
theorem card_startWalks_le (hdeg : ∀ v, G.degree v ≤ Δ) (X : Finset V) (l : ℕ) :
    (startWalks G X l).card ≤ X.card * Δ^l := by
  classical
  induction l with
  | zero =>
    simp only [pow_zero, mul_one]
    refine Finset.card_le_card_of_injOn (fun p => p 0) (fun _ hp => (mem_startWalks.mp hp).2) ?_
    intro p _ q _ he
    funext t
    fin_cases t
    exact he
  | succ l ih =>
    let pre (p : Seq V (l+1)) : Seq V l := fun t => p t.castSucc
    have hstep : (startWalks G X (l+1)).card ≤ Δ * (startWalks G X l).card := by
      apply Finset.card_le_mul_card_image_of_maps_to (f := pre)
      · intro p hp
        obtain ⟨hw, hx⟩ := mem_startWalks.mp hp
        exact mem_startWalks.mpr ⟨(fun a => hw a.castSucc), hx⟩
      · intro q _
        apply le_trans (b := (G.neighborFinset (q (Fin.last l))).card) _ (hdeg _)
        apply Finset.card_le_card_of_injOn (fun p => p (Fin.last (l+1)))
        · intro p hp
          obtain ⟨hP, he⟩ := mem_filter.mp hp
          apply (G.mem_neighborFinset _ _).mpr
          rw [← he]
          exact (mem_startWalks.mp hP).1 (Fin.last l)
        · intro p hp r hr he
          have eqpre : pre p = pre r := (mem_filter.mp hp).2.trans (mem_filter.mp hr).2.symm
          funext t
          exact Fin.lastCases (motive := fun a => p a = r a) he (fun a => congrFun eqpre a) t
    calc
      _ ≤ Δ * (startWalks G X l).card := hstep
      _ ≤ Δ * (X.card * Δ^l) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_succ]; ac_rfl

/-- With a specified start vertex there are at most `Δ^l` walks. -/
theorem card_startWalks_singleton_le (hdeg : ∀ v, G.degree v ≤ Δ) (x : V) (l : ℕ) :
    (startWalks G {x} l).card ≤ Δ^l := by
  simpa using card_startWalks_le (G := G) hdeg {x} l

/-- The version taking the graph's maximum degree directly. -/
theorem card_startWalks_le_of_maxDegree (hΔ : G.maxDegree ≤ Δ) (X : Finset V) (l : ℕ) :
    (startWalks G X l).card ≤ X.card * Δ^l :=
  card_startWalks_le (fun v => (G.degree_le_maxDegree v).trans hΔ) X l

open Classical in
/-- Count distinct slices, not the multiplicities of their containing walks. -/
theorem card_sliceImage_le {P : Finset (Seq V j)} {X : Finset V} (hdeg : ∀ v, G.degree v ≤ Δ)
    {s h : ℕ} (hsh : s+h ≤ j) (hwalk : ∀ p ∈ P, IsWalk G p)
    (hstart : ∀ p ∈ P, p ⟨s, by omega⟩ ∈ X) :
    (P.image (fun p => slice p s h hsh)).card ≤ X.card * Δ^h := by
  classical
  apply le_trans (b := (startWalks G X h).card) _ (card_startWalks_le hdeg X h)
  apply card_le_card
  refine image_subset_iff.mpr ?_
  intro p hp
  exact mem_startWalks.mpr ⟨isWalk_slice (hwalk p hp) _ _ _, hstart p hp⟩

open Classical in
/-- Bound the number of possible end vertices of a slice whose first vertex lies in `X`. -/
theorem card_sliceEndImage_le {P : Finset (Seq V j)} {X : Finset V} (hdeg : ∀ v, G.degree v ≤ Δ)
    {s h : ℕ} (hsh : s+h ≤ j) (hwalk : ∀ p ∈ P, IsWalk G p)
    (hstart : ∀ p ∈ P, p ⟨s, by omega⟩ ∈ X) :
    (P.image (fun p => p ⟨s+h, by omega⟩)).card ≤ X.card * Δ^h := by
  classical
  let Q := P.image (fun p => slice p s h hsh)
  have he : P.image (fun p => p ⟨s+h, by omega⟩) = Q.image (fun q => q (Fin.last h)) := by
    unfold Q
    rw [image_image]
    rfl
  rw [he]
  exact card_image_le.trans (card_sliceImage_le hdeg hsh hwalk hstart)

open Classical in
/-- The distinct length-`(j−1)` prefixes starting in `X`. -/
theorem card_prefixImage_le {P : Finset (Seq V j)} {X : Finset V} (hdeg : ∀ v, G.degree v ≤ Δ)
    (hwalk : ∀ p ∈ P, IsWalk G p) (hstart : ∀ p ∈ P, p 0 ∈ X) :
    (P.image (fun p => slice p 0 (j-1) (by omega))).card ≤ X.card * Δ^(j-1) :=
  card_sliceImage_le hdeg _ hwalk hstart

open Classical in
/-- All ends of walks whose second vertex is `w` are ends of length-`(j−1)`
walks from `w`. No restrictions at the ends of the original walks are needed. -/
theorem card_suffixEndImage_le {P : Finset (Seq V j)} {w : V} (hdeg : ∀ v, G.degree v ≤ Δ)
    (hj : 1 ≤ j) (hwalk : ∀ p ∈ P, IsWalk G p) (hsecond : ∀ p ∈ P, p ⟨1, by omega⟩ = w) :
    (P.image (fun p => p (Fin.last j))).card ≤ Δ^(j-1) := by
  classical
  have hsh : 1+(j-1) ≤ j := by omega
  have hc := card_sliceEndImage_le (X := {w}) hdeg hsh hwalk
    (fun p hp => Finset.mem_singleton.mpr (hsecond p hp))
  have he : (⟨1+(j-1), by omega⟩ : Fin (j+1)) = Fin.last j := by
    apply Fin.ext
    change 1+(j-1) = j
    omega
  simpa only [he, card_singleton, one_mul] using hc

end WalkCounting

namespace HeavySeq

/-- A slice of a slice is the corresponding slice of the original sequence. -/
theorem slice_slice_eq {p : Seq V j} {s h a b : ℕ} (hsh : s+h ≤ j) (hab : a+b ≤ h) :
    slice (slice p s h hsh) a b hab = slice p (s+a) b (by omega) := by
  funext u
  apply congrArg p
  apply Fin.ext
  exact (Nat.add_assoc s a u.val).symm

/-- Contiguous restriction preserves injectivity. -/
theorem injective_slice {p : Seq V j} (hp : Injective p) (s h : ℕ) (hsh : s+h ≤ j) :
    Injective (slice p s h hsh) := by
  intro a b he
  have en := congrArg Fin.val (hp he)
  apply Fin.ext
  exact Nat.add_left_cancel (show s+a.val = s+b.val from en)

/-- Every contiguous slice is eligible at every cutoff no greater than the
parent sequence's cutoff. This does not require a bound on any heavy family. -/
theorem slice_mem_eligible_of_le [Fintype V] {G : SimpleGraph V} {bad : (h : ℕ) → Finset (Seq V h)}
    {p : Seq V j} {q q' : ℕ} (hp : p ∈ eligible G bad q j) {s h : ℕ}
    (hsh : s+h ≤ j) (hqq : q' ≤ q) : slice p s h hsh ∈ eligible G bad q' h := by
  classical
  obtain ⟨_, hw, hi, ha⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨mem_univ _, isWalk_slice hw _ _ _, injective_slice hi _ _ _, ?_⟩
  intro a b hab hb hcut
  rw [slice_slice_eq]
  exact ha (s+a) b _ hb (hcut.trans hqq)

end HeavySeq

/-- Uniform pin bounds for the shorter eligible families control all proper
nonempty slices of sequences eligible through length `j−1`. -/
theorem sliceBound_eligible_pred [Fintype V] {G : SimpleGraph V} {bad : (h : ℕ) → Finset (Seq V h)}
    (hpin : ∀ h, 1 ≤ h → h < j → ∀ x y, (pin (eligible G bad h h) x y).card ≤ M) :
    SliceBound (eligible G bad (j-1) j) (j-1) M := by
  classical
  intro s h hsh hpos hcut x y
  have hlt : h < j := by omega
  apply le_trans (b := (pin (eligible G bad h h) x y).card) _ (hpin _ hpos hlt _ _)
  apply card_le_card
  intro r hr
  obtain ⟨him, hend⟩ := mem_filter.mp hr
  obtain ⟨p, hp, rfl⟩ := mem_image.mp him
  exact mem_filter.mpr ⟨slice_mem_eligible_of_le hp hsh hcut, hend⟩

end Erdos571.Corridor
