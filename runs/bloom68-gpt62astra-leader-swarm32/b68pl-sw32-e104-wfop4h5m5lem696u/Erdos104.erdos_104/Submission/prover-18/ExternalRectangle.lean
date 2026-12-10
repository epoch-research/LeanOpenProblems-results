import Mathlib

/-! # An internal marked rectangle for an external finite-rank kernel

`A n`, `B n`, and the simple marked relation `E n` are ordinary finite data. Row and
column records are arbitrary functions on the *whole sequences of labels*. In particular the
records need not be internal or measurable, and need not be definable from the finite data.
The output sets are represented by actual sequences of finite sets. No count involving any
external records is performed. One only takes ordinary finite-dimensional spans.
-/

namespace Erdos104.ExternalRectangle
open Filter Finset

noncomputable section
attribute [local instance] Classical.propDecidable

variable {N : Type*} {P Q : N → Type*}

/-- An actual sequence of finite left or right rosters. -/
abbrev Roster (T : N → Type*) := (n : N) → Finset (T n)

/-- Raw sequences representing members of a roster at the filter. -/
def Members (f : Filter N) (X : Roster P) : Set ((n : N) → P n) :=
  {a | ∀ᶠ n in f, a n ∈ X n}

/-- The graph on raw sequences induced by the rowwise finite marked graph. -/
def Linked (f : Filter N) (E : (n : N) → P n → Q n → Prop)
    (a : (n : N) → P n) (b : (n : N) → Q n) := ∀ᶠ n in f, E n (a n) (b n)

/-- The number of chosen simple pairs in a finite rectangle. -/
def edges {I J : Type*} (E : I → J → Prop) (A : Finset I) (B : Finset J) : ℕ :=
  ∑ a ∈ A, (B.filter (E a)).card

private lemma swap {I J : Type*} (E : I → J → Prop) (A : Finset I) (B : Finset J) :
    edges E A B = edges (fun b a ↦ E a b) B A :=
  Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow E

/-- At least half of a lower bound for edge mass is retained by the heavy rows. -/
private lemma heavy_mass {I : Type*} (A : Finset I) (w : I → ℕ) (t M : ℕ)
    (h : A.card * M ≤ t * ∑ a ∈ A, w a) :
    A.card * M ≤ (2*t) * ∑ a ∈ A.filter (fun i ↦ M ≤ (2*t)*w i), w a := by
  have H : (2*t) * ∑ a ∈ A, w a ≤
      A.card * M + (2*t) * ∑ a ∈ A.filter (fun i ↦ M ≤ (2*t)*w i), w a := by
    rw [Finset.mul_sum, Finset.sum_filter, Finset.mul_sum,
      ← Finset.sum_const_nat (s := A) (m := M) (f := fun _ ↦ M) (by simp),
      ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    split_ifs <;> omega
  have h₂ : 2 * (A.card * M) ≤ (2*t) * ∑ a ∈ A, w a :=
    (Nat.mul_le_mul_left 2 h).trans_eq (Nat.mul_assoc ..).symm
  omega

private lemma dense_from_rows {I J : Type*} (E : I → J → Prop) {A : Finset I} {B : Finset J}
    {t : ℕ} (h : ∀ a ∈ A, B.card ≤ t * (B.filter (E a)).card) :
    A.card * B.card ≤ t * edges E A B := by
  simpa [edges, Finset.mul_sum, Nat.mul_comm] using Finset.sum_le_sum (s := A) h

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W]

/-- This is an ordinary subspace over an ordinary field. Its generating set may be external. -/
def supportSpan (f : Filter N) (u : ((n : N) → P n) → V) (X : Roster P) : Submodule K V :=
  Submodule.span K (u '' Members f X)

omit [FiniteDimensional K V] in
private lemma span_mono (f : Filter N) (u : ((n : N) → P n) → V) {X Y : Roster P}
    (h : ∀ n, X n ⊆ Y n) : supportSpan (K := K) f u X ≤ supportSpan f u Y := by
  apply Submodule.span_mono
  apply Set.image_mono
  intro a ha
  exact ha.mono (fun n hn ↦ h n hn)

/-- Positive internal sets have an external span of *standard finite* dimension. A heavy
column can strictly reduce this dimension at most `finrank K V` times. -/
theorem rectangle (f : Filter N) (E : (n : N) → P n → Q n → Prop)
    (u : ((n : N) → P n) → V) (L : ((n : N) → Q n) → V →ₗ[K] W)
    (A : Roster P) (B : Roster Q) (d : ℕ) (hd : 0 < d)
    (hB : ∀ᶠ n in f, 0 < (B n).card)
    (hE : ∀ᶠ n in f, (A n).card * (B n).card ≤ d * edges (E n) (A n) (B n))
    (hz : ∀ a ∈ Members f A, ∀ b ∈ Members f B, Linked f E a b → L b (u a) = 0) :
    ∃ (X : Roster P) (Y : Roster Q), (∀ n, X n ⊆ A n ∧ Y n ⊆ B n) ∧
      (∀ᶠ n in f, (A n).card * (B n).card ≤
        (2*d)*(4*d)^(Module.finrank K V+1) * edges (E n) (X n) (Y n)) ∧
      ∀ a ∈ Members f X, ∀ b ∈ Members f Y, L b (u a) = 0 := by
  classical
  let A₀ : Roster P := fun n ↦ (A n).filter (fun a ↦
    (B n).card ≤ (2*d) * ((B n).filter (E n a)).card)
  have sub₀ (n) : A₀ n ⊆ A n := Finset.filter_subset ..
  have good₀ (n) (a) (ha : a ∈ A₀ n) : (B n).card ≤ (2*d) * ((B n).filter (E n a)).card :=
    (Finset.mem_filter.mp ha).2
  have mass₀ : ∀ᶠ n in f, (A n).card ≤ (2*d) * (A₀ n).card := by
    filter_upwards [hB,hE] with n hb he
    have h := heavy_mass (A n) (fun a ↦ ((B n).filter (E n a)).card) d (B n).card he
    have h' : ∑ a ∈ A₀ n, ((B n).filter (E n a)).card ≤ (A₀ n).card * (B n).card := by
      simpa using Finset.sum_le_sum (s := A₀ n) (fun a _ ↦ (B n).card_filter_le (E n a))
    exact Nat.le_of_mul_le_mul_right (h.trans ((Nat.mul_le_mul_left (2*d) h').trans_eq
      (Nat.mul_assoc _ _ _).symm)) hb
  let r := Module.finrank K V
  let dim := fun X : Roster P ↦ Module.finrank K (supportSpan (K := K) f u X)
  -- Among density-certified internal restrictions choose one of least ordinary rank. The
  -- allowed reciprocal density doubles by a factor 4d at each rank lost.
  let Eligible := fun X : Roster P ↦ (∀ n, X n ⊆ A₀ n) ∧
    ∀ᶠ n in f, (A₀ n).card ≤ (4*d)^(r-dim X) * (X n).card
  have start : Eligible A₀ := by
    refine ⟨fun _ ↦ fun _ h ↦ h, .of_forall fun n ↦ ?_⟩
    exact Nat.le_mul_of_pos_left _ (pow_pos (by omega : 0 < 4*d) _)
  let Z := fun l : ℕ ↦ ∃ X : Roster P, Eligible X ∧ dim X = l
  have existsZ : ∃ l, Z l := ⟨_, A₀, start, rfl⟩
  obtain ⟨X, ⟨hsub, hmass⟩, hdim⟩ := Nat.find_spec existsZ
  have least {T : Roster P} (hT : Eligible T) : dim X ≤ dim T := by
    rw [hdim]; exact Nat.find_min' existsZ ⟨T,hT,rfl⟩
  let Y : Roster Q := fun n ↦ (B n).filter (fun b ↦
    (X n).card ≤ (4*d) * ((X n).filter (fun a ↦ E n a b)).card)
  have occ (n) : (X n).card * (B n).card ≤ (4*d) * edges (E n) (X n) (Y n) := by
    have full := dense_from_rows (E n) (fun a ha ↦ good₀ n a (hsub n ha))
    rw [swap] at full
    have h := heavy_mass (B n) (fun b ↦ ((X n).filter (fun a ↦ E n a b)).card)
      (2*d) (X n).card ((Nat.mul_comm _ _).trans_le full)
    rw [Nat.mul_comm (X n).card, swap]
    simpa [Y, edges, show 2*(2*d)=4*d by omega] using h
  have hdpos : 0 < 4*d := by omega
  refine ⟨X,Y,fun n ↦ ⟨(hsub n).trans (sub₀ n),Finset.filter_subset ..⟩, ?_, ?_⟩
  · filter_upwards [mass₀,hmass] with n h h'
    have p : (4*d)^(r-dim X) ≤ (4*d)^r := Nat.pow_le_pow_right hdpos (Nat.sub_le ..)
    have bound := Nat.mul_le_mul_right (B n).card <|
      h.trans (Nat.mul_le_mul_left (2*d) (h'.trans (Nat.mul_le_mul_right _ p)))
    calc
      _ ≤ (2*d*(4*d)^r) * ((X n).card * (B n).card) := by simpa [Nat.mul_assoc] using bound
      _ ≤ _ := (Nat.mul_le_mul_left _ (occ n)).trans_eq (by dsimp [r]; ring)
  · intro a ha b hb
    let T : Roster P := fun n ↦ (X n).filter (fun x ↦ E n x (b n))
    have hTX (n) : T n ⊆ X n := Finset.filter_subset ..
    have hSX := span_mono (K := K) f u hTX
    have cardT : ∀ᶠ n in f, (X n).card ≤ (4*d) * (T n).card := hb.mono (fun n h ↦
      (Finset.mem_filter.mp h).2)
    have dimX : dim X ≤ r := Submodule.finrank_le _
    have same : supportSpan (K := K) f u T = supportSpan f u X := by
      apply Submodule.eq_of_le_of_finrank_le hSX
      change dim X ≤ dim T
      by_contra! hlt
      apply Nat.not_lt_of_ge (least (T := T) ?_) hlt
      refine ⟨fun n ↦ (hTX n).trans (hsub n), ?_⟩
      filter_upwards [hmass, cardT] with n h h'
      have hp : (4*d)^(r-dim X+1) ≤ (4*d)^(r-dim T) := Nat.pow_le_pow_right hdpos (by omega)
      calc
        _ ≤ (4*d)^(r-dim X) * (4*d*(T n).card) := h.trans (Nat.mul_le_mul_left _ h')
        _ = (4*d)^(r-dim X+1) * (T n).card := by rw [pow_succ]; ring
        _ ≤ _ := Nat.mul_le_mul_right _ hp
    have hbB : b ∈ Members f B := hb.mono (fun n h ↦ (Finset.mem_filter.mp h).1)
    have kills : supportSpan f u T ≤ (L b).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a', ha', rfl⟩
      apply (LinearMap.mem_ker).mpr
      have hTa : a' ∈ Members f A := ha'.mono (fun n h ↦ sub₀ n (hsub n (hTX n h)))
      exact hz a' hTa b hbB (ha'.mono (fun n h ↦ (Finset.mem_filter.mp h).2))
    rw [same] at kills
    exact LinearMap.mem_ker.mp (kills (Submodule.subset_span ⟨a, ha, rfl⟩))

end
end Erdos104.ExternalRectangle
