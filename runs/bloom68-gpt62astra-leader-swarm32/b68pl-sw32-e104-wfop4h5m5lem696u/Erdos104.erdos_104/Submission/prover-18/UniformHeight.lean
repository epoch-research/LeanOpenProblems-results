import Submission.HeightEndpoint

/-! # A single finite accuracy, size, and support quota, uniform over all curve models -/

open Filter
namespace Erdos104.UniformHeight
open GainDerivative RowCarrier SectionRectangle ExactCarrier HeightEndpoint
universe u v
variable {G : Type v} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

/-- One finite actual bipartite roster. The field and the reference height can change
arbitrarily with the roster. No presentation or height bound on sites has to be supplied. -/
structure Chart (G : Type v) [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] where
  P : Type u
  Q : Type u
  K : Type u
  [field : Field K]
  [cz : CharZero K]
  A : Finset P
  B : Finset Q
  p : P → Site K
  q : Q → Site K
  E : P → Q → Prop
  t : P → Q → K
  H : G
  height : K → G
  rules : HeightCut.Rules height

attribute [instance] Chart.field Chart.cz

variable (s : Chart.{u} G)

/-- Input from the accurately gauged true high chords at a requested cutoff `m`. -/
structure Ready (d b m : ℕ) : Prop where
  widthA : m ≤ s.A.card
  widthB : m ≤ s.B.card
  sepA (j : Fin 5) (hj : j ∈ ({0,1} : Finset (Fin 5))) : Set.InjOn (fun x ↦ tag j (s.p x)) s.A
  sepB (j : Fin 5) (hj : j ∈ ({0,1} : Finset (Fin 5))) : Set.InjOn (fun x ↦ tag j (s.q x)) s.B
  dense : s.A.card*s.B.card ≤ d*(pairs s.E s.A s.B).card
  nonneg : 0 ≤ s.H
  exactGain : All s.A s.B s.E (fun x y ↦ TrueGain (s.p x) (s.q y) (s.t x y))
  high : All s.A s.B s.E (fun x y ↦ s.H < b • s.height (data (s.p x) (s.q y)))
  small : All s.A s.B s.E (fun x y ↦ m • s.height (s.t x y) ≤ s.H)

/-- True paired load of a bilinear form. -/
noncomputable def load (c : Fin 4 → s.K) := by
  classical
  exact ((pairs s.E s.A s.B).filter (fun e ↦
    quad c (s.p e.1).z (s.p e.1).w=0 ∧ quad c (s.q e.2).z (s.q e.2).w=0)).card

def Target (m : ℕ) : Prop := ∃ c : Fin 4 → s.K, c ≠ 0 ∧ s.A.card*s.B.card ≤ m*load s c

/-- The product-field carrier interface (`provedExactCarrier`) in a single universe. -/
abbrev ProductLaw := ∀ (L : Type u) [Field L] [CharZero L] [IsAlgClosed L], HasLaw L

/-- Single standard cutoff. At dense true paired gain accuracy `m`, sizes ≥`m`, and fixed
protected chord scale `b`, a nonzero form hits ≥`AB/m` of the original observed edges. -/
theorem uniform (d b : ℕ) (hd : 0 < d) (fieldLaw : ProductLaw.{u}) :
    ∃ m : ℕ, 0 < m ∧ ∀ s : Chart.{u} G, Ready s d b m → Target s m := by
  classical
  by_contra! bad
  let I := ULift.{u} ℕ
  have bad' (i : I) : ∃ s : Chart.{u} G, Ready s d b (i.down+1) ∧ ¬Target s (i.down+1) :=
    bad (i.down+1) (Nat.succ_pos _)
  choose D hD hbad using bad'
  let U : Ultrafilter I := Ultrafilter.of atTop
  have grow (m : ℕ) : ∀ᶠ i : I in (U : Filter I), m ≤ i.down+1 :=
    ((eventually_ge_atTop (ULift.up m : I)).filter_mono (Ultrafilter.of_le _)).mono
      (fun i hi ↦ Nat.le_succ_of_le (show m ≤ i.down from hi))
  let : ∀ i,Nonempty (D i).P := fun i ↦ (Finset.card_pos.mp ((Nat.succ_pos _).trans_le (hD i).widthA)).to_subtype.map Subtype.val
  let : ∀ i,Nonempty (D i).Q := fun i ↦ (Finset.card_pos.mp ((Nat.succ_pos _).trans_le (hD i).widthB)).to_subtype.map Subtype.val
  let : HasLaw (GlobalRecords.Over (RowField.Ext U (fun i ↦ (D i).K))) := fieldLaw _
  obtain ⟨m,hm⟩ := HeightEndpoint.rows U (fun i ↦ (D i).E) (fun i ↦ (D i).A) (fun i ↦ (D i).B)
    (fun i ↦ (D i).p) (fun i ↦ (D i).q)
    ⟨tendsto_atTop.mpr (fun m ↦ (grow m).mono (fun i hi ↦ hi.trans (hD i).widthA)),Eventually.of_forall fun i ↦ (hD i).sepA⟩
    ⟨tendsto_atTop.mpr (fun m ↦ (grow m).mono (fun i hi ↦ hi.trans (hD i).widthB)),Eventually.of_forall fun i ↦ (hD i).sepB⟩
    d hd (Eventually.of_forall fun i ↦ (hD i).dense) (fun i ↦ (D i).height) (fun i ↦ (D i).rules)
    (fun i ↦ (D i).H) (Eventually.of_forall fun i ↦ (hD i).nonneg) (fun i ↦ (D i).t) b
    (Eventually.of_forall fun i ↦ (hD i).exactGain) (Eventually.of_forall fun i ↦ (hD i).high)
    (fun m ↦ (grow m).mono (fun i hi x hx y hy he ↦
      (nsmul_le_nsmul_left ((D i).rules.nonneg _) hi).trans ((hD i).small x hx y hy he)))
  obtain ⟨i,⟨c,hc,hh⟩,hi⟩ := (hm.and (grow m)).exists
  exact hbad i ⟨c,hc,hh.trans (Nat.mul_le_mul_right _ hi)⟩

end Erdos104.UniformHeight
