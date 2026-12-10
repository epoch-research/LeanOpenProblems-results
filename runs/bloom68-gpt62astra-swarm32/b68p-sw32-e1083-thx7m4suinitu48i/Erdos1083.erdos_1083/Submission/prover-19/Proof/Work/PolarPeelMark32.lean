import Submission.Proof.Work.PolarClaims5
import Submission.Proof.Work.PeelReturn

/-! # The carrier-containment peel used by both polar inductions -/

noncomputable section
namespace Erdos1083.PolarPeel32
open Finset PolarClaims5

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {Cn : ℕ → Space V → Prop} {p e r : ℕ}

/-- Exactly the graded subspace tests in `PolarClaims5.Good.cap`. -/
@[ext] structure Mark (Cn : ℕ → Space V → Prop) (p e : ℕ) where
  order : ℕ
  space : Space V
  lo : e ≤ order
  hi : order < p
  canon : Cn order space

abbrev Mark.grade (t : Mark Cn p e) := t.order - e

/-- Remember homogeneity of the actual sites in the test. This lets a proper-cut
lemma use irreducibility of the tested subcarriers without changing the index type. -/
abbrev Mark.test (t : Mark Cn p e) (U : Space V) := Cn e U ∧ U ≤ t.space

abbrev PeelCert (Cn : ℕ → Space V → Prop) (p e r : ℕ) (X : Finset (Space V)) :=
  OwnPeel.Cert (@Mark.test V _ _ Cn p e) (fun t => r^t.grade) Mark.grade X

/-- A self-order cap is supplied by the geometry even without using a parent's
caps. Hence increasing the base of the powers never costs a zero exponent. -/
def Unique (Cn : ℕ → Space V → Prop) : Prop :=
  ∀ ⦃i : ℕ⦄ ⦃U J : Space V⦄, Cn i U → Cn i J → U ≤ J → U = J

theorem unique_linear [FiniteDimensional ℝ V] : Unique (LinearCarrier (V := V)) := by
  intro i U J hU hJ hle
  exact Submodule.eq_of_le_of_finrank_eq hle (hU.trans hJ.symm)

/-- Each proper one-sided full-space test reduces to at most `L` lower grades. -/
abbrev CutLaw {β : Type*} (Cn : ℕ → Space V → Prop) (p e : ℕ) (F : Space V → β → Prop)
    (L : ℕ) : Prop := OwnPeel.LowerCut (@Mark.test V _ _ Cn p e) Mark.grade F (fun t => F t.space) L

/-- The universal prefix of a proper cut: a prescribed `ℓ` failing on `J`, and
one family of smaller pieces respecting this hyperplane. -/
def HyperCut (Cn : ℕ → Space V → Prop) (L : ℕ) : Prop :=
  ∀ {q : ℕ} (J : Space V), Cn q J → ∀ (ℓ : Dual V), ¬ J ≤ ℓ.ker →
    ∃ T : Finset (ℕ × Space V), T.card ≤ L ∧ (∀ t ∈ T, t.1 < q ∧ Cn t.1 t.2) ∧
      ∀ {j : ℕ} {U : Space V}, Cn j U → U ≤ J → U ≤ ℓ.ker →
        ∃ t ∈ T, j ≤ t.1 ∧ U ≤ t.2

/-- Sufficient data for a directed relation, in either orientation. -/
def Detects {β : Type*} (F : Space V → β → Prop) : Prop :=
  ∀ J y, ¬ F J y → ∃ ℓ : Dual V, ¬ J ≤ ℓ.ker ∧ ∀ U, F U y → U ≤ ℓ.ker

theorem cutLaw_of_hyperCut {β : Type*} {F : Space V → β → Prop} {L : ℕ}
    (hp : HyperCut Cn L) (hd : Detects F) : CutLaw Cn p e F L := by
  classical
  intro t _ y hy
  obtain ⟨l,hl,hd⟩ := hd t.space y hy
  obtain ⟨T,hcard,hT,hcover⟩ := hp t.space t.canon l hl
  let J := (T.filter fun z => e ≤ z.1).attach
  let m (z : { x // x ∈ T.filter fun z => e ≤ z.1 }) : Mark Cn p e :=
    ⟨z.val.1,z.val.2,(mem_filter.mp z.property).2,
     (hT _ (mem_filter.mp z.property).1).1.trans t.hi,(hT _ (mem_filter.mp z.property).1).2⟩
  refine ⟨J.image m, card_image_le.trans ?_, ?_, ?_⟩
  · simpa [J] using (card_filter_le T (fun z : ℕ × Space V => e ≤ z.1)).trans hcard
  · intro s hs
    obtain ⟨z,_,rfl⟩ := mem_image.mp hs
    have := (hT _ (mem_filter.mp z.property).1).1
    have := (mem_filter.mp z.property).2
    change z.val.1 - e < t.order - e
    omega
  · intro U hu hedge
    obtain ⟨w,hw,hwlo,hle⟩ := hcover hu.1 hu.2 (hd U hedge)
    let z : { x // x ∈ T.filter fun z => e ≤ z.1 } := ⟨w, mem_filter.mpr ⟨hw,hwlo⟩⟩
    exact ⟨m z,mem_image.mpr ⟨z,mem_attach ..,rfl⟩,hu.1,hle⟩

end Erdos1083.PolarPeel32
