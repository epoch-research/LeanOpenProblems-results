import Submission.HostSeq
import Submission.ShortPath
import Submission.HostRefine

/-!
# Stabilizing rich-path abundance under dense refinements

Counts are of **ordered injective paths**, not just endpoint pairs. Every step can only
lose active lengths. Minimizing the number of active lengths in `[2,k]` over dense
refinements therefore makes the entire set permanent. At each active length one common
reciprocal density constant works for every cutoff, including along a diagonal subsequence.
-/

namespace Erdos571.HostSeq
open Filter SimpleGraph Finset

/-- Number of length-`j` paths whose endpoints are `A`-rich in host `i`. -/
noncomputable def rc (S : HostSeq) (i j A : ℕ) : ℕ :=
  Nat.card {p : SP.Path (S.G i) j // SP.Rich (S.G i) j A p.start p.finish}

open scoped Classical in
theorem rc_eq_card_filter (S : HostSeq) (i j A : ℕ) : S.rc i j A =
    (univ.filter (fun p : SP.Path (S.G i) j => SP.Rich (S.G i) j A p.start p.finish)).card := by
  rw [rc, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- The same vertex embeddings witness richness after adding edges and lowering the cutoff. -/
theorem richPath_card_mono {V : Type*} [Finite V] {G H : SimpleGraph V} (hGH : G ≤ H)
    {j A B : ℕ} (hAB : A ≤ B) :
    Nat.card {p : SP.Path G j // SP.Rich G j B p.start p.finish} ≤
      Nat.card {p : SP.Path H j // SP.Rich H j A p.start p.finish} := by
  let lift (p : SP.Path G j) : SP.Path H j := ⟨p.val, fun i => hGH (p.property i)⟩
  let f (p : {p : SP.Path G j // SP.Rich G j B p.start p.finish}) :
      {p : SP.Path H j // SP.Rich H j A p.start p.finish} :=
    ⟨lift p.val, fun T hT => by
      obtain ⟨q, hs, hf, ha⟩ := p.property T (hT.trans hAB)
      exact ⟨lift q, hs, hf, ha⟩⟩
  exact Nat.card_le_card_of_injective f fun _ _ h =>
    Subtype.ext (Subtype.ext (congrArg (fun p => p.val.val) h))

theorem rc_antitone (S : HostSeq) (i j : ℕ) : Antitone (S.rc i j) :=
  fun _ _ h => richPath_card_mono le_rfl h

variable {S : HostSeq} {j k : ℕ}

theorem Step.rc_le (F : S.Step) (i j A : ℕ) : F.out.rc i j A ≤ S.rc (F.index i) j A :=
  richPath_card_mono (F.le i) le_rfl

@[simp] theorem Step.subseq_rc (s : ℕ → ℕ) (hs : StrictMono s) (i j A : ℕ) :
    (Step.subseq S s hs).out.rc i j A = S.rc (s i) j A := rfl

/-- Every reciprocal density target can eventually be beaten with a fixed cutoff. -/
def Inactive (S : HostSeq) (j : ℕ) : Prop :=
  ∀ Q : ℕ, ∃ A : ℕ, ∀ᶠ i in atTop, Q * S.rc i j A < S.n i * S.D i ^ j

abbrev Active (S : HostSeq) (j : ℕ) : Prop := ¬ S.Inactive j

theorem active_iff_frequently : S.Active j ↔
    ∃ Q : ℕ, ∀ A : ℕ, ∃ᶠ i in atTop, S.n i * S.D i ^ j ≤ Q * S.rc i j A := by
  simp only [Active, Inactive, not_forall, not_exists, not_eventually, not_lt]

/-- Inactivity persists even for non-dense edge restrictions. -/
theorem Step.inactive (F : S.Step) (h : S.Inactive j) : F.out.Inactive j := by
  intro Q
  obtain ⟨A, hA⟩ := h Q
  refine ⟨A, ?_⟩
  filter_upwards [F.eventually_index hA] with i hi
  exact (Nat.mul_le_mul_left Q (F.rc_le i j A)).trans_lt hi

/-- Fix the density constant before prescribing *any* sequence of cutoffs. -/
theorem Active.subseq_forall (h : S.Active j) :
    ∃ Q : ℕ, ∀ a : ℕ → ℕ, ∃ s : ℕ → ℕ, StrictMono s ∧
      ∀ i, S.n (s i) * S.D (s i) ^ j ≤ Q * S.rc (s i) j (a i) := by
  obtain ⟨Q, hQ⟩ := active_iff_frequently.mp h
  exact ⟨Q, fun a => extraction_forall_of_frequently fun i => hQ (a i)⟩

/-- Use cutoff `i` at the `i`th chosen stage, with no exceptional initial stages. -/
theorem Active.diagonal (h : S.Active j) :
    ∃ (Q : ℕ) (s : ℕ → ℕ), StrictMono s ∧
      ∀ i, S.n (s i) * S.D (s i) ^ j ≤ Q * S.rc (s i) j i := by
  obtain ⟨Q, hQ⟩ := h.subseq_forall
  exact ⟨Q, hQ id⟩

/-- Active lengths in the finite interval of interest. -/
noncomputable def activeIndices (S : HostSeq) (k : ℕ) : Finset ℕ := by
  classical
  exact (Icc 2 k).filter S.Active

@[simp] theorem mem_activeIndices : j ∈ S.activeIndices k ↔ j ∈ Icc 2 k ∧ S.Active j := by
  classical
  exact mem_filter

theorem Step.activeIndices_subset (F : S.Step) (k : ℕ) :
    F.out.activeIndices k ⊆ S.activeIndices k := by
  intro j hj
  obtain ⟨hjk, ha⟩ := mem_activeIndices.mp hj
  exact mem_activeIndices.mpr ⟨hjk, fun h => ha (F.inactive h)⟩

/-- All further dense refinements have exactly the same active lengths in `[2,k]`. -/
def Stable (S : HostSeq) (k : ℕ) : Prop :=
  ∀ T : S.Ref, T.out.activeIndices k = S.activeIndices k

/-- Minimize over all dense refinements, which include the identity. A further dense
refinement has no more active lengths by heredity, and no fewer by minimality. -/
theorem exists_stable_ref (S : HostSeq) (k : ℕ) (h : S.Dense) : ∃ F : S.Ref, F.out.Stable k := by
  let : Nonempty S.Ref := ⟨Ref.id S h⟩
  let score (F : S.Ref) := (F.out.activeIndices k).card
  let F := Function.argmin score
  refine ⟨F, fun T => Finset.eq_of_subset_of_card_le (T.val.activeIndices_subset k) ?_⟩
  exact Function.argmin_le score (F.comp T)

theorem Stable.active_iff (h : S.Stable k) (T : S.Ref) (hj : j ∈ Icc 2 k) :
    T.out.Active j ↔ S.Active j := by
  have he : j ∈ T.out.activeIndices k ↔ j ∈ S.activeIndices k := by rw [h T]
  simpa only [mem_activeIndices, hj, true_and] using he

theorem Stable.inactive_iff (h : S.Stable k) (T : S.Ref) (hj : j ∈ Icc 2 k) :
    T.out.Inactive j ↔ S.Inactive j := by
  simpa only [Active, not_not] using (h.active_iff T hj).not

/-- Stability is itself available at every later dense stage. -/
theorem Stable.refine (h : S.Stable k) (F : S.Ref) : F.out.Stable k :=
  fun T => (h (F.comp T)).trans (h F).symm

end Erdos571.HostSeq
