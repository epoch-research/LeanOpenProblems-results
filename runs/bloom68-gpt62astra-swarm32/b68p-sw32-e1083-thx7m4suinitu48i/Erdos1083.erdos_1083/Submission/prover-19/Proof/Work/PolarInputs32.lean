import Submission.Proof.Work.PolarLeaf32
import Submission.Proof.Work.PeelGeometry32
import Submission.Proof.Work.PolarFamily32

/-! # Uniform constants and monotone input fields on the promoted orders -/
noncomputable section
namespace Erdos1083.PolarPeel32
open Finset PolarClaims5 QuadraticMap

/-- Select one function of the fixed grade before the parent and its realization.
We only ask for constants on the finitely many intermediate grades. -/
theorem costs {s : Finset ℕ} {P : ℕ → ℝ → Prop} (h : ∀ k ∈ s, ∃ D : ℝ, 0 < D ∧ P k D) :
    ∃ H : ℕ → ℝ, (∀ k ∈ s, 0 ≤ H k) ∧ ∀ k ∈ s, P k (H k) := by
  classical
  have h' (k : ℕ) : ∃ D : ℝ, 0 ≤ D ∧ (k ∈ s → P k D) := by
    by_cases hk : k ∈ s
    · obtain ⟨D,hD,hp⟩ := h k hk
      exact ⟨D,hD.le,fun _ => hp⟩
    · exact ⟨0,le_rfl,fun h => (hk h).elim⟩
  choose H hH ht using h'
  exact ⟨H,fun k _ => hH k,ht⟩

section Queries
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  {cx : ℕ → Space V → Prop} {p e r k : ℕ} {Xc : Finset (Space V)}
  {Y : Finset (Space W)} {F : Space V → Space W → Prop} {E : Finset (Space V × Space W)}

/-- The promoted mask consists of actual universal queries among higher-order flags. -/
theorem queries_sub (C : PeelCert cx p e r Xc) : queries C k F E Y ⊆ flags F (batch C k) Y := by
  intro z hz
  obtain ⟨t,ht,hJ,hy,hF,-⟩ := (mem_queries C).mp hz
  exact mem_flags.mpr ⟨(mem_batch C).mpr ⟨t,ht,hJ⟩,hy,hJ ▸ hF⟩

theorem flags_transpose (F : Space V → Space W → Prop) (A : Finset (Space V)) (B : Finset (Space W)) :
    transpose (flags F A B) = flags (flip F) B A := by
  ext ⟨y,x⟩
  rw [mem_transpose,mem_flags,mem_flags]
  exact ⟨fun ⟨hx,hy,h⟩ => ⟨hy,hx,h⟩,fun ⟨hy,hx,h⟩ => ⟨hx,hy,h⟩⟩

end Queries

/-- In the compressed model admissibility is inherited by passing to a subfamily or by
replacing every index with a container of at least one valid old red index. -/
theorem admissible_extends {V : Type*} [AddCommGroup V] [Module ℝ V] {m : Mode} {p b : ℕ}
    {Q : QuadraticForm ℝ V} {X X' : Finset (Space (Dual V))} (ha : Admissible m p b Q X)
    (h : ∀ J ∈ X', ∃ U ∈ X, U ≤ J) : Admissible m p b Q X' := by
  cases m with
  | witt =>
    refine ⟨ha.1,ha.2.imp_right ?_⟩
    intro htr J hJ
    obtain ⟨U,hU,hUJ⟩ := h J hJ
    exact fun hle => htr U hU (hUJ.trans hle)
  | neg =>
    refine ⟨ha.1,ha.2.1,?_⟩
    intro J hJ
    obtain ⟨U,hU,hUJ⟩ := h J hJ
    obtain ⟨v,hv,hm⟩ := ha.2.2 U hU
    exact ⟨v,hv,hUJ hm⟩

theorem mem_batch_has_source {V : Type*} [AddCommGroup V] [Module ℝ V] {Xc : Finset (Space V)}
    {p e k r : ℕ} {cx : ℕ → Space V → Prop} (C : PeelCert cx p e r Xc)
    {J : Space V} (hJ : J ∈ batch C k) : ∃ U ∈ Xc, U ≤ J := by
  obtain ⟨t,ht,rfl⟩ := (mem_batch C).mp hJ
  have hn := (C.mem_atGrade.mp ht).1
  obtain ⟨U,hU⟩ := card_pos.mp <| Nat.zero_lt_of_lt (C.rich t hn)
  exact ⟨U,C.inside hn hU,(OwnPeel.mem_trace.mp hU).2.2⟩

end Erdos1083.PolarPeel32
