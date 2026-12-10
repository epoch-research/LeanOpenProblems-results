import Submission.ChordSpokes
import Submission.SiteCutBudget

/-! # One dense residue-affine first-difference chart at diffuse abscissas

A single chosen subroster now supports a macroscopic number of **actual**
marks with distinct site records and equal affine values at the retained control.
The cut is a genuine valued-site box, not just a combinatorial partition.
-/
namespace Erdos104.SiteChordPeak
open Finset SiteChord SiteCutBudget PrefixGeometry
noncomputable section
variable {F Γ V A E : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ] {v : Valuation F Γ}

/-- One fraction bound on the number of labels with a given original abscissa. -/
def dilution (j μ : ℕ) := 128*(j+1)*(μ+1)

theorem dilution_pos (j μ : ℕ) : 0<dilution j μ := by unfold dilution; positivity

private lemma fits {j μ n s : ℕ} (size : dilution j μ ≤ n) (diffuse : dilution j μ*s ≤ n) :
    4*j*(μ*(n/dilution j μ+1)+2*(μ*(2*s))) ≤ n := by
  let L := dilution j μ
  let r := n/L
  have h : 32*j*μ≤L := by dsimp [L,dilution]; nlinarith [Nat.zero_le (j*μ)]
  have h₁ : 32*j*μ*r ≤ n := (Nat.mul_le_mul_right r h).trans (Nat.mul_div_le n L)
  have h₂ : 32*j*μ ≤ n := h.trans size
  have h₃ : 32*j*μ*s ≤ n := (Nat.mul_le_mul_right s h).trans diffuse
  change 4*j*(μ*(r+1)+2*(μ*(2*s))) ≤ n
  nlinarith only [h₁,h₂,h₃,Nat.zero_le n]

lemma converse_cap {M : Finset E} {a : E → A} {b : E → V} {μ : ℕ} (ab : PairCap M a b μ) : PairCap M b a μ := by
  classical
  intro i k; simpa only [and_comm] using ab k i

open Classical in
/-- The data returned include the genuine normalized valued box. Its
`L.crossed` supplies distinct records, distinct abscissas and exactly tied
scores at the displayed unary direction on every retained mark. -/
theorem site_peak (M : Finset E) (S : Finset V) (a : E → A) (b c : E → V) (z w : V → F)
    (α : A → K v) (ζ : K v) {n j μ s : ℕ}
    (roles : ∀ e∈M, b e∈S ∧ c e∈S) (width : S.card≤2*n) (mass : n^2≤j*M.card)
    (bc : PairCap M b c μ) (ab : PairCap M a b μ) (ac : PairCap M a c μ)
    (dup : ∀ x, ((M.image a).filter (fun i => α i=x)).card ≤ s)
    (size : dilution j μ ≤ n) (diffuse : dilution j μ*s ≤ n)
    (loc : ∀ U⊆S, 1<U.card → Nonempty (Local v M b c (fun e => direction ζ (α (a e))) z w U)) :
    ∃ U⊆S, 1<U.card ∧ ∃ L : Local v M b c (fun e => direction ζ (α (a e))) z w U,
      n^2 ≤ 8*j*(dilution j μ)^2*L.crossing.card := by
  classical
  let x := fun i => direction ζ (α i)
  let t := x ∘ a
  let Γ₀ := dilution j μ
  let T := n/Γ₀+1
  have dd (y : K v) : ((M.image a).filter (fun i => x i=y)).card ≤ 2*s := direction_cap ζ _ α dup y
  have bt : PairCap M b t (μ*(2*s)) := relabel x (converse_cap ab) dd
  have ct : PairCap M c t (μ*(2*s)) := relabel x (converse_cap ac) dd
  let Good (U : Finset V) (θ : V → K v×K v) := ∃ L : Local v M b c t z w U, θ=L.box.pos
  have hx {U : Finset V} (L : Local v M b c t z w U) : cross M b c U L.box.pos = L.crossing := by
    ext e; simp [cross,rect,Local.crossing,and_assoc]
  have rule (U : Finset V) (hs : U⊆S) (hu : 1<U.card) : ∃ θ, Good U θ ∧ Cuts M b c t decode U θ := by
    obtain ⟨L⟩ := loc U hs hu
    refine ⟨L.box.pos,⟨L,rfl⟩,?_,?_⟩
    · intro p
      have eq : child U L.box.pos p = L.child p := by ext i; simp [child,Local.child]
      exact eq ▸ L.smaller p
    · intro e he; exact (L.crossed ((hx L) ▸ he)).2.2.2.2.2.2
  obtain ⟨U,hs,hu,θ,⟨L,rfl⟩,_,cover⟩ := concentrate Good ((dilution_pos j μ).trans_le size)
    (show 0<T from Nat.zero_lt_succ _) roles width mass bc bt ct rule (Nat.lt_mul_div_succ n (dilution_pos j μ)).le (fits size diffuse)
  exact ⟨U,hs,hu,L,(hx L) ▸ cover⟩

open Classical in
/-- Drop-in diffuse-source chart from unscaled split reciprocal equations.
All spans, score records, marks and original argument labels are retained. -/
theorem reciprocal_peak (M : Finset E) (S : Finset V) (a : E → A) (b c : E → V)
    (z : V → O v) (w : V → F) (Z : E → O v) (W : E → F) (α : A → K v) (ζ : K v)
    {n j μ s : ℕ} (width : S.card≤2*n) (mass : n^2≤j*M.card)
    (bc : PairCap M b c μ) (ab : PairCap M a b μ) (ac : PairCap M a c μ)
    (dup : ∀ x, ((M.image a).filter (fun i => α i=x)).card ≤ s)
    (size : dilution j μ ≤ n) (diffuse : dilution j μ*s ≤ n)
    (hi : Set.InjOn (fun i => ((z i:F),w i)) (S:Set V)) (hz : ∀ i∈S, red v (z i)=ζ)
    (roles : ∀ e∈M, b e∈S ∧ c e∈S) (hZ : ∀ e∈M, red v (Z e)=α (a e))
    (hne : ∀ e∈M, ζ≠α (a e))
    (hb : ∀ e∈M, ((z (b e):F)-Z e)*(w (b e)-W e)=1)
    (hc : ∀ e∈M, ((z (c e):F)-Z e)*(w (c e)-W e)=1) :
    ∃ U⊆S, 1<U.card ∧ ∃ L : Local v M b c (fun e => direction ζ (α (a e))) (fun i => (z i:F)) w U,
      n^2 ≤ 8*j*(dilution j μ)^2*L.crossing.card :=
  site_peak M S a b c _ w α ζ roles width mass bc ab ac dup size diffuse
    (reciprocal_cuts M S a b c z w Z W α ζ hi hz roles hZ hne hb hc)

end
end Erdos104.SiteChordPeak
