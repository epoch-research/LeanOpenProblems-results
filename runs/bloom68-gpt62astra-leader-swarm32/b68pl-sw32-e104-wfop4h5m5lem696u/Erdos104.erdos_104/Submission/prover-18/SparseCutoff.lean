import Submission.CurveDiagram

/-! # A uniform cutoff on original sparse seed charts

This file is a quantifier bridge, not an assertion of the all-place exclusion.
If the gauge/contact ban holds on the prepared curve at complexity `(L+1)²`,
it rules out sparse ordinary input charts at the corresponding *seed* scale.
All constants are chosen before seeing the old coefficient field or its rank. -/

noncomputable section
namespace Erdos104.CurveDiagram
open PencilCore CurveBank HeightFrame GaugeLayer TauCeti

/-- Row-level output needed from the all-place obstruction. Only ordinary (Type 0)
models are requested since the generic pencil in `CurveModel` lies in Type 0. -/
def BankBan (d R B : ℕ) : Prop :=
  ∀ {F I E : Type} [Field F] [Algebra ℂ F] [Algebra (RatFunc ℂ) F]
    [IsScalarTower ℂ (RatFunc ℂ) F] [Fintype I] [Fintype E]
    {hF : IsFunctionField ℂ F} {D : Diagram F I E} {H L : ℕ},
    Ready hF D d R H L → B*(L+1)^2 ≤ Fintype.card I → False

/-- The raw-contact threshold has a quadratic factor `(X+1)²`; its guide on a
rank-`L` sparse box has `X=2+2L`. -/
lemma room_jet {A L n : ℕ} (hn : 9*A*(L+1)^2 ≤ n) : A*((2+2*L)+1)^2 ≤ n := by
  refine le_trans ?_ hn
  calc A*((2+2*L)+1)^2 ≤ A*(3*(L+1))^2 := by gcongr; omega
    _ = 9*A*(L+1)^2 := by ring

/-- Source expression on the complement of the chosen transcendence basis;
this is the output of the original sparse-component theorem. -/
def Box {F σ : Type*} [Field F] [Algebra ℂ F] [Fintype σ] [DecidableEq σ] (v : σ→F) (L : ℕ) : Prop :=
  ∃ B : Finset σ, IsTranscendenceBasis ℂ (fun i:B ↦ v i) ∧
    ∃ W : {i // i∉B}→ℕ, (∑j,W j) ≤ L ∧
      Submodule.span (IntermediateField.adjoin ℂ (Set.range fun i:B ↦ v i))
        (Set.range (PencilCore.monomial (fun j : {i // i∉B} ↦ v (j:σ)) W)) = ⊤

lemma budget_room {A Q s L n : ℕ} (hw : L ≤ s*Q) (hn : (A*(Q+1)^2)*(s+1)^2 ≤ n) : A*(L+1)^2 ≤ n := by
  have hl : L+1 ≤ (Q+1)*(s+1) := by nlinarith [hw]
  refine le_trans ?_ hn
  calc A*(L+1)^2 ≤ A*((Q+1)*(s+1))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl 2)
    _ = (A*(Q+1)^2)*(s+1)^2 := by ring

/-- Input fields, seed charts, the distinguished coordinate and every mark high
test are chosen AFTER the single integer `N(d,Q)` below. Thus a scheme can work
with `(#seeds+1)²` instead of the unknown original degree, new genus, or height. -/
theorem sparse_ban (all : ∀d R, 0<d → ∃B,BankBan d R B) (d Q : ℕ) (hd : 0<d) :
    ∃ N : ℕ, 0<N ∧ ∀{k E σ V : Type} [Field k] [Countable k] [Field E] [Algebra ℂ E]
    [Algebra.EssFiniteType ℂ E] [Fintype σ] [DecidableEq σ] [Fintype V] [DecidableEq V],
    ∀ (c : k→+*ℂ) (v : σ→E) (L : ℕ) (x : V→Pt E) (T : Finset (Finset V)) (q : Finset V→Pt E),
    Box v L → L ≤ Fintype.card σ*Q → (∀j, SiteForm c x (v j)) →
    N*(Fintype.card σ+1)^2 ≤ Fintype.card V → (Fintype.card V)^2 ≤ d*T.card →
    Core x T q → Ordinary x T q → False := by
  obtain ⟨n₀,C,hC,red⟩ := from_sparse_component d hd
  obtain ⟨B,ban⟩ := all (d*⌈C⌉₊) (Controlled.guard C) (Nat.mul_pos hd (Nat.ceil_pos.mpr hC))
  let N := max (n₀+1) (B*(Q+1)^2)
  have hN : 0<N := (Nat.succ_pos n₀).trans_le (le_max_left ..)
  refine ⟨N,hN,?_⟩
  intro k E σ V _ _ _ _ _ _ _ _ _ c v L x T q hbox hL hv hn hdens P o
  have hp : 0<(Fintype.card σ+1)^2 := Nat.pow_pos (Nat.succ_pos _) (n:=2)
  have hN' : n₀ ≤ Fintype.card V :=
    ((Nat.le_succ n₀).trans (le_max_left ..)).trans ((Nat.le_mul_of_pos_right N hp).trans hn)
  obtain ⟨p⟩ := red c v L x T q hbox hv hN' hdens P
  obtain ⟨r⟩ := fromSized p o (enumerate P.three) hdens
  exact ban r (budget_room hL ((Nat.mul_le_mul_right _ (le_max_right _ _)).trans hn))

/-- A tolerance for the *original* seed set. Two scalar coordinates per seed are
permitted and the integer additive overhead is absorbed uniformly. -/
lemma seed_tolerance (K : ℕ) : ∃ ε : ℝ, 0<ε ∧ ∃ N : ℕ, ∀ n s : ℕ, N≤n →
    (s:ℝ) ≤ ε*Real.sqrt n → K*(2*s+1)^2 ≤ n := by
  let A := (K:ℝ)+1
  have hA : 0<A := by dsimp [A]; positivity
  refine ⟨1/(4*A),by positivity,(4*(K+1))^2,?_⟩
  intro n s hn hs
  have hbig : (4*A)^2 ≤ (n:ℝ) := by dsimp [A]; exact_mod_cast hn
  have h1 : 4*A ≤ Real.sqrt n := Real.le_sqrt_of_sq_le hbig
  have h2 : (s:ℝ)*(4*A) ≤ Real.sqrt n := (le_div_iff₀ (by positivity)).mp (by simpa only [div_eq_mul_inv,one_mul,mul_comm] using hs)
  have h3 : A*(2*s+1:ℝ) ≤ Real.sqrt n := by nlinarith only [h1,h2,Real.sqrt_nonneg (n:ℝ)]
  have h4 : (A*(2*s+1:ℝ))^2 ≤ (n:ℝ) := (pow_le_pow_left₀ (by positivity) h3 2).trans_eq (Real.sq_sqrt (Nat.cast_nonneg _))
  have hz : (K:ℝ) ≤ A^2 := by dsimp [A]; nlinarith [sq_nonneg (K:ℝ),Nat.cast_nonneg K (α:=ℝ)]
  have h5 := mul_le_mul_of_nonneg_right hz (sq_nonneg (2*(s:ℝ)+1))
  rw [mul_pow] at h4
  exact_mod_cast h5.trans h4

/-- Actual form using two split scalars per seed and a small-seed tolerance
chosen before the field, center roster, and pinned chart are selected. -/
theorem tiny_split_ban (all : ∀d R, 0<d → ∃B,BankBan d R B) (d Q : ℕ) (hd : 0<d) :
    ∃ ε : ℝ, 0<ε ∧ ∃ N : ℕ, ∀{E σ V : Type} [Field E] [Algebra ℂ E] [Algebra.EssFiniteType ℂ E]
    [Fintype σ] [DecidableEq σ] [Fintype V] [DecidableEq V],
    ∀ (v : σ→E) (L : ℕ) (x : V→Pt E) (T : Finset (Finset V)) (q : Finset V→Pt E) (s : ℕ),
    Box v L → L ≤ Fintype.card σ*Q → (∀j, ∃i, v j=(x i).1 ∨ v j=(x i).2) →
    Fintype.card σ ≤ 2*s → N ≤ Fintype.card V → (s:ℝ) ≤ ε*Real.sqrt (Fintype.card V) →
    (Fintype.card V)^2 ≤ d*T.card → Core x T q → Ordinary x T q → False := by
  obtain ⟨K,_,kill⟩ := sparse_ban all d Q hd
  obtain ⟨ε,hε,N,tiny⟩ := seed_tolerance K
  refine ⟨ε,hε,N,?_⟩
  intro E σ V _ _ _ _ _ _ _ v L x T q s hbox hw hs hσ hn hε' hdens P o
  have room : K*(Fintype.card σ+1)^2 ≤ Fintype.card V :=
    (Nat.mul_le_mul_left K (Nat.pow_le_pow_left (Nat.add_le_add_right hσ 1) 2)).trans (tiny _ _ hn hε')
  exact kill (algebraMap ℚ ℂ) v L x T q hbox hw (PencilCore.split_forms hs) room hdens P o

end Erdos104.CurveDiagram
