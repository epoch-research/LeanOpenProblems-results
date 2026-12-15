import Submission.ColumnCarryGraphFinite
import Submission.ColumnHoleCancellationFinite

/-!
Combines the actual-graph and abstract cancellation lemmas.  The main theorem
`ordinary_sidon_graph_bound` proves the one-mark-per-column bound from
mathlib's ordinary `IsSidon` condition.  It is not an unrestricted Erdős 30
statement.  See ColumnFirstMomentResearch.md.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ColumnSidonCubic

open ColumnCarryGraphFinite ColumnHoleCancellationFinite
open scoped BigOperators

/-- Cubic bound for s>=6, with n=M+s. -/
theorem graph_cubic_large
    (n M s : ℕ) (f : ℕ → ℤ)
    (hM : 1 ≤ M) (hn : n=M+s) (hs : 6 ≤ s)
    (hu : UniqueDifferences n M f)
    (hf : ∀ i < n, 0 ≤ f i ∧ f i < (M:ℤ)) :
    ((s:ℝ)-3)^3 ≤ (27/4)*((M:ℝ)-1) := by
  let H : ℕ := 2*(s-2)/3
  have hchoice := optimized_block_choice s (by omega)
  change 1 ≤ H ∧ 2*(s-3) ≤ 3*H ∧ 3*H ≤ 2*(s-2) at hchoice
  rcases hchoice with ⟨hH, hlo, hhi⟩
  have hcap : n ≤ 2*M := first_lag_capacity (by omega) hM hu hf
  have hsM : s ≤ M := by omega
  have hlag : 2*H+1 < n := by omega
  have hMreal : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hsreal : (6:ℝ) ≤ s := by exact_mod_cast hs
  have hsub3 : ((s-3:ℕ):ℝ)=(s:ℝ)-3 := by
    simpa using (Nat.cast_sub (by omega : 3 ≤ s) : ((s-3:ℕ):ℝ)=(s:ℝ)-(3:ℝ))
  have hsub2 : ((s-2:ℕ):ℝ)=(s:ℝ)-2 := by
    simpa using (Nat.cast_sub (by omega : 2 ≤ s) : ((s-2:ℕ):ℝ)=(s:ℝ)-(2:ℝ))
  have hlo' : 2*((s:ℝ)-3)/3 ≤ (H:ℝ) := by
    have hh' := (Nat.cast_le (α := ℝ)).2 hlo
    push_cast at hh'
    rw [hsub3] at hh'
    linarith
  have hhi' : (H:ℝ) ≤ 2*((s:ℝ)-2)/3 := by
    have hh' := (Nat.cast_le (α := ℝ)).2 hhi
    push_cast at hh'
    rw [hsub2] at hh'
    linarith
  have hnreal : (n:ℝ)-(M:ℝ)=(s:ℝ) := by
    have hh' := congrArg (fun x : ℕ => (x:ℝ)) hn
    push_cast at hh'
    linarith
  have hnrealM : (M:ℝ)*((n:ℝ)-(M:ℝ))=(M:ℝ)*(s:ℝ) :=
    congrArg (fun x : ℝ => (M:ℝ)*x) hnreal
  let D : ℕ → ℝ := fun h => (signedCount n f h:ℝ)
  let Z : ℕ → ℝ := fun h => ((zeros n f h).card:ℝ)
  let T : ℕ → ℝ := fun h => (signedTotal n f h:ℝ)
  let R : ℕ → ℝ := fun h => (negativeMagnitude n f h:ℝ)
  let E : ℕ → ℝ := fun h => ((holes n M f h).card:ℝ)
  let L : ℕ → ℝ := fun h => (missingSum n M f h:ℝ)
  have hZ : ∀ h, 2 ≤ h → h ≤ 2*H+1 → 0 ≤ Z h ∧ Z h ≤ 1 := by
    intro h hh0 hh1
    constructor
    · dsimp [Z]; positivity
    · have hz := zeros_card_le_one n f h
      dsimp [Z]
      exact_mod_cast hz
  have hE : ∀ h, 1 ≤ h → h ≤ 2*H → 0 ≤ E h := by
    intro h hh0 hh1
    dsimp [E]
    positivity
  have hR : ∀ h, 1 ≤ h → h ≤ 2*H+1 → 0 ≤ R h ∧ R h ≤ (M:ℝ)*((M:ℝ)-1)/2 := by
    intro h hh0 hh1
    have hr := negativeMagnitude_bound (h := h) hM hf
    have hr0 : (0:ℝ) ≤ (negativeMagnitude n f h:ℝ) := by exact_mod_cast hr.1
    have hr1 := (Int.cast_le (R := ℝ)).2 hr.2
    push_cast at hr1
    dsimp [R]
    constructor
    · exact hr0
    · linarith
  have hT : ∀ j, 1 ≤ j → j ≤ H → T (j+H)-T j ≤ (H:ℝ)*((M:ℝ)-1) := by
    intro j hj0 hj1
    have hb := signedTotal_block_upper (n := n) (M := M) (j := j) (H := H) (by omega) hf
    have hb' := (Int.cast_le (R := ℝ)).2 hb
    push_cast at hb'
    simpa only [T] using hb'
  have hL : ∀ h, 1 ≤ h → h ≤ 2*H → 0 ≤ L h ∧ L h ≤ ((M:ℝ)-1)*E h := by
    intro h hh0 hh1
    have hb := missingSum_bound (n := n) (M := M) (h := h) (f := f)
    have hb0 : (0:ℝ) ≤ (missingSum n M f h:ℝ) := by exact_mod_cast hb.1
    have hb1 := (Int.cast_le (R := ℝ)).2 hb.2
    push_cast at hb1
    dsimp [L,E]
    exact ⟨hb0,hb1⟩
  have hmoment : ∀ h, 1 ≤ h → h ≤ 2*H →
      (M:ℝ)*D (h+1) = (M:ℝ)*((s:ℝ)-(h:ℝ)-Z (h+1))+
        2*(T h+R h-R (h+1)+L h) := by
    intro h hh0 hh1
    have hm := graph_first_moment hM hu hh0 (by omega) hf
    have hm' := congrArg (fun x : ℤ => (x:ℝ)) hm
    push_cast at hm'
    dsimp [D,Z,T,R,L]
    nlinarith [hm',hnrealM]
  have hgrad : ∀ h, 2 ≤ h → h ≤ 2*H →
      D (h+1)-D h ≥ 2*((s:ℝ)-(h:ℝ))-1+2*E h := by
    intro h hh0 hh1
    have hg := signed_gradient_exact hM hu (by omega : 1 ≤ h) (by omega : h+1 ≤ n) hf
    have hg' := congrArg (fun x : ℤ => (x:ℝ)) hg
    push_cast at hg'
    have hz0 : ((zeros n f h).card:ℝ) ≤ 1 := by
      exact_mod_cast zeros_card_le_one n f h
    have hz1 : ((zeros n f (h+1)).card:ℝ) ≤ 1 := by
      exact_mod_cast zeros_card_le_one n f (h+1)
    dsimp [D,E]
    linarith
  exact abstract_optimized_cubic_bound H (M:ℝ) (s:ℝ) D Z T R E L
    hH hMreal hsreal hlo' hhi' hZ hE hR hT hL hmoment hgrad

/-- The remaining small values of nonnegative s. -/
theorem graph_cubic_nonnegative
    (n M s : ℕ) (f : ℕ → ℤ)
    (hM : 1 ≤ M) (hn : n=M+s)
    (hu : UniqueDifferences n M f)
    (hf : ∀ i < n, 0 ≤ f i ∧ f i < (M:ℤ)) :
    ((s:ℝ)-3)^3 ≤ (27/4)*((M:ℝ)-1) := by
  by_cases hs : 6 ≤ s
  · exact graph_cubic_large n M s f hM hn hs hu hf
  · have hcap : n ≤ 2*M := first_lag_capacity (by omega) hM hu hf
    have hsM : s ≤ M := by omega
    have hsmall : s ≤ 5 := by omega
    have hMr : (1:ℝ) ≤ M := by exact_mod_cast hM
    have hsr : (s:ℝ) ≤ M := by exact_mod_cast hsM
    interval_cases s <;> (try simp only [Nat.cast_ofNat] at hsr) <;> norm_num <;> linarith [hMr,hsr]

/-- The cubic inequality for all n,M, including n<M. -/
theorem graph_cubic_all
    (n M : ℕ) (f : ℕ → ℤ) (hM : 1 ≤ M)
    (hu : UniqueDifferences n M f)
    (hf : ∀ i < n, 0 ≤ f i ∧ f i < (M:ℤ)) :
    ((n:ℝ)-(M:ℝ)-3)^3 ≤ (27/4)*((M:ℝ)-1) := by
  by_cases hMn : M ≤ n
  · let s := n-M
    have hn : n=M+s := by dsimp [s]; omega
    have hc := graph_cubic_nonnegative n M s f hM hn hu hf
    have hs : (s:ℝ)=(n:ℝ)-(M:ℝ) := by
      dsimp [s]
      exact Nat.cast_sub hMn
    rw [hs] at hc
    exact hc
  · have hnr : (n:ℝ) < M := by exact_mod_cast (show n<M by omega)
    have hMr : (1:ℝ) ≤ M := by exact_mod_cast hM
    let x : ℝ := (n:ℝ)-(M:ℝ)-3
    have hx : x ≤ 0 := by dsimp [x]; linarith
    have hp := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) hx
    have hc : x^3 ≤ 0 := by nlinarith [hp]
    dsimp [x] at hc
    nlinarith

def mark (M : ℕ) (f : ℕ → ℤ) (i : ℕ) : ℤ := (M:ℤ)*(i:ℤ)+f i

def marks (n M : ℕ) (f : ℕ → ℤ) : Finset ℤ :=
  (Finset.range n).image (mark M f)

/-- Proper digits make the marks strictly increasing in their column. -/
theorem mark_strict {n M i j : ℕ} {f : ℕ → ℤ}
    (hM : 1 ≤ M) (hf : ∀ k < n, 0 ≤ f k ∧ f k < (M:ℤ))
    (hij : i < j) (hj : j < n) : mark M f i < mark M f j := by
  have hi : i < n := by omega
  have h0 := hf i hi
  have h1 := hf j hj
  have hM' : (1:ℤ) ≤ M := by exact_mod_cast hM
  have hij' : (i:ℤ)+1 ≤ (j:ℤ) := by exact_mod_cast hij
  have hm : 0 ≤ (M:ℤ)*((j:ℤ)-(i:ℤ)-1) := by
    apply mul_nonneg <;> omega
  unfold mark
  nlinarith

/-- In particular the column index is determined by a mark. -/
theorem mark_injective_on {n M i j : ℕ} {f : ℕ → ℤ}
    (hM : 1 ≤ M) (hf : ∀ k < n, 0 ≤ f k ∧ f k < (M:ℤ))
    (hi : i<n) (hj : j<n) (heq : mark M f i = mark M f j) : i=j := by
  rcases lt_trichotomy i j with hij|hij|hji
  · have hs := mark_strict hM hf hij hj
    linarith
  · exact hij
  · have hs := mark_strict hM hf hji hi
    linarith

/-- Mathlib's ordinary Sidon sum condition implies the ordered
    positive-difference uniqueness used by the graph lemmas. -/
theorem uniqueDifferences_of_sidon {n M : ℕ} {f : ℕ → ℤ}
    (hM : 1 ≤ M) (hf : ∀ i < n, 0 ≤ f i ∧ f i < (M:ℤ))
    (hA : IsSidon ((marks n M f : Finset ℤ) : Set ℤ)) :
    UniqueDifferences n M f := by
  intro i j k l hij hj hkl hl heq
  have hi : i<n := by omega
  have hk : k<n := by omega
  have hiA : mark M f i ∈ (marks n M f : Set ℤ) := by
    exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
  have hjA : mark M f j ∈ (marks n M f : Set ℤ) := by
    exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
  have hkA : mark M f k ∈ (marks n M f : Set ℤ) := by
    exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩
  have hlA : mark M f l ∈ (marks n M f : Set ℤ) := by
    exact Finset.mem_image.mpr ⟨l, Finset.mem_range.mpr hl, rfl⟩
  have hsum : mark M f j + mark M f k = mark M f l + mark M f i := by
    change mark M f j - mark M f i = mark M f l - mark M f k at heq
    linarith
  rcases hA (mark M f j) hjA (mark M f l) hlA
      (mark M f k) hkA (mark M f i) hiA hsum with hgood|hbad
  · constructor
    · exact mark_injective_on hM hf hi hk hgood.2.symm
    · exact mark_injective_on hM hf hj hl hgood.1
  · have hs := mark_strict hM hf hij hj
    linarith [hbad.1]

/-- The complete one-column cubic theorem from mathlib's `IsSidon`, for all
    n and positive M.  No conjectural Erdős 30 assertion is used. -/
theorem ordinary_sidon_graph_cubic
    (n M : ℕ) (f : ℕ → ℤ) (hM : 1 ≤ M)
    (hf : ∀ i < n, 0 ≤ f i ∧ f i < (M:ℤ))
    (hA : IsSidon ((marks n M f : Finset ℤ) : Set ℤ)) :
    ((n:ℝ)-(M:ℝ)-3)^3 ≤ (27/4)*((M:ℝ)-1) :=
  graph_cubic_all n M f hM (uniqueDifferences_of_sidon hM hf hA) hf

/-- The same complete theorem in the explicit real cube-root form. -/
theorem ordinary_sidon_graph_bound
    (n M : ℕ) (f : ℕ → ℤ) (hM : 1 ≤ M)
    (hf : ∀ i < n, 0 ≤ f i ∧ f i < (M:ℤ))
    (hA : IsSidon ((marks n M f : Finset ℤ) : Set ℤ)) :
    (n:ℝ)-(M:ℝ) ≤ 3+((27/4)*((M:ℝ)-1))^(1/3:ℝ) := by
  let c : ℝ := (27/4)*((M:ℝ)-1)
  let r : ℝ := c^(1/3:ℝ)
  let x : ℝ := (n:ℝ)-(M:ℝ)-3
  have hMr : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hc0 : 0 ≤ c := by dsimp [c]; linarith
  have hr0 : 0 ≤ r := Real.rpow_nonneg hc0 _
  have hr3 : r^3=c := by
    dsimp [r]
    calc
      (c^(1/3:ℝ))^3 = (c^(1/3:ℝ))^(3:ℝ) := (Real.rpow_natCast _ 3).symm
      _ = c^((1/3:ℝ)*3) := (Real.rpow_mul hc0 _ _).symm
      _ = c := by norm_num
  have hcubic : x^3 ≤ c := by
    dsimp [x,c]
    exact ordinary_sidon_graph_cubic n M f hM hf hA
  change (n:ℝ)-(M:ℝ) ≤ 3+r
  by_contra h
  have hdiff : 0 < x-r := by dsimp [x]; linarith
  have hx : 0 < x := by linarith
  have hx2 : 0 < x^2 := pow_pos hx 2
  have hxr : 0 ≤ x*r := mul_nonneg (le_of_lt hx) hr0
  have hr2 : 0 ≤ r^2 := sq_nonneg r
  have hq : 0 < x^2+x*r+r^2 := by linarith
  have hp := mul_pos hdiff hq
  nlinarith [hp,hcubic,hr3]


end ColumnSidonCubic
