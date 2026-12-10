import Submission.ExpanderSeed
import Submission.ExpandGrowth
import Submission.CoreScales
import Submission.GapProducts

/-! # Selecting one strongly expanding core with sparse exterior attachment

An initial expanding seed can be grown until its high-attachment exterior is at
most a constant multiple of it. The powers in the hypotheses of the subsequent
routing argument can be chosen arbitrarily in advance, independent of the order
of the graph. We use genuine integer inequalities, not a real-to-integer
change of the predicates for cuts or degrees.
-/
namespace Erdos184.DenseSeed

open SimpleGraph
universe u

/-- Core and grey vertex data for eliminating a dense part by a single portal. -/
structure Witness {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (M a r T : ℕ) where
  core : Finset V
  grey : Finset V
  A : ℕ
  s : ℕ
  disj : Disjoint core grey
  grey_bound : grey.card ≤ M * core.card
  expand : Growth.CutExpands G core s
  size_bound : s ≤ core.card
  strength : Fintype.card V ≤ A * s
  log_bound : T + Scale.logbase (Fintype.card V) ≤ A
  room : A^r ≤ Fintype.card V
  exposure : ∀ v ∉ core ∪ grey, (core.filter (G.Adj v)).card ≤ Fintype.card V / A^a

/-- A uniformly bounded-growth expanding core exists above the density cut-off
of the sparse branch. `a` controls the maximum exterior-to-core degree,
`r` the room for routing in the core, and `T` is an arbitrary fixed margin. -/
theorem exists_witness (a r T : ℕ) (hr : 0 < r) :
    ∃ M N₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], N₀ ≤ Fintype.card V → (Fintype.card V)^2 <
        G.edgeFinset.card * (Scale.logbase (Fintype.card V))^16 → Nonempty (Witness G M a r T) := by
  let b := 2*(a+1)
  let K := b+2
  let M := K^(6*17+1)
  have hK : 2 ≤ K := by dsimp [K]; omega
  obtain ⟨N₀, hN⟩ := Scale.exists_coreScale_interval 17 K r (T+8) (by decide) hK
  refine ⟨M, N₀, ?_⟩
  intro V instV instEq G instAdj hn hd
  classical
  let n := Fintype.card V
  let D := Scale.coreDenom n 17 K
  let s := fun i ↦ n / D i
  let t := fun i ↦ n / ((D i)^b)
  have hmono : Monotone D := Scale.coreDenom_mono (by omega)
  obtain ⟨J, hJ, hT, hM, hroom⟩ := hN n hn
  change T+8 ≤ D 0 at hT
  change (T+8) * D 0 ≤ M^J at hM
  change D J ^ r ≤ n at hroom
  have h8 (i) : 8 ≤ D i := (show 8 ≤ D 0 by omega).trans (hmono (Nat.zero_le i))
  have hsucc (i) : D (i+1) = D i ^ K := Scale.coreDenom_succ ..
  have hd' : (Fintype.card V)^2 < G.edgeFinset.card * ((Fintype.card V).log2+1)^16 := by
    simpa only [Nat.log2_eq_log_two, Scale.logbase] using hd
  obtain ⟨C₀, hC, hseed⟩ := Expand.dense_seed G hd'
  have hss : s 0 = n / (n.log2+1)^17 := by simp [s,D,Scale.logbase,Nat.log2_eq_log_two]
  change 2 * (n / (n.log2+1)^17) < C₀.card at hC
  have hinit : Growth.CutExpands G C₀ (s 0) := hss ▸ hseed
  have hfull : Fintype.card V < M^J * C₀.card := by
    have hpos : 0 < D 0 := by have := h8 0; omega
    have hdiv : n < (s 0 + 1) * D 0 := (Nat.div_lt_iff_lt_mul hpos).mp (Nat.lt_succ_self _)
    rw [← hss] at hC
    calc n < (s 0 + 1) * D 0 := hdiv
         _ ≤ C₀.card * D 0 := Nat.mul_le_mul_right _ (by omega)
         _ ≤ M^J * C₀.card := by
           rw [Nat.mul_comm]
           have hratio : D 0 ≤ (T+8)*D 0 := Nat.le_mul_of_pos_left _ (by omega)
           exact Nat.mul_le_mul_right _ (hratio.trans hM)
  have hstep (i : ℕ) (_ : i < J) : s (i+1) ≤ s i ∧ 2*s (i+1) ≤ t i ∧
      2*(s (i+1)*Fintype.card V) ≤ s i*t i := by
    dsimp only [s,t]; rw [hsucc]
    obtain ⟨h₁,h₂⟩ := GapProducts.div_gap_rest n (D i) b K (h8 _) le_rfl
    refine ⟨h₂,h₁,?_⟩
    simpa only [← Nat.mul_assoc, Nat.mul_right_comm _ n] using GapProducts.div_gap_mul n (D i) b K (h8 _) le_rfl
  obtain ⟨i, hi, C, P, hsub, hdis, hgrey, hex, hy⟩ := Growth.expander_plateau G C₀ s t M J hinit hfull hstep
  have hr' : ((D i)^K)^r ≤ n := by
    rw [← hsucc]; exact (Nat.pow_le_pow_left (hmono hi) r).trans hroom
  have htwo : 2 ≤ D i := (by have := h8 i; omega)
  obtain ⟨hsA, hroom', htA⟩ := GapProducts.doubled_scale (a := a) htwo hK hr' hr
  have hsi : s i ≤ s 0 := Nat.div_le_div_left (hmono (Nat.zero_le i)) (by have := h8 0; omega)
  have hlog : Scale.logbase n ≤ D i := by
    have hz : Scale.logbase n ≤ D 0 := by simp only [D,Scale.coreDenom_zero]; exact Nat.le_self_pow (by decide) _
    exact hz.trans (hmono (Nat.zero_le i))
  refine ⟨⟨C,P,2*D i,s i,hdis,hgrey,hex,?_,hsA,?_,hroom',?_⟩⟩
  · rw [← hss] at hC
    exact hsi.trans <| (show s 0 ≤ C₀.card by omega).trans (Finset.card_le_card hsub)
  · change T + Scale.logbase n ≤ 2*D i
    have h' := hmono (Nat.zero_le i); omega
  · exact fun v hv ↦ (hy v hv).le.trans htA

end Erdos184.DenseSeed
