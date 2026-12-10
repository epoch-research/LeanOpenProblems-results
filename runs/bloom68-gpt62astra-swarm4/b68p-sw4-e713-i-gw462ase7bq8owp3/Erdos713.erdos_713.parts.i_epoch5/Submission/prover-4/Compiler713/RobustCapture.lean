import Submission.Compiler713.Capture
import Submission.Compiler713.CaptureTrim

/-! # Simultaneous sparse, macroscopic and robust common-neighborhood capture

Isolating the exceptional labels in the auxiliary graph, *not* the host,
retains the whole terminal mass guarantee and makes every edge robust.
In particular no exception set or choice of safe terminal subset need be
carried in subsequent capacity arguments. -/

open Finset SimpleGraph
open scoped Classical
namespace Compiler713.Bare
universe v

/-- Strong form: the same sparse graph works for all high-port sets and
every one of its edges (without any exceptions) supports a budget-`K`
pinned-square bus in the original host. `u` and `K` may be as large as
needed, but are fixed before choosing `N`. -/
theorem robust_capture_uniform (u K : ℕ) (D η ε : ℝ) (hD : 0<D) (hη : 0<η) (hε : 0<ε) :
    ∃ γ : ℝ, 0<γ ∧ ∃ L N : ℕ, ∀ {V : Type v} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj], S.Free G → N≤Fintype.card V →
      (∀p,(G.degree p:ℝ)≤D*Real.sqrt (Fintype.card V)) →
      ∃ J : SimpleGraph V, J.maxDegree≤L ∧
        (∀ ⦃r s⦄, J.Adj r s → γ*Real.sqrt (Fintype.card V)≤(co G (r,s):ℝ) ∧ Robust G u K r s) ∧
        ∀ X : Finset V, (∀ p∈X,(14+η)*(Fintype.card V:ℝ)≤(G.degree p:ℝ)^2) →
          ((∑z∈cliqueFails G J X,(1+co G z)):ℝ)≤ε*(Fintype.card V:ℝ)^2 := by
  have ep : 0<ε/4 := by positivity
  obtain ⟨R,Nt,t⟩ := pinned_tail_uniform.{v} D (ε/4) hD ep
  obtain ⟨γ,hγ,L,Nj,j⟩ := capture_uniform.{v} D η (ε/2) hD hη (by positivity)
  let κ := (ε/4)/(((R:ℝ)+1)*D^2)
  have den : 0<((R:ℝ)+1)*D^2 := by positivity
  have hk : 0<κ := div_pos ep den
  have eq : κ*(((R:ℝ)+1)*D^2)=ε/4 := div_mul_cancel₀ _ den.ne'
  obtain ⟨Nz,z⟩ := macro_cover_uniform.{v} u K γ κ D hγ hk hD
  refine ⟨γ,hγ,L,max (max Nt Nj) Nz,?_⟩
  intro V _ _ G _ free hn cap
  obtain ⟨hnt,hnj⟩ := max_le_iff.mp (max_le_iff.mp hn).1
  have hnz := (max_le_iff.mp hn).2
  obtain ⟨J,deg,large,capt⟩ := j G free hnj cap
  obtain ⟨Z,hZ,safe⟩ := z G free hnz cap
  refine ⟨shield J Z,(SimpleGraph.maxDegree_mono (show shield J Z ≤ J from fun _ _ h => h.1)).trans deg,?_,?_⟩
  · intro r s hrs
    have c := large hrs.1
    refine ⟨c,safe r s hrs.2.1 hrs.2.2 hrs.1.ne ?_⟩
    simpa only [Macro.codeg_eq_inter] using c
  intro X high
  let n : ℝ := Fintype.card V
  let x := Real.sqrt n
  let Δ := ⌊D*x⌋₊
  have hxx : x^2=n := Real.sq_sqrt (by positivity)
  have hΔ : (Δ:ℝ) ≤ D*x := Nat.floor_le (mul_nonneg hD.le (Real.sqrt_nonneg _))
  have scale : ((R:ℝ)+1)*Z.card*(Δ:ℝ)^2 ≤ ε/4*n^2 := calc
    _ ≤ ((R:ℝ)+1)*(κ*n)*(D*x)^2 := by gcongr
    _ = (κ*(((R:ℝ)+1)*D^2))*n*x^2 := by ring
    _ = _ := by rw [hxx,eq]; ring
  have loss := shield_loss G J Z X R Δ (fun p => Nat.le_floor (cap p))
  have orig := capt X high
  have U := t G free hnt cap
  have cc : (((∑p∈cliqueFails G (shield J Z) X,(1+co G p)):ℕ):ℝ) ≤
      (((∑p∈cliqueFails G J X,(1+co G p)):ℕ):ℝ) + ((R:ℝ)+1)*Z.card*(Δ:ℝ)^2 + Pinned.tail G R := by
    exact_mod_cast loss
  push_cast at cc
  change _ ≤ ε/2*n^2 at orig
  change _ ≤ ε/4*n^2 at U
  change _ ≤ ε*n^2
  linarith

/-- Full-terminal connector in the literal ordinary codegree-sum convention.
It can be used in `HaveCapture` with an empty exceptional set and target
precision unchanged. -/
theorem robust_capture_all (u K : ℕ) (D η ε : ℝ) (hD : 0<D) (hη : 0<η) (hε : 0<ε) :
    ∃ L N : ℕ, ∀ {V : Type v} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj], S.Free G → N≤Fintype.card V →
      (∀p,(G.degree p:ℝ)≤D*Real.sqrt (Fintype.card V)) →
      (∀p,(14+η)*(Fintype.card V:ℝ) ≤ (G.degree p:ℝ)^2) →
      ∃ J : SimpleGraph V, J.maxDegree≤L ∧
        (∀ ⦃r s⦄, J.Adj r s → Robust G u K r s) ∧
        ((∑ z : V×V with z.1≠z.2 ∧
          ¬(↑(G.neighborFinset z.1 ∩ G.neighborFinset z.2):Set V).Pairwise J.Adj,
          (G.neighborFinset z.1 ∩ G.neighborFinset z.2).card : ℕ):ℝ) ≤ ε*(Fintype.card V:ℝ)^2 := by
  obtain ⟨γ,_,L,N,H⟩ := robust_capture_uniform.{v} u K D η ε hD hη hε
  use L,N
  intro V _ _ G _ free hn cap high
  obtain ⟨J,hL,hj,ok⟩ := H G free hn cap
  refine ⟨J,hL,fun _ _ h => (hj h).2,?_⟩
  have f := ok univ (fun p _ => high p)
  have bound : (∑z∈cliqueFails G J univ,co G z) ≤ ∑z∈cliqueFails G J univ,(1+co G z) :=
    sum_le_sum fun _ _ => Nat.le_add_left ..
  have left : ((∑z∈cliqueFails G J univ,co G z:ℕ):ℝ) ≤ ε*(Fintype.card V:ℝ)^2 :=
    (Nat.cast_le.mpr bound).trans (by simpa only [Nat.cast_sum, Nat.cast_add, Nat.cast_one] using f)
  simpa only [cliqueFails,Finset.mem_univ,true_and] using left

/-- Graph-free interpretation of the multiscale conclusion. A problematic
terminal pair has at least one distinct ordered common-corner pair whose
codegree is below the tested level or that fails the requested robust bus.
In particular levels `o(√n)` can grow at *any* rate. -/
noncomputable def gapPairs {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u K : ℕ) (q : ℝ) (X : Finset V) : Finset (V×V) :=
  univ.filter fun p => p.1≠p.2 ∧ p.2∈X ∧ ∃ r∈common G p.1 p.2, ∃ s∈common G p.1 p.2,
    r≠s ∧ ((co G (r,s):ℝ)<q ∨ ¬Robust G u K r s)

theorem submacro_pairs_uniform (u K : ℕ) (D η ε : ℝ) (hD : 0<D) (hη : 0<η) (hε : 0<ε) :
    ∃ γ : ℝ, 0<γ ∧ ∃ N : ℕ, ∀ {V : Type v} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj], S.Free G → N≤Fintype.card V →
      (∀p,(G.degree p:ℝ)≤D*Real.sqrt (Fintype.card V)) →
      ∀ X : Finset V, (∀p∈X,(14+η)*(Fintype.card V:ℝ)≤(G.degree p:ℝ)^2) →
        ∀ q : ℝ, q≤γ*Real.sqrt (Fintype.card V) →
          ((∑z∈gapPairs G u K q X,(1+co G z)):ℝ)≤ε*(Fintype.card V:ℝ)^2 := by
  obtain ⟨γ,hγ,_,N,H⟩ := robust_capture_uniform.{v} u K D η ε hD hη hε
  use γ,hγ,N
  intro V _ _ G _ free hn cap X high q hq
  obtain ⟨J,_,j,ok⟩ := H G free hn cap
  have sub : gapPairs G u K q X ⊆ cliqueFails G J X := by
    intro p hp
    obtain ⟨ne,hx,r,hr,s,hs,dist,fail⟩ := (mem_filter.mp hp).2
    refine mem_filter.mpr ⟨mem_univ _,ne,hx,?_⟩
    intro cl
    have h := j (cl hr hs dist)
    exact fail.elim (fun small => small.not_ge (hq.trans h.1)) (fun bad => bad h.2)
  apply le_trans _ (ok X high)
  exact sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => by positivity

end Compiler713.Bare
