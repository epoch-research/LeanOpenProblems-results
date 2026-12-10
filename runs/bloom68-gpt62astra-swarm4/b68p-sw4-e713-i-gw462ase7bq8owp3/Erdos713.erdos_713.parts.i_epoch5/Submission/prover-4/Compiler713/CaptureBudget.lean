import Submission.Compiler713.CaptureInputs

/-! # Accounting for failed terminal pairs, by count and by wedge mass

The tail threshold for the *terminal* codegree is chosen first. Only then
are the unweighted error budgets and the macroscopic corner threshold chosen.
This order keeps the error and the degree bound uniform in the host and all
admissible port subsets. -/

open Finset SimpleGraph
open scoped Classical
namespace Compiler713.Bare
universe v

/-- Actual ordered, off-diagonal terminal pairs into `X` with a nonclique
common neighborhood. This definition uses the client's actual adjacency and
vertex equality decisions; no tagged bipartite copy or orientation change. -/
noncomputable def cliqueFails {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (J : SimpleGraph V) (X : Finset V) : Finset (V×V) :=
  univ.filter fun z => z.1≠z.2 ∧ z.2∈X ∧ ¬(↑(common G z.1 z.2):Set V).Pairwise J.Adj

/-- Independent numerical choice of all cutoffs. The three finite hypotheses
on `J` are verified for the actual symmetric nonexcellent relation in the
capture theorem. -/
theorem capture_budget (D η ε : ℝ) (hD : 0<D) (hη : 0<η) (hε : 0<ε) :
    ∃ γ : ℝ, 0<γ ∧ ∃ L N : ℕ, ∀ {V : Type v} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj], S.Free G → N≤Fintype.card V →
      (∀ p, (G.degree p : ℝ) ≤ D*Real.sqrt (Fintype.card V)) →
      let m := ⌈γ*Real.sqrt (Fintype.card V)⌉₊
      10240 ≤ m ∧ ∀ (J : SimpleGraph V) [DecidableRel J.Adj],
        (∀ r, m*J.degree r ≤ 10240*G.degree r) →
        (∀ X, (cliqueFails G J X).card ≤ (Pinned.openPairs G 57 5000 X).card +
          (Pinned.lowNonopenPairs G 57 5000 10240 X).card + 10240*m*(∑p,G.degree p)) →
        (∀ X R, (∑z∈cliqueFails G J X, co G z) ≤ R*(cliqueFails G J X).card + Pinned.tail G R) →
        (∀ r, J.degree r≤L) ∧ ∀ X : Finset V,
          (∀ p∈X,(14+η)*(Fintype.card V:ℝ)≤(G.degree p:ℝ)^2) →
          ((∑z∈cliqueFails G J X, (1+co G z)):ℝ) ≤ ε*(Fintype.card V:ℝ)^2 := by
  classical
  have epos : 0<ε/2 := by positivity
  obtain ⟨R,Nt,ht⟩ := pinned_tail_uniform.{v} D (ε/2) hD epos
  let a := ε/(6*((R:ℝ)+1))
  have den : 0<6*((R:ℝ)+1) := by positivity
  have aeq : a*(6*((R:ℝ)+1))=ε := div_mul_cancel₀ _ den.ne'
  have ha : 0<a := div_pos hε den
  obtain ⟨No,hop⟩ := open_uniform.{v} D η a hD hη ha
  obtain ⟨Nb,hbad⟩ := low_nonopen_uniform.{v} 10240 D a hD ha
  obtain ⟨γ,hγ,L,Nm,scale⟩ := capture_scale 5120 (by decide) D a hD ha
  refine ⟨γ,hγ,L,max (max Nt No) (max Nb Nm),?_⟩
  intro V _ _ G _ free hn cap
  let n : ℝ := Fintype.card V
  let x := Real.sqrt n
  let m := ⌈γ*x⌉₊
  have ⟨hnt,hno⟩ := max_le_iff.mp (max_le_iff.mp hn).1
  have ⟨hnb,hnm⟩ := max_le_iff.mp (max_le_iff.mp hn).2
  obtain ⟨hm,hex,hrel⟩ := scale _ hnm
  refine ⟨hm,?_⟩
  intro J _ jdeg csmall trunc
  refine ⟨fun r => hrel _ _ (cap r) (jdeg r),?_⟩
  intro X high
  let E := cliqueFails G J X
  let o := (Pinned.openPairs G 57 5000 X).card
  let b := (Pinned.lowNonopenPairs G 57 5000 10240 X).card
  let v := ∑p,G.degree p
  have vol : (v:ℝ) ≤ n*(D*x) := calc
    _ = ∑p:V,(G.degree p:ℝ) := by simp [v]
    _ ≤ ∑_p:V, D*x := sum_le_sum (fun p _ => cap p)
    _ = _ := by simp [n]
  have mez : (10240:ℝ)*m*v ≤ a*n^2 := calc
    _ ≤ 10240*(m:ℝ)*(n*(D*x)) := mul_le_mul_of_nonneg_left vol (by positivity)
    _ ≤ _ := by simpa only [Nat.cast_ofNat,show 2*(5120:ℝ)=10240 by norm_num] using hex
  have cr : (E.card:ℝ) ≤ (o:ℝ)+(b:ℝ)+10240*(m:ℝ)*(v:ℝ) := by exact_mod_cast csmall X
  have opr : (o:ℝ) ≤ a*n^2 := hop G free hno cap X high
  have bpr : (b:ℝ) ≤ a*n^2 := hbad G free hnb cap X
  have ecard : (E.card:ℝ) ≤ 3*a*n^2 := by linarith
  have tail : (Pinned.tail G R:ℝ) ≤ ε/2*n^2 := ht G free hnt cap
  have mass : ((∑z∈E, co G z : ℕ):ℝ) ≤ (R:ℝ)*E.card + Pinned.tail G R := by exact_mod_cast trunc X R
  calc ((∑z∈E, (1+co G z)) : ℝ) = (E.card:ℝ) + ((∑z∈E, co G z : ℕ):ℝ) := by
         simp [sum_add_distrib]
       _ ≤ ((R:ℝ)+1)*E.card + Pinned.tail G R := by linarith
       _ ≤ ((R:ℝ)+1)*(3*a*n^2)+ε/2*n^2 := add_le_add (mul_le_mul_of_nonneg_left ecard (by positivity)) tail
       _ = ε*n^2 := by nlinarith only [congrArg (fun z : ℝ => z*n^2) aeq]

end Compiler713.Bare
