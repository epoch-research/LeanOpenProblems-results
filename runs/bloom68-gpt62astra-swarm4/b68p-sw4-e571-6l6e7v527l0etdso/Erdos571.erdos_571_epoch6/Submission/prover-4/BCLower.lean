import Submission.BCEliminate
import Submission.BCPattern
import Submission.BCExtract
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Data.Nat.Prime.Infinite

/-!
# A deterministic polynomial lower bound for the extremal number of rooted powers

Let `H` have `a` nonroots and `b ≥ a` edges, each with a nonroot endpoint.
We exhibit a fixed power `T` with `ex(n,H^T) = Ω(n^(2-a/b))`. In a function graph
on a field of order `q`, all `p*b` edges of a rooted `p`th power give distinct
polynomial interpolation constraints, where `p = b * (# roots) + 1`. Interpolating
the host coefficients at these inputs gives a uniform algebraic relation between the
coefficients and `p` specified vertex coordinates. A sufficiently large power would
allow these `p` coordinates to range over a grid on which the relation cannot vanish.
-/

open Finset Filter SimpleGraph MvPolynomial Asymptotics

namespace Erdos571.Lower

/-- A nontrivial relation for all embeddings of the small `p`-power implies that a large
power is missing in the host. -/
theorem free_of_power_relation {K L A J R U : Type} [Field K] [Field L] [Algebra K L]
    [Fintype K] [Fintype A] [Fintype J] {m p T : ℕ}
    (c : CoeffIdx A K m → L) (H : SimpleGraph (R ⊕ U)) (u : U)
    (P : MvPolynomial (CoeffIdx A K m ⊕ Fin p) K)
    (hP : specializeLeft c P ≠ 0)
    (hT : 2 * (P.totalDegree + p ^ 2) ^ Fintype.card (VecIdx A J) < T)
    (hvan : ∀ (g : (rootPower H (Fin p)).Copy (polyHost (J := J) c)) (k : VecIdx A J),
      aeval (Sum.elim c (fun t : Fin p => flat (g (.inr (t, u))) k)) P = 0) :
    (rootPower H (Fin T)).Free (polyHost (J := J) c) := by
  classical
  rintro ⟨g⟩
  let F (t : Fin T) := g (.inr (t, u))
  have hF : Function.Injective F := by
    intro i j h
    have hi := g.injective h
    simpa using hi
  obtain ⟨k, hk⟩ := exists_large_coord hT F hF
  let S := univ.image fun i => flat (F i) k
  obtain ⟨y, hyinj, hyS, hy⟩ := exists_injective_eval_ne_zero_on_grid (specializeLeft c P) hP S
    ((Nat.add_le_add_right (totalDegree_specializeLeft_le c P) _).trans_lt hk)
  have hpre (t : Fin p) : ∃ i : Fin T, flat (F i) k = y t := by
    obtain ⟨i, _, hi⟩ := mem_image.mp (hyS t)
    exact ⟨i, hi⟩
  choose j hj using hpre
  have hjinj : Function.Injective j := by
    intro t t' h
    apply hyinj
    rw [← hj, ← hj, h]
  let e : Fin p ↪ Fin T := ⟨j, hjinj⟩
  have hvals : (fun t : Fin p => flat ((g.comp (rootPowerSub H e)) (.inr (t, u))) k) = y :=
    funext hj
  rw [eval_specializeLeft] at hy
  exact hy (hvals ▸ hvan (g.comp (rootPowerSub H e)) k)

/-- The lower bound for some (strictly positive) fixed power of a rooted graph.
All edges of the graph must have a nonroot endpoint. -/
theorem exists_rootPower_lower {R U : Type} [Finite R] [Finite U] [Nonempty U]
    (H : SimpleGraph (R ⊕ U)) (hind : ∀ x y : R, ¬ H.Adj (.inl x) (.inl y))
    (hab : Nat.card U ≤ Nat.card H.edgeSet) :
    ∃ T : ℕ, 0 < T ∧
      (fun n : ℕ => (n : ℝ) ^ (2 - (Nat.card U : ℝ) / Nat.card H.edgeSet)) =O[atTop]
        (fun n : ℕ => (extremalNumber n (rootPower H (Fin T)) : ℝ)) := by
  classical
  let :=  Fintype.ofFinite R
  let :=  Fintype.ofFinite U
  let a := Nat.card U
  let b := Nat.card H.edgeSet
  let p := b * Fintype.card R + 1
  let m := p * b
  let J := Fin (b - a)
  have ha : Fintype.card U = a := Nat.card_eq_fintype_card.symm
  have hab' : a ≤ b := hab
  have hb : 0 < b := (Fintype.card_pos.trans_eq ha).trans_le hab
  have hB : Fintype.card (VecIdx U J) = b := by
    simp only [VecIdx, Fintype.card_sum, J, Fintype.card_fin, ha]
    exact Nat.sub_add_cancel hab
  obtain ⟨g, hg, hprime⟩ := Nat.exists_infinite_primes (m*m*(inputDim U J)+1)
  have : Fact g.Prime := ⟨hprime⟩
  let K := ZMod g
  have hcK : m*m*(inputDim U J) < Fintype.card K := by simpa [K] using hg
  let u : U := Classical.choice inferInstance
  let V := PowVert R U (Fin p)
  have hdim : Fintype.card (V × VecIdx U J) < Fintype.card U * m + p := by
    rw [Fintype.card_prod, hB, ha]
    change (Fintype.card (R ⊕ Fin p × U)) * b < _
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ha]
    dsimp [m, p]
    ring_nf
    omega
  obtain ⟨l,r,hn,hadj⟩ := exists_power_edges H p hind
  let obs (t : Fin p) : V := .inr (t, u)
  obtain ⟨P,hP,hvan⟩ := exists_pattern_relation (K := K) (A := U) (J := J)
    l r hn obs (fun xi eta w => exists_constraint_relation hcK hdim xi eta w)
  obtain ⟨Q,hQ,hQspec⟩ := exists_stabilizer.{0,0,0,0} P hP
  let T := 2*(P.totalDegree + p^2)^b + 1
  refine ⟨T, Nat.succ_pos _, isBigO_extremal_of_field_sizes _ g b a hprime.one_lt hab hb ?_⟩
  filter_upwards [eventually_ge_atTop (Q.totalDegree + 1)] with k hk
  let L := GaloisField g k
  let : Fintype L := Fintype.ofFinite L
  have hcardL : Fintype.card L = g^k := Nat.card_eq_fintype_card.symm.trans
    (GaloisField.card g k (by omega))
  obtain ⟨c, hc⟩ := exists_aeval_ne_zero (L := L) Q hQ
    (by rw [hcardL]; exact (by omega : Q.totalDegree ≤ k).trans_lt (Nat.lt_pow_self hprime.one_lt))
  let G := polyHost (A := U) (J := J) c
  have hfree : (rootPower H (Fin T)).Free G := by
    apply free_of_power_relation c H u P (hQspec L c hc).1
    · rw [hB]; exact Nat.lt_succ_self _
    · intro f k'
      exact hvan L c f f.injective (fun e => f.toHom.map_adj (hadj e)) k'
  have hVCard : Fintype.card (HostVert U J L) = 2*(g^k)^b := by
    simp only [HostVert, Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, hB, hcardL,
      J, Fintype.card_fin, ha, ← pow_add, Nat.sub_add_cancel hab', two_mul]
  have hECard : G.edgeFinset.card = (g^k)^(2*b-a) := by
    calc
      _ = Fintype.card (VecIdx U J → L) * Fintype.card (J → L) :=
        card_funGraph_edges (fun (x : VecIdx U J → L) (t : J → L) => polyOut c (edgeInput x t))
      _ = _ := by
        simp only [Fintype.card_fun, hB, hcardL, J, Fintype.card_fin, ← pow_add]
        congr 1
        omega
  rw [← hVCard, ← hECard]
  exact card_edgeFinset_le_extremalNumber hfree

/-- The same lower bound then holds for all sufficiently large orders of the power. -/
theorem eventually_rootPower_lower {R U : Type} [Finite R] [Finite U] [Nonempty U]
    (H : SimpleGraph (R ⊕ U)) (hind : ∀ x y : R, ¬ H.Adj (.inl x) (.inl y))
    (hab : Nat.card U ≤ Nat.card H.edgeSet) :
    ∀ᶠ t : ℕ in atTop,
      (fun n : ℕ => (n : ℝ) ^ (2 - (Nat.card U : ℝ) / Nat.card H.edgeSet)) =O[atTop]
        (fun n : ℕ => (extremalNumber n (rootPower H (Fin t)) : ℝ)) := by
  obtain ⟨t,_,h⟩ := exists_rootPower_lower H hind hab
  filter_upwards [eventually_ge_atTop t] with T hT
  exact h.trans_le (fun n => by
    simp only [Real.norm_eq_abs, Nat.abs_cast]
    exact_mod_cast (IsContained.extremalNumber_le (n := n) ⟨rootPowerSub H (Fin.castLEEmb hT)⟩))

end Erdos571.Lower
