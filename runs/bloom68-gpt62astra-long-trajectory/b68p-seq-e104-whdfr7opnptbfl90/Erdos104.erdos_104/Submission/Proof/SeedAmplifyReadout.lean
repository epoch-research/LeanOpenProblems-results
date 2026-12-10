import Submission.Proof.SeedAmplifyTable

/-! Bounded arity after unfolding, as a subset of the actual seed pins.
The scalar numerator and denominator are formal multivariate ℚ-polynomials. -/
namespace SeedAmplify
noncomputable section
open Finset MesoPack
open scoped Classical

theorem Built.support {G : Menu} {T : Table} {S : Finset ℂ} {l : ℕ} {p : ℂ} (h : Built G T S l p) :
    ∃ W ⊆ S, W.card ≤ 6^l ∧ Built G T W l p := by
  induction h with
  | @seed l p hp => exact ⟨{p},singleton_subset_iff.mpr hp,by rw [card_singleton]; exact one_le_pow₀ (by decide), .seed (mem_singleton_self _)⟩
  | @gate l p h i j hh hi hj hd hg _ ih =>
    choose W hW cW bW using ih
    let U := univ.biUnion W
    refine ⟨U,biUnion_subset.mpr (fun x _ => hW x),?_,Built.gate hh hi hj hd hg ?_⟩
    · simpa only [card_univ,Fintype.card_fin,pow_succ' 6 l] using card_biUnion_le_card_mul univ W (6^l) (fun x _ => cW x)
    · exact fun x => (bW x).lift ⟨Subset.rfl,Subset.rfl,rfl⟩ (subset_biUnion_of_mem W (mem_univ x))

/-- A common bound for gate depth, scalar input arity, arithmetic tree size,
and both *unreduced* coordinate degrees. -/
def readBound (G : Menu) (l : ℕ) := max l (max (2*(6^l)) (format G^l))

def coords (W : Finset ℂ) (i : W × Bool) := xy i.1.val i.2

def Readout (S : Finset ℂ) (D : ℕ) (p : ℂ) := ∃ W ⊆ S, 2*W.card ≤ D ∧ ∀ c : Bool,
  ∃ e : Expr (W × Bool), e.size ≤ D ∧ e.Defined (coords W) ∧ e.value (coords W) = xy p c ∧
    e.fraction.1.totalDegree ≤ D ∧ e.fraction.2.totalDegree ≤ D ∧ Expr.readPoly (coords W) e.fraction.2 ≠ 0 ∧
      Expr.readPoly (coords W) e.fraction.1 = xy p c * Expr.readPoly (coords W) e.fraction.2

theorem Built.readout {G : Menu} {T : Table} {S : Finset ℂ} {l : ℕ} {p : ℂ} (h : Built G T S l p) :
    Readout S (readBound G l) p := by
  obtain ⟨W,hW,cW,bW⟩ := h.support
  refine ⟨W,hW,(Nat.mul_le_mul_left 2 cW).trans ((le_max_left ..).trans (le_max_right ..)),?_⟩
  intro c; obtain ⟨e,cs,he,eq⟩ := bW.compile c
  have size : e.size ≤ readBound G l := cs.trans ((le_max_right ..).trans (le_max_right ..))
  obtain ⟨nz,ev⟩ := e.fraction_spec (coords W) he
  change e.value (coords W) = xy p c at eq
  exact ⟨e,size,he,eq,e.degree_bound.1.trans size,e.degree_bound.2.trans size,nz,by rwa [eq] at ev⟩

end
end SeedAmplify
