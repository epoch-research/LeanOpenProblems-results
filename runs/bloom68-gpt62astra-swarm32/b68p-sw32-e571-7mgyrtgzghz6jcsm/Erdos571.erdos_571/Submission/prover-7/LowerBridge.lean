import Submission.LowerGraph
import Submission.LowerGaps
import Submission.PetalGrid

/-! # From a polynomial obstruction to the lower bound for rooted powers -/

open SimpleGraph Function Filter Asymptotics MvPolynomial
namespace Erdos571.Lower

def KernelStatement : Prop :=
  ∀ (S A V L : Type) [Fintype S] [Fintype A] [Fintype V] [Fintype L]
    (n p : ℕ) [Fact p.Prime], n*n < p →
    Fintype.card V * (Fintype.card S + Fintype.card A) + 1 <
        n * Fintype.card A + Fintype.card L →
    ∃ D : ℕ, ∀ (K : Type) [Field K] [Fintype K] [Algebra (ZMod p) K], D < Fintype.card K →
      ∃ (f : ((S ⊕ A) → K) → (S → K) → A → K) (Q : MvPolynomial L K),
        Q ≠ 0 ∧ Q.totalDegree ≤ D ∧ ∀ (g : V → (S ⊕ A) → K) (src dst : Fin n → V),
        Function.Injective (fun i ↦ (g (src i), fun s ↦ g (dst i) (.inl s))) →
        (∀ i a, f (g (src i)) (fun s ↦ g (dst i) (.inl s)) a = g (dst i) (.inr a)) →
        ∀ sel : L → V × (S ⊕ A), MvPolynomial.eval (fun l ↦ g (sel l).1 (sel l).2) Q = 0

theorem power_lower_of_kernel (ker : KernelStatement)
    {R U : Type} [Finite R] [Finite U] (T : SimpleGraph (R ⊕ U))
    (hr : ∀ r s : R, ¬ T.Adj (.inl r) (.inl s)) (u0 : U)
    (hab : Nat.card U ≤ Nat.card T.edgeSet) :
    ∃ t0 : ℕ, ∀ t : ℕ, t0 ≤ t →
      (fun n : ℕ ↦ (n:ℝ)^(2 - (Nat.card U:ℝ) / Nat.card T.edgeSet)) =O[atTop]
      (fun n : ℕ ↦ (extremalNumber n (rootedPower T (Fin t)):ℝ)) := by
  classical
  let := Fintype.ofFinite R
  let := Fintype.ofFinite U
  let a := Fintype.card U
  let b := Fintype.card T.edgeSet
  let r := Fintype.card R
  have hab' : a ≤ b := by simpa [a,b,Nat.card_eq_fintype_card] using hab
  have hb : 0 < b := lt_of_lt_of_le (Fintype.card_pos_iff.mpr ⟨u0⟩) hab'
  let s := b - a
  have hsa : s+a=b := Nat.sub_add_cancel hab'
  let S := Fin s
  let A := Fin a
  let l := r*b+2
  let V := PowV R U (Fin l)
  let L := Fin l
  let n := l*b
  have hdim : Fintype.card V * (Fintype.card S + Fintype.card A) + 1 < n * Fintype.card A + Fintype.card L := by
    simp only [V, PowV, L, S,A, Fintype.card_sum, Fintype.card_prod,Fintype.card_fin,hsa]
    change (r + l*a)*b + 1 < l*b*a + l
    nlinarith only [show r*b+1 < l by dsimp [l]; omega]
  obtain ⟨p,hp0,hp⟩ := Nat.exists_infinite_primes (n*n+1)
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨D, hD⟩ := ker S A V L n p (by omega) hdim
  use l*(2*D^b+1)
  intro t ht
  have heq : 2 - (Nat.card U:ℝ)/Nat.card T.edgeSet = ((b+s:ℕ):ℝ)/b := by
    simp only [Nat.card_eq_fintype_card]
    change 2 - (a:ℝ)/b = ((b+s:ℕ):ℝ)/b
    have hreal : (s:ℝ)+(a:ℝ)=(b:ℝ) := by exact_mod_cast hsa
    have hpos : (b:ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    linarith
  simp_rw [heq]
  apply lower_from_field_hosts (p:=p) _ _ s hp.one_lt hb
  filter_upwards [eventually_ge_atTop (D+1)] with m hm
  let K := GaloisField p m
  let := Fintype.ofFinite K
  have hK : Fintype.card K = p^m := (Nat.card_eq_fintype_card.symm.trans (GaloisField.card p m (by omega)))
  have hDK : D < Fintype.card K := hK ▸ (show D < p^m from by
    have hh := Nat.lt_pow_self (n:=m) hp.one_lt
    omega)
  obtain ⟨f, Q, hQ, hQD, hvan⟩ := hD K hDK
  suffices hfree : (rootedPower T (Fin t)).Free (funcHost f) by
    have hh := card_edgeFinset_le_extremalNumber hfree
    have hH := card_funcHost (S:=S) (A:=A) (K:=K) f
    have hV := card_hostV (S:=S) (A:=A) (K:=K)
    simp only [← SimpleGraph.card_edgeSet, ← Nat.card_eq_fintype_card] at hH hV hh
    rw [hH,hV] at hh
    simpa only [S,A,Nat.card_fin,GaloisField.card p m (by omega : m ≠ 0),K,hsa] using hh
  rintro ⟨c⟩
  let point (i : Fin t) : HostV S A K := c (.inr (i,u0))
  have hpoint : Injective point := by
    intro i j hh
    simpa [point,c.injective.eq_iff] using c.injective hh
  have hgrid : Fintype.card L*(2*D^Fintype.card (S⊕A)+1) ≤ Fintype.card (Fin t) := by simpa [S,A,L,hsa] using ht
  obtain ⟨e,j,heval⟩ := exists_petal_choice Q hQ D hQD hgrid (hostSide ∘ point) (hostCoord ∘ point)
    (hostCoord_side_injective.comp hpoint)
  let c' := c.comp (rootedPowerCopy T e)
  let g : V → (S⊕A) → K := hostCoord ∘ c'
  obtain ⟨src,dst,hinj,happly⟩ := petal_constraints T hr c'
  let idx : Fin n ≃ (Fin l × T.edgeSet) :=
    (Fintype.equivFinOfCardEq (by simp [n,b])).symm
  let q : L → V × (S⊕A) := fun i ↦ (Sum.inr (i,u0), j i)
  exact heval (hvan g (src ∘ idx) (dst ∘ idx) (hinj.comp idx.injective)
    (fun i a ↦ happly _ a) q)

end Erdos571.Lower
