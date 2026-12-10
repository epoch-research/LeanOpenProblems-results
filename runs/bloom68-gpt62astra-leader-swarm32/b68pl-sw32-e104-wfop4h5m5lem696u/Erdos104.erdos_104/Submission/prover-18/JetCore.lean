import Submission.JetFactor

/-! # Quantitative reduction of a high-chord family to one ODE packet test -/

open Polynomial Finset
open scoped Polynomial.Bivariate WithZero

namespace Erdos104.JetInterpolation
namespace HighContacts

variable {F k V I J : Type*} [Field F] [Field k] [Algebra k F]
variable {S : PoleResidues k F V} {A : PlaceSystem S} {a b K P H G : ℕ} {x y : I → F}

/-- Actual secant and slope data attached to the marked pairs. In applications
`lam_v` is the ratio of the Euler derivation to the ordinary global derivation. -/
structure EulerData (C : HighContacts (J := J) A x y b K P) where
  lam : V → F
  regular : ∀ j ∈ C.marks, A.val (C.place j) (lam (C.place j)) ≤ 1
  distinct : ∀ j ∈ C.marks, x (C.r j) - x (C.l j) ≠ 0
  raw_bound : ∀ j ∈ C.marks, A.val (C.place j) (rawSec (x (C.l j)) (y (C.l j)) (x (C.r j)) (y (C.r j))) ≤ WithZero.exp (C.ramp j : ℤ)
  unit_sec : ∀ j ∈ C.marks, A.val (C.place j) (lam (C.place j)*rawSec (x (C.l j)) (y (C.l j)) (x (C.r j)) (y (C.r j)))=1

/-- Requirements at one endpoint used by the archimedean packet argument;
`deltaPhi` is exactly the difference of the algebraic and actual Euler secants. -/
def Witness (C : HighContacts (J := J) A x y b K P) (D : EulerData C) (Q : F[X][Y]) (j : J) :=
    Simple Q (x (C.l j)) (y (C.l j)) ∧ dxEval Q (x (C.l j)) (y (C.l j)) ≠ 0 ∧
    A.val (C.place j) (slope Q (D.lam <| C.place j) (x (C.l j)) (y (C.l j)) -
      D.lam (C.place j)*rawSec (x (C.l j)) (y (C.l j)) (x (C.r j)) (y (C.r j))) < 1

open scoped Classical in
/-- Fundamental pair of inequalities for high contacts. All coefficient and
non-simple-root costs are already incorporated in `cost`. The caller only needs
the genuine mixed packet bound, in the form of `oracle` for arbitrary subfamilies. -/
theorem reduction [Fintype I] [Infinite V] [CharZero F] (C : HighContacts (J := J) A x y b K P) (U : EulerData C)
    (hx : ∀ i, mass V (S.pole (x i)) ≤ H) (hy : ∀ i, mass V (S.pole (y i)) ≤ G)
    (hinj : Function.Injective x) (hb : 0 < b) (W : Finset I) (hk : 2*W.card ≤ (a+1)*(b+1))
    {E₀ Δ : V →₀ ℕ} (hd : 0 < mass V Δ)
    (bank : ∀ l : ℕ, mass V Δ*(l+1) ≤ Module.finrank k (S.bounded (E₀+l•Δ)))
    (d Amax : ℕ) (hmin : ∀ i : I, d ≤ (C.marks.filter fun j => C.r j=i).card)
    (oracle : ∀ Q : F[X][Y], Irreducible Q → 0 < (Bivariate.swap Q).natDegree → (Bivariate.swap Q).natDegree ≤ a →
        0 < Q.natDegree → Q.natDegree ≤ b → ∀ T ⊆ C.marks, (∀ j ∈ T, Witness C U Q j) → T.card^2 ≤ Amax) :
    let cost := K * (4*mass V E₀ + 3*(a*H) + 3*(b*G) + 2)*Fintype.card I
    ∃ M L : ℕ, d*W.card ≤ cost + P*(M*W.card) ∧
      d*M ≤ (b+2)*cost + P*(a*a) + (b*b)*L ∧ L^2 ≤ Amax := by
  classical
  obtain ⟨M,hM,B,hB,hCount,E,hE,Q,hQ,hQr⟩ := C.sample_ladder hx hy hinj hb W hk hd bank d hmin
  obtain ⟨B',hB',hCount',hGood⟩ := C.taylor_witnesses hQ hx hy B hB U.lam
    (fun j hj => U.regular j (hB hj)) hQr (fun j hj => U.distinct j (hB hj)) (fun j hj => U.raw_bound j (hB hj))
  let cost := K*(4*mass V E₀+3*(a*H)+3*(b*G)+2)*Fintype.card I
  have hcost : K*(2*mass V E+a*H+b*G)*Fintype.card I ≤ cost :=
    Nat.mul_le_mul_right _ <| Nat.mul_le_mul_left _ <| by omega
  have hcnt' : d*M ≤ (b+2)*cost + P*(a*a) + b*B'.card := calc
    _ ≤ 2*cost+P*(a*a)+b*B.card := hCount
    _ ≤ 2*cost+P*(a*a)+b*(B'.card+cost) := by gcongr; exact hCount'.trans (Nat.add_le_add_left hcost _)
    _ = _ := by ring
  rcases B'.eq_empty_or_nonempty with h₀ | hn
  · exact ⟨M,0,hM,by simpa [h₀,cost] using hcnt',by simp⟩
  have hroot (j) (hj:j ∈ B') : Simple Q (x (C.l j)) (y (C.l j)) := hQr j (hB' hj) _ (mem_insert_self ..)
  obtain ⟨R,T,hT,hTcard,hIr,hDvd,hRD,hTrue⟩ := common_factor hn _ _ hroot
  have hne : Q≠0 := by intro hz; obtain ⟨j,hj⟩:=hn; exact (hroot j hj).2 (by simp [hz])
  have hdeg := (natDegree_le_of_dvd hDvd hne).trans hQ.degY
  have hswap := (natDegree_le_of_dvd (map_dvd Bivariate.swap hDvd) (show Bivariate.swap Q ≠ 0 from fun he => hne (Bivariate.swap.injective (he.trans (map_zero Bivariate.swap).symm)))).trans (swap_deg_iff.mpr hQ.degX)
  have hwit (j) (hj:j ∈ T) : Witness C U R j := by
    obtain ⟨hr,he⟩ := hTrue j hj
    have hu := hGood j (hT hj); rw [he] at hu
    refine ⟨hr,?_,hu⟩
    intro hz; have := U.unit_sec j (hB (hB' (hT hj))); simp [slope,hz,this] at hu
  obtain ⟨j,hj⟩ : T.Nonempty := card_pos.mp <| by
    by_contra! h; have := card_pos.mpr hn
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at hTcard; omega
  have hd' : B'.card ≤ b*T.card := hTcard.trans (Nat.mul_le_mul_right _ hQ.degY)
  refine ⟨M,T.card,hM,?_,oracle _ hIr (swap_deg_pos (hwit _ hj).2.1) hswap hRD hdeg T ((hT.trans hB').trans hB) hwit⟩
  rw [mul_assoc b b]; exact hcnt'.trans (Nat.add_le_add_left (Nat.mul_le_mul_left b hd') _)

end HighContacts
end Erdos104.JetInterpolation
