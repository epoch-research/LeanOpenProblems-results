import Submission.PacketBridge
import Submission.PacketScalarExtension
import Submission.PlaceContact
import Submission.JetTCInterface

/-! # From a split packet bound to the function-field contact test

Rescale the vertical coordinate over the original field, then split the exceptional
polynomial. The ramification index multiplies both the separation threshold and the
contact orders; its inverse is the coefficient of the Euler derivative in the chart.
-/

namespace Erdos104.PacketField
open Filter Polynomial SlopeCertificate JetInterpolation PacketScalarExtension
open scoped Topology Polynomial.Bivariate

universe u

private lemma degree_budget {K : Type*} [Field K] (P : K[X][Y]) {a b : ℕ}
    (hw : wdeg P ≤ a) (hu : P.natDegree ≤ b) :
    (1 + P.natDegree * (wdeg P + P.natDegree + 1)) * ((exception P).natDegree + 1) ≤
      ((b+1)*(4*b+2))*(a+b+1)^2 := by
  have hE := (exceptional_degree P).trans (show (4*P.natDegree+1)*wdeg P ≤ (4*b+1)*a by gcongr)
  have h₁ : 1 + P.natDegree * (wdeg P + P.natDegree + 1) ≤ (b+1)*(a+b+1) := calc
    _ ≤ 1 + b*(a+b+1) := by gcongr
    _ ≤ _ := by rw [Nat.add_mul, one_mul]; omega
  have h₂ : (exception P).natDegree + 1 ≤ (4*b+2)*(a+b+1) := calc
    _ ≤ (4*b+1)*a + 1 := Nat.add_le_add_right hE 1
    _ ≤ (4*b+1)*(a+b+1) + (a+b+1) := by gcongr <;> omega
    _ = _ := by ring
  calc
    _ ≤ ((b+1)*(a+b+1))*((4*b+2)*(a+b+1)) := Nat.mul_le_mul h₁ h₂
    _ = _ := by ring

/-- A split bound for fields of meromorphic germs implies the packet test at every
place of `F`. Irreducibility is used only before passing to the splitting field. -/
theorem of_split {F : Type u} [Field F] [Algebra ℂ F] (hF : TauCeti.IsFunctionField ℂ F)
    (hpack : ∀ (K : Type u) [Field K], PacketBridge.SplitBound K F) (b : ℕ) :
    JetInterpolation.TC.PacketTest ℂ F b ((b+1)*(4*b+2)) := by
  classical
  intro v π D hπ hDπ a h Q Z _ hQ hw0 hw hu0 hu hsep htest
  have hπ0 : π ≠ 0 := by rintro rfl; simp at hπ
  have hD : D ≠ 0 := fun h0 => hDπ (by simp [h0])
  let lam := π / D π
  have hl : lam ≠ 0 := div_ne_zero hπ0 hDπ
  let P₀ := EulerScale.eqn Q lam
  have h₀u : P₀.natDegree = Q.natDegree := EulerScale.natDegree Q hl
  have h₀w : wdeg P₀ = wdeg Q := EulerScale.swap_degree Q hl
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap ℂ F).injective
  have hE : exception P₀ ≠ 0 := exceptional_ne (P := P₀) (EulerScale.irreducible hQ hl)
    (by rw [h₀u]; exact hu0.ne') (by rw [h₀w]; exact hw0.ne')
  let L := (exception P₀).SplittingField
  let i := algebraMap F L
  let P := bmap i P₀
  have hPu : P.natDegree = Q.natDegree := (natDegree_bmap i P₀).trans h₀u
  have hPw : wdeg P = wdeg Q := (wdeg_bmap i P₀).trans h₀w
  have hEP : exception P ≠ 0 := by
    rw [show exception P = (exception P₀).map i from exception_bmap i P₀]
    exact Polynomial.map_ne_zero hE
  obtain ⟨w, e, m, he, hram, _, hEuler, hslope, _⟩ :=
    PlaceSplit.packet_model hF v π hπ D hD (exception P₀) hE
  let M : GermPolynomial.Lift (𝓝[≠] (0:ℂ)) L ℂ := ⟨m.hom, m.rep, fun x => (m.rel x).symm⟩
  have heZ : 0 < (e:ℤ) := by exact_mod_cast he
  have heC : (e:ℂ) ≠ 0 := by exact_mod_cast he.ne'
  choose partner hne _ hdepth hwit using fun s hs => (htest s hs).2.2.2
  let n (s : F) : ℤ := if hs : s ∈ Z then v.ord (partner s hs - s) else 0
  refine le_trans ?_ (degree_budget P (hPw.le.trans hw) (hPu.le.trans hu))
  refine hpack L M m.mero P (hPu.symm ▸ hu0.ne') hEP (splitting_exception P₀) Z i
    (fun s => i (lam * D s)) (fun s => i (slope Q lam s (D s))) (e:ℂ)⁻¹
    ((e:ℤ)*h) (fun s => (e:ℤ)*n s) (inv_ne_zero heC) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    exact euler_mark i Q hl s (D s) (htest s hs).2.1
  · intro s _
    filter_upwards [hEuler s] with t ht
    exact ht.trans (by rw [div_eq_mul_inv, mul_comm t (e:ℂ)⁻¹])
  · intro s hs
    have H := hslope (partner s hs - s) (sub_ne_zero.mpr (hne s hs)) (slope Q lam s (D s))
      (by simpa only [mul_div_assoc] using hwit s hs)
    simpa only [n, dif_pos hs, Int.cast_mul, Int.cast_natCast, inv_mul_cancel_left₀ heC] using H
  · intro s hs
    apply mul_le_mul_of_nonneg_left _ heZ.le
    simp only [n, dif_pos hs]
    have := hdepth s hs
    omega
  · intro s hs t ht hst
    have hn : i (s-t) ≠ 0 := by simpa using i.injective.ne (sub_ne_zero.mpr hst)
    calc
      _ = meromorphicOrderAt (m.rep (i (s-t))) 0 := by
        rw [map_sub]; exact (meromorphicOrderAt_congr (m.rep_sub (i s) (i t))).symm
      _ = (w.ord (i (s-t)) : WithTop ℤ) := m.ord hn
      _ < _ := by
        rw [hram, WithTop.coe_lt_coe]
        exact mul_lt_mul_of_pos_left (hsep s hs t ht hst) heZ

end Erdos104.PacketField
