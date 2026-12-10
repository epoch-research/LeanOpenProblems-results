import Submission.E773.FromTriads
import Submission.E773.CrossRect

/-!
# Absolute-parameter adapter for the signed cross rectangle

A first-rectangle absolute loss `R` gives relative density `1/(4R)`.
After a second rectangle at relative density `(1/(4R))^4/4`, both its edge
count and the first graph's surviving row degrees have absolute cost at most
`8R(4R)^4`. The radius for the square-difference cross uses only `8Y²R/N`.
-/
noncomputable section
namespace E773.FromTriadsCross
open Finset FromTriads

/-- The absolute loss for both the second rectangle and its original row degree. -/
def crossCost (K : ℕ) : ℕ := 8 * cost K * (4 * cost K)^4

lemma crossCost_eq (K : ℕ) : crossCost K = 2048 * (cost K)^5 := by unfold crossCost; ring

/-- A monomial in the original input, with no hidden graph parameters. -/
lemma crossCost_poly (K : ℕ) : crossCost K = 2^236 * K^65 := by
  rw [crossCost_eq, cost_eq]; ring

lemma crossCost_pos {K : ℕ} (hK : 1 ≤ K) : 0 < crossCost K := by
  rw [crossCost_eq]; have := cost_pos hK; positivity

/-- Solver for a `δ⁴/4` fraction, with the endpoint's chosen `δ = 1/(4R)`. -/
private lemma fraction_nat {R x y : ℕ} (hR : 0 < R)
    (h : (1/(4*(R:ℝ)))^4/4*x ≤ y) : x ≤ (4*(4*R)^4)*y := by
  have hp : 0 < (R:ℝ) := by exact_mod_cast hR
  have h' : (x:ℝ)/(4*(4*R)^4) ≤ y := by
    convert h using 1; ring
  exact_mod_cast (by simpa only [mul_comm (y:ℝ)] using
    (div_le_iff₀ (by positivity)).mp h' : (x:ℝ) ≤ (4*(4*R)^4)*y)

/-- The number of host columns cannot be too small, even if `S` is not a full interval. -/
private lemma column_mass {Y R : ℕ} {M S : Finset ℤ} {E : Finset (ℤ × ℤ)}
    (hY : 1 ≤ Y) (hM : M ⊆ Icc (0:ℤ) Y) (hE : E ⊆ M ×ˢ S) (hd : Y^2 ≤ R*E.card) :
    Y ≤ (2*R)*S.card := by
  have hac : E.card ≤ M.card*S.card := by simpa only [card_product] using card_le_card hE
  apply Nat.le_of_mul_le_mul_left (c:=Y) _ hY
  calc
    Y*Y = Y^2 := by ring
    _ ≤ R*E.card := hd
    _ ≤ R*((2*Y)*S.card) := Nat.mul_le_mul_left _ (hac.trans (Nat.mul_le_mul_right _ (card_box hY hM)))
    _ = Y*((2*R)*S.card) := by ring

private lemma scale_edges {Y K : ℕ} {M S : Finset ℤ} {T E : Finset (ℤ × ℤ)}
    (hK : 1 ≤ K) (hE : E ⊆ M ×ˢ S) (hd : Y^2 ≤ cost K*E.card)
    (hT : (1/(4*(cost K:ℝ)))^4/4*(M.card:ℝ)*S.card ≤ T.card) : Y^2 ≤ crossCost K*T.card := by
  have hfrac := fraction_nat (x:=M.card*S.card) (cost_pos hK)
    (by simpa only [Nat.cast_mul, mul_assoc] using hT :
      (1/(4*(cost K:ℝ)))^4/4*(M.card*S.card:ℕ) ≤ (T.card:ℝ))
  have hamb : E.card ≤ M.card*S.card := by simpa only [card_product] using card_le_card hE
  calc
    Y^2 ≤ cost K*((4*(4*cost K)^4)*T.card) := hd.trans (Nat.mul_le_mul_left _ (hamb.trans hfrac))
    _ ≤ (2 : ℕ)*(cost K*((4*(4*cost K)^4)*T.card)) := Nat.le_mul_of_pos_left _ (by decide)
    _ = _ := by unfold crossCost; ring

private lemma scale_degree {Y K v : ℕ} {M S : Finset ℤ} {E : Finset (ℤ × ℤ)}
    (hY : 1 ≤ Y) (hK : 1 ≤ K) (hM : M ⊆ Icc (0:ℤ) Y) (hE : E ⊆ M ×ˢ S)
    (hd : Y^2 ≤ cost K*E.card) (hv : (1/(4*(cost K:ℝ)))^4/4*S.card ≤ v) : Y ≤ crossCost K*v := by
  have hc := column_mass hY hM hE hd
  have hf := fraction_nat (cost_pos hK) hv
  calc
    Y ≤ (2*cost K)*((4*(4*cost K)^4)*v) := hc.trans (Nat.mul_le_mul_left _ hf)
    _ = _ := by unfold crossCost; ring

private lemma abs_sq_le {Y : ℕ} {x : ℤ} (hx : x ∈ Icc (0:ℤ) Y) : |x^2| ≤ (Y:ℤ)^2 := by
  rcases mem_Icc.mp hx with ⟨hx0,hx'⟩
  rw [abs_of_nonneg (sq_nonneg x)]
  exact pow_le_pow_left₀ hx0 hx' 2

/-- A second rectangle of `E` with large **original `E`-row degree**, and actual fixed
`A` and `D` in the cross estimate. Nothing here asserts a large `T`-row degree. -/
abbrev Anchored (Y K : ℕ) (M S : Finset ℤ) (E : Finset (ℤ × ℤ)) (A D : ℤ → ℝ) : Prop :=
  ∃ m₀ ∈ M, ∃ n₀ ∈ S, ∃ T ⊆ E, Y^2 ≤ crossCost K*T.card ∧
    ∀ m n, (m,n) ∈ T → TwoFreq.corners E m m₀ n n₀ ∧
      Y ≤ crossCost K * (S.filter (fun j => (m,j) ∈ E)).card ∧
      AlmostInt (8*(Y:ℝ)^2*((cost K:ℝ)/rootN Y))
        (((n:ℝ)^2-(n₀:ℝ)^2)*(A m-A m₀) - ((m:ℝ)^2-(m₀:ℝ)^2)*(D n-D n₀))

/-- The anchored graph retains all four original separated corners and the separated readings
on the entire pre-anchored subgraph, using the very same maps in the cross equation. -/
abbrev Crossed (Y K : ℕ) (M S : Finset ℤ) (G : Finset (ℤ × ℤ)) (u : ℤ → ℤ → ℝ) : Prop :=
  ∃ E ⊆ G, Y^2 ≤ cost K * E.card ∧ ∃ A B C D : ℤ → ℝ,
    (∀ m n, (m,n) ∈ E → AlmostInt ((cost K:ℝ)/rootN Y) ((m:ℝ)^2*u m n-A m-B n) ∧
      AlmostInt ((cost K:ℝ)/rootN Y) ((n:ℝ)^2*u m n-C m-D n)) ∧ Anchored Y K M S E A D

/-- Actual `CrossRect.cross` call for fixed inputs: there is no re-selection of `E` or of
any separated coordinates. All densities and error numerators are discharged here. -/
theorem of_reads {Y K : ℕ} {M S : Finset ℤ} {E : Finset (ℤ × ℤ)}
    (hY : 1 ≤ Y) (hK : 1 ≤ K) (hM : M ⊆ Icc (0:ℤ) Y) (hS : S ⊆ Icc (0:ℤ) Y)
    (hES : E ⊆ M ×ˢ S) (hd : Y^2 ≤ cost K*E.card)
    (u : ℤ → ℤ → ℝ) (A B C D : ℤ → ℝ)
    (hsep : ∀ m n, (m,n) ∈ E → AlmostInt ((cost K:ℝ)/rootN Y) ((m:ℝ)^2*u m n-A m-B n) ∧
      AlmostInt ((cost K:ℝ)/rootN Y) ((n:ℝ)^2*u m n-C m-D n)) : Anchored Y K M S E A D := by
  obtain ⟨hmne,hsne⟩ := nonempty_sides hY hES hd
  have hmpos : (0:ℝ) < M.card := by exact_mod_cast hmne.card_pos
  have hspos : (0:ℝ) < S.card := by exact_mod_cast hsne.card_pos
  have hR : 0 < cost K := cost_pos hK
  have hδ := (le_div_iff₀ (mul_pos hmpos hspos)).mp (density_le_ratio hY hR hM hS hES hd)
  have hcoef (x : ℤ) (hx : x ∈ Icc (0:ℤ) Y) : |((x^2 : ℤ):ℝ)| ≤ (Y:ℝ)^2 := by
    exact_mod_cast abs_sq_le hx
  obtain ⟨m₀,hm₀,n₀,hn₀,T,hTE,ht,hT⟩ := CrossRect.cross M S E hmne hsne hES
    (by positivity : 0 < 1/(4*(cost K:ℝ))) (by simpa only [mul_assoc] using hδ)
    (fun m => m^2) (fun n => n^2) u A B C D (by positivity : 0 ≤ (cost K:ℝ)/rootN Y)
    (fun m hm => hcoef m (hM hm)) (fun n hn => hcoef n (hS hn))
    (fun m n he => by simpa only [Int.cast_pow] using (hsep m n he).1)
    (fun m n he => by simpa only [Int.cast_pow] using (hsep m n he).2)
  refine ⟨m₀,hm₀,n₀,hn₀,T,hTE,scale_edges hK hES hd ht,?_⟩
  intro m n he
  obtain ⟨hcorn,hdeg,hcross⟩ := hT m n he
  refine ⟨hcorn,scale_degree hY hK hM hES hd ?_,?_⟩
  · rw [CrossRect.degree_eq hES m] at hdeg
    -- The generic degree lemma uses classical membership on its abstract vertex types.
    convert hdeg using 4
  · simpa only [Int.cast_pow] using hcross

/-- Pass from the actual first-rectangle output to an anchored subgraph while retaining
its witnesses, sharp separation radius, original-edge membership, and dense original rows. -/
theorem of_squares {Y K : ℕ} {M S : Finset ℤ} {G : Finset (ℤ × ℤ)} {u : ℤ → ℤ → ℝ}
    (hY : 1 ≤ Y) (hK : 1 ≤ K) (hM : M ⊆ Icc (0:ℤ) Y) (hS : S ⊆ Icc (0:ℤ) Y)
    (hG : G ⊆ M ×ˢ S) (hsq : Squares Y K G u) : Crossed Y K M S G u := by
  obtain ⟨E,hEG,hd,A,B,C,D,hsep⟩ := hsq
  exact ⟨E,hEG,hd,A,B,C,D,hsep,of_reads hY hK hM hS (Subset.trans hEG hG) hd u A B C D hsep⟩

/-- End-to-end cross rectangle with the hypotheses of `FromTriads.of_split`. -/
theorem of_split {Y K : ℕ} {M S : Finset ℤ} {G : Finset (ℤ × ℤ)}
    (hY : 1 ≤ Y) (hK : 1 ≤ K) (hM : M ⊆ Icc (0:ℤ) Y) (hS : S ⊆ Icc (0:ℤ) Y)
    (hG : G ⊆ M ×ˢ S) (hd : Y^2 ≤ K*G.card) {fp fm : Wave}
    (hfp : Supported Y fp) (hfm : Supported Y fm) (hup : UnitBound fp) (hum : UnitBound fm)
    (Hp Hm Kp Km : ℤ → ℤ)
    (hKp : ∀ n ∈ S, |Kp n| ≤ 8*(rootN Y:ℤ)) (hKm : ∀ n ∈ S, |Km n| ≤ 8*(rootN Y:ℤ))
    (u : ℤ → ℤ → ℝ)
    (hp : ∀ m n, (m,n) ∈ G → 1/(K:ℝ) ≤ ‖WigCut.W Y fp (Hp m + Kp n) (tp u m n)‖)
    (hm : ∀ m n, (m,n) ∈ G → 1/(K:ℝ) ≤ ‖WigCut.W Y fm (Hm m + Km n) (tm u m n)‖) :
    Crossed Y K M S G u :=
  of_squares hY hK hM hS hG (FromTriads.of_split hY hK hM hS hG hd hfp hfm hup hum
    Hp Hm Kp Km hKp hKm u hp hm)

/-- End-to-end cross rectangle with the hypotheses of `FromTriads.of_actual`. -/
theorem of_actual {Y K : ℕ} {M S : Finset ℤ} {G : Finset (ℤ × ℤ)}
    (hY : 1 ≤ Y) (hK : 1 ≤ K) (hM : M ⊆ Icc (0:ℤ) Y) (hS : S ⊆ Icc (0:ℤ) Y)
    (hG : G ⊆ M ×ˢ S) (hd : Y^2 ≤ K*G.card) {fp fm : Wave}
    (hfp : Supported Y fp) (hfm : Supported Y fm) (hup : UnitBound fp) (hum : UnitBound fm)
    {d σp σm : ℤ} (hd' : |d| ≤ 8*(gapH Y:ℤ)) (hσp : |σp| ≤ 1) (hσm : |σm| ≤ 1)
    (u : ℤ → ℤ → ℝ)
    (hp : ∀ m n, (m,n) ∈ G → 1/(K:ℝ) ≤ ‖WigCut.W Y fp (σp*(m^2+n^2)*d) (tp u m n)‖)
    (hm : ∀ m n, (m,n) ∈ G → 1/(K:ℝ) ≤ ‖WigCut.W Y fm (σm*(m^2-n^2)*d) (tm u m n)‖) :
    Crossed Y K M S G u :=
  of_squares hY hK hM hS hG (FromTriads.of_actual hY hK hM hS hG hd hfp hfm hup hum
    hd' hσp hσm u hp hm)

/-- End-to-end cross rectangle with the hypotheses of `FromTriads.of_negative`. -/
theorem of_negative {Y K : ℕ} {M S : Finset ℤ} {G : Finset (ℤ × ℤ)}
    (hY : 1 ≤ Y) (hK : 1 ≤ K) (hM : M ⊆ Icc (0:ℤ) Y) (hS : S ⊆ Icc (0:ℤ) Y)
    (hG : G ⊆ M ×ˢ S) (hd : Y^2 ≤ K*G.card) {fp fm : Wave}
    (hfp : Supported Y fp) (hfm : Supported Y fm) (hup : UnitBound fp) (hum : UnitBound fm)
    {d σp σm : ℤ} (hd' : |d| ≤ 8*(gapH Y:ℤ)) (hσp : |σp| ≤ 1) (hσm : |σm| ≤ 1)
    (u : ℤ → ℤ → ℝ)
    (hp : ∀ m n, (m,n) ∈ G → 1/(K:ℝ) ≤ ‖WigCut.W Y fp (σp*(m^2+n^2)*d) (-tp u m n)‖)
    (hm : ∀ m n, (m,n) ∈ G → 1/(K:ℝ) ≤ ‖WigCut.W Y fm (σm*(m^2-n^2)*d) (-tm u m n)‖) :
    Crossed Y K M S G u :=
  of_squares hY hK hM hS hG (FromTriads.of_negative hY hK hM hS hG hd hfp hfm hup hum
    hd' hσp hσm u hp hm)

/-- End-to-end cross rectangle with the hypotheses of `FromTriads.of_odd_chart`. -/
theorem of_odd_chart {Y K : ℕ} {M S : Finset ℤ} {G : Finset (ℤ × ℤ)}
    (hY : 1 ≤ Y) (hK : 1 ≤ K) (hM : M ⊆ Icc (0:ℤ) Y) (hS : S ⊆ Icc (0:ℤ) Y)
    (hG : G ⊆ M ×ˢ S) (hd : Y^2 ≤ K*G.card) {fp fm : Wave}
    (hfp : Supported Y fp) (hfm : Supported Y fm) (hup : UnitBound fp) (hum : UnitBound fm)
    {d : ℤ} (hd' : |d| ≤ 8*(gapH Y:ℤ)) (hodd : ∀ m n, (m,n) ∈ G → Odd m ∧ Odd n)
    (u : ℤ → ℤ → ℝ)
    (hp : ∀ m n, (m,n) ∈ G → 1/(K:ℝ) ≤ ‖WigCut.W Y fp ((m^2+n^2)*d)
      ((-((m^2+n^2)/2) : ℤ) * u m n)‖)
    (hm : ∀ m n, (m,n) ∈ G → 1/(K:ℝ) ≤ ‖WigCut.W Y fm ((n^2-m^2)*d)
      ((-((m^2-n^2)/2) : ℤ) * u m n)‖) : Crossed Y K M S G u :=
  of_squares hY hK hM hS hG (FromTriads.of_odd_chart hY hK hM hS hG hd hfp hfm hup hum
    hd' hodd u hp hm)

end E773.FromTriadsCross
