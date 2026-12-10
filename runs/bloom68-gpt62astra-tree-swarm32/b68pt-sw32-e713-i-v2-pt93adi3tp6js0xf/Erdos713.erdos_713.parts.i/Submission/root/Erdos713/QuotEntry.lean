import Submission.Erdos713.ClusterEntry
import Submission.Erdos713.RoundRect
import Submission.Erdos713.QuotScale

/-! Near equality in the strict link book bound forces a near-plane quotient and
dense rectangles in the original graph. -/
open Finset SimpleGraph
open scoped BigOperators symmDiff
namespace Lac713.Stability
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [vdec : DecidableEq V]

private theorem cast_dist' (a b : ℕ) : (Nat.dist a b : ℝ) = |(a:ℝ)-b| := by
  rcases le_total a b with h|h
  · have h' : (a : ℝ) ≤ b := by exact_mod_cast h
    rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h, abs_of_nonpos (sub_nonpos.mpr h')]; ring
  · have h' : (b : ℝ) ≤ a := by exact_mod_cast h
    rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h, abs_of_nonneg (sub_nonneg.mpr h')]

lemma pairDev_eq_pairDefect (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) :
    pairDev G t = (pairDefect G t:ℝ) := by simp only [pairDev,pairDefect,Nat.cast_sum,cast_dist',qcCodeg,cn]

lemma edit_eq_rect (G W : SimpleGraph V) [dG : DecidableRel G.Adj] [dW : DecidableRel W.Adj] (x : V) :
    editNgh G W x = rectNGDiff G W x := by
  obtain rfl : Classical.decEq V = vdec := Subsingleton.elim _ _
  classical
  unfold rectNGDiff editNgh
  rw [show dG = Classical.decRel G.Adj from Subsingleton.elim _ _,
      show dW = Classical.decRel W.Adj from Subsingleton.elim _ _]
  symm; apply Finset.card_union_of_disjoint; exact disjoint_sdiff_sdiff

lemma rectDensity_mono {H G : SimpleGraph V} (h : H≤G) (S T : Finset V) :
    rectDensity H S T ≤ rectDensity G S T := by
  apply expect_le_expect fun x _ => expect_le_expect fun y _ => ?_
  by_cases hy : H.Adj x y
  · simp [rectAdj,hy,h hy]
  · simp only [rectAdj,if_neg hy]; split <;> norm_num

/-- Off-diagonal block density in terms of missing ordered adjacencies. -/
lemma rect_nonedges_le (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) {δ : ℝ}
    (h : 1-δ ≤ rectDensity G S T) :
    ((∑ x ∈ S, (T.filter (fun y => ¬G.Adj x y)).card : ℕ):ℝ) ≤ δ*S.card*T.card := by
  classical
  have he (x : V) : (((T.filter (fun y => ¬ G.Adj x y)).card : ℕ):ℝ) =
      ∑ y ∈ T, (1-rectAdj G x y) := by
    rw [Finset.card_filter, Nat.cast_sum]; apply Finset.sum_congr rfl
    intro y _; by_cases hy : G.Adj x y <;> simp [hy, rectAdj]
  have hmissing : ((∑ x ∈ S, (T.filter (fun y => ¬G.Adj x y)).card:ℕ):ℝ) =
      S.card*(T.card:ℝ)-S.card*(T.card*rectDensity G S T) := by
    simp only [Nat.cast_sum,he,Finset.sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
    rw [rectDensity, mul_expect, card_mul_expect]; simp only [card_mul_expect]
  rw [hmissing]
  linarith only [mul_le_mul_of_nonneg_left h (show (0:ℝ)≤S.card*T.card by positivity)]

/-- Finite entry theorem. Here `I` is a finset of pivots, hence the quotient's vertex type
is the finite subtype `I`; there is no ambient-type relabeling cost. -/
theorem quotient_of_links (G : SimpleGraph V) [DecidableRel G.Adj] {M q u t b L : ℕ}
    (e : ℝ) (heq : e=(M:ℝ)⁻¹) (hM : 10000≤M) (hq : M≤q) (hu : 0<u)
    (ht : t=M^20*u) (hn : Fintype.card V=t*q^2)
    (hL : 2*(b+1)+2≤L) (hq' : 2*L≤t*q)
    (hbook : ∀ x y, G.Adj x y → ¬∃ B : LinkBook G x y (b+1), B.Strict)
    (hbudget : (b:ℝ)+2≤2*(1+e^200)*t)
    (htail : (b:ℝ)/L ≤ e^200/2)
    (hlight : 1+2*(b:ℝ)+(2*b+2*b*L)*L ≤ e^200/2*Real.sqrt ((t:ℝ)*q))
    (hden : (1-e^200/2)*Fintype.card V*((t:ℝ)*q) ≤ degSum G) :
    ∃ I : Finset V, ∃ B : I→Finset V, ∃ Q : SimpleGraph I, ∃ _ : DecidableRel Q.Adj,
      (Pairwise fun i j => Disjoint (B i) (B j)) ∧
      (1-4*e)*(Fintype.card V:ℝ) ≤ ((univ.biUnion B).card:ℝ) ∧
      (∀ i, (1-16*e)*(t:ℝ) ≤ (B i).card) ∧ (∀ i, ((B i).card:ℝ) ≤ (1+64*e)*t) ∧
      QuotScaleResult Q q (1000*e) ∧
      (∀ i, (Q.degree i:ℝ) ≤ (1+640*e)*q) ∧
      ∀ i j, Q.Adj i j → 1-64*e ≤ rectDensity G (B i) (B j) := by
  obtain rfl : Classical.decEq V = vdec := Subsingleton.elim _ _
  classical
  have hmp : 0<M := by omega
  have hqp : 0<q := by omega
  have htp : 0<t := by rw [ht]; positivity
  have hMR : (10000:ℝ) ≤ M := by exact_mod_cast hM
  have hMRp : 0<(M:ℝ) := by exact_mod_cast hmp
  have he : 0<e := by rw [heq]; positivity
  have he' : e≤1/10000 := by rw [heq, inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hMR
  have hD : 0≤(t:ℝ)*q := by positivity
  have hnN : 0≤(Fintype.card V:ℝ) := by positivity
  have htr : 0<(t:ℝ) := by exact_mod_cast htp
  have hqr : 1≤(q:ℝ) := by exact_mod_cast hqp
  have heq' : 1≤e*(q:ℝ) := by
    rw [heq, ← div_eq_inv_mul]; exact (one_le_div₀ hMRp).mpr (by exact_mod_cast hq)
  obtain ⟨H,instH,hHG,hcap,hvol,hpair,I,B,hd,hcov,hlo,hhi,hdist⟩ :=
    clusters_of_links G e heq (by omega) hq hu ht hn hL hq' hbook hbudget htail hlight hden
  obtain rfl : Classical.decRel H.Adj = instH := Subsingleton.elim _ _
  let δ := 64*e
  let η := 1000*e
  have hd' (i j : I) (h : i≠j) : Disjoint (B i) (B j) := hd h
  let Q := rectQ H B δ
  let W := rectW Q B hd'
  have hW : IsCellBlowup Q B W := rectW_blowup Q B hd'
  have hd0 : 0<δ := by dsimp [δ]; positivity
  have hd1 : δ ≤ 1/2 := by dsimp [δ]; linarith only [he']
  have hηd : δ≤η := by dsimp [δ,η]; linarith only [he]
  have he12 : e^12 ≤ e := by
    simpa only [pow_one] using pow_le_pow_of_le_one he.le (show e≤1 by linarith) (show 1≤12 by decide)
  have heδ : e^12 ≤ δ := he12.trans (by dsimp [δ]; linarith)
  have hlδ (i : I) : (1-δ)*(t:ℝ) ≤ (B i).card := (mul_le_mul_of_nonneg_right
    (show 1-δ≤1-16*e by dsimp [δ]; linarith) htr.le).trans (hlo i)
  have hcovδ : (1-δ)*(Fintype.card V:ℝ) ≤ ((univ.biUnion B).card:ℝ) := (mul_le_mul_of_nonneg_right
    (show 1-δ≤1-4*e by dsimp [δ]; linarith) hnN).trans hcov
  have hcapδ (y : V) : (H.degree y:ℝ) ≤ (1+δ)*((t:ℝ)*q) :=
    (hcap y).trans (mul_le_mul_of_nonneg_right (add_le_add_right heδ _) hD)
  have hnear (i : I) (x : V) (hx : x∈B i) (z : V) (hz : z∈B i) :
      (((H.neighborFinset x) ∆ (H.neighborFinset z)).card:ℝ) ≤ δ^2*((t:ℝ)*q) :=
    (hdist i x hx z hz).trans (mul_le_mul_of_nonneg_right
      (show 16*e^2 ≤ δ^2 by dsimp [δ]; nlinarith only [sq_nonneg e]) hD)
  have hcv : rectCover B = univ.biUnion B := by ext x; simp
  obtain ⟨hedit,hqcap⟩ := rect_scaled_rounding H W B htr hqr hd0 hd1 hd' hlδ hhi (hcv ▸ hcovδ) hcapδ hnear hW
  have hQcap (i : I) : (Q.degree i:ℝ) ≤ (1+640*e)*q := by
    change ((rectQ H B δ).degree i:ℝ) ≤ _
    simpa only [δ, show 10*(64*e)=640*e by ring] using hqcap i
  have h2 (i : I) : Q.degree i ≤ 2*q := by
    exact_mod_cast ((hQcap i).trans (mul_le_mul_of_nonneg_right (show 1+640*e≤2 by linarith) (Nat.cast_nonneg (α:=ℝ) q)))
  have hLη (i : I) : (1-η)*(t:ℝ)≤(B i).card := (mul_le_mul_of_nonneg_right
    (sub_le_sub_left hηd 1) htr.le).trans (hlδ i)
  have hUη (i : I) : ((B i).card:ℝ)≤(1+η)*t := (hhi i).trans (mul_le_mul_of_nonneg_right
    (add_le_add_right hηd _) htr.le)
  have hco : (pairDefect H t:ℝ) ≤ η*(Fintype.card V:ℝ)^2*t := by
    rw [← pairDev_eq_pairDefect]; apply hpair.trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (show e≤η by dsimp [η]; linarith) (sq_nonneg _)) htr.le
  have hedit' : ((∑ x, editNgh H W x : ℕ):ℝ) ≤ η*(Fintype.card V:ℝ)*t*q := by
    simp_rw [edit_eq_rect]
    apply hedit.trans
    dsimp only [δ,η]
    have hbase := mul_le_mul_of_nonneg_right heq' (show 0≤(Fintype.card V:ℝ)*t by positivity)
    have hslack : 0 ≤ e*Fintype.card V*(t:ℝ)*q := by positivity
    linarith only [hbase,hslack]
  have hres := quotScale H W Q B q t η hqp htp (le_trans hd0.le hηd)
    (show η≤1/8 by dsimp [η]; linarith) hn hd hW hLη hUη
    ((mul_le_mul_of_nonneg_right (sub_le_sub_left hηd 1) hnN).trans hcovδ)
    (fun x => (hcapδ x).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (add_le_add_right hηd _) hD))
    (by rw [Nat.cast_sum]; rw [mul_assoc _ (t:ℝ) (q:ℝ)]
        apply le_trans _ hvol
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (sub_le_sub_left
          (heδ.trans hηd) 1) hnN) hD) hco h2 hedit'
  exact ⟨I,B,Q,Classical.decRel Q.Adj,hd,hcov,hlo,hhi,hres,hQcap,
    fun i j hij => hij.2.trans (rectDensity_mono hHG (B i) (B j))⟩

end Lac713.Stability
