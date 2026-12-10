import Submission.Erdos713.QuotCodeg

/-! Quantitative consequences of approximation by a disjoint-cell blowup. -/

namespace Lac713
open Finset SimpleGraph

/-- Ordered-pair L1 error in the common-neighbor counts, diagonal included. -/
noncomputable abbrev pairDefect {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℕ) : ℕ := ∑ x : V, ∑ z : V, Nat.dist (qcCodeg G x z) t

private lemma distReal (a b : ℕ) : (Nat.dist a b : ℝ) = |(a:ℝ)-b| := by
  rcases le_total a b with h|h
  · have h' : (a : ℝ) ≤ b := by exact_mod_cast h
    rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h, abs_of_nonpos (sub_nonpos.mpr h')]
    ring
  · have h' : (b : ℝ) ≤ a := by exact_mod_cast h
    rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h, abs_of_nonneg (sub_nonneg.mpr h')]

section Finite
variable {V : Type*} [Fintype V] [DecidableEq V] (G W : SimpleGraph V)
  [DecidableRel G.Adj] [DecidableRel W.Adj]

theorem degree_le_add_edit (x : V) : G.degree x ≤ W.degree x + editNgh G W x := by
  rw [← G.card_neighborFinset_eq_degree, ← W.card_neighborFinset_eq_degree, editNgh]
  have he := card_sdiff_add_card_inter (G.neighborFinset x) (W.neighborFinset x)
  have hs : (G.neighborFinset x ∩ W.neighborFinset x).card ≤ (W.neighborFinset x).card :=
    card_le_card inter_subset_right
  omega

theorem volume_le_add_edit :
    (∑ x, G.degree x) ≤ (∑ x, W.degree x) + ∑ x, editNgh G W x := by
  rw [← sum_add_distrib]
  exact sum_le_sum fun x _ => degree_le_add_edit G W x

theorem pairDefect_after_edit (t : ℕ) :
    pairDefect W t ≤ pairDefect G t + ∑ y, (G.degree y + W.degree y) * editNgh G W y := by
  have h (x z : V) : Nat.dist (qcCodeg W x z) t ≤
      Nat.dist (qcCodeg G x z) t + Nat.dist (qcCodeg G x z) (qcCodeg W x z) := by
    rw [Nat.dist_comm (qcCodeg G x z) (qcCodeg W x z), Nat.add_comm]
    exact Nat.dist.triangle_inequality _ _ _
  calc
    _ ≤ ∑ x, ∑ z, (Nat.dist (qcCodeg G x z) t + Nat.dist (qcCodeg G x z) (qcCodeg W x z)) :=
      sum_le_sum fun x _ => sum_le_sum fun z _ => h x z
    _ = pairDefect G t + (∑ x, ∑ z, Nat.dist (qcCodeg G x z) (qcCodeg W x z)) := by
      simp only [sum_add_distrib, pairDefect]
    _ ≤ _ := Nat.add_le_add_left (totalCodegEdit G W) _

/-- The sum of degree squares is within the codegree error of the square of the order. -/
theorem sqVolume_le_defect :
    (∑ i, G.degree i ^ 2) ≤ Fintype.card V ^ 2 + pairDefect G 1 := by
  have hs : (∑ i, ∑ k, qcCodeg G i k) = ∑ j, G.degree j ^ 2 := by
    simpa only [qcCodeg, sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_one, Nat.one_mul] using
      sum_common_weight G (fun _ => 1)
  rw [← hs]
  have h (n : ℕ) : n ≤ 1 + Nat.dist n 1 := by unfold Nat.dist; omega
  calc
    _ ≤ ∑ i : V, ∑ k : V, (1 + Nat.dist (qcCodeg G i k) 1) :=
      sum_le_sum fun _ _ => sum_le_sum fun _ _ => h _
    _ = _ := by simp [sum_add_distrib, pairDefect, nsmul_eq_mul, pow_two]

end Finite

section Cells
variable {I V : Type*} [Fintype I] [DecidableEq I] (Q : SimpleGraph I) [DecidableRel Q.Adj]
  [Fintype V] [DecidableEq V] (B : I → Finset V) (W : SimpleGraph V) [DecidableRel W.Adj]

/-- Vertices outside the covering cells carry no degree in the approximate blowup. -/
theorem degree_off_cells (hW : IsCellBlowup Q B W) (x : V) (hx : x ∉ univ.biUnion B) :
    W.degree x = 0 := by
  apply (W.degree_eq_zero_iff_notMem_support _).mpr
  intro hs
  obtain ⟨y,e⟩ := W.mem_support.mp hs
  obtain ⟨i,j,hi,hj,hij⟩ := (hW x y).mp e
  exact hx <| mem_biUnion.mpr ⟨i,mem_univ _,hi⟩

private lemma degree_le_cell_bound (hd : Pairwise fun i k => Disjoint (B i) (B k))
    (hW : IsCellBlowup Q B W) (A : ℝ) (ha : ∀ j, ((B j).card : ℝ) ≤ A)
    {i : I} {x : V} (hi : x ∈ B i) : (W.degree x : ℝ) ≤ A * Q.degree i := by
  rw [degree_of_cells Q B W hd hW hi, Nat.cast_sum]
  calc
    _ ≤ ∑ j ∈ Q.neighborFinset i, A := sum_le_sum fun j _ => ha j
    _ = _ := by simp [nsmul_eq_mul, mul_comm, Q.card_neighborFinset_eq_degree]

private lemma volume_le_cell_bound (hd : Pairwise fun i k => Disjoint (B i) (B k))
    (hW : IsCellBlowup Q B W) (A : ℝ) (hA : 0 ≤ A) (ha : ∀ j, ((B j).card : ℝ) ≤ A) :
    ((∑ x, W.degree x : ℕ) : ℝ) ≤ A^2 * (∑ i, Q.degree i : ℕ) := by
  push_cast
  calc
    _ = ∑ i, ∑ x ∈ B i, (W.degree x : ℝ) := by
      rw [← sum_biUnion (fun _ _ _ _ h => hd h)]
      symm
      apply Fintype.sum_subset
      intro x hx
      by_contra h
      simp [degree_off_cells Q B W hW x h] at hx
    _ ≤ ∑ i, ∑ x ∈ B i, A * (Q.degree i:ℝ) :=
      sum_le_sum fun _ _ => sum_le_sum fun _ hx => degree_le_cell_bound Q B W hd hW A ha hx
    _ = ∑ i, ((B i).card:ℝ) * (A * Q.degree i) := by simp [nsmul_eq_mul]
    _ ≤ ∑ i, A * (A * Q.degree i) := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (ha i) (mul_nonneg hA (Nat.cast_nonneg _))
    _ = _ := by rw [← mul_sum, ← mul_sum]; ring

end Cells

private lemma order_scale {m t q η : ℝ} (ht : 0 < t) (hη0 : 0 ≤ η) (hη : η ≤ 1/8)
    (hm : (1-η)*(t*q^2) ≤ m*((1+η)*t)) (hm' : m*((1-η)*t) ≤ t*q^2) :
    (1 - 2*η)*q^2 ≤ m ∧ m ≤ (1+2*η)*q^2 := by
  have epos : 0 < 1+η := by linarith
  have eneg : 0 < 1-η := by linarith
  have h1 : (1-η)*q^2 ≤ (1+η)*m := by
    apply le_of_mul_le_mul_left (a := t) _ ht
    linarith only [hm]
  have h2 : (1-η)*m ≤ q^2 := by
    apply le_of_mul_le_mul_left (a := t) _ ht
    linarith only [hm']
  constructor
  · apply le_of_mul_le_mul_left (a := 1+η) _ epos
    calc
      _ = ((1+η)*(1-2*η))*q^2 := by ring
      _ ≤ (1-η)*q^2 := mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg η]) (sq_nonneg q)
      _ ≤ _ := h1
  · apply le_of_mul_le_mul_left (a := 1-η) _ eneg
    calc
      _ ≤ q^2 := h2
      _ ≤ ((1-η)*(1+2*η))*q^2 := by
        apply le_mul_of_one_le_left (sq_nonneg _)
        nlinarith [mul_nonneg hη0 (show 0 ≤ 1/2-η by linarith)]
      _ = _ := by ring

private lemma volume_scale {m t q η v : ℝ} (ht : 0 < t) (hq : 0 ≤ q)
    (hη0 : 0 ≤ η) (hη : η ≤ 1/8) (hm : m ≤ (1+2*η)*q^2)
    (hv : (1-2*η)*(t*q^2)*t*q ≤ ((1+η)*t)^2*v) :
    (1-8*η)*m*q ≤ v := by
  have h : (1+η)^2 * (1+2*η) * (1-8*η) ≤ 1-2*η := by
    nlinarith [sq_nonneg η, pow_nonneg hη0 3, pow_nonneg hη0 4]
  apply le_of_mul_le_mul_left (a := ((1+η)*t)^2) _ (by positivity)
  calc
    _ ≤ ((1+η)*t)^2*((1-8*η)*((1+2*η)*q^2)*q) := by
      gcongr
      linarith
    _ = ((1+η)^2*(1+2*η)*(1-8*η))*(t^2*q^3) := by ring
    _ ≤ (1-2*η)*(t^2*q^3) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = (1-2*η)*(t*q^2)*t*q := by ring
    _ ≤ _ := hv

/-- A lower bound on the fraction of a rounded rectangle gives a near-sharp quotient degree. -/
theorem maxDegQuot_of_rect {q t d η : ℝ} (ht : 0 < t) (hq : 0 ≤ q)
    (hη0 : 0 ≤ η) (hη : η ≤ 1/8) (hd : (1-η)^2*t*d ≤ (1+η)*t*q) :
    d ≤ (1+5*η)*q := by
  have h' : (1+η) ≤ (1-η)^2*(1+5*η) := by
    nlinarith [mul_nonneg hη0 (show 0 ≤ 1/8 - η by linarith), pow_nonneg hη0 3]
  have hη' : 0 < 1-η := by linarith
  apply le_of_mul_le_mul_left (a := (1-η)^2*t) _ (by positivity)
  calc
    _ ≤ (1+η)*t*q := hd
    _ = (1+η)*(t*q) := by ring
    _ ≤ ((1-η)^2*(1+5*η))*(t*q) := mul_le_mul_of_nonneg_right h' (by positivity)
    _ = _ := by ring

private lemma defect_scale {m t q η l d : ℝ} (ht : 0 < t) (hq : 0 ≤ q)
    (hη0 : 0 ≤ η) (hη : η ≤ 1/8) (hl : (1-η)*t ≤ l)
    (hm : (1-2*η)*q^2 ≤ m)
    (hd : t*l^2*d ≤ 5*η*(t*q^2)^2*t+l^2*(4*η*t*m*q^2)) : d ≤ 32*η*m^2 := by
  have hlo : (3/4)*t ≤ l := le_trans (mul_le_mul_of_nonneg_right (by linarith) ht.le) hl
  have hlpos : 0 < l := lt_of_lt_of_le (by positivity : (0:ℝ)<(3/4)*t) hlo
  have hmlo : (3/4)*q^2 ≤ m := le_trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg q)) hm
  have hmpos : 0 ≤ m := le_trans (by positivity) hmlo
  have ht2 : t^2 ≤ 2*l^2 := by nlinarith only [pow_le_pow_left₀ (by positivity) hlo 2]
  have hq2 : q^2 ≤ (3/2)*m := by linarith
  have ha : (q^2)^2 ≤ ((3/2)*m)^2 := pow_le_pow_left₀ (sq_nonneg q) hq2 2
  apply le_of_mul_le_mul_left (a := t*l^2) _ (by positivity)
  calc
    _ ≤ _ := hd
    _ = 5*η*t*(t^2*(q^2)^2) + l^2*(4*η*t*m)*q^2 := by ring
    _ ≤ 5*η*t*((2*l^2)*(((3/2)*m)^2)) + l^2*(4*η*t*m)*((3/2)*m) := by gcongr
    _ ≤ _ := by nlinarith only [show 0 ≤ t*l^2*η*m^2 by positivity]

private lemma variance_scale {m q η v s : ℝ} (hm0 : 0 ≤ m) (hq : 0 ≤ q)
    (hη0 : 0 ≤ η) (hη : η ≤ 1/8) (hm : m ≤ (1+2*η)*q^2)
    (hv : (1-8*η)*m*q ≤ v) (hs : s ≤ m^2 + 32*η*m^2) :
    s - 2*q*v + m*q^2 ≤ 64*η*m*q^2 := by
  have h : ((1+32*η)*(1+2*η) - 2*(1-8*η)+1) ≤ 64*η := by
    nlinarith [mul_nonneg hη0 (show 0 ≤ 1/8 - η by linarith)]
  have hsm : s ≤ (1+32*η)*m*((1+2*η)*q^2) := calc
    _ ≤ (1+32*η)*m*m := by linarith only [hs]
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity)
  calc
    _ ≤ (1+32*η)*m*((1+2*η)*q^2) - 2*q*((1-8*η)*m*q) + m*q^2 := by gcongr
    _ = ((1+32*η)*(1+2*η)-2*(1-8*η)+1)*(m*q^2) := by ring
    _ ≤ 64*η*(m*q^2) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by ring

section Scale
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

/-- Quantitative near-plane parameters of the rounded quotient. -/
structure QuotScaleResult (Q : SimpleGraph I) [DecidableRel Q.Adj] (q : ℕ) (η : ℝ) : Prop where
  sizeLo : (1 - 2*η)*(q:ℝ)^2 ≤ Fintype.card I
  sizeHi : (Fintype.card I:ℝ) ≤ (1 + 2*η)*(q:ℝ)^2
  volLo : (1-8*η)*(Fintype.card I:ℝ)*q ≤ ((∑ i, Q.degree i : ℕ):ℝ)
  degMax : ∀ i, Q.degree i ≤ 2*q
  codegL1 : (pairDefect Q 1:ℝ) ≤ 32*η*(Fintype.card I:ℝ)^2
  degVariance : (∑ i, ((Q.degree i:ℝ)-(q:ℝ))^2) ≤ 64*η*(Fintype.card I:ℝ)*(q:ℝ)^2

/-- Quantitative transfer from edit-close, nearly equal cells to one-common-neighbor quotient. -/
theorem quotScale (G W : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel W.Adj]
    (Q : SimpleGraph I) [DecidableRel Q.Adj] (B : I → Finset V) (q t : ℕ) (η : ℝ)
    (hq : 0 < q) (ht : 0 < t) (hη0 : 0 ≤ η) (hη : η ≤ 1/8)
    (hn : Fintype.card V = t*q^2) (hd : Pairwise fun i k => Disjoint (B i) (B k))
    (hW : IsCellBlowup Q B W)
    (hlo : ∀ i, (1-η)*(t:ℝ) ≤ (B i).card) (hhi : ∀ i, ((B i).card:ℝ) ≤ (1+η)*t)
    (hcover : (1-η)*(Fintype.card V:ℝ) ≤ ((univ.biUnion B).card:ℝ))
    (hGmax : ∀ x, (G.degree x:ℝ) ≤ (1+η)*t*q)
    (hGvol : (1-η)*(Fintype.card V:ℝ)*t*q ≤ ((∑ x,G.degree x : ℕ):ℝ))
    (hGco : (pairDefect G t:ℝ) ≤ η*(Fintype.card V:ℝ)^2*t)
    (hQmax : ∀ i, Q.degree i ≤ 2*q)
    (hedit : ((∑ x,editNgh G W x : ℕ):ℝ) ≤ η*(Fintype.card V:ℝ)*t*q) :
    QuotScaleResult Q q η := by
  classical
  have htR : 0 < (t:ℝ) := by exact_mod_cast ht
  have hqR : 0 ≤ (q:ℝ) := by positivity
  have hnR : (Fintype.card V:ℝ) = (t:ℝ)*(q:ℝ)^2 := by exact_mod_cast hn
  have hcard : ((univ.biUnion B).card:ℝ) = ∑ i, ((B i).card:ℝ) := by
    exact_mod_cast (card_biUnion (s := (univ : Finset I)) (fun _ _ _ _ h => hd h))
  have hbounds : (1 - 2*η)*(q:ℝ)^2 ≤ (Fintype.card I:ℝ) ∧
      (Fintype.card I:ℝ) ≤ (1+2*η)*(q:ℝ)^2 := by
    apply order_scale htR hη0 hη
    · rw [← hnR]
      calc
        _ ≤ ((univ.biUnion B).card:ℝ) := hcover
        _ = _ := hcard
        _ ≤ ∑ i : I, ((1+η)*(t:ℝ)) := sum_le_sum fun i _ => hhi i
        _ = _ := by simp [nsmul_eq_mul]
    · rw [← hnR]
      calc
        _ = ∑ i : I, ((1-η)*(t:ℝ)) := by simp [nsmul_eq_mul]
        _ ≤ ∑ i, ((B i).card:ℝ) := sum_le_sum fun i _ => hlo i
        _ = ((univ.biUnion B).card:ℝ) := hcard.symm
        _ ≤ _ := by exact_mod_cast (univ.biUnion B).card_le_univ
  have hWV := volume_le_cell_bound Q B W hd hW ((1+η)*(t:ℝ)) (by positivity) hhi
  have hv : (1-8*η)*(Fintype.card I:ℝ)*q ≤ ((∑ i,Q.degree i:ℕ):ℝ) := by
    apply volume_scale htR hqR hη0 hη hbounds.2
    rw [← hnR]
    have hV : ((∑ x, G.degree x : ℕ):ℝ) ≤ ((∑ x, W.degree x : ℕ):ℝ) +
        ((∑ x, editNgh G W x:ℕ):ℝ) := by exact_mod_cast volume_le_add_edit G W
    linarith only [hV,hWV,hGvol,hedit]
  have hWmax (x : V) : (W.degree x:ℝ) ≤ (1+η)*(t:ℝ)*(2*(q:ℝ)) := by
    by_cases hx : x ∈ univ.biUnion B
    · obtain ⟨i,_,hx⟩ := mem_biUnion.mp hx
      exact (degree_le_cell_bound Q B W hd hW _ hhi hx).trans <|
        mul_le_mul_of_nonneg_left (by exact_mod_cast hQmax i) (by positivity)
    · rw [degree_off_cells Q B W hW x hx, Nat.cast_zero]
      positivity
  have hmax (x : V) : ((G.degree x + W.degree x:ℕ):ℝ) ≤ 4*(t:ℝ)*(q:ℝ) := by
    rw [Nat.cast_add]
    calc
      _ ≤ (1+η)*t*q+(1+η)*t*(2*(q:ℝ)) := add_le_add (hGmax x) (hWmax x)
      _ = (3*(1+η))*((t:ℝ)*q) := by ring
      _ ≤ 4*((t:ℝ)*q) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  have hWco : (pairDefect W t:ℝ) ≤ 5*η*((t:ℝ)*(q:ℝ)^2)^2*t := by
    have he : (pairDefect W t:ℝ) ≤ (pairDefect G t:ℝ) +
        ∑ x, ((G.degree x + W.degree x:ℕ):ℝ) * (editNgh G W x:ℝ) := by
      exact_mod_cast pairDefect_after_edit G W t
    have hE : (∑ x, (editNgh G W x:ℝ)) ≤ η*(Fintype.card V:ℝ)*t*q := by
      simpa only [Nat.cast_sum] using hedit
    calc
      _ ≤ _ := he
      _ ≤ η*(Fintype.card V:ℝ)^2*t + ∑ x, 4*(t:ℝ)*q*(editNgh G W x:ℝ) :=
        add_le_add hGco <| sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hmax x) (by positivity)
      _ = η*(Fintype.card V:ℝ)^2*t + 4*(t:ℝ)*q*(∑ x, (editNgh G W x:ℝ)) := by rw [mul_sum]
      _ ≤ η*(Fintype.card V:ℝ)^2*t + 4*(t:ℝ)*q*(η*(Fintype.card V:ℝ)*t*q) := by gcongr
      _ = _ := by rw [hnR]; ring
  have hmass : ((∑ j, Nat.dist ((B j).card) t * Q.degree j ^ 2 : ℕ):ℝ) ≤
      4*η*t*(Fintype.card I:ℝ)*(q:ℝ)^2 := by
    push_cast
    have hdev (j : I) : (Nat.dist ((B j).card) t:ℝ) ≤ η*t := by
      rw [distReal, abs_sub_le_iff]
      constructor <;> linarith only [hhi j, hlo j]
    calc
      _ ≤ ∑ j : I, (η*(t:ℝ))*((2*(q:ℝ))^2) := by
        apply sum_le_sum
        intro j _
        apply mul_le_mul (hdev j) _ (sq_nonneg _) (by positivity)
        exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hQmax j) 2
      _ = _ := by simp [nsmul_eq_mul]; ring
  let L := ⌈(1-η)*(t:ℝ)⌉₊
  have hl : ∀ j, L ≤ (B j).card := fun j => Nat.ceil_le.mpr (hlo j)
  have hc : (pairDefect Q 1:ℝ) ≤ 32*η*(Fintype.card I:ℝ)^2 := by
    apply defect_scale htR hqR hη0 hη (Nat.le_ceil ((1-η)*(t:ℝ))) hbounds.1
    have he : (t:ℝ)*(L:ℝ)^2*(pairDefect Q 1:ℝ) ≤ (pairDefect W t:ℝ) +
        (L:ℝ)^2*((∑ j, Nat.dist ((B j).card) t * Q.degree j^2:ℕ):ℝ) := by
      exact_mod_cast quotientCodegL1 Q B W t L hd hl hW
    exact he.trans <| add_le_add hWco (mul_le_mul_of_nonneg_left hmass (sq_nonneg (L:ℝ)))
  refine ⟨hbounds.1,hbounds.2,hv,hQmax,hc,?_⟩
  have hs2 : ((∑ i, Q.degree i^2 : ℕ):ℝ) ≤ (Fintype.card I:ℝ)^2 + 32*η*(Fintype.card I:ℝ)^2 :=
    calc
      _ ≤ (Fintype.card I:ℝ)^2 + (pairDefect Q 1:ℝ) := by exact_mod_cast sqVolume_le_defect Q
      _ ≤ _ := add_le_add le_rfl hc
  have he : (∑ i, ((Q.degree i:ℝ)-(q:ℝ))^2) =
      ((∑ i, Q.degree i^2 : ℕ):ℝ) - 2*(q:ℝ)*((∑ i, Q.degree i : ℕ):ℝ) +
        (Fintype.card I:ℝ)*(q:ℝ)^2 := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, Nat.cast_sum, Nat.cast_pow,
      sum_const, nsmul_eq_mul, card_univ, ← sum_mul, ← mul_sum]
    ring
  rw [he]
  exact variance_scale (Nat.cast_nonneg _) hqR hη0 hη hbounds.2 hv hs2
end Scale
end Lac713
