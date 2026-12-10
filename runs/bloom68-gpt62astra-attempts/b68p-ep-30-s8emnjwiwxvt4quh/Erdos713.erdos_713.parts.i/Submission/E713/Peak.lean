import Submission.E713.Core

/-! # The affine polarity peak in characteristic two -/

open SimpleGraph Finset Filter Matrix
open scoped Topology

namespace E713

/-- The affine polarity graph, with the loops removed. -/
def affinePolarity (F : Type*) [Field F] : SimpleGraph (F × F) where
  Adj p q := p ≠ q ∧ p.2 + q.2 = p.1 * q.1
  symm := ⟨fun p q h => ⟨h.1.symm, by simpa only [add_comm q.2, mul_comm q.1] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable {F : Type*} [Field F]

-- We use incidence without removing loops when working with the point and line roles of D.
private abbrev OnLine (p l : F × F) : Prop := p.2 + l.2 = p.1 * l.1

private theorem onLine_swap {p l : F × F} (h : OnLine p l) : OnLine l p := by
  simpa only [OnLine, add_comm l.2, mul_comm l.1] using h

private theorem fst_ne_onLine {p q l : F × F} (hp : OnLine p l) (hq : OnLine q l)
    (hne : p ≠ q) : p.1 ≠ q.1 := by
  intro h
  apply hne
  apply Prod.ext h
  unfold OnLine at hp hq
  rw [h] at hp
  linear_combination hp - hq

private theorem onLine_linear {x y a b : F × F} (hxa : OnLine x a) (hxb : OnLine x b)
    (hya : OnLine y a) (hyb : OnLine y b) : x = y ∨ a = b := by
  by_cases h : x = y
  · exact Or.inl h
  right
  by_contra hab
  apply mul_ne_zero (sub_ne_zero.mpr (fst_ne_onLine hxa hya h))
    (sub_ne_zero.mpr (fst_ne_onLine (onLine_swap hxa) (onLine_swap hxb) hab))
  unfold OnLine at *
  linear_combination hxb + hya - hxa - hyb

/-- Two distinct vertices have at most one common neighbor. -/
theorem affinePolarity_linear : Linear (affinePolarity F) :=
  fun _ _ _ _ h₁ h₂ h₃ h₄ => onLine_linear h₁.2 h₂.2 h₃.2 h₄.2

-- Homogeneous coordinates let us handle all side intersections without division.
private def peakPoint (p : F × F) : Fin 3 → F := ![p.1, p.2, 1]
private def peakLine (l : F × F) : Fin 3 → F := ![l.1, -1, -l.2]

private theorem dot_eq_zero_iff_onLine (p l : F × F) :
    peakPoint p ⬝ᵥ peakLine l = 0 ↔ OnLine p l := by
  simp only [peakPoint, peakLine, vec3_dotProduct, Matrix.cons_val, mul_neg, mul_one, one_mul, OnLine]
  constructor <;> intro h <;> linear_combination -h

private theorem cross_points {p q l : F × F} (hp : OnLine p l) (hq : OnLine q l) :
    peakPoint p ⨯₃ peakPoint q = (p.1 - q.1) • peakLine l := by
  have hp' := eq_sub_of_add_eq hp
  have hq' := eq_sub_of_add_eq hq
  funext i
  fin_cases i <;> simp [cross_apply, peakPoint, peakLine, hp', hq'] <;> ring

private theorem cross_lines {p l m : F × F} (hl : OnLine p l) (hm : OnLine p m) :
    peakLine l ⨯₃ peakLine m = (m.1 - l.1) • peakPoint p := by
  have hl' := eq_sub_of_add_eq (onLine_swap hl)
  have hm' := eq_sub_of_add_eq (onLine_swap hm)
  funext i
  fin_cases i <;> simp [cross_apply, peakPoint, peakLine, hl', hm'] <;> ring

/-- Homogeneous coordinates for an intersection of two opposite sides. The scale factor
is nonzero since both pairs of points, and the two side lines, are distinct. -/
private theorem diagonal_repr {a b c d x l m : F × F}
    (ha : OnLine a l) (hb : OnLine b l) (hc : OnLine c m) (hd : OnLine d m)
    (hl : OnLine x l) (hm : OnLine x m) (hab : a ≠ b) (hcd : c ≠ d) (hlm : l ≠ m) :
    ∃ s : F, s ≠ 0 ∧ (peakPoint a ⨯₃ peakPoint b) ⨯₃ (peakPoint c ⨯₃ peakPoint d) =
      s • peakPoint x := by
  refine ⟨(a.1 - b.1) * ((c.1 - d.1) * (m.1 - l.1)), ?_, ?_⟩
  · exact mul_ne_zero (sub_ne_zero.mpr (fst_ne_onLine ha hb hab))
      (mul_ne_zero (sub_ne_zero.mpr (fst_ne_onLine hc hd hcd))
        (sub_ne_zero.mpr (fst_ne_onLine (onLine_swap hm) (onLine_swap hl) hlm.symm)))
  · rw [cross_points ha hb, cross_points hc hd, LinearMap.map_smul₂, map_smul,
      cross_lines hl hm, smul_smul, smul_smul, mul_assoc]

/-- The three double cross products sum to zero in characteristic two. -/
private theorem diagonal_sum [CharP F 2] (a b c d : Fin 3 → F) :
    (a ⨯₃ b) ⨯₃ (c ⨯₃ d) + (a ⨯₃ c) ⨯₃ (b ⨯₃ d) + (a ⨯₃ d) ⨯₃ (b ⨯₃ c) = 0 := by
  funext i
  fin_cases i <;> simp [cross_apply] <;> ring_nf <;> simp [CharTwo.two_eq_zero]

/-- A copy of D would put three distinct diagonal points on a common line *and* supply
three distinct lines for their pairwise joins. -/
theorem affinePolarity_D_free [CharP F 2] : D.Free (affinePolarity F) := by
  rintro ⟨f⟩
  let p (i : Fin 7) : F × F := f (.inl i)
  let l (j : Fin 9) : F × F := f (.inr j)
  have pi : Function.Injective p := f.injective.comp Sum.inl_injective
  have li : Function.Injective l := f.injective.comp Sum.inr_injective
  have inc (i : Fin 7) (j : Fin 9) (h : incD i j = true) : OnLine (p i) (l j) :=
    (f.toHom.map_adj (show D.Adj (.inl i) (.inr j) from h)).2
  have repr (a b c d x : Fin 7) (u v : Fin 9)
      (h : incD a u ∧ incD b u ∧ incD c v ∧ incD d v ∧ incD x u ∧ incD x v ∧
        a ≠ b ∧ c ≠ d ∧ u ≠ v) :
      ∃ s : F, s ≠ 0 ∧ (peakPoint (p a) ⨯₃ peakPoint (p b)) ⨯₃
        (peakPoint (p c) ⨯₃ peakPoint (p d)) = s • peakPoint (p x) := by
    obtain ⟨ha, hb, hc, hd, hu, hv, hab, hcd, huv⟩ := h
    exact diagonal_repr (inc a u ha) (inc b u hb) (inc c v hc) (inc d v hd) (inc x u hu)
      (inc x v hv) (pi.ne hab) (pi.ne hcd) (li.ne huv)
  obtain ⟨s, _, hs⟩ := repr 0 1 2 3 4 0 1 (by decide)
  obtain ⟨t, _, ht⟩ := repr 0 2 1 3 5 2 3 (by decide)
  obtain ⟨u, hu, he⟩ := repr 0 3 1 2 6 4 5 (by decide)
  have hz := diagonal_sum (peakPoint (p 0)) (peakPoint (p 1)) (peakPoint (p 2)) (peakPoint (p 3))
  rw [hs, ht, he] at hz
  have ev := congrArg (fun w => w ⬝ᵥ peakLine (l 6)) hz
  have h4 := (dot_eq_zero_iff_onLine _ _).2 (inc 4 6 (by decide))
  have h5 := (dot_eq_zero_iff_onLine _ _).2 (inc 5 6 (by decide))
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct, h4, h5, mul_zero,
    zero_add] at ev
  have h6 := (dot_eq_zero_iff_onLine _ _).1 ((mul_eq_zero.mp ev).resolve_left hu)
  rcases onLine_linear (inc 4 6 (by decide)) (inc 4 7 (by decide)) h6 (inc 6 7 (by decide)) with h | h
  · exact pi.ne (by decide : (4 : Fin 7) ≠ 6) h
  · exact li.ne (by decide : (6 : Fin 9) ≠ 7) h

open Classical in
/-- The full polar line consists of one vertex per field element. Deleting the loop
costs exactly one neighbor if the vertex lies on its own polar line. -/
theorem affinePolarity_degree [Fintype F] (p : F × F) :
    (affinePolarity F).degree p =
      if p.2 + p.2 = p.1 * p.1 then Fintype.card F - 1 else Fintype.card F := by
  let e : F ↪ F × F := ⟨fun x => (x, p.1 * x - p.2), fun _ _ h => congrArg Prod.fst h⟩
  let s : Finset (F × F) := univ.map e
  have mem (z : F × F) : z ∈ s ↔ OnLine p z := by
    simp only [s, Finset.mem_map, mem_univ, true_and]
    constructor
    · rintro ⟨x, rfl⟩
      change p.2 + (p.1 * x - p.2) = p.1 * x
      ring
    · intro hz
      refine ⟨z.1, Prod.ext rfl ?_⟩
      change p.1 * z.1 - p.2 = z.2
      unfold OnLine at hz
      linear_combination -hz
  have hn : (affinePolarity F).neighborFinset p = s.erase p := by
    ext z
    rw [mem_neighborFinset, mem_erase, mem]
    exact and_congr ne_comm Iff.rfl
  rw [← card_neighborFinset_eq_degree, hn, card_erase_eq_ite]
  have hs : s.card = Fintype.card F := by simp [s]
  simp only [mem, OnLine, hs]

open Classical in
/-- In characteristic two exactly the `q` points with zero first coordinate lose a loop,
so the number of ordered edges is `q³ - q`. -/
theorem affinePolarity_edges [Fintype F] [CharP F 2] :
    2 * (affinePolarity F).edgeFinset.card + Fintype.card F = Fintype.card F ^ 3 := by
  have hloop : (∑ p : F × F, if p.1 = 0 then 1 else 0 : ℕ) = Fintype.card F := by
    rw [Fintype.sum_prod_type_right]
    simp
  have heach (p : F × F) : (affinePolarity F).degree p + (if p.1 = 0 then 1 else 0) =
      Fintype.card F := by
    have h : p.2 + p.2 = p.1 * p.1 ↔ p.1 = 0 := by
      rw [CharTwo.add_self_eq_zero, eq_comm, mul_eq_zero, or_self]
    simp only [affinePolarity_degree, h]
    split_ifs <;> simp [Nat.sub_add_cancel (Fintype.card_pos : 1 ≤ Fintype.card F)]
  conv_lhs => rw [← sum_degrees_eq_twice_card_edges, ← hloop, ← sum_add_distrib]
  simp only [heach, sum_const, card_univ, Fintype.card_prod, smul_eq_mul]
  ring

/-- The ordered-edge density has the exact deficit `1/q²`. -/
theorem affinePolarity_rate [Fintype F] [CharP F 2] :
    rate (affinePolarity F) = 1 - ((Fintype.card F : ℝ)⁻¹) ^ 2 := by
  classical
  have h : 2 * ((affinePolarity F).edgeFinset.card : ℝ) + Fintype.card F =
      (Fintype.card F : ℝ) ^ 3 := by exact_mod_cast affinePolarity_edges (F := F)
  have hq : (0 : ℝ) < Fintype.card F := by exact_mod_cast (Fintype.card_pos (α := F))
  rw [rate, Fintype.card_prod, Nat.cast_mul, ← sq, Real.sqrt_sq hq.le, eq_sub_of_add_eq h]
  field_simp

/-- The characteristic-two affine polarity graphs on `4 ^ (i + 1)` vertices attain the lower
geometric peak while avoiding both squares and `D`. -/
theorem geom_peak :
    ∃ (V : ℕ → Type) (_ : ∀ i, Fintype (V i)) (G : ∀ i, SimpleGraph (V i)),
      (∀ i, Fintype.card (V i) = 4 ^ (i + 1)) ∧ (∀ i, Linear (G i)) ∧ (∀ i, D.Free (G i)) ∧
        Tendsto (fun i => rate (G i)) atTop (𝓝 1) := by
  let K (i : ℕ) := GaloisField 2 (i + 1)
  let inst (i : ℕ) : Fintype (K i) := Fintype.ofFinite _
  have hk (i : ℕ) : Fintype.card (K i) = 2 ^ (i + 1) := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 (i + 1) (Nat.succ_ne_zero i)
  refine ⟨fun i => K i × K i, fun i => inferInstanceAs (Fintype (K i × K i)),
    fun i => affinePolarity (K i), ?_, fun _ => affinePolarity_linear,
    fun _ => affinePolarity_D_free, ?_⟩
  · intro i
    change Fintype.card (K i × K i) = _
    rw [Fintype.card_prod, hk, ← mul_pow]
    rfl
  · have hq : Tendsto (fun i : ℕ => (2 : ℝ) ^ (i + 1)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp (tendsto_add_atTop_nat 1)
    change Tendsto (fun i => rate (affinePolarity (K i))) atTop (𝓝 1)
    simp_rw [affinePolarity_rate, hk, Nat.cast_pow, Nat.cast_ofNat]
    simpa only [Function.comp_apply, zero_pow (by decide : 2 ≠ 0), sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_inv_atTop_zero.comp hq).pow 2)

end E713
