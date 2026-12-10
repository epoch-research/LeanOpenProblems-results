import Submission.RayLagRows773

/-! # From a masked set of integer triples to separated rich row pairs

The input triple order is `(m,n,a)`, all integers. The output `m,n` are
natural numbers in their respective positive boxes, ready for `RowRays.fixed_rows`
when the two scales coincide. The original triple membership is not forgotten.
-/

namespace Erdos773.RayLag

open Finset

abbrev Triple := ℤ × ℤ × ℤ

/-- Site set of one row of the original triple mask. -/
noncomputable def rowSites (T : Finset Triple) (V H m : ℕ) : Finset (ℤ × ℕ) :=
  (Icc (-(H:ℤ)) (H:ℤ) ×ˢ Icc V (2*V)).filter fun q => ((m:ℤ),(q.2:ℤ),q.1) ∈ T

/-- Exact reindexing on a positive dyadic chart, not a count of its containing box. -/
theorem card_eq_rowSites {U V H : ℕ} (T : Finset Triple)
    (hbox : ∀ x ∈ T, x.1 ∈ Icc (U:ℤ) (2*U) ∧ x.2.1 ∈ Icc (V:ℤ) (2*V) ∧ |x.2.2| ≤ H) :
    T.card = ∑ m ∈ Icc U (2*U), (rowSites T V H m).card := by
  let f (p : ℕ × ℤ × ℕ) : Triple := ((p.1:ℤ),(p.2.2:ℤ),p.2.1)
  have hi : Function.Injective f := by
    rintro ⟨m,a,n⟩ ⟨m',a',n'⟩ h; simpa [f, and_left_comm, and_comm] using h
  have he : (pairsOn (Icc U (2*U)) (rowSites T V H)).image f = T := by
    ext x; constructor
    · intro hx; obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp (mem_pairsOn.mp hp).2).2
    · rcases x with ⟨m,n,a⟩
      intro hx; obtain ⟨hm,hn,ha⟩ := hbox _ hx
      obtain ⟨m₁,m₂⟩ := mem_Icc.mp hm; obtain ⟨n₁,n₂⟩ := mem_Icc.mp hn
      obtain ⟨a₁,a₂⟩ := abs_le.mp ha
      dsimp only at m₁ m₂ n₁ n₂ a₁ a₂
      have em : (m.toNat:ℤ) = m := Int.toNat_of_nonneg (by dsimp at *; omega)
      have en : (n.toNat:ℤ) = n := Int.toNat_of_nonneg (by dsimp at *; omega)
      apply mem_image.mpr ⟨(m.toNat,a,n.toNat),mem_pairsOn.mpr ⟨mem_Icc.mpr ⟨by dsimp; omega,by dsimp; omega⟩,
        mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨a₁,a₂⟩,mem_Icc.mpr ⟨by dsimp; omega,by dsimp; omega⟩⟩,
          by simpa only [em,en] using hx⟩⟩,?_⟩
      simp [f,em,en]
  calc
    _ = _ := congrArg card he.symm
    _ = _ := (card_image_of_injective _ hi).trans (card_pairsOn ..)

/-- The explicit common-site and row-pair budget after the first Cauchy step. -/
def rowBudget (K : ℕ) : ℕ := 2*(12*K)^2

/-- Many *ordered and separated* row pairs. For every one, the frequent bases
and each base's shared `n` retain both of the original successful triples.
`U=V=M` gives f116:131; no coprimality or phase assumptions are made here. -/
theorem dyadic_rows {U V H K : ℕ} (T : Finset Triple)
    (hK : 0 < K) (hU : 8*rowBudget K ≤ U) (hV : 0 < V) (hH : 0 < H)
    (hbox : ∀ x ∈ T, x.1 ∈ Icc (U:ℤ) (2*U) ∧ x.2.1 ∈ Icc (V:ℤ) (2*V) ∧ |x.2.2| ≤ H)
    (hd : U*H*V ≤ K*T.card) :
    ∃ P : Finset (ℕ × ℕ), U^2 ≤ 4*rowBudget K*P.card ∧ ∀ p ∈ P,
      p.1 ∈ Icc U (2*U) ∧ p.2 ∈ Icc U (2*U) ∧ p.2 < p.1 ∧ U ≤ 16*rowBudget K*(p.1-p.2) ∧
      H*V ≤ rowBudget K*(rowSites T V H p.1 ∩ rowSites T V H p.2).card ∧
      ∃ (G : Finset ℤ) (S : ℤ → Finset ℕ), G ⊆ Icc (-(H:ℤ)) H ∧ H ≤ 2*rowBudget K*G.card ∧
        ∀ a ∈ G, S a ⊆ Icc V (2*V) ∧ V ≤ 2*rowBudget K*(S a).card ∧
          ∀ n ∈ S a, ((p.1:ℤ),(n:ℤ),a) ∈ T ∧ ((p.2:ℤ),(n:ℤ),a) ∈ T := by
  let A := Icc (-(H:ℤ)) (H:ℤ)
  let I := Icc U (2*U)
  let N := Icc V (2*V)
  let X := A ×ˢ N
  let B := rowSites T V H
  let J := rowBudget K
  have hJ : 0 < J := by dsimp [J,rowBudget]; positivity
  have hU₀ : 0 < U := by change 8*J ≤ U at hU; omega
  have cI : I.card = U+1 := by dsimp only [I]; rw [Nat.card_Icc]; omega
  have cN : N.card = V+1 := by dsimp only [N]; rw [Nat.card_Icc]; omega
  have cA : A.card = 2*H+1 := by dsimp only [A]; rw [Int.card_Icc]; omega
  have hN : N.Nonempty := card_pos.mp (by omega)
  have hX : X.Nonempty := (card_pos.mp (show 0 < A.card by omega)).product hN
  have hB (i : ℕ) : B i ⊆ X := filter_subset ..
  have hI : I.card ≤ 2*U := by omega
  have hd' : I.card*X.card ≤ (12*K)*(∑ m ∈ I, (B m).card) := calc
    _ = I.card*(A.card*N.card) := by simp only [X,card_product]
    _ ≤ (2*U)*((3*H)*(2*V)) := Nat.mul_le_mul hI (Nat.mul_le_mul (by omega) (by omega))
    _ = 12*(U*H*V) := by ring
    _ ≤ 12*(K*T.card) := Nat.mul_le_mul_left 12 hd
    _ = _ := by rw [card_eq_rowSites T hbox]; ring
  let C := sharedPairs I X B J
  have hsize : U^2 ≤ J*C.card := (Nat.pow_le_pow_left (show U ≤ I.card by omega) 2).trans
    (sharedPairs_lower I X B hX (fun i _ => hB i) hd')
  have hsym (p) (hp : p ∈ C) : p.swap ∈ C := by
    obtain ⟨hp,hc⟩ := mem_filter.mp hp
    obtain ⟨hm,hn⟩ := mem_product.mp hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hn,hm⟩,by simpa only [Prod.fst_swap,Prod.snd_swap,inter_comm] using hc⟩
  let P := C.filter fun p => U/(16*J) < p.1-p.2
  refine ⟨P,separated_lower I C hU hI (filter_subset ..) hsym hsize,?_⟩
  intro p hp
  obtain ⟨hc,hfar⟩ := mem_filter.mp hp
  obtain ⟨hi,hcommon⟩ := mem_filter.mp hc
  obtain ⟨hm₁,hm₂⟩ := mem_product.mp hi
  have hgap := Nat.lt_mul_of_div_lt hfar (show 0 < 16*J by positivity)
  have hsite : H*V ≤ J*(B p.1 ∩ B p.2).card := le_trans
    (show H*V ≤ X.card by simp only [X,card_product]; exact Nat.mul_le_mul (by omega) (by omega)) hcommon
  have hcap : A.card*N.card ≤ J*(B p.1 ∩ B p.2).card := by simpa only [X,card_product] using hcommon
  obtain ⟨G,S,hGA,hcount,hS⟩ := shared_base_fibers A N (B p.1 ∩ B p.2) hN
    (inter_subset_left.trans (hB _)) hcap
  refine ⟨hm₁,hm₂,Nat.sub_pos_iff_lt.mp (lt_of_le_of_lt (Nat.zero_le _) hfar),
    by change U ≤ (16*J)*_; rw [mul_comm (16*J)]; exact hgap.le,hsite,
    G,S,hGA,(show H ≤ A.card by omega).trans hcount,fun a ha => ?_⟩
  obtain ⟨hs,hdS,hsites⟩ := hS a ha
  refine ⟨hs,(show V ≤ N.card by omega).trans hdS,fun n hn => ?_⟩
  obtain ⟨hp,hq⟩ := mem_inter.mp (hsites n hn)
  exact ⟨(mem_filter.mp hp).2,(mem_filter.mp hq).2⟩

/-- Actual signed quadratic row gap `L=2(m²-n²)` has the required two bounds. -/
theorem dyadic_squared_gap {U B m n : ℕ} (hm : m ∈ Icc U (2*U)) (hn : n ∈ Icc U (2*U))
    (hlt : n < m) (hgap : U ≤ B*(m-n)) :
    (U:ℤ)^2 ≤ B*(2*((m:ℤ)^2-(n:ℤ)^2)) ∧ 2*((m:ℤ)^2-(n:ℤ)^2) ≤ 8*(U:ℤ)^2 := by
  have hB : (U:ℤ) ≤ B*((m:ℤ)-n) := by simpa only [Nat.cast_mul,Nat.cast_sub hlt.le] using
    (show (U:ℤ) ≤ ((B*(m-n):ℕ):ℤ) by exact_mod_cast hgap)
  have hm' : (m:ℤ) ≤ 2*U := by exact_mod_cast (mem_Icc.mp hm).2
  have hn' : (U:ℤ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
  have h' : (U:ℤ) ≤ 2*((m:ℤ)+n) := by omega
  constructor
  · have hh := mul_le_mul hB h' (Int.natCast_nonneg U) ((Int.natCast_nonneg U).trans hB)
    nlinarith only [hh]
  · nlinarith [mul_self_le_mul_self (Int.natCast_nonneg m) hm',sq_nonneg (n:ℤ)]

end Erdos773.RayLag
