import Mathlib

/-!
Finite-field tools for integral planar distances at every odd prime.
The crucial Paley-clique estimate is proved from an exact quadratic-character
correlation using mathlib's Jacobi-sum identity; no conjectural inputs are used.
-/
namespace Erdos213Paley
open Finset

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]

lemma jacobi_quadratic (hF : ringChar F ≠ 2) :
    jacobiSum (quadraticChar F) (quadraticChar F) = -(quadraticChar F (-1)) := by
  have h := jacobiSum_nontrivial_inv (quadraticChar_ne_one (F := F) hF)
  simpa only [(quadraticChar_isQuadratic F).inv] using h

lemma quadratic_correlation (hF : ringChar F ≠ 2) (x y : F) (hxy : x ≠ y) :
    (∑ t : F, quadraticChar F (t-x) * quadraticChar F (t-y)) = -1 := by
  classical
  have hne : y-x ≠ 0 := sub_ne_zero.mpr hxy.symm
  let e : F ≃ F := (Equiv.mulLeft₀ (y-x) hne).trans (Equiv.addRight x)
  have he1 (u : F) : e u - x = (y-x)*u := by simp [e]
  have he2 (u : F) : e u - y = (y-x)*(-(1-u)) := by simp [e]; ring
  have hterm (u : F) :
      quadraticChar F (e u-x) * quadraticChar F (e u-y) =
        quadraticChar F (-1) * (quadraticChar F u * quadraticChar F (1-u)) := by
    rw [← map_mul, he1, he2]
    have hid : ((y-x)*u) * ((y-x)*(-(1-u))) = ((y-x)^2)*(-1)*(u*(1-u)) := by ring
    rw [hid]
    simp only [map_mul, quadraticChar_sq_one' hne, one_mul]
  calc
    _ = ∑ u : F, quadraticChar F (e u-x) * quadraticChar F (e u-y) :=
      (Equiv.sum_comp e (fun t => quadraticChar F (t-x) * quadraticChar F (t-y))).symm
    _ = quadraticChar F (-1) * jacobiSum (quadraticChar F) (quadraticChar F) := by
      simp_rw [hterm]
      rw [jacobiSum, mul_sum]
    _ = -1 := by
      rw [jacobi_quadratic F hF]
      have hh := quadraticChar_sq_one (F := F) (a := (-1 : F)) (neg_ne_zero.mpr one_ne_zero)
      nlinarith

lemma quadratic_diagonal_sum (x : F) :
    (∑ t : F, quadraticChar F (t-x)^2) = (Fintype.card F : ℤ)-1 := by
  classical
  have hequiv : (∑ t : F, quadraticChar F (t-x)^2) =
      ∑ t : F, quadraticChar F t^2 := by
    exact Equiv.sum_comp (Equiv.subRight x) (fun t => quadraticChar F t^2)
  rw [hequiv]
  have hfun (t : F) : quadraticChar F t ^ 2 = if t = 0 then 0 else 1 := by
    by_cases ht : t = 0
    · rw [if_pos ht, ht, quadraticChar_zero]; norm_num
    · rw [if_neg ht]; exact quadraticChar_sq_one ht
  simp_rw [hfun]
  rw [Finset.sum_ite]
  simp only [Finset.sum_const_zero, zero_add]
  have hfilter : (Finset.univ : Finset F).filter (fun x => ¬ x = 0) = Finset.univ.erase 0 := by
    ext t; simp
  rw [hfilter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ]
  exact Nat.cast_sub (by have := Fintype.card_pos (α := F); omega)


/-- A set of elements whose pairwise differences are nonzero squares
has size at most the square root of the field size (rounded down). -/
theorem quadratic_clique_square_bound (hF : ringChar F ≠ 2) (C : Finset F)
    (hC : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → quadraticChar F (x-y) = 1)
    (q : ℕ) (hcard : Fintype.card F = q^2) : C.card ≤ q := by
  classical
  by_cases hne : C.Nonempty
  · have hn0 : 0 < C.card := Finset.card_pos.mpr hne
    have hn : 0 < (C.card : ℤ) := by exact_mod_cast hn0
    let f : F → ℤ := fun t => ∑ x ∈ C, quadraticChar F (t-x)
    have hf (t : F) (ht : t ∈ C) : f t = (C.card : ℤ)-1 := by
      have h1 : f t = ∑ x ∈ C.erase t, quadraticChar F (t-x) := by
        have hh := Finset.sum_erase_add C (fun x => quadraticChar F (t-x)) ht
        simpa only [sub_self, quadraticChar_zero, add_zero, f] using hh.symm
      rw [h1]
      calc
        _ = ∑ _x ∈ C.erase t, (1 : ℤ) := by
          apply Finset.sum_congr rfl
          intro x hx
          exact hC t ht x (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp hx).1.symm
        _ = (C.card : ℤ)-1 := by
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem ht]
          exact Nat.cast_sub (by omega)
    have hc (x : F) (hx : x ∈ C) :
        (∑ y ∈ C, ∑ t : F, quadraticChar F (t-x) * quadraticChar F (t-y)) =
          (Fintype.card F : ℤ) - C.card := by
      have herase :
          (∑ y ∈ C.erase x, ∑ t : F, quadraticChar F (t-x) * quadraticChar F (t-y)) =
            -((C.card : ℤ)-1) := by
        calc
          _ = ∑ _y ∈ C.erase x, (-1 : ℤ) := by
            apply Finset.sum_congr rfl
            intro y hy
            exact quadratic_correlation F hF x y (Finset.mem_erase.mp hy).1.symm
          _ = -((C.card : ℤ)-1) := by
            simp only [Finset.sum_const, nsmul_eq_mul, mul_neg, mul_one,
              Finset.card_erase_of_mem hx, Nat.cast_sub (by omega : 1 ≤ C.card), Nat.cast_one]
      have hsplit := Finset.sum_erase_add C
        (fun y => ∑ t : F, quadraticChar F (t-x) * quadraticChar F (t-y)) hx
      rw [herase] at hsplit
      have hdiag : (∑ t : F, quadraticChar F (t-x) * quadraticChar F (t-x)) =
          (Fintype.card F : ℤ)-1 := by
        simp_rw [← pow_two]
        exact quadratic_diagonal_sum F x
      rw [hdiag] at hsplit
      linarith
    have henergy : (∑ t : F, f t ^ 2) = (C.card : ℤ)*((Fintype.card F : ℤ)-C.card) := by
      calc
        _ = ∑ t : F, ∑ x ∈ C, ∑ y ∈ C, quadraticChar F (t-x) * quadraticChar F (t-y) := by
          apply Finset.sum_congr rfl
          intro t ht
          dsimp only [f]
          simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x hx
          apply Finset.sum_congr rfl
          intro y hy
          ring
        _ = ∑ x ∈ C, ∑ y ∈ C, ∑ t : F,
            quadraticChar F (t-x) * quadraticChar F (t-y) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro x hx
          rw [Finset.sum_comm]
        _ = ∑ _x ∈ C, ((Fintype.card F : ℤ)-C.card) := by
          apply Finset.sum_congr rfl
          intro x hx
          exact hc x hx
        _ = (C.card : ℤ)*((Fintype.card F : ℤ)-C.card) := by
          simp [Finset.sum_const]; ring
    have hlower : (C.card : ℤ)*((C.card : ℤ)-1)^2 ≤ ∑ t : F, f t^2 := by
      calc
        _ = ∑ _t ∈ C, ((C.card : ℤ)-1)^2 := by simp [Finset.sum_const]
        _ = ∑ t ∈ C, f t^2 := by apply Finset.sum_congr rfl; intro t ht; rw [hf t ht]
        _ ≤ ∑ t : F, f t^2 := Finset.sum_le_univ_sum_of_nonneg (fun t => sq_nonneg _)
    rw [henergy] at hlower
    have hineq : ((C.card : ℤ)-1)^2 ≤ (Fintype.card F : ℤ)-C.card :=
      (mul_le_mul_iff_right₀ hn).mp hlower
    rw [hcard] at hineq
    have hq : 0 ≤ (q : ℤ) := by positivity
    by_contra hbad
    have hbig : (q : ℤ)+1 ≤ C.card := by exact_mod_cast (show q+1 ≤ C.card by omega)
    have h1 : 0 ≤ (C.card : ℤ) - q - 1 := by omega
    have h2 : 0 ≤ (C.card : ℤ)+q := by positivity
    have hmul := mul_nonneg h1 h2
    push_cast at hineq
    nlinarith
  · have hc : C.card = 0 := Finset.not_nonempty_iff_eq_empty.mp hne ▸ rfl
    simp [hc]


/-- In a quadratic finite-field extension, a square norm forces the element
to be a square.  No assumption on a chosen basis is needed. -/
theorem square_of_square_norm {K L : Type*} [Field K] [Fintype K]
    [Field L] [Fintype L] [Algebra K L] (hK : ringChar K ≠ 2)
    (hcard : Fintype.card L = (Fintype.card K)^2) (z : L)
    (hNorm : IsSquare (Algebra.norm K z)) : IsSquare z := by
  classical
  let q : ℕ := Fintype.card K
  have hq : 1 < q := Fintype.one_lt_card
  have hodd : q % 2 = 1 := FiniteField.odd_card_of_char_ne_two hK
  have hodd2 : q^2 % 2 = 1 := by simp [Nat.pow_mod, hodd]
  have hL : ringChar L ≠ 2 := by
    intro hh
    have hc := (FiniteField.even_card_iff_char_two (F := L)).mp hh
    change Fintype.card L = q^2 at hcard
    rw [hcard,hodd2] at hc
    omega
  by_cases hz : z = 0
  · simp [hz]
  · have hnorm0 : Algebra.norm K z ≠ 0 := Algebra.norm_ne_zero_iff.mpr hz
    have hn := (FiniteField.isSquare_iff hK hnorm0).mp hNorm
    have he : (q^2-1)/(q-1) = q+1 := by
      have hs : q-1+1 = q := Nat.sub_add_cancel (by omega)
      have hp : q^2-1+1 = q^2 := Nat.sub_add_cancel (by nlinarith)
      have hh : q^2-1 = (q+1)*(q-1) := by nlinarith
      rw [hh, Nat.mul_div_cancel _ (by omega : 0 < q-1)]
    have hd : q^2/2 = (q+1)*(q/2) := by
      have h1 := Nat.div_add_mod q 2
      have h2 := Nat.div_add_mod (q^2) 2
      rw [hodd] at h1
      rw [hodd2] at h2
      nlinarith
    have hm := congrArg (algebraMap K L) hn
    rw [map_pow, map_one] at hm
    have hnormpow := FiniteField.algebraMap_norm_eq_pow (K := K) (K' := L) (x := z)
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hnormpow
    change (algebraMap K L) (Algebra.norm K z) = z^((Fintype.card L-1)/(q-1)) at hnormpow
    change Fintype.card L = q^2 at hcard
    rw [hcard,he] at hnormpow
    rw [hnormpow] at hm
    apply (FiniteField.isSquare_iff hL hz).mpr
    rw [hcard,hd,pow_mul]
    exact hm


/-- The integral-distance graph of an anisotropic 2-dimensional finite
quadratic space has no clique larger than the base field. -/
theorem anisotropic_square_distance_clique {K : Type*} [Field K] [Fintype K]
    [DecidableEq K] (hK : ringChar K ≠ 2) (δ : K) (hns : ¬ IsSquare (-δ))
    (C : Finset (K × K))
    (hC : ∀ u ∈ C, ∀ v ∈ C, u ≠ v →
      IsSquare ((u.1-v.1)^2 + δ*(u.2-v.2)^2)) : C.card ≤ Fintype.card K := by
  classical
  have hN (r : K) : r^2 ≠ -δ + 0*r := by
    intro hr
    apply hns
    exact ⟨r, by simpa [pow_two] using hr.symm⟩
  let : Fact (∀ r : K, r^2 ≠ -δ + 0*r) := ⟨hN⟩
  let B := QuadraticAlgebra K (-δ) 0
  let : Fintype B := Fintype.ofEquiv (K × K) (QuadraticAlgebra.equivProd (-δ) 0).symm
  have hcard : Fintype.card B = (Fintype.card K)^2 := by
    rw [Fintype.card_congr (QuadraticAlgebra.equivProd (-δ) 0)]
    simp [pow_two]
  have hB : ringChar B ≠ 2 := by
    intro hh
    have heven := (FiniteField.even_card_iff_char_two (F := B)).mp hh
    have hodd := FiniteField.odd_card_of_char_ne_two hK
    rw [hcard] at heven
    simp [Nat.pow_mod, hodd] at heven
  have norm_eq (z : B) : Algebra.norm K z = QuadraticAlgebra.norm z := by
    rw [Algebra.norm_apply]
    change (DistribSMul.toLinearMap K B z).det = _
    exact QuadraticAlgebra.det_toLinearMap_eq_norm z
  let e : K × K ≃ B := (QuadraticAlgebra.equivProd (-δ) 0).symm
  let D : Finset B := C.map e.toEmbedding
  have hD : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → quadraticChar B (x-y) = 1 := by
    intro x hx y hy hxy
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hy
    have huv : u ≠ v := fun h => hxy (congrArg e h)
    have hnorm : IsSquare (Algebra.norm K (e u-e v)) := by
      rw [norm_eq]
      have hid : QuadraticAlgebra.norm (e u-e v) =
          (u.1-v.1)^2 + δ*(u.2-v.2)^2 := by
        change QuadraticAlgebra.norm ((⟨u.1,u.2⟩ : B) - ⟨v.1,v.2⟩) = _
        simp [QuadraticAlgebra.norm_def]
        ring
      rw [hid]
      exact hC u hu v hv huv
    have hn : e u-e v ≠ 0 := sub_ne_zero.mpr hxy
    exact (quadraticChar_one_iff_isSquare hn).mpr (square_of_square_norm hK hcard _ hnorm)
  have hb := quadratic_clique_square_bound B hB D hD (Fintype.card K) hcard
  simpa [D] using hb


/-- A square-distance model in any finite field of odd characteristic admits
at most `#K` classes in which every distance is zero in the field. -/
theorem finite_quadratic_model_colorable {K α : Type*} [Field K] [Fintype K]
    [DecidableEq K] (hK : ringChar K ≠ 2) (S : Set α)
    (x t : α → K) (δ : K) (d : α → α → K)
    (hdist : ∀ a ∈ S, ∀ b ∈ S,
      d a b ^ 2 = (x a-x b)^2 + δ*(t a-t b)^2) :
    ∃ color : α → Fin (Fintype.card K), ∀ a ∈ S, ∀ b ∈ S,
      color a = color b → d a b = 0 := by
  classical
  by_cases hsplit : IsSquare (-δ)
  · obtain ⟨r,hr⟩ := hsplit
    have hr' : r^2 = -δ := by simpa [pow_two] using hr.symm
    have hδ : δ = -(r^2) := by linear_combination hr'
    refine ⟨fun a => Fintype.equivFin K (x a+r*t a), ?_⟩
    intro a ha b hb he
    have heq := (Fintype.equivFin K).injective he
    have hdiff : (x a-x b)+r*(t a-t b)=0 := by linear_combination heq
    have hv : (x a-x b)^2+δ*(t a-t b)^2=0 := by
      calc
        _ = ((x a-x b)+r*(t a-t b))*((x a-x b)-r*(t a-t b)) := by rw [hδ]; ring
        _ = 0 := by rw [hdiff]; ring
    exact sq_eq_zero_iff.mp ((hdist a ha b hb).trans hv)
  · let C : Finset (K × K) := Finset.univ.filter
        (fun u => ∃ a ∈ S, (x a,t a) = u)
    have hC : ∀ u ∈ C, ∀ v ∈ C, u ≠ v →
        IsSquare ((u.1-v.1)^2 + δ*(u.2-v.2)^2) := by
      intro u hu v hv _
      obtain ⟨a,ha,rfl⟩ := (Finset.mem_filter.mp hu).2
      obtain ⟨b,hb,rfl⟩ := (Finset.mem_filter.mp hv).2
      have hs := IsSquare.sq (d a b)
      rw [hdist a ha b hb] at hs
      exact hs
    have hc := anisotropic_square_distance_clique hK δ hsplit C hC
    have hc' : Fintype.card (↥C) ≤ Fintype.card K := by simpa using hc
    let encode : ↥C → Fin (Fintype.card K) := fun u =>
      Fin.castLE hc' (Fintype.equivFin ↥C u)
    have henc : Function.Injective encode := by
      intro u v huv
      exact (Fintype.equivFin ↥C).injective ((Fin.castLE_injective hc') huv)
    let default : Fin (Fintype.card K) := ⟨0,Fintype.card_pos⟩
    refine ⟨fun a => if ha : (x a,t a) ∈ C then encode ⟨(x a,t a),ha⟩ else default, ?_⟩
    intro a ha b hb he
    have haC : (x a,t a) ∈ C := by
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨a,ha,rfl⟩
    have hbC : (x b,t b) ∈ C := by
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨b,hb,rfl⟩
    simp only [dif_pos haC, dif_pos hbC] at he
    have hcval := congrArg Subtype.val (henc he)
    have hx : x a = x b := congrArg Prod.fst hcval
    have ht : t a = t b := congrArg Prod.snd hcval
    have hz : d a b ^ 2 = 0 := by rw [hdist a ha b hb, hx,ht]; ring
    exact sq_eq_zero_iff.mp hz

#print axioms quadratic_correlation
#print axioms quadratic_diagonal_sum
#print axioms quadratic_clique_square_bound
#print axioms square_of_square_norm
#print axioms anisotropic_square_distance_clique
#print axioms finite_quadratic_model_colorable
end Erdos213Paley
