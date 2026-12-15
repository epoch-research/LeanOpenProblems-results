import FormalConjecturesUtil

/-!
# Lower bounds from finite graphs on the dyadic scales

Includes the norm graph lower bounds for squares and for the Thomsen graph.
-/

open Filter Finset SimpleGraph

namespace Erdos714

/-- The individual lower bound in the conjecture. -/
def Lower (r : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ^ ((2 : ℝ) - 1 / (r : ℝ)) ≤
        (extremalNumber n (completeBipartiteGraph (Fin r) (Fin r)) : ℝ)

def NoGrid {V : Type*} (G : SimpleGraph V) (r : ℕ) : Prop :=
  ∀ x y : Fin r → V, Function.Injective x → Function.Injective y →
    (∀ i j, G.Adj (x i) (y j)) → False

lemma NoGrid.map_free {V W : Type*} {G : SimpleGraph V} {r : ℕ} (h : NoGrid G r)
    (hr : 0 < r) (e : V ↪ W) :
    (completeBipartiteGraph (Fin r) (Fin r)).Free (G.map e) := by
  rintro ⟨f⟩
  have a (i j : Fin r) : (G.map e).Adj (f.toHom (.inl i)) (f.toHom (.inr j)) :=
    f.toHom.map_rel' (by simp)
  have b (i j : Fin r) := (map_adj e G _ _).mp (a i j)
  choose x y hxy hx hy using b
  let z : Fin r := ⟨0,hr⟩
  have hi : Function.Injective (fun i => x i z) := by
    intro i j hh
    apply Sum.inl_injective (β := Fin r)
    apply f.injective
    rw [← hx i z, ← hx j z, show x i z = x j z from hh]
  have hj : Function.Injective (fun j => y z j) := by
    intro i j hh
    apply Sum.inr_injective (α := Fin r)
    apply f.injective
    rw [← hy z i, ← hy z j, show y z i = y z j from hh]
  exact h _ _ hi hj fun i j => map_adj_apply.mp (by rw [hx,hy]; exact a i j)

lemma NoGrid.bound {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r n : ℕ} (h : NoGrid G r) (hr : 0 < r) (hn : Fintype.card V ≤ n) :
    #G.edgeFinset ≤ extremalNumber n (completeBipartiteGraph (Fin r) (Fin r)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card V ≤ Fintype.card (Fin n) by simpa)
  have hf := card_edgeFinset_le_extremalNumber (h.map_free hr e)
  rwa [Fintype.card_fin, card_edgeFinset_map] at hf

/-- A finite witness at scale `q`. -/
def Construction (r C q : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
    Fintype.card V ≤ q^r ∧ q^r * q^(r-1) ≤ C * #G.edgeFinset ∧ NoGrid G r

lemma construction_lower (r C : ℕ) (hr : 2 ≤ r) (hC : 0 < C)
    (w : ∀ m : ℕ, 0 < m → Construction r C (2^m)) : Lower r := by
  let B : ℕ := 2^r * 2^(r-1) * C
  have hB : 0 < (B : ℝ) := by unfold B; positivity
  refine ⟨(B : ℝ)⁻¹, by positivity, eventually_atTop.mpr ⟨2^r, ?_⟩⟩
  intro n hn
  have ht : 1 < 2^r := Nat.one_lt_two_pow (by omega)
  let m := Nat.log (2^r) n
  let q := 2^m
  have h₁ : q^r ≤ n := by
    rw [show q^r = (2^r)^m by unfold q; rw [← pow_mul, ← pow_mul, mul_comm]]
    exact Nat.pow_log_le_self _ (by omega)
  have h₂ : n ≤ (2*q)^r := by
    rw [mul_pow, show q^r = (2^r)^m by unfold q; rw [← pow_mul, ← pow_mul, mul_comm],
      ← pow_succ']
    exact (Nat.lt_pow_succ_log_self ht n).le
  obtain ⟨V,inst,G,inst',hv,he,hf⟩ := w m (Nat.log_pos ht hn)
  have le : (2*q)^r * (2*q)^(r-1) ≤ B * extremalNumber n
      (completeBipartiteGraph (Fin r) (Fin r)) := by
    calc
      _ = 2^r * 2^(r-1) * (q^r * q^(r-1)) := by rw [mul_pow, mul_pow]; ring
      _ ≤ 2^r * 2^(r-1) * (C * #G.edgeFinset) := Nat.mul_le_mul_left _ he
      _ = B * #G.edgeFinset := by unfold B; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (hf.bound (by omega) (hv.trans h₁))
  have hr' : 2 ≤ (r : ℝ) := by exact_mod_cast hr
  have hpow : 0 ≤ (2 : ℝ) - 1 / (r : ℝ) := by
    rw [sub_nonneg, div_le_iff₀ (by linarith : (0 : ℝ) < r)]
    linarith
  rw [inv_mul_le_iff₀ hB]
  refine (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr h₂) hpow).trans ?_
  have hindex : (r : ℝ) * (2 - 1 / (r : ℝ)) = ((r+(r-1) : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    have : (r : ℝ) ≠ 0 := by linarith
    field_simp
    ring
  rw [Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity), hindex, Real.rpow_natCast,
    pow_add]
  exact_mod_cast le

namespace NG

variable (K E : Type) [Field K] [Field E] [Algebra K E] [Finite E] [CharP E 2]

/-- Norm graph in characteristic two, so the equation rules out loops. -/
noncomputable def graph : SimpleGraph (E × Kˣ) where
  Adj x y := Algebra.norm K (x.1 + y.1) = (x.2 : K) * y.2
  symm := ⟨fun {x y} h => by rw [add_comm, mul_comm]; exact h⟩
  loopless := ⟨fun x h => by
    have : Algebra.norm K (x.1 + x.1) ≠ 0 := h.symm ▸ mul_ne_zero x.2.ne_zero x.2.ne_zero
    exact (Algebra.norm_ne_zero_iff.mp this) (CharTwo.add_self_eq_zero _)⟩

omit [Field E] [Algebra K E] [Finite E] [CharP E 2] in
lemma vcard [Fintype E] [Fintype K] [DecidableEq K] :
    Fintype.card (E × Kˣ) = Nat.card E * (Nat.card K - 1) := by
  rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_units]

lemma degree [Fintype E] [Fintype K] [DecidableEq K] [DecidableRel (graph K E).Adj] (x : E × Kˣ) :
    Nat.card E - 1 ≤ (graph K E).degree x := by
  classical
  let f (u : Eˣ) : (graph K E).neighborSet x :=
    ⟨(↑u - x.1, Units.mk0 (Algebra.norm K (u : E) / x.2)
      (div_ne_zero (Algebra.norm_ne_zero_iff.mpr u.ne_zero) x.2.ne_zero)), by
      change Algebra.norm K (x.1 + (↑u - x.1)) = ↑x.2 * (Algebra.norm K (u : E) / x.2)
      rw [add_sub_cancel, mul_div_cancel₀ _ x.2.ne_zero]⟩
  rw [← Nat.card_units, Nat.card_eq_fintype_card, ← card_neighborSet_eq_degree]
  exact Fintype.card_le_of_injective f fun u v h =>
    Units.ext (sub_left_inj.mp (congrArg (fun z => z.val.1) h))

lemma construction [Finite K] (r q : ℕ) (hr : 2 ≤ r) (hq : 2 ≤ q) (hK : Nat.card K = q)
    (hE : Nat.card E = q^(r-1)) (hf : NoGrid (graph K E) r) : Construction r 8 q := by
  classical
  let : Fintype E := Fintype.ofFinite E
  let : Fintype K := Fintype.ofFinite K
  let G := graph K E
  refine ⟨_,inferInstance,G,Classical.decRel _,?_,?_,hf⟩
  · rw [vcard, hK, hE]
    exact (Nat.mul_le_mul_left _ (Nat.sub_le q 1)).trans_eq (by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)])
  · have hge : 2 ≤ q^(r-1) := hq.trans (Nat.le_pow (by omega))
    have hd : Fintype.card (E × Kˣ) * (Nat.card E - 1) ≤ 2 * #G.edgeFinset := by
      rw [← G.sum_degrees_eq_twice_card_edges]
      simpa using (sum_le_sum (s := univ) (fun x _ => degree K E x))
    rw [vcard, hE, hK] at hd
    calc
      _ = q^(r-1) * q * q^(r-1) := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      _ ≤ q^(r-1) * (2*(q-1)) * (2*(q^(r-1)-1)) := by gcongr <;> omega
      _ = 4 * (q^(r-1) * (q-1) * (q^(r-1)-1)) := by ring
      _ ≤ _ := by omega

lemma firsts {n : ℕ} (x : Fin n → E × Kˣ) (y : E × Kˣ) (hx : Function.Injective x)
    (hxy : ∀ i, (graph K E).Adj (x i) y) : Function.Injective (fun i => (x i).1) := by
  intro i j he
  apply hx
  refine Prod.ext he (Units.ext (mul_right_cancel₀ y.2.ne_zero ?_))
  rw [← (show Algebra.norm K ((x i).1 + y.1) = ↑(x i).2 * (y.2 : K) from hxy i),
    show (x i).1 = (x j).1 from he]
  exact hxy j

lemma square [CharP K 2] [Finite K] : NoGrid (graph K K) 2 := by
  intro x y hx hy hxy
  have hx0 : ((x 0).2 : K) ≠ (x 1).2 := by
    intro h
    have e : (x 0).1 + (y 0).1 = (x 1).1 + (y 0).1 := by
      have h0 : Algebra.norm K ((x 0).1 + (y 0).1) = ↑(x 0).2 * ((y 0).2 : K) := hxy 0 0
      rw [h] at h0
      have h1 : Algebra.norm K ((x 1).1 + (y 0).1) = ↑(x 1).2 * ((y 0).2 : K) := hxy 1 0
      rw [Algebra.norm_self] at h0 h1
      exact h0.trans h1.symm
    exact (by decide : (0 : Fin 2) ≠ 1) (hx (Prod.ext (add_right_cancel e) (Units.ext h)))
  have eq (i j : Fin 2) : (x i).1 + (y j).1 = ↑(x i).2 * ((y j).2 : K) := by
    have e : Algebra.norm K ((x i).1 + (y j).1) = ↑(x i).2 * ((y j).2 : K) := hxy i j
    rw [Algebra.norm_self] at e
    exact e
  have e : (↑(x 0).2 - (↑(x 1).2 : K)) * (↑(y 0).2 - (↑(y 1).2 : K)) = 0 := by
    linear_combination -eq 0 0 + eq 0 1 + eq 1 0 - eq 1 1
  have hy0 := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr hx0))
  have hy1 := eq 0 0
  rw [hy0, ← eq 0 1] at hy1
  exact (by decide : (0 : Fin 2) ≠ 1) (hy (Prod.ext (add_left_cancel hy1) (Units.ext hy0)))

/- Three distinct evaluations of a Cauchy row combination determine its first
coefficient. -/
omit [Algebra K E] [Finite E] [CharP E 2] in
private lemma cauchy {a b c x y z u v w : E} (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u)
    (hyx : y ≠ x) (hzx : z ≠ x)
    (hu : a * (y+u) * (z+u) + b * (x+u) * (z+u) + c * (x+u) * (y+u) = 0)
    (hv : a * (y+v) * (z+v) + b * (x+v) * (z+v) + c * (x+v) * (y+v) = 0)
    (hw : a * (y+w) * (z+w) + b * (x+w) * (z+w) + c * (x+w) * (y+w) = 0) : a = 0 := by
  have h₂ : a+b+c = 0 := by
    have h : (a+b+c)*(u-v)*(v-w)*(w-u) = 0 := by
      linear_combination (w-v) * hu + (u-w) * hv + (v-u) * hw
    simp only [mul_eq_zero, sub_ne_zero.mpr huv, sub_ne_zero.mpr hvw,
      sub_ne_zero.mpr hwu, or_false] at h
    exact h
  have h₁ : a*(y+z)+b*(x+z)+c*(x+y) = 0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr huv)
    rw [zero_mul]
    linear_combination hu - hv - (u^2-v^2) * h₂
  have h₀ : a * (y-x) * (z-x) = 0 := by
    linear_combination hu + (x^2-u^2) * h₂ - (x+u) * h₁
  simp only [mul_eq_zero, sub_ne_zero.mpr hyx, sub_ne_zero.mpr hzx, or_false] at h₀
  exact h₀

lemma thomsen [Fintype K] (he : Nat.card E = Nat.card K ^ 2) : NoGrid (graph K E) 3 := by
  intro X Y hx hy hxy
  have ix := firsts K E X (Y 0) hx (fun i => hxy i 0)
  have iy := firsts K E Y (X 0) hy (fun j => (hxy 0 j).symm)
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic K E
  have hnorm (t : E) : algebraMap K E (Algebra.norm K t) = t * σ t := by
    rw [FiniteField.algebraMap_norm_eq_pow, he]
    have hK : 2 ≤ Nat.card K := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
    have hdiv : (Nat.card K ^ 2 - 1) / (Nat.card K - 1) = Nat.card K + 1 := by
      apply Eq.trans _ (Nat.mul_div_cancel_left (Nat.card K + 1) (by omega : 0 < Nat.card K - 1))
      congr 1
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ Nat.card K)
      rw [hk, Nat.add_sub_cancel_left, Nat.sub_eq_iff_eq_add (by nlinarith)]
      ring
    rw [hdiv, pow_succ', Nat.card_eq_fintype_card]
    rfl
  let x := (X 0).1
  let y := (X 1).1
  let z := (X 2).1
  let k (i : Fin 3) := algebraMap K E ((X i).2 : K)
  let a := (σ y - σ z) * k 0
  let b := (σ z - σ x) * k 1
  let c := (σ x - σ y) * k 2
  have hp (j : Fin 3) : a * (y+(Y j).1) * (z+(Y j).1) + b * (x+(Y j).1) * (z+(Y j).1)
      + c * (x+(Y j).1) * (y+(Y j).1) = 0 := by
    let d := algebraMap K E ((Y j).2 : K)
    let t := (Y j).1
    have hd : d ≠ 0 := (map_ne_zero (algebraMap K E)).mpr (Y j).2.ne_zero
    have eq (i : Fin 3) : k i * d = ((X i).1+t) * (σ (X i).1 + σ t) := by
      have h : Algebra.norm K ((X i).1+t) = ↑(X i).2 * ((Y j).2 : K) := hxy i j
      unfold k d
      rw [← map_mul, ← h, hnorm, map_add]
    apply mul_left_cancel₀ hd
    rw [mul_zero]
    unfold a b c
    have h0 : k 0 * d = (x+t) * (σ x + σ t) := eq 0
    have h1 : k 1 * d = (y+t) * (σ y + σ t) := eq 1
    have h2 : k 2 * d = (z+t) * (σ z + σ t) := eq 2
    change d * ((σ y - σ z) * k 0 * (y+t) * (z+t) + (σ z - σ x) * k 1 * (x+t) * (z+t) +
      (σ x - σ y) * k 2 * (x+t) * (y+t)) = 0
    linear_combination (σ y - σ z) * (y+t) * (z+t) * h0 + (σ z - σ x) * (x+t) * (z+t) * h1 +
      (σ x - σ y) * (x+t) * (y+t) * h2
  have h := cauchy E (iy.ne (by decide : (0 : Fin 3) ≠ 1))
    (iy.ne (by decide : (1 : Fin 3) ≠ 2)) (iy.ne (by decide : (2 : Fin 3) ≠ 0))
    (ix.ne (by decide : (1 : Fin 3) ≠ 0)) (ix.ne (by decide : (2 : Fin 3) ≠ 0))
    (hp 0) (hp 1) (hp 2)
  exact mul_ne_zero (sub_ne_zero.mpr (σ.injective.ne (ix.ne (by decide : (1 : Fin 3) ≠ 2))))
    ((map_ne_zero (algebraMap K E)).mpr (X 0).2.ne_zero) h

end NG

theorem lower_two : Lower 2 := by
  apply construction_lower 2 8 (by decide) (by decide)
  intro m hm
  let K := GaloisField 2 m
  have hK := GaloisField.card 2 m hm.ne'
  exact NG.construction K K 2 _ (by decide) (Nat.one_lt_two_pow hm.ne') hK
    (by simpa using hK) (NG.square K)

theorem lower_three : Lower 3 := by
  apply construction_lower 3 8 (by decide) (by decide)
  intro m hm
  let K := GaloisField 2 m
  let E := GaloisField 2 (m*2)
  have hm2 : m*2 ≠ 0 := by omega
  have hK : Nat.card K = 2^m := GaloisField.card 2 m hm.ne'
  have hE : Nat.card E = (2^m)^2 := (GaloisField.card 2 (m*2) hm2).trans (pow_mul 2 m 2)
  have hd : Module.finrank (ZMod 2) K ∣ Module.finrank (ZMod 2) E := by
    rw [GaloisField.finrank 2 hm.ne', GaloisField.finrank 2 hm2]
    exact dvd_mul_right _ _
  obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd hd
  let : Algebra K E := f.toRingHom.toAlgebra
  let : Fintype K := Fintype.ofFinite _
  exact NG.construction K E 3 _ (by decide) (Nat.one_lt_two_pow hm.ne') hK hE
    (NG.thomsen K E (by rw [hK]; exact hE))

theorem lower_of_le_three (r : ℕ) (hr : 2 ≤ r) (hu : r ≤ 3) : Lower r := by
  interval_cases r
  · exact lower_two
  · exact lower_three

end Erdos714
