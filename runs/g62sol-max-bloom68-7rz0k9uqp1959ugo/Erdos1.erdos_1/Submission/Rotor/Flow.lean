import Submission.Rotor.Core

/-!
The closed graph gives an integer relation for each vertex. The forward edges
and the last vertex make these relations independent modulo two. This allows
us to pass from a potential congruence to an integer flow on the closed graph.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ErdosRotor

private abbrev Vec (k : ℕ) := Fin k → ℤ

private def basisVec {k : ℕ} (i : Fin k) : Vec k := fun j => if j = i then 1 else 0

private def headVec {k : ℕ} (G : Graph k) : Head k → Vec k :=
  headValue (basisVec G.root) basisVec

private def angle {k : ℕ} (G : Graph k) (i : Fin k) (b : Bool) : Vec k :=
  basisVec i - headVec G (G.edge i b)

private def row {k : ℕ} (G : Graph k) (i : Fin k) : Vec k :=
  angle G i true + angle G i false

private def relations {k : ℕ} (G : Graph k) : Submodule ℤ (Vec k) :=
  Submodule.span ℤ (Set.range (row G))

variable {k : ℕ}

private lemma row_mem (G : Graph k) (i : Fin k) : row G i ∈ relations G :=
  Submodule.subset_span (Set.mem_range_self i)

private lemma row_apply (G : Graph k) (i j : Fin k) :
    row G i j = 2 * basisVec i j - headVec G (G.edge i true) j -
      headVec G (G.edge i false) j := by
  simp only [row, angle, Pi.add_apply, Pi.sub_apply]
  ring

private lemma headVec_edge_eq_zero (G : Graph k) {i j : Fin k} {b : Bool}
    (hr : j ≠ G.root) (hh : G.edge i b ≠ .inner j) :
    headVec G (G.edge i b) j = 0 := by
  cases he : G.edge i b with
  | inner t =>
      have hjt : j ≠ t := by
        intro h
        subst t
        exact hh he
      simp [headVec, headValue, basisVec, hjt]
  | win => simp [headVec, headValue, basisVec, hr]
  | lose => rfl

private lemma dvd_term_of_dvd_sum (f : Fin k → ℤ) (i : Fin k)
    (h : (2 : ℤ) ∣ ∑ j, f j) (hrest : ∀ j, j ≠ i → (2 : ℤ) ∣ f j) :
    (2 : ℤ) ∣ f i := by
  have hs : (2 : ℤ) ∣ ∑ j ∈ Finset.univ.erase i, f j :=
    Finset.dvd_sum fun j hj => hrest j (Finset.mem_erase.mp hj).1
  rw [← Finset.sum_erase_add Finset.univ f (Finset.mem_univ i)] at h
  simpa only [add_sub_cancel_left] using dvd_sub h hs

/-- Inspect the column immediately after each row, then the root column. -/
private lemma row_coeff_even (G : Graph k) (z : Fin k → ℤ)
    (h : ∀ j, (2 : ℤ) ∣ (∑ i, z i • row G i) j) : ∀ i, (2 : ℤ) ∣ z i := by
  have hcol (j : Fin k) : (2 : ℤ) ∣ ∑ i, z i * row G i j := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h j
  have hnotlast : ∀ n (i : Fin k), i.val = n → i.val + 1 < k → (2 : ℤ) ∣ z i := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro i hin hi
      let j : Fin k := ⟨i.val + 1, hi⟩
      have hj : j.val = i.val + 1 := rfl
      have hjr : j ≠ G.root := by
        intro h
        have he := congrArg Fin.val h
        rw [G.root_zero] at he
        omega
      have hji : j ≠ i := by
        intro h
        have he := congrArg Fin.val h
        omega
      obtain ⟨b, hb, hb'⟩ := G.next i j hj
      have hp : headVec G (G.edge i b) j = 1 := by
        simp [hb, headVec, headValue, basisVec]
      have hm := headVec_edge_eq_zero G hjr hb'
      have hrow : row G i j = -1 := by
        have hd : basisVec i j = 0 := if_neg hji
        rw [row_apply, hd]
        cases b <;> simp only [Bool.not_false, Bool.not_true] at hm <;> norm_num [hp, hm]
      have hrest (t : Fin k) (hti : t ≠ i) : (2 : ℤ) ∣ z t * row G t j := by
        by_cases ht : t.val < i.val
        · exact dvd_mul_of_dvd_left (ih t.val (by omega) t rfl (by omega)) _
        · have hjt : j.val ≤ t.val := by
            have hval : t.val ≠ i.val := fun e => hti (Fin.ext e)
            omega
          have hz (a : Bool) : headVec G (G.edge t a) j = 0 :=
            headVec_edge_eq_zero G hjr (fun he => (not_lt_of_ge hjt) (G.forward t a j he))
          rw [row_apply, hz true, hz false, sub_zero, sub_zero]
          exact ⟨z t * basisVec t j, by ring⟩
      have ht := dvd_term_of_dvd_sum (fun t => z t * row G t j) i (hcol j) hrest
      simpa [hrow] using ht
  intro i
  by_cases hi : i.val + 1 < k
  · exact hnotlast i.val i rfl hi
  · have hi' := i.isLt
    have hilast : i.val + 1 = k := by omega
    obtain ⟨hw, hl⟩ := G.last i hilast
    have hrow : row G i G.root = 2 * basisVec i G.root - 1 := by
      simp [row_apply, hw, hl, headVec, headValue, basisVec]
    have hrest (t : Fin k) (hti : t ≠ i) : (2 : ℤ) ∣ z t * row G t G.root := by
      have ht := t.isLt
      have hval : t.val ≠ i.val := fun e => hti (Fin.ext e)
      exact dvd_mul_of_dvd_left (hnotlast t.val t rfl (by omega)) _
    have ht := dvd_term_of_dvd_sum (fun t => z t * row G t G.root) i (hcol G.root) hrest
    change (2 : ℤ) ∣ z i * row G i G.root at ht
    rw [hrow, show z i * (2 * basisVec i G.root - 1) =
      2 * (z i * basisVec i G.root) - z i by ring] at ht
    simpa only [sub_sub_cancel] using dvd_sub (dvd_mul_right 2 (z i * basisVec i G.root)) ht

private lemma half_mem (G : Graph k) {v : Vec k}
    (hv : (2 : ℤ) • v ∈ relations G) : v ∈ relations G := by
  obtain ⟨z, hz⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hv
  have he := row_coeff_even G z (fun j => by rw [hz]; exact ⟨v j, rfl⟩)
  choose z' hz' using he
  refine (Submodule.mem_span_range_iff_exists_fun ℤ).mpr ⟨z', ?_⟩
  have hscale : (2 : ℤ) • (∑ i, z' i • row G i) = (2 : ℤ) • v := by
    rw [Finset.smul_sum, ← hz]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, ← hz' i]
  funext j
  have hj := congrFun hscale j
  simp only [Pi.smul_apply, smul_eq_mul] at hj
  exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) hj

private lemma pow_mem (G : Graph k) (n : ℕ) {v : Vec k}
    (hv : (2 : ℤ)^n • v ∈ relations G) : v ∈ relations G := by
  induction n with
  | zero => simpa using hv
  | succ n ih =>
      apply ih
      apply half_mem G
      simpa only [pow_succ', mul_smul] using hv

/-- Scan backwards. At index `i`, the potential is divisible by `2^i`, and
its quotient gives the corresponding multiple of the root vector. -/
private lemma scaled_basis_mem_aux (G : Graph k) (D : Fin k → ℤ) (hD : G.harmonic D)
    (i : Fin k) : ∃ d : ℤ, D i = (2 : ℤ)^i.val * d ∧
      (2 : ℤ)^(k - i.val) • basisVec i - d • basisVec G.root ∈ relations G := by
  suffices h : ∀ n (i : Fin k), k - i.val = n → ∃ d : ℤ, D i = (2 : ℤ)^i.val * d ∧
      (2 : ℤ)^(k - i.val) • basisVec i - d • basisVec G.root ∈ relations G from h _ i rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro i hin
    have hi := i.isLt
    have hhead (b : Bool) : ∃ d : ℤ,
        headValue ((2 : ℤ)^k) D (G.edge i b) = (2 : ℤ)^(i.val + 1) * d ∧
        (2 : ℤ)^(k - (i.val + 1)) • headVec G (G.edge i b) -
          d • basisVec G.root ∈ relations G := by
      cases he : G.edge i b with
      | inner j =>
          have hij := G.forward i b j he
          have hj := j.isLt
          obtain ⟨d, hd, hm⟩ := ih (k - j.val) (by omega) j rfl
          let c : ℤ := 2^(j.val - (i.val + 1))
          refine ⟨c * d, ?_, ?_⟩
          · change D j = (2 : ℤ)^(i.val + 1) * (c * d)
            rw [hd, ← mul_assoc]
            dsimp only [c]
            rw [← pow_add, Nat.add_sub_of_le (show i.val + 1 ≤ j.val by omega)]
          · have hc : c * (2 : ℤ)^(k - j.val) = (2 : ℤ)^(k - (i.val + 1)) := by
              dsimp only [c]
              rw [← pow_add]
              congr 1
              omega
            simpa only [headVec, headValue, smul_sub, smul_smul, hc] using
              (relations G).smul_mem c hm
      | win =>
          refine ⟨(2 : ℤ)^(k - (i.val + 1)), ?_, ?_⟩
          · change (2 : ℤ)^k = (2 : ℤ)^(i.val + 1) * (2 : ℤ)^(k - (i.val + 1))
            rw [← pow_add, Nat.add_sub_of_le (show i.val + 1 ≤ k by omega)]
          · simp [headVec, headValue]
      | lose => exact ⟨0, by simp [headValue], by simp [headVec, headValue]⟩
    obtain ⟨p, hp, hmp⟩ := hhead true
    obtain ⟨m, hm, hmm⟩ := hhead false
    refine ⟨p + m, ?_, ?_⟩
    · have h := hD i
      rw [hp, hm, pow_succ'] at h
      have heq : 2 * D i = 2 * ((2 : ℤ)^i.val * (p + m)) := h.trans (by ring)
      exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) heq
    · let c : ℤ := 2^(k - (i.val + 1))
      have hc : (2 : ℤ)^(k - i.val) = c * 2 := by
        change (2 : ℤ)^(k - i.val) = (2 : ℤ)^(k - (i.val + 1)) * 2
        rw [show k - i.val = (k - (i.val + 1)) + 1 by omega, pow_succ]
      have heq : (2 : ℤ)^(k - i.val) • basisVec i - (p + m) • basisVec G.root =
          c • row G i + (c • headVec G (G.edge i true) - p • basisVec G.root) +
            (c • headVec G (G.edge i false) - m • basisVec G.root) := by
        funext j
        rw [hc]
        simp only [row, angle, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply]
        ring
      rw [heq]
      exact (relations G).add_mem ((relations G).add_mem
        ((relations G).smul_mem c (row_mem G i)) hmp) hmm

private lemma scaled_basis_mem (G : Graph k) (D : Fin k → ℤ) (hD : G.harmonic D)
    (i : Fin k) :
    (2 : ℤ)^k • basisVec i - D i • basisVec G.root ∈ relations G := by
  obtain ⟨d, hd, hm⟩ := scaled_basis_mem_aux G D hD i
  have hp : (2 : ℤ)^i.val * (2 : ℤ)^(k - i.val) = (2 : ℤ)^k := by
    rw [← pow_add, Nat.add_sub_of_le i.isLt.le]
  simpa only [smul_sub, smul_smul, hp, ← hd] using
    (relations G).smul_mem ((2 : ℤ)^i.val) hm

private lemma scaled_head_mem (G : Graph k) (D : Fin k → ℤ) (hD : G.harmonic D)
    (a : Head k) : (2 : ℤ)^k • headVec G a -
      headValue ((2 : ℤ)^k) D a • basisVec G.root ∈ relations G := by
  cases a with
  | inner i => exact scaled_basis_mem G D hD i
  | win => simp [headVec, headValue]
  | lose => simp [headVec, headValue]

private lemma scaled_angle_mem (G : Graph k) (D : Fin k → ℤ) (hD : G.harmonic D)
    (i : Fin k) : (2 : ℤ)^k • angle G i true +
      G.coefficient D i • basisVec G.root ∈ relations G := by
  convert (relations G).sub_mem (scaled_basis_mem G D hD i)
    (scaled_head_mem G D hD (G.edge i true)) using 1
  funext j
  simp only [angle, Graph.coefficient, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

private def bitInt (b : Bool) : ℤ := if b then 1 else 0

private def delta (x y : Config k) (i : Fin k) : ℤ := bitInt (x i) - bitInt (y i)

private lemma bits_sub_eq (a : Fin k → ℤ) (x y : Config k) :
    bits a x - bits a y = ∑ i, delta x y i * a i := by
  rw [bits, bits, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases hx : x i <;> cases hy : y i <;> simp [delta, bitInt, hx, hy]

private lemma move_mem (G : Graph k) (D : Fin k → ℤ) (hD : G.harmonic D)
    (x y : Config k) (hm : G.modulus D ∣ bits (G.coefficient D) x - bits (G.coefficient D) y) :
    (∑ i, delta x y i • angle G i true) ∈ relations G := by
  have hroot : G.modulus D • basisVec G.root ∈ relations G := by
    simpa only [Graph.modulus, sub_smul] using scaled_basis_mem G D hD G.root
  have hdiff : (bits (G.coefficient D) x - bits (G.coefficient D) y) •
      basisVec G.root ∈ relations G := by
    obtain ⟨c, hc⟩ := hm
    rw [hc, mul_comm, ← smul_smul]
    exact (relations G).smul_mem c hroot
  have hsum : (2 : ℤ)^k • (∑ i, delta x y i • angle G i true) +
      (bits (G.coefficient D) x - bits (G.coefficient D) y) • basisVec G.root ∈ relations G := by
    rw [Finset.smul_sum, bits_sub_eq, Finset.sum_smul, ← Finset.sum_add_distrib]
    apply (relations G).sum_mem
    intro i _
    rw [smul_smul, mul_comm ((2 : ℤ)^k) (delta x y i)]
    simpa only [smul_add, smul_smul] using
      (relations G).smul_mem (delta x y i) (scaled_angle_mem G D hD i)
  apply pow_mem G k
  simpa only [add_sub_cancel_right] using (relations G).sub_mem hsum hdiff

private def divergence (G : Graph k) (f : Fin k → Bool → ℤ) : Vec k :=
  ∑ i, (f i true • angle G i true + f i false • angle G i false)

private lemma divergence_neg (G : Graph k) (f : Fin k → Bool → ℤ) :
    divergence G (fun i b => -f i b) = -divergence G f := by
  simp only [divergence, neg_smul, ← neg_add, Finset.sum_neg_distrib]

private def cutSum (U : Finset (Fin k)) : Vec k →ₗ[ℤ] ℤ where
  toFun v := ∑ j ∈ U, v j
  map_add' v w := by simp only [Pi.add_apply, Finset.sum_add_distrib]
  map_smul' c v := by simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]

private def destWeight (U : Finset (Fin k)) (o : Option (Fin k)) : ℤ :=
  o.elim 0 (fun j => if j ∈ U then 1 else 0)

private lemma destWeight_bounds (U : Finset (Fin k)) (o : Option (Fin k)) :
    0 ≤ destWeight U o ∧ destWeight U o ≤ 1 := by
  cases o with
  | none => simp [destWeight]
  | some j => by_cases hj : j ∈ U <;> simp [destWeight, hj]

private lemma cutSum_basis (U : Finset (Fin k)) (i : Fin k) :
    cutSum U (basisVec i) = if i ∈ U then 1 else 0 := by
  change (∑ j ∈ U, if j = i then (1 : ℤ) else 0) = _
  rw [Finset.sum_ite_eq']

private lemma cutSum_head (G : Graph k) (U : Finset (Fin k)) (a : Head k) :
    cutSum U (headVec G a) = destWeight U (G.closed a) := by
  cases a <;> simp [headVec, headValue, destWeight, Graph.closed, cutSum_basis]

private lemma cutSum_angle (G : Graph k) (U : Finset (Fin k)) (i : Fin k) (b : Bool) :
    cutSum U (angle G i b) = (if i ∈ U then 1 else 0) -
      destWeight U (G.closed (G.edge i b)) := by
  rw [angle, map_sub, cutSum_basis, cutSum_head]

/-- Across the cut of vertices having positive outgoing flow, every edge
contributes nonnegatively. Conservation then keeps every positive selected
edge inside this cut, which is forbidden by acyclicity. -/
private lemma flow_nonpos (G : Graph k) (x : Config k) (hx : G.acyclic x)
    (f : Fin k → Bool → ℤ) (hdiv : divergence G f = 0)
    (hclose : ∀ i, f i true ≤ f i false + 1 ∧ f i false ≤ f i true + 1)
    (hmax : ∀ i b, f i b ≤ f i (x i)) : ∀ i b, f i b ≤ 0 := by
  let U : Finset (Fin k) := Finset.univ.filter fun i => 0 < f i true ∨ 0 < f i false
  have hmem (i : Fin k) : i ∈ U ↔ 0 < f i true ∨ 0 < f i false := by simp [U]
  have hprod (i : Fin k) (b : Bool) : 0 ≤ f i b * cutSum U (angle G i b) := by
    rw [cutSum_angle]
    have hw := destWeight_bounds U (G.closed (G.edge i b))
    by_cases hi : i ∈ U
    · have hf : 0 ≤ f i b := by
        have hp := (hmem i).mp hi
        have hb := hclose i
        cases b <;> omega
      apply mul_nonneg hf
      simp only [hi, if_true]
      omega
    · have hf : f i b ≤ 0 := by
        rw [hmem] at hi
        cases b <;> omega
      apply mul_nonneg_of_nonpos_of_nonpos hf
      simp only [hi, if_false]
      omega
  have hcut : (∑ i, (f i true * cutSum U (angle G i true) +
      f i false * cutSum U (angle G i false))) = 0 := by
    simpa only [divergence, map_sum, map_add, LinearMap.map_smul, smul_eq_mul, map_zero] using
      congrArg (cutSum U) hdiv
  have hzero (i : Fin k) (b : Bool) : f i b * cutSum U (angle G i b) = 0 := by
    have hs := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => add_nonneg (hprod i true) (hprod i false))).mp hcut i (Finset.mem_univ i)
    have hp := hprod i true
    have hm := hprod i false
    cases b <;> omega
  have hclosed (i : Fin k) (hi : i ∈ U) : ∃ j ∈ U, G.follows x i j := by
    have hp : 0 < f i (x i) := ((hmem i).mp hi).elim
      (fun ht => lt_of_lt_of_le ht (hmax i true)) (fun hf => lt_of_lt_of_le hf (hmax i false))
    have hz : cutSum U (angle G i (x i)) = 0 :=
      (mul_eq_zero.mp (hzero i (x i))).resolve_left (ne_of_gt hp)
    rw [cutSum_angle, if_pos hi] at hz
    unfold Graph.follows
    cases he : G.closed (G.edge i (x i)) with
    | none => simp [destWeight, he] at hz
    | some j =>
        have hj : j ∈ U := by
          by_contra hj
          simp [destWeight, he, hj] at hz
        exact ⟨j, hj, rfl⟩
  intro i b
  by_contra hb
  have hp : 0 < f i b := lt_of_not_ge hb
  have hi : i ∈ U := by
    rw [hmem]
    cases b
    · exact Or.inr hp
    · exact Or.inl hp
  exact hx U ⟨i, hi⟩ hclosed

/-- The difference of the selected-edge vectors is a combination of rows.
After subtracting it from that row combination, `y` selects the larger edge
count at each vertex and `x` the smaller. -/
private lemma eq_of_move_mem (G : Graph k) {x y : Config k}
    (hx : G.acyclic x) (hy : G.acyclic y)
    (hv : (∑ i, delta x y i • angle G i true) ∈ relations G) : x = y := by
  obtain ⟨z, hz⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hv
  let f (i : Fin k) (b : Bool) : ℤ := if b then z i - delta x y i else z i
  have hdiv : divergence G f = 0 := by
    have he : divergence G f =
        (∑ i, z i • row G i) - (∑ i, delta x y i • angle G i true) := by
      rw [divergence, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      change (z i - delta x y i) • angle G i true + z i • angle G i false = _
      rw [row, sub_smul, smul_add]
      abel
    rw [he, hz, sub_self]
  have hclose (i : Fin k) : f i true ≤ f i false + 1 ∧ f i false ≤ f i true + 1 := by
    cases hxi : x i <;> cases hyi : y i <;> simp [f, delta, bitInt, hxi, hyi] <;> omega
  have hmax (i : Fin k) (b : Bool) : f i b ≤ f i (y i) := by
    cases hxi : x i <;> cases hyi : y i <;> cases b <;>
      simp [f, delta, bitInt, hxi, hyi]
  have hmin (i : Fin k) (b : Bool) : -f i b ≤ -f i (x i) := by
    cases hxi : x i <;> cases hyi : y i <;> cases b <;>
      simp [f, delta, bitInt, hxi, hyi]
  have hnonpos := flow_nonpos G y hy f hdiv hclose hmax
  have hneg : divergence G (fun i b => -f i b) = 0 := by rw [divergence_neg, hdiv, neg_zero]
  have hclose' (i : Fin k) : -f i true ≤ -f i false + 1 ∧ -f i false ≤ -f i true + 1 := by
    have hb := hclose i
    omega
  have hnonneg := flow_nonpos G x hx (fun i b => -f i b) hneg hclose' hmin
  have hf (i : Fin k) (b : Bool) : f i b = 0 :=
    le_antisymm (hnonpos i b) (neg_nonpos.mp (hnonneg i b))
  funext i
  have ht : z i - delta x y i = 0 := hf i true
  have hf' : z i = 0 := hf i false
  have hd : delta x y i = 0 := by omega
  cases hxi : x i <;> cases hyi : y i <;> simp [delta, bitInt, hxi, hyi] at hd ⊢

/-- Harmonic bit sums modulo the graph's modulus distinguish the acyclic configurations. -/
theorem acyclic_injective {k : ℕ} (G : Graph k) (D : Fin k → ℤ) (hD : G.harmonic D)
    {x y : Config k} (hx : G.acyclic x) (hy : G.acyclic y)
    (hm : G.modulus D ∣ bits (G.coefficient D) x - bits (G.coefficient D) y) : x = y :=
  eq_of_move_mem G hx hy (move_mem G D hD x y hm)

end ErdosRotor
