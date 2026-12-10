import FormalConjecturesUtil

/-!
# Binary-scale endgame for extremal numbers

A function with a positive monomial asymptotic has no gap between cofinal lower
coefficients and eventual lower coefficients after normalization by any fixed power.
The midpoint of consecutive binary-plane orders stays uniformly far from every
binary-plane order, also after blowing up. We combine these facts for extremal numbers.
-/

open Filter Asymptotics SimpleGraph
open scoped Topology Classical
noncomputable section

namespace Erdos713.BinaryEndgame

/-- A cofinal lower bound on the coefficient when normalized by `n ^ r`.
Useful even if the normalized values are not bounded. -/
def Peak (f : ℕ → ℝ) (r K : ℝ) : Prop :=
  ∀ t : ℝ, t < K → ∃ᶠ n : ℕ in atTop, t ≤ f n / (n : ℝ) ^ r

/-- The limiting exponent and coefficient in a positive pure power asymptotic. -/
def Law (f : ℕ → ℝ) (a c : ℝ) : Prop :=
  IsEquivalent atTop f (fun n ↦ c * (n : ℝ) ^ a)

lemma tendsto_normalized_of_law {f : ℕ → ℝ} {a c : ℝ} (hc : c ≠ 0) (h : Law f a c) :
    Tendsto (fun n ↦ f n / (n : ℝ) ^ a) atTop (𝓝 c) := by
  have hz : ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ a ≠ 0 := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    exact mul_ne_zero hc (Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < n by omega)) _).ne'
  have h1 := (isEquivalent_iff_tendsto_one hz).1 h
  have h2 := h1.mul_const c
  rw [one_mul] at h2
  apply h2.congr'
  exact Eventually.of_forall fun n ↦ by
    change (f n / (c * (n : ℝ) ^ a)) * c = f n / (n : ℝ) ^ a
    field_simp

lemma normalize_eq {f : ℕ → ℝ} (a r : ℝ) :
    (fun n ↦ (f n / (n : ℝ) ^ a) * (n : ℝ) ^ (a-r)) =ᶠ[atTop]
      fun n ↦ f n / (n : ℝ) ^ r := by
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [Real.rpow_sub hn']
  field_simp [(Real.rpow_pos_of_pos hn' a).ne', (Real.rpow_pos_of_pos hn' r).ne']

lemma tendsto_normalized_of_lt {f : ℕ → ℝ} {a c r : ℝ} (h : Law f a c)
    (hc : 0 < c) (ha : a < r) : Tendsto (fun n ↦ f n / (n : ℝ) ^ r) atTop (𝓝 0) := by
  have h1 := tendsto_normalized_of_law hc.ne' h
  have h2 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (a - r)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_rpow_neg_atTop (sub_pos.mpr ha)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa using (h1.mul h2).congr' (normalize_eq a r)

lemma tendsto_normalized_of_gt {f : ℕ → ℝ} {a c r : ℝ} (h : Law f a c)
    (hc : 0 < c) (ha : r < a) : Tendsto (fun n ↦ f n / (n : ℝ) ^ r) atTop atTop := by
  have h1 := tendsto_normalized_of_law hc.ne' h
  have h2 := (tendsto_rpow_atTop (sub_pos.mpr ha)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  exact (Tendsto.pos_mul_atTop hc h1 h2).congr' (normalize_eq a r)

/-- A positive cofinal peak forces the power exponent to be at least the normalizing exponent. -/
lemma exponent_ge_of_peak {f : ℕ → ℝ} {r K a c : ℝ} (h : Law f a c) (hc : 0 < c)
    (hp : Peak f r K) (hK : 0 < K) : r ≤ a := by
  by_contra! ha
  obtain ⟨n, hl, hu⟩ := ((hp _ (half_lt_self hK)).and_eventually
    ((tendsto_normalized_of_lt h hc ha).eventually_lt_const (half_pos hK))).exists
  exact (not_lt_of_ge hl) hu

/-- An eventually bounded normalized extremal number rules out a strictly larger exponent. -/
lemma exponent_le_of_bounded {f : ℕ → ℝ} {a c r C : ℝ} (h : Law f a c) (hc : 0 < c)
    (hb : ∀ᶠ n in atTop, f n / (n : ℝ) ^ r ≤ C) : a ≤ r := by
  by_contra! ha
  obtain ⟨n, hl, hu⟩ := ((tendsto_normalized_of_gt h hc ha).eventually (eventually_ge_atTop (C+1)) |>.and hb).exists
  linarith

lemma mulCoeff_ge_of_peak {f : ℕ → ℝ} {r K c : ℝ} (h : Law f r c)
    (hc : 0 < c) (hp : Peak f r K) : K ≤ c := by
  by_contra! h'
  obtain ⟨n, hl, hu⟩ := ((hp _ (show (K+c)/2 < K by linarith)).and_eventually
    ((tendsto_normalized_of_law hc.ne' h).eventually_lt_const (show c < (K+c)/2 by linarith))).exists
  exact (not_lt_of_ge hl) hu

/-- In the presence of a power law, *any* strict lower approximation to a cofinal positive
coefficient is in fact an eventual lower bound. A separate same-order upper estimate is not
needed for this transfer. -/
theorem eventually_ge_of_peak {f : ℕ → ℝ} {a c r K t : ℝ}
    (h : Law f a c) (hc : 0 < c) (hp : Peak f r K) (hK : 0 < K) (ht : t < K) :
    ∀ᶠ n in atTop, t ≤ f n / (n : ℝ) ^ r := by
  rcases lt_or_eq_of_le (exponent_ge_of_peak h hc hp hK) with hlt | rfl
  · exact (tendsto_normalized_of_gt h hc hlt).eventually (eventually_ge_atTop t)
  · exact (tendsto_normalized_of_law hc.ne' h).eventually_const_le (ht.trans_le (mulCoeff_ge_of_peak h hc hp))

/-- Scale `b` binary-plane blowups and the intermediate order. -/
def midpoint (b k : ℕ) : ℕ := 2 * b * 4 ^ k

lemma midpoint_pos {b : ℕ} (hb : 0 < b) (k : ℕ) : 0 < midpoint b k := by
  dsimp [midpoint]; positivity

lemma tendsto_midpoint {b : ℕ} (hb : 0 < b) : Tendsto (midpoint b) atTop atTop := by
  apply tendsto_atTop_mono _ tendsto_id
  intro k
  have h := Nat.lt_pow_self (n := k) (a := 4) (by decide)
  change k ≤ 2 * b * 4 ^ k
  calc k ≤ 4 ^ k := h.le
       _ ≤ 2 * b * 4 ^ k := Nat.le_mul_of_pos_left _ (by omega)

/-- A coarse multiplicative neighborhood of any blown-up binary-plane scale. -/
def NearBinary (b n : ℕ) : Prop := ∃ j : ℕ,
  (2/3 : ℝ) * n ≤ (b : ℝ) * 4 ^ j ∧ (b : ℝ) * 4 ^ j ≤ 3/2 * n

lemma midpoint_not_nearBinary {b : ℕ} (hb : 0 < b) (k : ℕ) : ¬ NearBinary b (midpoint b k) := by
  rintro ⟨j, hj, hj'⟩
  have hp : 0 < (b : ℝ) * (4:ℝ)^k := mul_pos (by exact_mod_cast hb) (by positivity)
  push_cast [midpoint] at hj hj'
  by_cases h : j ≤ k
  · have hbound := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (a := (4:ℝ)) (by norm_num) h)
      (Nat.cast_nonneg b : (0 : ℝ) ≤ b)
    linarith
  · have hk : k+1 ≤ j := by omega
    have hbound := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (a := (4:ℝ)) (by norm_num) hk)
      (Nat.cast_nonneg b : (0 : ℝ) ≤ b)
    rw [pow_succ] at hbound
    linarith

noncomputable def coeff (b : ℕ) : ℝ := Real.sqrt b / 2
lemma coeff_pos {b : ℕ} (hb : 0 < b) : 0 < coeff b := by unfold coeff; positivity

/-- Normalizing exponent for the binary-plane construction. -/
abbrev r₀ : ℝ := 3 / 2

noncomputable def ext {V : Type*} (H : SimpleGraph V) (n : ℕ) : ℝ := extremalNumber n H

/-- The universal assertion in the spec, abstracted for transport to any finite vertex type. -/
def AllFiniteLaw : Prop := ∀ (q : ℕ) (H : SimpleGraph (Fin q)), H.IsBipartite →
  2 ≤ H.edgeFinset.card → ∃ a c : ℝ, a ∈ Set.Ico 1 2 ∧ 0 < c ∧ Law (ext H) a c

theorem law_on_fintype {V : Type*} [Fintype V] {H : SimpleGraph V}
    (hall : AllFiniteLaw) (hB : H.IsBipartite) (hE : 2 ≤ H.edgeFinset.card) :
    ∃ a c : ℝ, a ∈ Set.Ico 1 2 ∧ 0 < c ∧ Law (ext H) a c := by
  classical
  let e := Fintype.equivFin V
  let H' := H.map e
  have he : H ≃g H' := Iso.map e H
  have hB' : H'.IsBipartite := hB.of_hom he.symm.toHom
  have hE' : 2 ≤ H'.edgeFinset.card := he.card_edgeFinset_eq ▸ hE
  obtain ⟨a, c, ha, hc, h⟩ := hall _ H' hB' (by convert! hE')
  refine ⟨a, c, ha, hc, ?_⟩
  have hExt : ext H = ext H' := funext fun n ↦ by simp only [ext, extremalNumber_congr_right he]
  rwa [hExt]

/-- Passing to an arbitrary cofinal subsequence for a lower construction. -/
lemma peak_of_subseq {f : ℕ → ℝ} {r K : ℝ} (n : ℕ → ℕ) (hco : Tendsto n atTop atTop)
    {g : ℕ → ℝ} (hl : ∀ᶠ i in atTop, g i ≤ f (n i) / (n i : ℝ) ^ r)
    (ht : Tendsto g atTop (𝓝 K)) : Peak f r K := by
  intro t htk
  apply hco.frequently
  apply Eventually.frequently
  filter_upwards [ht.eventually_const_le htk, hl] with i hi hi'
  exact hi.trans hi'

/-- The exact lower-bound inequality supplied by the affine binary polarity construction. -/
def BinaryLower {V : Type*} (H : SimpleGraph V) (b : ℕ) : Prop := ∀ m : ℕ, m ≠ 0 →
  (b*(2^m)^2)*(b*(2^m-1)) ≤ 2 * extremalNumber (b*(2^m)^2) H

lemma affine_size_pow {b q : ℕ} (hb : 0 < b) :
    (↑(b * q ^ 2) : ℝ) ^ r₀ = ((b:ℝ) * Real.sqrt b) * (q:ℝ)^3 := by
  push_cast
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul (Nat.cast_nonneg q)]
  have ha : (b : ℝ) ^ r₀ = b * Real.sqrt b := by
    rw [show r₀ = (1 : ℝ) + 1/2 by norm_num [r₀], Real.rpow_add (by exact_mod_cast hb),
       Real.rpow_one, ←Real.sqrt_eq_rpow]
  rw [ha, show (↑(2:ℕ) : ℝ) * r₀ = (3:ℕ) by norm_num [r₀], Real.rpow_natCast]

/-- Affine binary orders suffice for `Peak`; no prime gaps or order interpolation. -/
lemma peak_of_binary_lower {V : Type*} {H : SimpleGraph V} {b : ℕ} (hb : 0 < b)
    (h : BinaryLower H b) : Peak (ext H) r₀ (coeff b) := by
  let n : ℕ → ℕ := fun m ↦ b * (2^m)^2
  apply peak_of_subseq n (g := fun m : ℕ ↦ (coeff b) * (1-(2:ℝ)⁻¹^m))
  · apply tendsto_atTop_mono ?_ tendsto_id
    intro m
    dsimp [n]
    calc m ≤ 2^m := (Nat.lt_pow_self (a := 2) (by decide)).le
         _ ≤ (2^m)^2 := Nat.le_self_pow (by decide) _
         _ ≤ b * (2^m)^2 := Nat.le_mul_of_pos_left _ hb
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with m hm
    let q : ℕ := 2^m
    have hq : (0 : ℕ) < q := pow_pos (by decide) _
    have hs : (↑(n m) : ℝ) ^ r₀ = ((b:ℝ) * Real.sqrt b) * (q:ℝ)^3 := affine_size_pow hb
    have hl := h m (by omega)
    change (b*q^2) * (b*(q-1)) ≤ 2 * extremalNumber (n m) H at hl
    have hnum := Nat.cast_le (α := ℝ).2 hl
    push_cast [Nat.cast_sub (show 1 ≤ q by omega)] at hnum
    have hqin : (((2:ℝ)⁻¹)^m) = (q:ℝ)⁻¹ := by simp [q]
    rw [hqin]
    apply (le_div_iff₀ (by positivity : 0 < (↑(n m):ℝ)^r₀)).2
    rw [hs, ext]
    unfold coeff
    have hq' : (0:ℝ)<q := by exact_mod_cast hq
    have hb' : (0:ℝ)≤b := Nat.cast_nonneg _
    calc √(b:ℝ) / 2 * (1 - (q:ℝ)⁻¹) * ((b * √(b:ℝ)) * (q:ℝ)^3) =
        ((b:ℝ)*q^2)*(b*(q-1))/2 := by field_simp; nlinarith [Real.sq_sqrt hb']
         _ ≤ _ := by linarith
  · have hl : Tendsto (fun m : ℕ ↦ ((2:ℝ)⁻¹)^m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub hl).const_mul (coeff b)

/-- Finite (constant-tolerance) version of approximate-binary-order transfer. -/
lemma nearBinary_of_size_chart {b n N k : ℕ} {e : ℝ} (he : e ≤ 1/100)
    (hnl : (1-e) * n ≤ (N:ℝ)*b) (hnu : (N:ℝ)*b ≤ (1+e)*n)
    (hchart : |Real.sqrt N / (2:ℝ)^k - 1| ≤ 1/10) : NearBinary b n := by
  have hp : (0 : ℝ) < (2:ℝ)^k := by positivity
  obtain ⟨hl,hu⟩ := abs_le.1 hchart
  have hlow := (le_div_iff₀ hp).1 (show (9/10 : ℝ) ≤ √(N:ℝ)/(2:ℝ)^k by linarith)
  have hhig := (div_le_iff₀ hp).1 (show √(N:ℝ)/(2:ℝ)^k ≤ 11/10 by linarith)
  have hlow' := pow_le_pow_left₀ (show (0:ℝ)≤(9/10 : ℝ)*2^k by positivity) hlow 2
  have hhig' := pow_le_pow_left₀ (Real.sqrt_nonneg _) hhig 2
  have hbin : ((2:ℝ)^k)^2 = 4^k := by rw [←pow_mul, Nat.mul_comm, pow_mul]; norm_num
  rw [mul_pow, hbin, Real.sq_sqrt (Nat.cast_nonneg _)] at hlow'
  rw [mul_pow, hbin, Real.sq_sqrt (Nat.cast_nonneg _)] at hhig'
  have hlowB := mul_le_mul_of_nonneg_right hlow' (Nat.cast_nonneg b)
  have hhigB := mul_le_mul_of_nonneg_right hhig' (Nat.cast_nonneg b)
  have herr := mul_le_mul_of_nonneg_right he (Nat.cast_nonneg n)
  exact ⟨k, by linarith, by linarith⟩

/-- Twice the edge count, with the same normalization as the stability modules. -/
def twiceE {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ := 2 * (G.edgeFinset.card : ℝ)

/-- Critical degree-sum scale at clone budget `b`. -/
def scale (n b : ℕ) : ℝ := Real.sqrt ((b:ℝ)*n) * n

lemma scale_eq (n b : ℕ) : scale n b = 2 * coeff b * (n:ℝ)^r₀ := by
  unfold scale coeff
  rw [Real.sqrt_mul (Nat.cast_nonneg _)]
  rcases n.eq_zero_or_pos with rfl | hn
  · norm_num [r₀]
  · rw [show r₀ = 1 / 2 + (1:ℝ) by norm_num [r₀], Real.rpow_add (by exact_mod_cast hn),
      Real.rpow_one, ←Real.sqrt_eq_rpow]
    ring

/-- The complete endgame, parametrized by the two combinatorial predicates, for use after
merging the four vertical proofs. The tolerances in B and C are arbitrary strictly positive
constants ≤1/100. D is needed only at an absolute tolerance of 1/10, on arbitrarily large
quotients. C's macro predicate can directly encode `C4`- and non-Fano-freeness. Its `e` can
incorporate constant losses such as peeling a low-degree part. -/
theorem disproof_from_interfaces {V : ℕ → Type*} [∀ b, Fintype (V b)]
    (H : ∀ b, SimpleGraph (V b))
    (bookOK : (b n : ℕ) → SimpleGraph (Fin n) → Prop)
    (macroOK : (N : ℕ) → SimpleGraph (Fin N) → Prop)
    (A : ∀ᶠ b : ℕ in atTop,
      (H b).IsBipartite ∧ 2 ≤ (H b).edgeFinset.card ∧ BinaryLower (H b) b)
    (B : ∀ δ : ℝ, 0 < δ → δ ≤ 1/100 → ∀ᶠ b : ℕ in atTop, ∀ a c : ℝ,
      a ∈ Set.Ico 1 2 → r₀ ≤ a → 0 < c → (a = r₀ → coeff b ≤ c) → Law (ext (H b)) a c →
      ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n), (H b).Free G ∧ bookOK b n G ∧
        (1-δ) * scale n b ≤ twiceE G)
    (C : ∀ e : ℝ, 0 < e → e ≤ 1/100 → ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/100 ∧
      ∀ᶠ b : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
      (H b).Free G → bookOK b n G → (1-δ)*scale n b ≤ twiceE G →
      ∃ (N : ℕ) (Q : SimpleGraph (Fin N)),
        (1-e)*n ≤ (N:ℝ)*b ∧ (N:ℝ)*b ≤ (1+e)*n ∧ macroOK N Q ∧
        (1-e)*N*Real.sqrt N ≤ twiceE Q ∧ ∀ v, (Q.degree v:ℝ) ≤ (1+e)*Real.sqrt N)
    (D : ∃ e : ℝ, 0 < e ∧ e ≤ 1/100 ∧ ∀ᶠ N : ℕ in atTop, ∀ Q : SimpleGraph (Fin N),
      macroOK N Q → (1-e)*N*Real.sqrt N ≤ twiceE Q →
      (∀ v, (Q.degree v:ℝ) ≤ (1+e)*Real.sqrt N) →
      ∃ k : ℕ, |Real.sqrt N / (2:ℝ)^k - 1| ≤ 1/10) : ¬ AllFiniteLaw := by
  intro hall
  obtain ⟨e, he, heb, hD⟩ := D
  obtain ⟨N₀, hD⟩ := eventually_atTop.1 hD
  obtain ⟨δ, hδ, hd, hC⟩ := C e he heb
  obtain ⟨b, hA, hB, hC, hb⟩ := (A.and ((B δ hδ hd).and (hC.and (eventually_ge_atTop (1:ℕ))))).exists
  obtain ⟨hbip, hedge, hlo⟩ := hA
  have hb' : 0 < b := by omega
  obtain ⟨a, c, ha, hc, hlaw⟩ := law_on_fintype hall hbip hedge
  have hpe := peak_of_binary_lower hb' hlo
  have hexa := exponent_ge_of_peak hlaw hc hpe (coeff_pos hb')
  have hcbd : a = r₀ → coeff b ≤ c := fun har ↦ mulCoeff_ge_of_peak (har ▸ hlaw) hc hpe
  obtain ⟨m, ⟨G, hf, hbo, hdense⟩, hQ, hm⟩ := (((tendsto_midpoint hb').eventually
    (hB a c ha hexa hc hcbd hlaw)).and (((tendsto_midpoint hb').eventually hC).and
      ((tendsto_midpoint hb').eventually (eventually_ge_atTop (2*N₀*b))))).exists
  obtain ⟨N,Q,hlo',hhi,hf',hdQ,hdeg⟩ := hQ G hf hbo hdense
  have hN : N₀ ≤ N := by
    by_contra! hl
    have hm' : (2:ℝ) * N₀ * b ≤ midpoint b m := by exact_mod_cast hm
    have hle := mul_le_mul_of_nonneg_right heb (Nat.cast_nonneg (midpoint b m))
    have hnneg := Nat.cast_nonneg (midpoint b m) (α := ℝ)
    have hprod := mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hl : (N:ℝ) < N₀) (by exact_mod_cast hb' : (0:ℝ)<b)
    linarith
  obtain ⟨k, hk⟩ := hD N hN Q hf' hdQ hdeg
  exact midpoint_not_nearBinary hb' m (nearBinary_of_size_chart heb hlo' hhi hk)

end Erdos713.BinaryEndgame
