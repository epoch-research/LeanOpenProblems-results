import FormalConjecturesUtil

/-! # Lower tail in a finite independent-key model

The estimate is stated for any positive expectation functional satisfying the
joint moment identities of independent, possibly inhomogeneous, Bernoulli
keys. Only finitely many edge indicators occur in each estimate.
-/

namespace Erdos66.KeyLower

open Finset
noncomputable section

variable {V : Type*} [DecidableEq V]

/-- Indicator that all keys in a given finite set have been selected. -/
def hit (e : Finset V) (x : Finset V) : ℝ := if e ⊆ x then 1 else 0

private lemma hit_nonneg (e x : Finset V) : 0 ≤ hit e x := by simp [hit]; split <;> norm_num
private lemma hit_le_one (e x : Finset V) : hit e x ≤ 1 := by simp [hit]; split <;> norm_num
@[simp] private lemma hit_empty (x : Finset V) : hit ∅ x = 1 := by simp [hit]
@[simp] private lemma hit_union_keys (e f x : Finset V) : hit (e ∪ f) x = hit e x * hit f x := by
  by_cases h : e ⊆ x <;> by_cases k : f ⊆ x <;> simp [hit, h, k, Finset.union_subset_iff]

private lemma hit_pin (e P x : Finset V) : hit e (x ∪ P) = hit (e \ P) x := by
  have : e ⊆ x ∪ P ↔ e \ P ⊆ x := by
    constructor
    · intro h a ha
      rcases Finset.mem_union.mp (h (mem_sdiff.mp ha).1) with hx|hp
      · exact hx
      · exact False.elim ((mem_sdiff.mp ha).2 hp)
    · intro h a ha
      by_cases hp : a ∈ P
      · exact mem_union_right _ hp
      · exact mem_union_left _ (h (mem_sdiff.mpr ⟨ha, hp⟩))
  simp [hit, this]

private lemma hit_mono (e : Finset V) {x y : Finset V} (h : x ⊆ y) : hit e x ≤ hit e y := by
  by_cases k : e ⊆ x
  · simp [hit, k, k.trans h]
  · simp [hit, k, apply_ite]

abbrev ExpFun (V : Type*) := (Finset V → ℝ) →ₗ[ℝ] ℝ

/-- Key probabilities determine every finite joint moment. -/
def KeyLaw (P : ExpFun V) (p : V → ℝ) : Prop := ∀ s : Finset V, P (hit s) = ∏ v ∈ s, p v

private def pin (P : Finset V) (f : Finset V → ℝ) (x : Finset V) : ℝ := f (x ∪ P)

private lemma pin_hit (t : Finset V) (f : ExpFun V) (p : V → ℝ) (h : KeyLaw f p)
    (e : Finset V) : f (hit t * hit e) = (∏ v ∈ t, p v) * f (pin t (hit e)) := by
  have h1 : hit t * hit e = hit (t ∪ e) := funext fun x => (hit_union_keys ..).symm
  have h2 : pin t (hit e) = hit (e \ t) := funext fun x => hit_pin ..
  rw [h1, h2, h (t ∪ e), h (e \ t)]
  have hu : t ∪ (e \ t) = t ∪ e := by ext; simp
  rw [← hu, Finset.prod_union (by exact disjoint_sdiff_self_right : Disjoint t (e \ t))]

private def factor (t : ℝ) (e : Finset V) : Finset V → ℝ := 1 - t • hit e
private def lap (t : ℝ) (A : Finset (Finset V)) : Finset V → ℝ := ∏ a ∈ A, factor t a

private lemma pin_lap (t : ℝ) (A : Finset (Finset V)) (s : Finset V)
    (E : ExpFun V) (p : V → ℝ) (h : KeyLaw E p) :
    E (hit s * lap t A) = (∏ v ∈ s, p v) * E (pin s (lap t A)) := by
  -- Expand the product in the span of the cylinder indicators.
  have expansion : lap t A = ∑ T ∈ A.powerset,
        ((-t)^T.card) • (hit (T.biUnion id)) := by
    ext x
    simp only [lap, factor, Finset.prod_apply, Pi.sub_apply, Pi.one_apply,
      Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    rw [Finset.prod_sub]
    apply Finset.sum_congr rfl
    intro T hT
    have prod_hit : ∏ e ∈ T, hit e x = hit (T.biUnion id) x := by
      clear hT
      induction T using Finset.induction_on with
      | empty => simp
      | insert b s hb ih => simp [hb, ih, Finset.biUnion_insert]
    simp only [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, prod_hit, Finset.prod_const]
    rw [show (-t)^T.card = (-1 : ℝ)^T.card * t^T.card by rw [← mul_pow]; simp]
    ring
  rw [expansion, Finset.mul_sum, map_sum]
  have pinSum : pin s (∑ T ∈ A.powerset, (-t)^T.card • hit (T.biUnion id)) =
        ∑ T ∈ A.powerset, (-t)^T.card • pin s (hit (T.biUnion id)) := by ext; simp [pin]
  rw [pinSum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T _
  rw [mul_smul_comm, map_smul, map_smul, smul_eq_mul, smul_eq_mul, pin_hit s E p h]
  ring

private lemma factor_nonneg {t : ℝ} (ht : t ∈ Set.Icc 0 1) (a x : Finset V) :
    0 ≤ factor t a x := by
  change 0 ≤ 1 - t * hit a x
  exact sub_nonneg.mpr ((mul_le_of_le_one_right ht.1 (hit_le_one ..)).trans ht.2)

private lemma factor_le_one {t : ℝ} (ht : 0 ≤ t) (a x : Finset V) :
    factor t a x ≤ 1 := by
  change 1 - t * hit a x ≤ 1
  exact sub_le_self _ (mul_nonneg ht (hit_nonneg ..))

private lemma lap_nonneg {t : ℝ} (ht : t ∈ Set.Icc 0 1) (s : Finset (Finset V)) :
    0 ≤ lap t s := by
  intro x
  simpa [lap] using Finset.prod_nonneg (s:=s) (fun a _ => factor_nonneg ht a x)

private lemma lap_antitone {t : ℝ} (ht : t ∈ Set.Icc 0 1) (s : Finset (Finset V)) :
    Antitone (lap t s) := by
  intro x y hxy
  simp only [lap, Finset.prod_apply]
  apply Finset.prod_le_prod (fun a _ => factor_nonneg ht a y)
  intro e _
  change 1 - t * hit e y ≤ 1 - t * hit e x
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (hit_mono e hxy) ht.1) _

private lemma prod_factors_ge {t : ℝ} (ht : t ∈ Set.Icc 0 1) (s : Finset (Finset V))
    (e x : Finset V) :
    1 - t * ∑ a ∈ s, hit (a \ e) x ≤ ∏ a ∈ s, factor t (a \ e) x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hh : 0 ≤ ∑ i ∈ s, hit (i \ e) x := Finset.sum_nonneg fun _ _ => hit_nonneg ..
    calc
      _ ≤ (1 - t * hit (a \ e) x) * (1 - t * ∑ i ∈ s, hit (i \ e) x) := by
        nlinarith [mul_nonneg (mul_nonneg ht.1 (hit_nonneg (a \ e) x)) (mul_nonneg ht.1 hh)]
      _ ≤ _ := mul_le_mul_of_nonneg_left ih (factor_nonneg ht (a \ e) x)

private def linked (s : Finset (Finset V)) (e : Finset V) := s.filter (fun a => ¬Disjoint a e)

private lemma pin_lap_ge {t : ℝ} (ht : t ∈ Set.Icc 0 1) (s : Finset (Finset V)) (e x : Finset V) :
    lap t s x * (1 - t * ∑ a ∈ linked s e, hit (a \ e) x) ≤ pin e (lap t s) x := by
  calc
    _ ≤ lap t s x * (∏ a ∈ linked s e, factor t (a \ e) x) :=
        mul_le_mul_of_nonneg_left (prod_factors_ge ht _ ..) (lap_nonneg ht s x)
    _ = ∏ a ∈ s, factor t a x * if ¬Disjoint a e then factor t (a \ e) x else 1 := by
      rw [Finset.prod_mul_distrib, ← Finset.prod_filter]; simp [lap, linked]
    _ ≤ _ := by
      unfold pin lap
      rw [Finset.prod_apply]
      apply Finset.prod_le_prod
      · intro a _
        apply mul_nonneg (factor_nonneg ht ..)
        split_ifs
        · exact zero_le_one
        · exact factor_nonneg ht ..
      · intro a _
        by_cases hd : Disjoint a e
        · have he : a \ e = a := Finset.sdiff_eq_self_iff_disjoint.mpr hd
          rw [if_neg (not_not_intro hd), mul_one]
          change 1 - t * hit a x ≤ 1 - t * hit a (x ∪ e)
          rw [hit_pin, he]
        · simp only [if_pos hd]
          change _ ≤ 1 - t * hit a (x ∪ e)
          rw [hit_pin]
          exact mul_le_of_le_one_left (factor_nonneg ht ..) (factor_le_one ht.1 ..)

private lemma mean_one {E : ExpFun V} {p : V → ℝ} (law : KeyLaw E p) : E 1 = 1 := by
  have ho : hit (∅ : Finset V) = 1 := by ext; simp
  simpa only [ho, Finset.prod_empty] using law ∅

private lemma pin_lap_mean_ge {t : ℝ} (ht : t ∈ Set.Icc 0 1) (s : Finset (Finset V)) (e : Finset V)
    (E : ExpFun V) (hE : Monotone E) (p : V → ℝ) (law : KeyLaw E p) (hp : ∀ v, 0 ≤ p v) :
    E (lap t s) * (1-t*∑ a ∈ linked s e, ∏ v ∈ a \ e, p v) ≤ E (pin e (lap t s)) := by
  let L := lap t s
  have ha a : E (hit (a \ e) * L) ≤ (∏ v ∈ a \ e, p v) * E L := by
    rw [pin_lap]
    · exact mul_le_mul_of_nonneg_left (hE fun x => lap_antitone ht s Finset.subset_union_left)
          (Finset.prod_nonneg fun _ _ => hp _)
    · exact law
  calc
    _ = E L - t * ∑ a ∈ linked s e, ((∏ v ∈ a \ e, p v) * E L) := by rw [← Finset.sum_mul]; ring
    _ ≤ E L - t * ∑ a ∈ linked s e, E (hit (a \ e) * L) := by
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ha i) ht.1) _
    _ = E (L - t • ∑ a ∈ linked s e, hit (a \ e) * L) := by simp
    _ ≤ _ := hE (by
      intro x
      simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
        Pi.mul_apply, ← Finset.sum_mul, mul_sub, mul_one, mul_left_comm, mul_comm, mul_assoc, one_mul, L]
        using pin_lap_ge ht s e x)

/-- Laplace-transform bound with an explicit bound on conditional neighbors.
Here `A` is a finite simple hypergraph on the keys; its random edge count is
`∑ e ∈ A, hit e x`. Conditional on all the vertices of `e` being present,
`prod_{v in a \\ e} p v` is the probability that `a` occurs. -/
theorem laplace_keys {t c : ℝ} (ht : t ∈ Set.Icc 0 1) (A : Finset (Finset V))
    (E : ExpFun V) (hE : Monotone E) (p : V → ℝ) (law : KeyLaw E p) (hp : ∀ v, 0 ≤ p v)
    (hc : ∀ e ∈ A, ∑ a ∈ (A.erase e).filter (fun f => ¬Disjoint f e), ∏ v ∈ a \ e, p v ≤ c) :
    E (fun x => ∏ e ∈ A, (1 - t * hit e x)) ≤
    Real.exp ((-t+t^2*c) * ∑ e ∈ A, ∏ v ∈ e, p v) := by
  rw [show (fun x => ∏ e ∈ A, (1 - t * hit e x)) = lap t A by ext x; simp [lap, factor]]
  induction A using Finset.induction_on with
  | empty => simp [lap, mean_one law]
  | insert e A he ih =>
    have hc' : ∀ f ∈ A, ∑ a ∈ (A.erase f).filter (fun z => ¬Disjoint z f), ∏ v ∈ a \ f, p v ≤ c := by
      intro f hf
      apply le_trans _ (hc f (mem_insert_of_mem hf))
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_erase] at *
        exact ⟨⟨ha.1.1, mem_insert_of_mem ha.1.2⟩,ha.2⟩
      · exact fun a _ _ => Finset.prod_nonneg fun v _ => hp _
    let L := lap t A
    let P := ∏ v ∈ e, p v
    have hP : 0 ≤ P := Finset.prod_nonneg fun _ _ => hp _
    have hL : 0 ≤ E L := by simpa using hE (lap_nonneg ht A)
    have hl : E (hit e * L) ≥ P * (E L * (1-t*c)) := by
      calc
        _ ≤ P * (E L * (1 - t * ∑ a ∈ linked A e, ∏ v ∈ a \ e, p v)) := by
          apply mul_le_mul_of_nonneg_left _ hP
          apply mul_le_mul_of_nonneg_left _ hL
          apply sub_le_sub_left
          apply mul_le_mul_of_nonneg_left _ ht.1
          simpa only [Finset.erase_insert he, linked] using hc e (mem_insert_self ..)
        _ ≤ _ := by rw [pin_lap t A e E p law]; exact mul_le_mul_of_nonneg_left
                      (pin_lap_mean_ge ht A e E hE p law hp) hP
    have hstep : E (lap t (insert e A)) = E L - t * E (hit e * L) := by
      simp [lap, he, factor, sub_mul, L]
    rw [hstep, Finset.sum_insert he, mul_add, Real.exp_add]
    calc
      _ ≤ E L - t * (P * (E L * (1-t*c)))  := by exact sub_le_sub_left (mul_le_mul_of_nonneg_left hl ht.1) _
      _ = (1 + (-t+t^2*c)*P) * E L := by ring
      _ ≤ Real.exp ((-t+t^2*c)*P) * E L :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp ((-t+t^2*c)*P)]) hL
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih hc') (Real.exp_nonneg _)

/-- For local dependency at most one, the lower tail has a quadratic
Chernoff exponent. -/
theorem lower_keys {ε : ℝ} (hε : ε ∈ Set.Icc 0 1) (A : Finset (Finset V))
    (E : ExpFun V) (hE : Monotone E) (p : V → ℝ) (law : KeyLaw E p) (hp : ∀ v, 0 ≤ p v)
    (hc : ∀ e ∈ A, ∑ a ∈ (A.erase e).filter (fun f => ¬Disjoint f e), ∏ v ∈ a \ e, p v ≤ 1) :
    let μ := ∑ e ∈ A, ∏ v ∈ e, p v
    E (fun x => if ∑ e ∈ A, hit e x ≤ (1 - ε) * μ then 1 else 0) ≤
      Real.exp (-(ε ^ 2 * μ) / 8) := by
  dsimp only
  let μ := ∑ e ∈ A, ∏ v ∈ e, p v
  let a := ε/4
  let t := 1 - Real.exp (-a)
  have hm : 0 ≤ μ := Finset.sum_nonneg fun e _ => Finset.prod_nonneg fun v _ => hp _
  have ha : 0 ≤ a := div_nonneg hε.1 (by norm_num)
  have ht : t ∈ Set.Icc 0 1 := ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)),
    sub_le_self _ (Real.exp_nonneg _)⟩
  have ht1 : t ≤ a := by dsimp [t]; linarith [Real.one_sub_le_exp_neg a]
  have ht2 : a - a^2 ≤ t := by
    suffices Real.exp (-a) ≤ (1-a+a^2) by dsimp only [t]; linarith
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    calc
      _ ≤ (1-a+a^2)*(a+1) := by nlinarith [mul_nonneg (sq_nonneg a) ha]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by nlinarith [sq_nonneg (a-1)])
  let Z := fun x => ∏ e ∈ A, (1 - t * hit e x)
  have hZ (x : Finset V) : Z x = Real.exp ((-a) * ∑ e ∈ A, hit e x) := by
    rw [Finset.mul_sum, Real.exp_sum]
    apply Finset.prod_congr rfl
    intro e _
    by_cases he : e ⊆ x <;> simp [hit, he, t]
  let ind := fun x => if ∑ e ∈ A, hit e x ≤ (1 - ε) * μ then (1:ℝ) else 0
  have hInd : ind ≤ Real.exp (a*((1-ε)*μ)) • Z := by
    intro x
    rw [Pi.smul_apply, smul_eq_mul, hZ, ← Real.exp_add]
    dsimp only [ind]
    split_ifs with h
    · exact Real.one_le_exp (by linarith [mul_le_mul_of_nonneg_left h ha])
    · exact Real.exp_nonneg _
  calc
    E ind ≤ E (Real.exp (a*((1-ε)*μ)) • Z) := hE hInd
    _ ≤ Real.exp (a*((1-ε)*μ)) * Real.exp ((-t+t^2*1)*μ) := by
      rw [map_smul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (laplace_keys ht A E hE p law hp hc) (Real.exp_nonneg _)
    _ ≤ _ := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      change _ ≤ -(ε^2*μ)/8
      have ht3 : t^2 ≤ a^2 := pow_le_pow_left₀ ht.1 ht1 _
      have hh : a*(1-ε)+(-t+t^2*1) ≤ -(ε^2)/8 := by
        dsimp only [a] at *; nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hh hm]

/-- Finite expectation, with arbitrary (not necessarily equal) point masses. -/
def finiteExp {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (sample : Ω → Finset V) : ExpFun V :=
  ∑ ω, w ω • LinearMap.proj (sample ω)

@[simp] theorem finiteExp_apply {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (s : Ω → Finset V)
    (f : Finset V → ℝ) : finiteExp w s f = ∑ ω, w ω * f (s ω) := by
  simp [finiteExp, LinearMap.sum_apply]

theorem monotone_finiteExp {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    (sample : Ω → Finset V) : Monotone (finiteExp w sample) := by
  intro f g hfg
  simp only [finiteExp_apply]
  exact Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hfg _) (hw ω)

variable [Fintype V]

/-- A concrete product-of-Bernoullis model. -/
def sampleKeys (x : V → Bool) : Finset V := Finset.univ.filter (fun i => x i = true)

def sampleWeight (p : V → ℝ) (x : V → Bool) : ℝ := ∏ v, if x v then p v else 1 - p v

theorem sampleWeight_nonneg (p : V → ℝ) (hp : ∀ v, p v ∈ Set.Icc 0 1) (x : V → Bool) :
    0 ≤ sampleWeight p x := by
  apply Finset.prod_nonneg
  intro v _
  split_ifs
  · exact (hp v).1
  · exact sub_nonneg.mpr (hp v).2

theorem sampleKeyLaw (p : V → ℝ) : KeyLaw (finiteExp (sampleWeight p) sampleKeys) p := by
  intro e
  let g := fun (v : V) (b : Bool) => if v ∈ e ∧ b = false then 0 else if b then p v else 1-p v
  have eqw (x : V → Bool) : sampleWeight p x * hit e (sampleKeys x) = ∏ v, g v (x v) := by
    by_cases he : e ⊆ sampleKeys x
    · rw [hit, if_pos he, mul_one]
      apply Finset.prod_congr rfl
      intro v _
      have : ¬(v∈e ∧ x v = false) := by
        rintro ⟨hv, hx⟩
        simpa [sampleKeys, hx] using he hv
      simp [g, this]
    · rw [hit, if_neg he, mul_zero]
      obtain ⟨v,hv,hx⟩ := Finset.not_subset.mp he
      have hxf : x v = false := by simpa [sampleKeys] using hx
      exact (Finset.prod_eq_zero (Finset.mem_univ v) (by simp [g, hv, hxf])).symm
  rw [finiteExp_apply, Finset.sum_congr rfl (fun ω _ => eqw ω), ← Fintype.prod_sum]
  simp only [Fintype.sum_bool]
  calc
    (∏ v, (g v true + g v false)) = ∏ v, (if v ∈ e then p v else 1) := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases h : i ∈ e <;> simp [g,h]
    _ = _ := Fintype.prod_ite_mem e p

end
end Erdos66.KeyLower
