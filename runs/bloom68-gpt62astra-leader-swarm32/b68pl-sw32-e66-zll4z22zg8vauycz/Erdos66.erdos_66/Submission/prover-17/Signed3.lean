import Submission.Factor3
import Submission.PrimeRecipe3

/-!
# Building the rolling wall from slow finite menus

At a given stage only the signs on its finite slope list matter. The threshold for all
menus at the stage can be fixed before deciding which stages and signs each factor uses.
A completed prime schedule yields an actual `Model` with field, hue and logarithmic-step
properties (not merely an untyped admissibility predicate).
-/

open Filter Finset Erdos66Template
namespace Erdos66.Roll.Signed3
open Factor3

lemma stride_pos (K : ℕ) : 0 < signStride K := by
  unfold signStride
  have := Nat.factorial_pos K
  positivity

lemma slope_pos (K i : ℕ) : 0 < signSlope K i := by
  unfold signSlope signStride
  have h := Nat.factorial_pos K
  have h1 : 0 < K.factorial^2 := by positivity
  have h2 := Nat.le_mul_of_pos_right (4*K.factorial^2) (show 0 < i+1 by omega)
  omega

lemma slope_succ (K i : ℕ) : signSlope K i + 1 = signStride K * (i+1) := by
  unfold signSlope
  apply Nat.sub_add_cancel
  exact Nat.mul_pos (stride_pos K) (show 0 < i+1 by omega)

lemma slope_linear (K i : ℕ) : signSlope K i = signSlope K 0 + signStride K * i := by
  have h := slope_succ K i
  have h0 := slope_succ K 0
  simp only [zero_add, mul_one] at h0
  rw [Nat.mul_add_one] at h
  omega

lemma slope_strictMono (K : ℕ) : StrictMono (signSlope K) := by
  intro a b hab
  rw [slope_linear K a, slope_linear K b]
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hab (stride_pos K)) _

lemma slope_sum (K i j : ℕ) : signSlope K i + signSlope K j =
    signSlope K (i+j) + signSlope K 0 := by
  rw [slope_linear K i, slope_linear K j, slope_linear K (i+j), Nat.mul_add]; omega

/-- Signs on the finite menu can be fed to the unrestricted Jacobi-symbol recipe. -/
def extSign {K : ℕ} (e : Fin K → Bool) (i : ℕ) : Bool := if hi : i<K then e ⟨i,hi⟩ else false

@[simp] lemma extSign_eq {K i : ℕ} (e : Fin K → Bool) (h : i<K) : extSign e i = e ⟨i,h⟩ := by
  simp [extSign,h]

/-- Facts directly exported from a successful prime choice at one menu item. -/
structure LocalPrime (p K H C pmin : ℕ) (signs : Fin K → Bool) : Prop where
  prime : p.Prime
  four : p%4 = 1
  p_gt : pmin < p
  size : 2*signSlope K K < p
  symbol : ∀ i : Fin K, jacobiSym (signSlope K i) p = if signs i then (-1:ℤ) else 1
  hues : hueOK p K H C (signSlope K)

variable (cap H buf : ℕ → ℕ) (θ : ℕ → ℝ) (C : ℕ) (pmin : ℕ → ℕ)

/-- Existence of each finite menu: signs, dimensions and lower thresholds are external. -/
theorem exists_menu (hb : ∀ j, 0 < buf j) (hθ : ∀ j, 0 < θ j)
    (hhue : ∀ j, ∀ᶠ p : ℕ in atTop, p.Prime → p%4 = 1 → hueOK p (cap j) (H j) C (signSlope (cap j))) :
    ∃ (menu : (j : ℕ) → (Fin (cap j) → Bool) → PrimeRecipe), ∀ j e,
      (menu j e).buffer = buf j ∧ (menu j e).θ = θ j ∧
      ∀ {u p}, (menu j e).Valid u p → LocalPrime p (cap j) (H j) C (pmin j) e := by
  classical
  have all (j : ℕ) (e : Fin (cap j) → Bool) : ∃ r : PrimeRecipe,
      r.buffer = buf j ∧ r.θ = θ j ∧ ∀ {u p}, r.Valid u p → LocalPrime p (cap j) (H j) C (pmin j) e := by
    let k := cap j
    let chart := fun p : ℕ ↦ pmin j < p ∧ 2 * signSlope k k < p ∧ hueOK p k (H j) C (signSlope k)
    have ha : ∀ᶠ p : ℕ in atTop, p.Prime → p%4 = 1 →
        (∀ i < k, jacobiSym (signSlope k i) p = if extSign e i then (-1:ℤ) else 1) → chart p := by
      filter_upwards [eventually_gt_atTop (pmin j),eventually_gt_atTop (2*signSlope k k),hhue j]
        with p h0 h1 h2 hp h4 _
      exact ⟨h0,h1,h2 hp h4⟩
    obtain ⟨r,hrb,hrθ,hr⟩ := PrimeRecipe.exists_signed k (buf j) (hb j) (θ j) (hθ j) (extSign e) chart ha
    refine ⟨r,hrb,hrθ,fun {u p} v ↦ ?_⟩
    rcases hr v with ⟨⟨h0,h1,h2⟩,h4,hsg⟩
    exact ⟨v.prime,h4,h0,h1,fun i ↦ by simpa only [extSign_eq e i.isLt] using hsg i i.isLt,h2⟩
  choose menu hmenu using all
  exact ⟨menu,hmenu⟩

/-- All the realized local data of a field in the target `Model`. -/
structure LocalFact (M : Model) (c K H C pmin : ℕ) (signs : ℕ → Bool) : Prop where
  p_gt : pmin < M.p c
  p_four : M.p c%4 = 1
  slope_eq : M.slope c = signSlope K
  size : 2*signSlope K K < M.p c
  symbol : ∀ i < K, jacobiSym (M.slope c i) (M.p c) = if signs i then (-1:ℤ) else 1
  palette_le : M.palette c ^ H ≤ M.p c ^ C
  coll_le : ∀ X < M.p c, ∀ Y < M.p c, ∀ h,
    (badLayer (M.p c) K (M.slope c) (M.hue c) X Y h).card ≤ 4*Nat.sqrt H+3

namespace LocalFact
variable {M : Model} {c K H C pmin : ℕ} {signs : ℕ → Bool} (F : LocalFact M c K H C pmin signs)

include F

lemma odd_p : Odd (M.p c) := Nat.odd_iff.mpr (by have := F.p_four; omega)

lemma char_ne_two : ringChar (ZMod (M.p c)) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]; have := F.p_four; omega

lemma sum_lt {i j : ℕ} (hi : i<K) (hj : j<K) : M.slope c i + M.slope c j < M.p c := by
  rw [F.slope_eq]
  have := (slope_strictMono K) hi; have := (slope_strictMono K) hj; have := F.size
  omega

lemma nz {i : ℕ} (hi : i<K) : (M.slope c i : ZMod (M.p c)) ≠ 0 := by
  have : NeZero (M.p c) := ⟨(M.prime_p c).ne_zero⟩
  have lt : M.slope c i < M.p c := by have := F.sum_lt hi hi; omega
  intro h
  rw [ZMod.natCast_eq_zero_iff] at h
  have hp : 0 < M.slope c i := by rw [F.slope_eq]; exact slope_pos K i
  exact lt.not_ge (Nat.le_of_dvd hp h)

lemma sum_nz {i j : ℕ} (hi : i<K) (hj : j<K) :
    (M.slope c i : ZMod (M.p c)) + (M.slope c j : ZMod (M.p c)) ≠ 0 := by
  have : NeZero (M.p c) := ⟨(M.prime_p c).ne_zero⟩
  intro h
  rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff] at h
  have hp : 0 < M.slope c i + M.slope c j := by rw [F.slope_eq]; have := slope_pos K i; omega
  exact (F.sum_lt hi hj).not_ge (Nat.le_of_dvd hp h)

lemma layer_constant (i j : ℕ) : M.slope c i + M.slope c j = M.slope c (i+j) + M.slope c 0 := by
  rw [F.slope_eq]; exact slope_sum _ _ _

lemma qchar [Fact (M.p c).Prime] {i : ℕ} (hi : i<K) :
    quadraticChar (ZMod (M.p c)) (M.slope c i) = if signs i then (-1:ℤ) else 1 := by
  have h := F.symbol i hi
  rwa [← jacobiSym.legendreSym.to_jacobiSym, legendreSym, Int.cast_natCast] at h

open Classical in
lemma card_model_bad {X Y : ℕ} (hx : X < M.p c) (hy : Y < M.p c) (h : ℕ)
    {a b : ℕ} (ha : a≤K) (hb : b≤K) :
    ((range a).filter (fun i ↦ i ≤ h ∧ h-i < b ∧ M.collision c i (h-i) X Y)).card ≤ 4*Nat.sqrt H+3 := by
  classical
  refine (card_le_card ?_).trans (F.coll_le X hx Y hy h)
  intro i hi
  rcases mem_filter.mp hi with ⟨hi,h1,h2,h3⟩
  exact mem_badLayer.mpr ⟨(mem_range.mp hi).trans_le ha,h1,h2.trans_le hb,h3⟩

end LocalFact

/-- The local factors, prescribed metadata, and multiplicative mesh of an actual rolling wall. -/
structure Realizes (M : Model) (seed : ℕ) (cap H buf : ℕ → ℕ) (θ : ℕ → ℝ) (C : ℕ)
    (pmin round left k : ℕ → ℕ) (signs : ℕ → ℕ → Bool) : Prop where
  seed_eq : M.seed = seed
  left_eq : M.left = left
  k_eq : M.k = k
  buf_eq : M.b = buf ∘ round
  fact : ∀ c, LocalFact M c (cap (round c)) (H (round c)) C (pmin (round c)) (signs c)
  log_step : ∀ c, (1+θ (round c))*Real.log (M.U c) < Real.log (M.U (c+1)) ∧
    Real.log (M.U (c+1)) < (1+2*θ (round c))*Real.log (M.U c)

/-- One threshold cost for each creation round, fixed BEFORE the clock and sign sequence.
For any sufficiently slow such clock, the chosen primes and hues make an actual `Model`. -/
theorem exists_model_cost (hb : ∀ j, 0 < buf j) (hθ : ∀ j, 0 < θ j)
    (hhue : ∀ j, ∀ᶠ p : ℕ in atTop, p.Prime → p%4 = 1 → hueOK p (cap j) (H j) C (signSlope (cap j))) :
    ∃ cost : ℕ → ℕ, ∀ seed : ℕ, 0 < seed → ∀ round left k : ℕ → ℕ, ∀ signs : ℕ → ℕ → Bool,
      (∀ t, left t ≤ t) → (∀ t, 0 < k t) → (∀ t, cost (round t) ≤ seed+t) →
      ∃ M : Model, Realizes M seed cap H buf θ C pmin round left k signs := by
  classical
  obtain ⟨menu,hmenu⟩ := exists_menu cap H buf θ C pmin hb hθ hhue
  obtain ⟨cost,hcost⟩ := PrimeSchedule.exists_cost menu
  refine ⟨cost, fun seed hseed round left k signs hleft hk hcap ↦ ?_⟩
  let E (t : ℕ) (i : Fin (cap (round t))) : Bool := signs t i
  obtain ⟨S⟩ := hcost seed hseed round E hcap
  have localPrime (t : ℕ) : LocalPrime (S.p t) (cap (round t)) (H (round t)) C (pmin (round t)) (E t) :=
    (hmenu (round t) (E t)).2.2 (S.valid t)
  let chart (t : ℕ) := Classical.choice (localPrime t).hues
  let M : Model := {
    seed := seed, seed_pos := hseed, p := S.p, b := buf ∘ round,
    prime_p := fun t ↦ (localPrime t).prime, b_pos := fun t ↦ hb _,
    left := left, left_le := hleft, k := k, k_pos := hk,
    slope := fun t ↦ signSlope (cap (round t)), hue := fun t ↦ (chart t).hue,
    palette := fun t ↦ (chart t).palette, hue_lt := fun t ↦ (chart t).hue_lt }
  have HU (t : ℕ) : M.U t = S.U t := by
    induction t with
    | zero => exact S.U_zero.symm
    | succ t ih =>
      rw [Model.U,ih,S.U_succ]
      apply congrArg (S.U t * ·)
      change (buf (round t) * S.p t)^2 = (S.p t * (menu (round t) (E t)).buffer)^2
      rw [(hmenu (round t) (E t)).1, Nat.mul_comm]
  refine ⟨M,rfl,rfl,rfl,rfl,?_,?_⟩
  · intro t
    have v := localPrime t
    exact ⟨v.p_gt,v.four,rfl,v.size,fun i hi ↦ v.symbol ⟨i,hi⟩,(chart t).palette_le,(chart t).coll_le⟩
  · intro t
    simpa only [HU, (hmenu (round t) (E t)).2.1] using S.log_step hseed t

end Erdos66.Roll.Signed3
