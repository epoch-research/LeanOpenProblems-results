import Submission.ESOpposite
import Submission.ESSmallReduction
import Submission.ESLowerGeometry
import Submission.ESUpper
import Mathlib.LinearAlgebra.Matrix.Integer

/-! # An exact integer-coordinate formulation

General position is an open condition. We keep the signs of all the turns
while perturbing the two coordinate columns into the rationals, then clear
the denominators. The result below only quantifies over integer arrays and
finite labels: in contrast with the unrestricted signotope sufficient
condition, failure of this test implies failure for real planar points.
-/

open Filter EuclideanGeometry ES107Lower
open scoped Topology

namespace ES107Small

variable {N : ℕ}

/-- Twice the oriented area, computed in the coordinate ring. -/
def det3 {R : Type*} [Ring R] (q : Fin N → Fin 2 → R) (i j k : Fin N) : R :=
  (q j 0-q i 0)*(q k 1-q i 1)-(q j 1-q i 1)*(q k 0-q i 0)

def intSigns (q : Fin N → Fin 2 → ℤ) : Table N := fun i j k => decide (0 < det3 q i j k)

def IntPosition (q : Fin N → Fin 2 → ℤ) : Prop := Function.Injective q ∧
  ∀ i j k, i ≠ j → j ≠ k → i ≠ k → det3 q i j k ≠ 0

/-- For a general-position enumeration, all strict sign conditions can be
realized simultaneously at integer coordinates. -/
theorem integer_copy (p : Fin N ↪ ℝ²) (hp : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
    turn (p i) (p j) (p k) ≠ 0) : ∃ q, IntPosition q ∧ intSigns q = signs p := by
  classical
  let X := Fin N → Fin 2 → ℝ
  let v : X := fun i j => p i j
  have inj : Function.Injective v := fun _ _ h => p.injective (PiLp.ext (congrFun h))
  have evI : ∀ᶠ x in 𝓝 v, Function.Injective x := by
    have h : ∀ᶠ x in 𝓝 v, ∀ i j, i ≠ j → x i ≠ x j := by
      apply eventually_all.mpr; intro i; apply eventually_all.mpr; intro j
      by_cases hij : i = j
      · simp [hij]
      · filter_upwards [(isOpen_ne_fun (continuous_apply i : Continuous fun x : X => x i)
            (continuous_apply j)).mem_nhds (inj.ne hij)] with x hx using fun _ => hx
    exact h.mono fun x hx _ _ e => by_contra fun hij => hx _ _ hij e
  have evD : ∀ᶠ x in 𝓝 v, ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      0 < det3 v i j k * det3 x i j k := by
    apply eventually_all.mpr; intro i; apply eventually_all.mpr; intro j; apply eventually_all.mpr; intro k
    by_cases hij : i = j; · simp [hij]
    by_cases hjk : j = k; · simp [hjk]
    by_cases hik : i = k; · simp [hik]
    apply Eventually.mono _ (fun _ h _ _ _ => h)
    have hc : Continuous fun x : X => det3 v i j k * det3 x i j k := by unfold det3; fun_prop
    exact (isOpen_lt continuous_const hc).mem_nhds (mul_self_pos.mpr (hp i j k hij hjk hik))
  let cast (q : Fin N → Fin 2 → ℚ) : X := fun i j => q i j
  have dense : DenseRange cast := DenseRange.piMap fun _ => DenseRange.piMap fun _ => Rat.denseRange_cast
  obtain ⟨q,hq⟩ := dense.mem_nhds (evI.and evD)
  have hqI : Function.Injective (cast q) := hq.1
  let A : Matrix (Fin N) (Fin 2) ℚ := q
  let D := A.den
  have hD : 0 < (D:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero A.den_ne_zero)
  have scale (i j) : (A.num i j : ℝ) = (cast q i j) * (D : ℝ) := by
    have eq := (div_eq_iff (Nat.cast_ne_zero.mpr A.den_ne_zero : (A.den:ℚ) ≠ 0)).mp (A.num_div_den i j)
    change _ = (A i j : ℝ) * (A.den:ℝ)
    exact_mod_cast eq
  have det (i j k) : ((det3 A.num i j k : ℤ) : ℝ) = D^2 * det3 (cast q) i j k := by
    unfold det3; push_cast; simp only [scale]; ring
  have pos {i j k} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
      0 < turn (p i) (p j) (p k) * ((det3 A.num i j k : ℤ) : ℝ) := by
    rw [det, mul_left_comm]
    exact mul_pos (pow_pos hD 2) (hq.2 i j k hij hjk hik)
  refine ⟨A.num, ⟨?_, ?_⟩, ?_⟩
  · intro i j e
    apply hqI; funext k; apply mul_right_cancel₀ hD.ne'
    rw [←scale, ←scale, congrFun e k]
  · intro i j k hij hjk hik he
    have := pos hij hjk hik; simp [he] at this
  · funext i j k
    by_cases hij : i = j; · subst j; simp [intSigns,det3,signs,positive,turn]
    by_cases hjk : j = k; · subst k; simp [intSigns,det3,signs,positive,turn,mul_comm]
    by_cases hik : i = k; · subst k; simp [intSigns,det3,signs,positive,turn]
    apply decide_eq_decide.mpr
    rcases mul_pos_iff.mp (pos hij hjk hik) with h|h
    · exact iff_of_true (by exact_mod_cast h.2) h.1
    · exact iff_of_false (not_lt.mpr (by exact_mod_cast h.2.le)) (not_lt.mpr h.1.le)

/-- The one-point-in-triangle obstruction, applied at both ends of a packet. -/
private def EndsRule (a b c d : Bool) : Prop :=
  (b = true → c = true → d = true → a = true) ∧ (a = true → b = true → c = true → d = true)

private lemma packet_convex : ∀ a b c d : Bool, Packet a b c d → EndsRule a b c d →
    EndsRule (!d) (!c) (!b) (!a) → a = b ∧ c = d := by
  intro a b c d; cases a <;> cases b <;> cases c <;> cases d <;> simp [Packet,EndsRule]

/-- Necessity of the paired-sign test for a convex set whose table has packets. -/
theorem goodOn_of_convexIndep {p : Fin N ↪ ℝ²} (hs : Signotope (signs p))
    (hp : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → turn (p i) (p j) (p k) ≠ 0)
    (S : Finset (Fin N)) (hcv : ConvexIndep (S.map p : Finset ℝ²)) : GoodOn (signs p) S := by
  have adm := admissible_of_convexIndep hcv
  have rules {i j k l : Fin N} (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) (hl : l ∈ S) :
      EndsRule (signs p i j k) (signs p i j l) (signs p i k l) (signs p j k l) := by
    have mem {t} (ht : t ∈ S) : p t ∈ S.map p := Finset.mem_map_of_mem p ht
    simp only [EndsRule, signs, positive, decide_eq_true_eq]
    refine ⟨adm (mem hi) (mem hj) (mem hk) (mem hl), ?_⟩
    intro h1 h2 h3
    apply adm (mem hj) (mem hk) (mem hl) (mem hi) <;> rwa [turn_cycle]
  have rev {i j k : Fin N} (hij : i < j) (hjk : j < k) : signs p k j i = !(signs p i j k) := by
    dsimp [signs,positive]; rw [turn_rev]
    rcases lt_or_gt_of_ne (hp i j k hij.ne hjk.ne (hij.trans hjk).ne) with ht|ht <;> simp [ht,ht.not_gt]
  intro i hi j hj k hk l hl hij hjk hkl
  have hr := rules hl hk hj hi
  rw [rev hjk hkl,rev (hij.trans hjk) hkl,rev hij (hjk.trans hkl),rev hij hjk] at hr
  exact packet_convex _ _ _ _ (hs _ _ _ _ hij hjk hkl) (rules hi hj hk hl) hr

/-- The sharp forcing question at positive `N` is exactly the common-chord
question on *integer-coordinate* realizations of rooted signotopes. -/
theorem mem_iff_integer_lengths {n : ℕ} (hn : 4 ≤ n) (hN : 0 < N) :
    N ∈ ES107Upper.cardSet n ↔ ∀ q : Fin N → Fin 2 → ℤ, IntPosition q →
      Signotope (intSigns q) → Rooted (intSigns q) → LongPair (intSigns q) n := by
  classical
  constructor
  · intro h q hq hs _
    let pts (i : Fin N) : ℝ² := WithLp.toLp 2 fun j => (q i j : ℝ)
    have inj : Function.Injective pts := by
      intro i j e; apply hq.1; funext k
      have he := congrArg (fun v : ℝ² => v k) e
      change (q i k : ℝ) = (q j k : ℝ) at he
      exact_mod_cast he
    let p : Fin N ↪ ℝ² := ⟨pts,inj⟩
    have det (i j k) : turn (p i) (p j) (p k) = ((det3 q i j k : ℤ):ℝ) := by
      unfold det3; push_cast; rfl
    have eq : signs p = intSigns q := by
      funext i j k; apply decide_eq_decide.mpr; rw [det]; norm_cast
    have neq (i j k) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : turn (p i) (p j) (p k) ≠ 0 := by
      rw [det]; exact_mod_cast hq.2 i j k hij hjk hik
    let P := Finset.univ.map p
    have gp : NonTrilinear (P : Set ℝ²) := by
      intro a ha b hb c hc hab hbc hac hcol
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp ha; obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hb
      obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp hc
      exact neq i j k (fun e => hab (congrArg p e)) (fun e => hbc (congrArg p e))
        (fun e => hac (congrArg p e)) (turn_zero_of_collinear hcol)
    obtain ⟨T,hc,hT,hconv⟩ := h P (by simp [P]) gp
    obtain ⟨S,_,rfl⟩ := Finset.subset_map_iff.mp (Finset.coe_subset.mp hT)
    rw [←eq] at hs ⊢
    exact (good_iff_longPair (by omega) hs).mp
      ⟨S,by simpa using hc,goodOn_of_convexIndep hs neq S hconv⟩
  · intro h P hc hgp
    obtain ⟨M,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    obtain ⟨p,hm,hs,hr⟩ := exists_rooted_signotope P hc hgp
    obtain ⟨q,hq,eq⟩ := integer_copy p (fun i j k hij hjk hik => turn_ne hgp (hm i) (hm j) (hm k)
      (p.injective.ne hij) (p.injective.ne hjk) (p.injective.ne hik))
    have hpair := h q hq (eq ▸ hs) (eq ▸ hr)
    rw [eq] at hpair
    obtain ⟨S,hcS,hS⟩ := (good_iff_longPair (by omega) hs).mpr hpair
    exact hasConvexNGon_of_goodOn hn hgp p hm S hcS hS

end ES107Small
