import FormalConjecturesUtil

/-!
# Ordered orientation tests for small Erdős–Szekeres numbers

Choose an exposed point `o` and enumerate the others in radial order. In the
projective chart `(X,Y) ↦ (Y/X,1/X)` with origin `o`, all denominators are
positive. Thus the other points are in increasing abscissa order, with all
triple signs preserved. We use the chart only for signs; the polygon witness
and the separating half-spaces in the proof are in the *original* plane.
-/

open EuclideanGeometry

namespace Erdos107.Small

/-- The signed double area in scalar coordinates. -/
def area (x y u v s t : ℝ) : ℝ := (u - x) * (t - y) - (s - x) * (v - y)

noncomputable def turn (a b c : ℝ²) : ℝ := area (a 0) (a 1) (b 0) (b 1) (c 0) (c 1)

theorem turn_cycle (a b c : ℝ²) : turn b c a = turn a b c := by
  unfold turn area; ring

theorem turn_swap (a b c : ℝ²) : turn a c b = -turn a b c := by
  unfold turn area; ring

/-- Noncollinearity gives a nonzero signed area. -/
private theorem turn_ne_zero {a b c : ℝ²} (h : ¬ Collinear ℝ {a,b,c}) : turn a b c ≠ 0 := by
  let v : Fin 2 → ℝ² := ![b - a, c - a]
  let e := WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of (e ∘ v)
  have hv : LinearIndependent ℝ v := by
    rw [← affineIndependent_iff_not_collinear_set,
      affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 3),
      ← linearIndependent_equiv (finSuccAboveEquiv (0 : Fin 3))] at h
    convert h using 1
    · funext i; fin_cases i <;> rfl
    · rfl
  have hm : LinearIndependent ℝ M.row := (e.toLinearMap.linearIndependent_iff e.ker).2 hv
  rw [Matrix.linearIndependent_rows_iff_isUnit, M.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at hm
  rw [Matrix.det_fin_two] at hm
  change (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) ≠ 0 at hm
  rwa [mul_comm (b 1 - a 1)] at hm

/-- Three signs, in this order, do not alternate. -/
def Between (a b c : Prop) : Prop := (a → c → b) ∧ (¬a → ¬c → ¬b)

/-- A rank-three signotope packet. The four signs in lexicographic order on
triples of a quadruple have at most one change. -/
def Packet (a b c d : Prop) : Prop :=
  Between a b c ∧ Between a b d ∧ Between a c d ∧ Between b c d

private theorem between_of_eq {a b c u v w : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (he : u * a + v * c = w * b) : Between (0 < a) (0 < b) (0 < c) := by
  constructor
  · intro ha hc
    exact (mul_pos_iff_of_pos_left hw).mp (he ▸ add_pos (mul_pos hu ha) (mul_pos hv hc))
  · simp only [not_lt]
    intro ha hc
    by_contra! hb
    have := add_nonpos (mul_nonpos_of_nonneg_of_nonpos hu.le ha) (mul_nonpos_of_nonneg_of_nonpos hv.le hc)
    exact (mul_pos hw hb).not_ge (he ▸ this)

private theorem ordered_packet {x₁ x₂ x₃ x₄ : ℝ} (y₁ y₂ y₃ y₄ : ℝ)
    (h₁ : x₁ < x₂) (h₂ : x₂ < x₃) (h₃ : x₃ < x₄) :
    Packet (0 < area x₁ y₁ x₂ y₂ x₃ y₃) (0 < area x₁ y₁ x₂ y₂ x₄ y₄)
      (0 < area x₁ y₁ x₃ y₃ x₄ y₄) (0 < area x₂ y₂ x₃ y₃ x₄ y₄) := by
  refine ⟨between_of_eq (sub_pos.mpr ((h₁.trans h₂).trans h₃)) (sub_pos.mpr h₁)
    (sub_pos.mpr (h₁.trans h₂)) ?_,
    between_of_eq (sub_pos.mpr (h₂.trans h₃)) (sub_pos.mpr h₁) (sub_pos.mpr h₂) ?_,
    between_of_eq (sub_pos.mpr h₃) (sub_pos.mpr (h₁.trans h₂)) (sub_pos.mpr h₂) ?_,
    between_of_eq (sub_pos.mpr h₃) (sub_pos.mpr ((h₁.trans h₂).trans h₃))
      (sub_pos.mpr (h₂.trans h₃)) ?_⟩ <;> unfold area <;> ring

/-- Avoid the finitely many shears that identify two abscissas. -/
private theorem exists_projection (P : Finset ℝ²) :
    ∃ t : ℝ, Set.InjOn (fun a : ℝ² => a 0 + t * a 1) P := by
  classical
  let bad := (P ×ˢ P).image fun (p : ℝ² × ℝ²) => (p.2 0 - p.1 0) / (p.1 1 - p.2 1)
  obtain ⟨t, ht⟩ := bad.exists_notMem
  refine ⟨t, ?_⟩
  intro a ha b hb h
  change a 0 + t * a 1 = b 0 + t * b 1 at h
  by_cases hy : a 1 = b 1
  · rw [hy] at h
    apply PiLp.ext; intro i
    fin_cases i
    · exact add_right_cancel h
    · exact hy
  · exfalso; apply ht
    apply Finset.mem_image.mpr
    refine ⟨(a,b), Finset.mem_product.mpr ⟨ha,hb⟩, ?_⟩
    apply (div_eq_iff (sub_ne_zero.mpr hy)).mpr
    linarith [mul_sub t (a 1) (b 1)]

/-- A radial enumeration, with positive triples through the anchor and ordered
packets on the remainder. No assumptions about the projection of the input. -/
theorem enumerate {N : ℕ} {P : Finset ℝ²} (hc : P.card = N+1) (hg : NonTrilinear (P : Set ℝ²)) :
    ∃ p : Fin (N+1) ↪ ℝ², (∀ i, p i ∈ P) ∧
      (∀ i j k, i < j → j < k → turn (p i) (p j) (p k) ≠ 0) ∧
      (∀ i j : Fin N, i < j → 0 < turn (p 0) (p i.succ) (p j.succ)) ∧
      ∀ i j k l : Fin N, i < j → j < k → k < l →
        let T (i j k : Fin N) := 0 < turn (p i.succ) (p j.succ) (p k.succ)
        Packet (T i j k) (T i j l) (T i k l) (T j k l) := by
  classical
  obtain ⟨t, ht⟩ := exists_projection P
  let f (a : ℝ²) := a 0 + t * a 1
  obtain ⟨o, ho, hmin⟩ := P.exists_min_image f (Finset.card_pos.mp (by omega))
  let X (a : ℝ²) := f a - f o
  let Y (a : ℝ²) := a 1 - o 1
  let E := P.erase o
  have hx (a : E) : 0 < X a := sub_pos.mpr <| lt_of_le_of_ne
    (hmin _ (Finset.mem_erase.mp a.2).2) (fun e => (Finset.mem_erase.mp a.2).1 (ht ho
      (Finset.mem_erase.mp a.2).2 e).symm)
  have hsize : E.card = N := by simp [E, Finset.card_erase_of_mem ho, hc]
  let e := (Finset.equivFinOfCardEq hsize).symm
  let s (a : E) := Y a / X a
  have hd (a b : E) : turn o a b = X a * Y b - X b * Y a := by unfold X Y f turn area; ring
  have hs : Function.Injective s := by
    intro a b he
    by_contra hab
    have hne := turn_ne_zero (hg ho (Finset.mem_erase.mp a.2).2 (Finset.mem_erase.mp b.2).2
      (Finset.mem_erase.mp a.2).1.symm (Subtype.coe_injective.ne hab) (Finset.mem_erase.mp b.2).1.symm)
    have hh := (div_eq_div_iff (hx a).ne' (hx b).ne').mp he
    rw [hd] at hne; apply hne; linarith
  let σ := Tuple.sort (s ∘ e)
  let q := e ∘ σ
  have hsort : StrictMono (s ∘ q) := (Tuple.monotone_sort (s ∘ e)).strictMono_of_injective
    ((hs.comp e.injective).comp σ.injective)
  let p : Fin (N+1) → ℝ² := Fin.cases o (fun i => (q i).val)
  have hpinj : Function.Injective p := by
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · simp
    · intro h; exact False.elim ((Finset.mem_erase.mp (q _).2).1 h.symm)
    · intro h; exact False.elim ((Finset.mem_erase.mp (q _).2).1 h)
    · exact fun h => congrArg Fin.succ ((e.injective.comp σ.injective) (Subtype.ext h))
  have hmem (i) : p i ∈ P := by
    cases i using Fin.cases with
    | zero => exact ho
    | succ i => exact (Finset.mem_erase.mp (q i).2).2
  refine ⟨⟨p,hpinj⟩, hmem, ?_, ?_, ?_⟩
  · intro i j k hij hjk
    exact turn_ne_zero (hg (hmem i) (hmem j) (hmem k) (hpinj.ne hij.ne) (hpinj.ne hjk.ne)
      (hpinj.ne (hij.trans hjk).ne))
  · intro i j hij
    change 0 < turn o (q i) (q j)
    rw [hd]
    have hh := (div_lt_div_iff₀ (hx (q i)) (hx (q j))).mp (hsort hij)
    linarith
  · let z (a : E) := 1 / X a
    have hchart (a b c : E) : (0 < turn a b c) ↔ 0 < area (s a) (z a) (s b) (z b) (s c) (z c) := by
      have heq : area (s a) (z a) (s b) (z b) (s c) (z c) * (X a * X b * X c) = turn a b c := by
        dsimp only [area, s, z]
        field_simp [(hx a).ne', (hx b).ne', (hx c).ne']
        unfold turn area X Y f; ring
      rw [← heq, mul_pos_iff_of_pos_right (mul_pos (mul_pos (hx a) (hx b)) (hx c))]
    intro i j k l hij hjk hkl
    change Packet (0 < turn (q i) (q j) (q k)) (0 < turn (q i) (q j) (q l))
      (0 < turn (q i) (q k) (q l)) (0 < turn (q j) (q k) (q l))
    simp only [hchart]
    exact ordered_packet _ _ _ _ (hsort hij) (hsort hjk) (hsort hkl)

private def Cyclic {n : ℕ} (i j k : Fin n) : Prop :=
  i < j ∧ j < k ∨ j < k ∧ k < i ∨ k < i ∧ i < j

private theorem cyclic_neighbors {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    ∃ l r, Cyclic l i r ∧ ∀ j, j ≠ i → j ≠ l → j ≠ r → Cyclic l r j := by
  let l : Fin n := ⟨if i.val = 0 then n-1 else i.val-1, by split <;> omega⟩
  let r : Fin n := ⟨if i.val+1 < n then i.val+1 else 0, by split <;> omega⟩
  refine ⟨l,r, ?_, ?_⟩
  · simp only [Cyclic, Fin.lt_def, l, r]; split_ifs <;> omega
  · intro j hji hjl hjr
    simp only [Cyclic, Fin.lt_def, ne_eq, Fin.ext_iff, l, r] at *
    split_ifs at * <;> omega

private theorem convex_turn_halfspace (a b : ℝ²) : Convex ℝ {q : ℝ² | 0 ≤ turn a b q} := by
  intro x hx y hy u v _ _ huv
  change 0 ≤ turn a b x at hx
  change 0 ≤ turn a b y at hy
  change 0 ≤ turn a b (u • x + v • y)
  have he : turn a b (u • x + v • y) = u * turn a b x + v * turn a b y := by
    unfold turn area
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination ((b 0)*(a 1) - (a 0)*(b 1)) * huv
  rw [he]; positivity

/-- If every increasing triple in an enumeration is a left turn, its image
is convex-independent. In particular the endpoints are retained. -/
theorem ngon_of_cycle {n : ℕ} (hn : 3 ≤ n) {P : Set ℝ²} (q : Fin n ↪ ℝ²) (hm : ∀ i, q i ∈ P)
    (h : ∀ i j k, i < j → j < k → 0 < turn (q i) (q j) (q k)) : HasConvexNGon n P := by
  let S := Finset.univ.map q
  have hcy {i j k : Fin n} (hc : Cyclic i j k) : 0 < turn (q i) (q j) (q k) := by
    rcases hc with ⟨hi,hj⟩ | ⟨hj,hk⟩ | ⟨hk,hi⟩
    · exact h _ _ _ hi hj
    · rw [← turn_cycle]; exact h _ _ _ hj hk
    · rw [turn_cycle (q k)]; exact h _ _ _ hk hi
  refine ⟨S, by simp [S], ?_, ?_⟩
  · intro x hx; obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx; exact hm i
  · intro x hx hin
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨l,r,hi,ho⟩ := cyclic_neighbors hn i
    have hneg : turn (q l) (q r) (q i) < 0 := by rw [turn_swap]; exact neg_neg_of_pos (hcy hi)
    apply hneg.not_ge
    refine convexHull_min ?_ (convex_turn_halfspace (q l) (q r)) hin
    rintro y ⟨hy, hne⟩
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hy
    change 0 ≤ turn (q l) (q r) (q j)
    by_cases hjl : j = l
    · simp [hjl, turn, area]
    by_cases hjr : j = r
    · simp [hjr, turn, area]
    exact (hcy (ho j (fun e => hne (congrArg q e)) hjl hjr)).le

end Erdos107.Small
