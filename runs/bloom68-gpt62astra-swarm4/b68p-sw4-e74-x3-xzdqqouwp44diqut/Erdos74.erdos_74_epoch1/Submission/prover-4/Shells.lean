import Submission.Core

namespace Erdos74
open SimpleGraph

universe u
variable {V : Type u}

/-- Radius in which to improve a bipartizing set of at most `2 * t` vertices. -/
def radius : ℕ → ℕ
  | 0 => 0
  | t+1 => (2*t+2) * (2*radius t+3)

private theorem ball_mono_radius (G : SimpleGraph V) (D : Finset V) : Monotone (ballN G D) :=
  monotone_nat_of_le_succ fun _ _ hv => Or.inl hv

private theorem step_ball {G : SimpleGraph V} {D : Finset V} {a : ℕ} {x y : V}
    (hx : x ∈ ballN G D a) (hxy : G.Adj x y) : y ∈ ballN G D (a+1) :=
  Or.inr ⟨x, hx, hxy⟩

private theorem stable_step (u : ℕ → ℕ) (m : ℕ) (mon : Monotone u) (hu : ∀ i, u i ≤ m) :
    ∃ i ≤ m, u i = u (i+1) := by
  by_contra! hn
  have strict (i : ℕ) (hi : i ≤ m) : u i < u (i+1) :=
    lt_of_le_of_ne (mon (Nat.le_succ _)) (hn _ hi)
  have grow (i : ℕ) (hi : i ≤ m+1) : i ≤ u i := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have h₁ := ih (by omega)
      have h₂ := strict i (by omega)
      omega
  have h₁ := grow (m+1) le_rfl
  have h₂ := hu (m+1)
  omega

/-- One of `E.card+1` consecutive, disjoint annular regions misses `E`. -/
private theorem clean_annulus (G : SimpleGraph V) (D E : Finset V) (q : ℕ) :
    ∃ a : ℕ, a + (2*q+1) ≤ (E.card+1)*(2*q+1) ∧
      ∀ x ∈ E, x ∈ ballN G D (a + (2*q+1)) → x ∈ ballN G D a := by
  classical
  let m := 2*q+1
  let T (i : ℕ) : Finset V := E.filter (fun x => x ∈ ballN G D (i*m))
  have hmono : Monotone T := by
    intro i j hij x hx
    obtain ⟨hE, h⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hE, ball_mono_radius G D (Nat.mul_le_mul_right m hij) h⟩
  obtain ⟨i, hi, heq⟩ := stable_step (fun i => (T i).card) E.card
    (fun _ _ h => Finset.card_le_card (hmono h))
    (fun i => Finset.card_le_card (Finset.filter_subset _ E))
  have hset : T i = T (i+1) := Finset.eq_of_subset_of_card_le (hmono (Nat.le_succ i)) heq.ge
  refine ⟨i*m, ?_, ?_⟩
  · change i*m+m ≤ (E.card+1)*m
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right m (by omega)
  · intro x hx hB
    change x ∈ ballN G D (i*m+m) at hB
    rw [← Nat.succ_mul] at hB
    have hxT : x ∈ T (i+1) := Finset.mem_filter.mpr ⟨hx, hB⟩
    exact (Finset.mem_filter.mp (hset.symm ▸ hxT : x ∈ T i)).2

/-- Thicken `E` by `k` steps. If its points avoid an annulus, then its
thickening still avoids the annulus after trimming `k` layers at each side. -/
private theorem trim_annulus (G : SimpleGraph V) (D E : Finset V) (a b k : ℕ)
    (h : ∀ x ∈ E, x ∈ ballN G D (b+k) → x ∈ ballN G D a) :
    ∀ ⦃x⦄, x ∈ ballN G E k → x ∈ ballN G D b → x ∈ ballN G D (a+k) := by
  induction k generalizing b with
  | zero => exact fun {x} hx hxB => h x hx hxB
  | succ k ih =>
    have h' : ∀ x ∈ E, x ∈ ballN G D ((b+1)+k) → x ∈ ballN G D a := by
      simpa only [Nat.succ_add, Nat.add_succ] using h
    intro x hx hxB
    rcases hx with hx | ⟨y, hy, hyx⟩
    · apply Or.inl
      exact ih (b+1) h' hx (Or.inl hxB)
    · apply step_ball (ih (b+1) h' hy (step_ball hxB hyx.symm)) hyx

private def ProperOn {K : Type*} (G : SimpleGraph V) (S : Set V) (c : V → K) : Prop :=
  ∀ ⦃v w⦄, v ∈ S → w ∈ S → G.Adj v w → c v ≠ c w

private def flip (z : Bool × Bool) : Bool × Bool := (!z.1, z.2)

private theorem flip_inj : Function.Injective flip := by
  intro (b,c) (b',c') h
  simpa [flip] using h

/-- Improve the defects inside the large ball, apply the induction hypothesis,
and glue at a clean shell. The first Boolean of the coloring separates the two
palettes; beyond the exterior radius we only use the first palette. -/
private theorem shell_coloring (G : SimpleGraph V)
    (red : ∀ (t : ℕ) (D : Finset V), D.card ≤ 2*(t+1) → ∃ E : Finset V,
      E.card ≤ 2*t ∧ ∃ c : V → Bool, GoodOn G (ballN G D (radius (t+1)) \ (E : Set V)) c)
    (t : ℕ) (S : Set V) (D : Finset V) (hD : D.card ≤ 2*t)
    (c : V → Bool) (hc : GoodOn G (S \ (D : Set V)) c) :
    ∃ C : V → Bool × Bool, ProperOn G S C ∧ ∀ x ∉ ballN G D (radius t), (C x).1 = false := by
  classical
  induction t generalizing S D c with
  | zero =>
    have h : D = ∅ := Finset.card_eq_zero.mp (by omega)
    subst D
    refine ⟨fun x => (false,c x), ?_, fun _ _ => rfl⟩
    intro x y hx hy hxy hh
    exact hc (by simpa using hx) (by simpa using hy) hxy (congrArg Prod.snd hh)
  | succ t ih =>
    obtain ⟨E, hE, c', hc'⟩ := red t D hD
    obtain ⟨C', hprop, hpal⟩ := ih (ballN G D (radius (t+1))) E hE c' hc'
    let q := radius t
    obtain ⟨a, ha, hA⟩ := clean_annulus G D E q
    let d := a+q+1
    have d_le : d ≤ radius (t+1) := by
      change d ≤ (2*t+2)*(2*q+3)
      have hmul : (E.card+1)*(2*q+1) ≤ (2*t+2)*(2*q+3) := Nat.mul_le_mul (by omega) (by omega)
      dsimp [d]
      omega
    have trim : ∀ ⦃x⦄, x ∈ ballN G E q → x ∈ ballN G D d → x ∈ ballN G D (a+q) := by
      apply trim_annulus G D E a d q
      simpa only [show d+q = a+(2*q+1) by dsimp [d]; omega] using hA
    have cross : ∀ ⦃x y⦄, x ∈ ballN G D d → y ∉ ballN G D d → G.Adj x y →
        (C' x).1 = false := by
      intro x y hx hy hxy
      apply hpal
      intro hxE
      exact hy (step_ball (trim hxE hx) hxy)
    let C (x : V) : Bool × Bool := if x ∈ ballN G D d then flip (C' x) else (false, c x)
    have outside {x : V} (hx : x ∉ ballN G D d) : x ∉ (D : Set V) :=
      fun h => hx (ball_mono_radius G D (Nat.zero_le d) h)
    refine ⟨C, ?_, ?_⟩
    · intro x y hx hy hxy hEq
      by_cases hxB : x ∈ ballN G D d <;> by_cases hyB : y ∈ ballN G D d
      · exact hprop (ball_mono_radius G D d_le hxB) (ball_mono_radius G D d_le hyB) hxy
          (flip_inj (by simpa [C, hxB, hyB] using hEq))
      · have hp := cross hxB hyB hxy
        simpa [C, hxB, hyB, flip, hp] using congrArg Prod.fst hEq
      · have hp := cross hyB hxB hxy.symm
        simpa [C, hxB, hyB, flip, hp] using congrArg Prod.fst hEq
      · exact hc ⟨hx, outside hxB⟩ ⟨hy, outside hyB⟩ hxy
          (by simpa [C, hxB, hyB] using congrArg Prod.snd hEq)
    · intro x hx
      have h : x ∉ ballN G D d := fun h => hx (ball_mono_radius G D d_le h)
      simp [C, h]

/-- Under local improvement, each finite vertex set can be colored with two
palettes of two colors. -/
theorem fourColor_on_finset_of_local_red (G : SimpleGraph V)
    (red : ∀ (t : ℕ) (D : Finset V), D.card ≤ 2*(t+1) → ∃ D' : Finset V,
      D'.card ≤ 2*t ∧ ∃ c : V → Bool, GoodOn G (ballN G D (radius (t+1)) \ (D' : Set V)) c)
    (s : Finset V) : (G.induce (s : Set V)).Colorable 4 := by
  have h : GoodOn G ((s : Set V) \ (s : Set V)) (fun _ => false) :=
    fun _ _ hx => False.elim (hx.2 hx.1)
  obtain ⟨C, hC, _⟩ := shell_coloring G red s.card (s : Set V) s (by omega) _ h
  let col : (G.induce (s : Set V)).Coloring (Bool × Bool) :=
    Coloring.mk (fun v => C v.val) fun {v w} hva => hC v.property w.property hva
  simpa using col.colorable

end Erdos74
