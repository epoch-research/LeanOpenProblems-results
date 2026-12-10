import Submission.E713.PrismTraceDefs

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Indexed, positive-length directed walks.  The length of `W g n x y` is `n+1`. -/
namespace Erdos713Partial.Prism.PTF

open Matrix
variable {X E : Type} (g : SymArcs X E)

abbrev Arc (x y : X) := {e : E // g.src e = x ∧ g.dst e = y}

abbrev W (n : ℕ) (x y : X) := {p : Fin (n+1) → E //
  g.src (p 0) = x ∧ g.dst (p (Fin.last n)) = y ∧
    ∀ i : Fin n, g.dst (p i.castSucc) = g.src (p i.succ)}

def oneEquiv (x y : X) : W g 0 x y ≃ Arc g x y where
  toFun p := ⟨p.1 0, p.2.1, p.2.2.1⟩
  invFun e := ⟨fun _ ↦ e.1, e.2.1, e.2.2, Fin.elim0⟩
  left_inv p := Subtype.ext (funext fun i ↦ congrArg p.1 (by exact (Subsingleton.elim (0 : Fin 1) i)))
  right_inv _ := rfl

def snocW {n : ℕ} {x z y : X} (p : W g n x z) (e : Arc g z y) : W g (n+1) x y := by
  refine ⟨Fin.snoc p.1 e.1, ?_, ?_, ?_⟩
  · simpa only [Fin.snoc_apply_zero] using p.2.1
  · simpa only [Fin.snoc_last] using e.2.2
  · intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last] using
        p.2.2.1.trans e.2.1.symm
    · simpa only [Fin.snoc_castSucc, ← Fin.castSucc_succ] using p.2.2.2 j

def splitW {n : ℕ} {x y : X} (p : W g (n+1) x y) : Σ z : X, W g n x z × Arc g z y := by
  let e := p.1 (Fin.last (n+1))
  refine ⟨g.src e, ⟨fun i ↦ p.1 i.castSucc, p.2.1, ?_, ?_⟩, ⟨e, rfl, p.2.2.1⟩⟩
  · exact p.2.2.2 (Fin.last n)
  · intro i; exact p.2.2.2 i.castSucc

private theorem parts_ext {n : ℕ} {x y : X} {s t : Σ z : X, W g n x z × Arc g z y}
    (hp : s.2.1.1 = t.2.1.1) (he : s.2.2.1 = t.2.2.1) : s = t := by
  rcases s with ⟨z, ⟨p, hp₁⟩, ⟨e, he₁⟩⟩
  rcases t with ⟨z', ⟨q, hp₂⟩, ⟨f, he₂⟩⟩
  change p = q at hp; change e = f at he
  subst q; subst f; obtain rfl := he₁.1.symm.trans he₂.1
  rfl

def snocEquiv (n : ℕ) (x y : X) : (Σ z : X, W g n x z × Arc g z y) ≃ W g (n+1) x y where
  toFun t := snocW g t.2.1 t.2.2
  invFun := splitW g
  left_inv := by
    intro t; apply parts_ext
    · funext i; simp [splitW, snocW]
    · simp [splitW, snocW]
  right_inv p := by
    apply Subtype.ext; funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [snocW, splitW]

noncomputable def count (n : ℕ) (x y : X) := Nat.card (W g n x y)

variable [Fintype X] [DecidableEq X] [Fintype E]

/-- Powers count arcs with their indices, not merely with their endpoint pairs. -/
theorem pow_count (n : ℕ) (x y : X) : (g.mat^(n+1)) x y = (count g n x y : ℝ) := by
  classical
  induction n generalizing x y with
  | zero => simpa [count, SymArcs.mat] using
      (congrArg (Nat.cast : ℕ → ℝ) (Nat.card_congr (oneEquiv g x y)).symm)
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih]
    rw [count, ← Nat.card_congr (snocEquiv g n x y), Nat.card_sigma]
    simp [Nat.cast_sum, count, SymArcs.mat, num, Arc]

def revArc (x y : X) : Arc g x y ≃ Arc g y x where
  toFun a := ⟨g.rev a.1, (g.src_rev _).trans a.2.2, (g.dst_rev _).trans a.2.1⟩
  invFun a := ⟨g.rev a.1, (g.src_rev _).trans a.2.2, (g.dst_rev _).trans a.2.1⟩
  left_inv a := Subtype.ext (g.rev_rev a.1)
  right_inv a := Subtype.ext (g.rev_rev a.1)

omit [Fintype X] [DecidableEq X] [Fintype E] in
theorem symm_mat : g.mat.IsSymm := by
  ext x y
  exact congrArg (Nat.cast : ℕ → ℝ) (Nat.card_congr (revArc g y x))

noncomputable def moment (n : ℕ) := ∑ x : X, ∑ y : X, count g n x y ^ 2

/-- The trace of an even power is a sum of squares of indexed path counts. -/
theorem trace_moment (n : ℕ) : (g.mat^((n+1)+(n+1))).trace = (moment g n : ℝ) := by
  classical
  rw [pow_add, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, moment, Nat.cast_sum, Nat.cast_pow]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  rw [((symm_mat g).pow (n+1)).apply x y, pow_count, pow_two]

instance finiteCycles : Finite (Cycles g) := by unfold Cycles; infer_instance

def cycleEquiv : Cycles g ≃ Σ x : X, W g 63 x x where
  toFun f := ⟨g.src (f.1 0), ⟨f.1, rfl, f.2 63, fun i ↦ (f.2 i.castSucc).trans
    (congrArg (fun j ↦ g.src (f.1 j)) (Fin.ext <| by simp))⟩⟩
  invFun t := ⟨t.2.1, by
    intro i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · exact t.2.2.2.1.trans t.2.2.1.symm
    · exact (t.2.2.2.2 j).trans (congrArg (fun l ↦ g.src (t.2.1 l)) (Fin.ext <| by simp))⟩
  left_inv _ := rfl
  right_inv := by rintro ⟨x, p, hs, ht, hp⟩; subst x; rfl

theorem trace_cycles : (g.mat^64).trace = (Nat.card (Cycles g) : ℝ) := by
  classical
  rw [Nat.card_congr (cycleEquiv g), Nat.card_sigma, Nat.cast_sum, Matrix.trace]
  exact Finset.sum_congr rfl fun x _ ↦ pow_count g 63 x x

theorem moment_cycles : moment g 31 = Nat.card (Cycles g) := by
  exact_mod_cast ((trace_moment g 31).symm.trans (trace_cycles g))

end Erdos713Partial.Prism.PTF
