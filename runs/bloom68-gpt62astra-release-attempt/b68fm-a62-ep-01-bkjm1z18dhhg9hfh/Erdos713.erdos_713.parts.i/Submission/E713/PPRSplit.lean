import Submission.E713.PPRPairs

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Degree splitting for a directed presentation. Enumerate each fiber of
`src`; blocks of `D` indices give the clones. The arc type and reversal stay
unchanged, so even parallel arcs retain their identities. -/
namespace Erdos713Partial.Prism.PPR

section Split
variable {X E : Type} [Fintype E] (g : SymArcs X E)

noncomputable abbrev deg (x : X) := num (fun e ↦ g.src e = x)
noncomputable abbrev Clone (D : ℕ) := Σ x : X, Fin (deg g x / D + 1)

private noncomputable def rank (e : E) : ℕ :=
  (Finite.equivFin {a // g.src a = g.src e} ⟨e,rfl⟩).val

private theorem rank_lt (e : E) : rank g e < deg g (g.src e) := (Fin.isLt _)

private theorem rank_at {x : X} {e : E} (hx : g.src e = x) :
    rank g e = (Finite.equivFin {a // g.src a = x} ⟨e,hx⟩).val := by subst x; rfl

private theorem rank_inj {e f : E} (hs : g.src e = g.src f) (hr : rank g e = rank g f) : e = f := by
  rw [rank_at g hs, rank_at g (e := f) rfl] at hr
  exact congrArg Subtype.val ((Finite.equivFin {a // g.src a = g.src f}).injective (Fin.ext hr))

private noncomputable def assign (D : ℕ) (e : E) : Clone g D :=
  ⟨g.src e, ⟨rank g e / D, Nat.lt_succ_of_le (Nat.div_le_div_right (rank_lt g e).le)⟩⟩

noncomputable def splitGraph (D : ℕ) : SymArcs (Clone g D) E where
  src := assign g D
  dst e := assign g D (g.rev e)
  rev := g.rev
  rev_rev := g.rev_rev
  src_rev _ := rfl
  dst_rev e := congrArg (assign g D) (g.rev_rev e)

private theorem split_degree {D : ℕ} (hD : 0 < D) (x : Clone g D) :
    num (fun e ↦ (splitGraph g D).src e = x) ≤ D := by
  let S := {e // assign g D e = x}
  let F (a : S) : Fin D := ⟨rank g a.1 % D, Nat.mod_lt _ hD⟩
  have hi : Function.Injective F := by
    intro a b hab
    have hx := a.2.trans b.2.symm
    apply Subtype.ext; apply rank_inj g (congrArg Sigma.fst hx)
    have hq : rank g a.1 / D = rank g b.1 / D := congrArg (fun v : Clone g D ↦ v.2.val) hx
    have hr : rank g a.1 % D = rank g b.1 % D := congrArg Fin.val hab
    calc rank g a.1 = _ := (Nat.div_add_mod _ D).symm
         _ = rank g b.1 := by rw [hq, hr, Nat.div_add_mod]
  exact (Nat.card_le_card_of_injective F hi).trans_eq (Nat.card_fin _)

/-- Allow one partially filled (possibly empty) block at each original vertex. -/
private theorem split_capacity [Fintype X] (D : ℕ) :
    D * Nat.card (Clone g D) ≤ Nat.card E + D * Nat.card X := by
  classical
  have hsum : ∑ x, deg g x = Nat.card E := by
    rw [← Nat.card_sigma]; exact Nat.card_congr (Equiv.sigmaFiberEquiv g.src)
  rw [Nat.card_sigma, Finset.mul_sum]
  calc
    _ ≤ ∑ x : X, (deg g x + D) := by
      apply Finset.sum_le_sum; intro x _
      rw [Nat.card_fin, Nat.mul_add, Nat.mul_one]
      exact Nat.add_le_add_right (by simpa [Nat.mul_comm] using Nat.div_mul_le_self (deg g x) D) D
    _ = _ := by rw [Finset.sum_add_distrib, hsum]; simp [Nat.card_eq_fintype_card, Nat.mul_comm]

/-- Use the old conflict tests on the first projections, including in the
local upper bounds. No clone becomes a fresh coordinate. -/
noncomputable def splitConflicts {b : ℕ} (c : Conflicts g b) (D : ℕ) : Conflicts (splitGraph g D) b where
  edge := c.edge
  vert x y := c.vert x.1 y.1
  edge_symm := c.edge_symm
  vert_symm := fun {_ _} hv ↦ c.vert_symm hv
  rev_iff := c.rev_iff
  ec x f := (num_mono (fun _ h ↦ And.intro (congrArg Sigma.fst h.1) h.2)).trans (c.ec x.1 f)
  vc x y := by
    apply (num_mono ?_).trans (c.vc x.1 y.1)
    intro e he; refine ⟨congrArg Sigma.fst he.1,?_⟩
    rw [← g.src_rev e]; exact he.2

private theorem split_noclean {b : ℕ} (c : Conflicts g b) (D : ℕ)
    (hn : ¬∃ f : Cycles g, Clean c f) : ¬∃ f : Cycles (splitGraph g D), Clean (splitConflicts g c D) f := by
  rintro ⟨f,hf⟩
  let old : Cycles g := ⟨f.1, fun i ↦ (g.src_rev _).symm.trans (congrArg Sigma.fst (f.2 i))⟩
  exact hn ⟨old,fun i j hij ↦ hf i j hij⟩

end Split

/-- An unsplit multigraph with at most `n` vertices inherits the walk estimate
with `2n` in the power. If it has fewer than `n` arcs no splitting is needed. -/
theorem walk_unsplit (hw : WalkBound) : ∃ L : ℝ, 0 < L ∧
    ∀ {X E : Type} [Fintype X] [Fintype E] (g : SymArcs X E) {b n : ℕ} (c : Conflicts g b),
    0 < b → 0 < n → Nat.card X ≤ n → (¬∃ f : Cycles g, Clean c f) →
    (Nat.card E : ℝ) ≤ L*b*(2*(n:ℝ))^(1+1/32 : ℝ) := by
  classical
  obtain ⟨K,hK,walk⟩ := hw
  refine ⟨K+1,by positivity,?_⟩
  intro X E _ _ g b n c hb hn hN hfree
  by_cases hdense : n ≤ Nat.card E
  · let D := Nat.card E / n + 1
    have hD : 0 < D := Nat.succ_pos _
    have hlo : Nat.card E ≤ D*n := ((Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_self _)).le
    have hhi : D*n ≤ 2*Nat.card E := by
      dsimp [D]; rw [Nat.add_mul, one_mul]; have := Nat.div_mul_le_self (Nat.card E) n; omega
    have hc := (split_capacity g D).trans (Nat.add_le_add_left (Nat.mul_le_mul_left D hN) _)
    have hsize : Nat.card (Clone g D) ≤ 2*n := by
      apply Nat.le_of_mul_le_mul_left _ hD
      calc D * Nat.card (Clone g D) ≤ _ := hc
           _ ≤ D*n+D*n := Nat.add_le_add_right hlo _
           _ = D*(2*n) := by ring
    have hreg : D * Nat.card (Clone g D) ≤ 4*Nat.card E := by omega
    obtain ⟨⟨e⟩,_⟩ := Nat.card_pos_iff.mp (hn.trans_le hdense)
    let : Nonempty (Clone g D) := ⟨assign g D e⟩
    let _ := Fintype.ofFinite (Clone g D)
    have hs := walk (splitGraph g D) (splitConflicts g c D) hb Nat.card_pos
      (split_degree g hD) (by exact_mod_cast hreg) (split_noclean g c D hfree)
    have hs' : (Nat.card (Clone g D) : ℝ) ≤ 2*(n:ℝ) := by exact_mod_cast hsize
    calc
      _ ≤ _ := hs
      _ ≤ (K+1)*b*(2*(n:ℝ))^(1+1/32 : ℝ) := by gcongr; linarith
  · have hnr : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hbr : (1:ℝ) ≤ b := by exact_mod_cast hb
    have hbase : (1:ℝ) ≤ 2*n := by linarith
    have hpow : 2*(n:ℝ) ≤ (2*(n:ℝ))^(1+1/32 : ℝ) := by
      simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_le hbase
        (by norm_num : (1:ℝ) ≤ 1+1/32))
    calc
      _ ≤ (n:ℝ) := by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hdense))
      _ ≤ 2*(n:ℝ) := by linarith
      _ ≤ _ := hpow
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le (by linarith) hbr)

end Erdos713Partial.Prism.PPR
