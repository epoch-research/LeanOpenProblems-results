import Submission.Upper.Paths.Basic

/-!
# Degree bounds for ordered paths

All bounds are natural-number, division-free inequalities. In particular they
also cover maximum degree zero, empty vertex sets, and length-zero paths.
-/

open Finset
open Classical

set_option backward.isDefEq.respectTransparency false

namespace Erdos571Proof.Paths

variable {V : Type*} {G : SimpleGraph V} {k Δ d : ℕ}

section FiniteCounting

variable {A B : Type*} [Fintype A] [Fintype B]

/-- A finite map with uniformly bounded fibres gives a cardinality bound. -/
theorem card_le_mul_of_fibers (f : A → B) (b : ℕ)
    (h : ∀ y, Fintype.card {x : A // f x = y} ≤ b) :
    Fintype.card A ≤ Fintype.card B * b := by
  have heq : Fintype.card A = ∑ y : B, Fintype.card {x : A // f x = y} := by
    simpa only [Fintype.card_sigma] using
      (Fintype.card_congr (Equiv.sigmaFiberEquiv f)).symm
  rw [heq]
  calc
    _ ≤ ∑ _y : B, b := Finset.sum_le_sum fun y _ => h y
    _ = _ := by simp

omit [Fintype A] [Fintype B] in
/-- The finite-set version, allowing a map into a specified finite target. -/
theorem finset_card_le_mul_of_fibers (s : Finset A) (t : Finset B) (f : A → B) (b : ℕ)
    (hf : ∀ x ∈ s, f x ∈ t) (h : ∀ y ∈ t, (s.filter fun x => f x = y).card ≤ b) :
    s.card ≤ t.card * b := by
  rw [Finset.card_eq_sum_card_fiberwise hf]
  calc
    _ ≤ ∑ _y ∈ t, b := Finset.sum_le_sum h
    _ = _ := by simp

end FiniteCounting

/-- A walk starting at `z` is determined by its next vertex and its tail. -/
def walkFromStep (z : V) (p : WalkFrom G (k + 1) z) :
    Σ v : G.neighborSet z, WalkFrom G k v.val :=
  ⟨⟨p.val.tail.start, by
      change G.Adj z p.val.tail.start
      have hh := p.val.consecutive (0 : Fin (k + 1))
      change G.Adj p.val.start p.val.tail.start at hh
      simpa only [p.property] using hh⟩, ⟨p.val.tail, rfl⟩⟩

theorem walkFromStep_injective (z : V) : Function.Injective (walkFromStep (G := G) (k := k) z) := by
  intro p q h
  apply Subtype.ext
  apply Walk.start_tail_injective
  apply Prod.ext
  · exact p.property.trans q.property.symm
  · exact congrArg (fun x : Σ v : G.neighborSet z, WalkFrom G k v.val => x.2.val) h

/-- The same decomposition retains a constraint on the terminal vertex. -/
def walkFromToStep (z : V) (Y : Set V) (p : WalkFromTo G (k + 1) z Y) :
    Σ v : G.neighborSet z, WalkFromTo G k v.val Y :=
  ⟨⟨p.val.tail.start, by
      change G.Adj z p.val.tail.start
      have hh := p.val.consecutive (0 : Fin (k + 1))
      change G.Adj p.val.start p.val.tail.start at hh
      simpa only [p.property.1] using hh⟩,
    ⟨p.val.tail, rfl, p.property.2⟩⟩

theorem walkFromToStep_injective (z : V) (Y : Set V) :
    Function.Injective (walkFromToStep (G := G) (k := k) z Y) := by
  intro p q h
  apply Subtype.ext
  apply Walk.start_tail_injective
  apply Prod.ext
  · exact p.property.1.trans q.property.1.symm
  · exact congrArg (fun x : Σ v : G.neighborSet z, WalkFromTo G k v.val Y => x.2.val) h

variable [Fintype V]

@[simp] theorem card_walkFrom_zero (z : V) : Fintype.card (WalkFrom G 0 z) = 1 := by
  let e : WalkFrom G 0 z ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨Walk.nil z, rfl⟩
      left_inv := by
        intro p
        apply Subtype.ext
        ext i
        have hi : i = 0 := Fin.ext (by omega)
        subst i
        exact p.property.symm
      right_inv := fun _ => rfl }
  exact (Fintype.card_congr e).trans (by decide)

@[simp] theorem card_pathFrom_zero (z : V) : Fintype.card (PathFrom G 0 z) = 1 := by
  let e : PathFrom G 0 z ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨Path.nil z, rfl⟩
      left_inv := by
        intro p
        apply Subtype.ext
        ext i
        have hi : i = 0 := Fin.ext (by omega)
        subst i
        exact p.property.symm
      right_inv := fun _ => rfl }
  exact (Fintype.card_congr e).trans (by decide)

/-- Recursive path count used in the first-crossing (layer) argument. -/
theorem card_walkFromTo_succ_le [DecidableRel G.Adj] (z : V) (Y : Set V) (k : ℕ) :
    Fintype.card (WalkFromTo G (k + 1) z Y) ≤
      ∑ v : G.neighborSet z, Fintype.card (WalkFromTo G k v.val Y) := by
  simpa only [Fintype.card_sigma] using
    Fintype.card_le_of_injective _ (walkFromToStep_injective (G := G) (k := k) z Y)

/-- At most `Δ^k` ordered walks of length `k` start at one vertex. -/
theorem card_walkFrom_le [DecidableRel G.Adj] (hΔ : ∀ v, G.degree v ≤ Δ) (k : ℕ) (z : V) :
    Fintype.card (WalkFrom G k z) ≤ Δ ^ k := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    calc
      _ ≤ Fintype.card (Σ v : G.neighborSet z, WalkFrom G k v.val) :=
        Fintype.card_le_of_injective _ (walkFromStep_injective z)
      _ = ∑ v : G.neighborSet z, Fintype.card (WalkFrom G k v.val) := Fintype.card_sigma
      _ ≤ ∑ _v : G.neighborSet z, Δ ^ k := Finset.sum_le_sum fun v _ => ih v.val
      _ = G.degree z * Δ ^ k := by simp [G.card_neighborSet_eq_degree]
      _ ≤ Δ * Δ ^ k := Nat.mul_le_mul_right _ (hΔ z)
      _ = Δ ^ (k + 1) := (pow_succ' _ _).symm

theorem card_walkFromTo_le [DecidableRel G.Adj] (hΔ : ∀ v, G.degree v ≤ Δ)
    (k : ℕ) (z : V) (Y : Set V) : Fintype.card (WalkFromTo G k z Y) ≤ Δ ^ k := by
  calc
    _ ≤ Fintype.card (WalkFrom G k z) :=
      Fintype.card_le_of_injective (fun p : WalkFromTo G k z Y => (⟨p.val, p.property.1⟩ : WalkFrom G k z))
        (fun _ _ h => Subtype.ext (congrArg (fun x : WalkFrom G k z => x.val) h))
    _ ≤ _ := card_walkFrom_le hΔ k z

theorem card_pathFromTo_le_walkFromTo (k : ℕ) (z : V) (Y : Set V) :
    Fintype.card (PathFromTo G k z Y) ≤ Fintype.card (WalkFromTo G k z Y) := by
  apply Fintype.card_le_of_injective
    (fun p => (⟨p.val.toWalk, p.property⟩ : WalkFromTo G k z Y))
  intro p q h
  apply Subtype.ext
  exact Path.ext (fun i => congrArg (fun x : WalkFromTo G k z Y => x.val i) h)

/-- The maximum-degree count for simple paths from a fixed start. -/
theorem card_pathFrom_le [DecidableRel G.Adj] (hΔ : ∀ v, G.degree v ≤ Δ) (k : ℕ) (z : V) :
    Fintype.card (PathFrom G k z) ≤ Δ ^ k := by
  calc
    _ ≤ Fintype.card (WalkFrom G k z) := by
      apply Fintype.card_le_of_injective
        (fun p => (⟨p.val.toWalk, p.property⟩ : WalkFrom G k z))
      intro p q h
      exact Subtype.ext (Path.ext (fun i => congrArg (fun x : WalkFrom G k z => x.val i) h))
    _ ≤ _ := card_walkFrom_le hΔ k z

theorem card_pathFromTo_le [DecidableRel G.Adj] (hΔ : ∀ v, G.degree v ≤ Δ)
    (k : ℕ) (z : V) (Y : Set V) : Fintype.card (PathFromTo G k z Y) ≤ Δ ^ k :=
  (card_pathFromTo_le_walkFromTo k z Y).trans (card_walkFromTo_le hΔ k z Y)

/-- The total number of simple ordered paths is at most `n Δ^k`. -/
theorem card_path_le [DecidableRel G.Adj] (hΔ : ∀ v, G.degree v ≤ Δ) (k : ℕ) :
    Fintype.card (Path G k) ≤ Fintype.card V * Δ ^ k := by
  apply card_le_mul_of_fibers Path.start (Δ ^ k)
  intro z
  convert card_pathFrom_le hΔ k z using 1
  congr!

/-- Pinning a noninitial position saves one degree factor, even for walks.
There is no restriction on whether the prescribed value equals the start. -/
theorem card_walk_at_le [DecidableRel G.Adj] (hΔ : ∀ v, G.degree v ≤ Δ)
    (z w : V) (j : Fin (k + 1)) (hj : 0 < j.val) :
    Fintype.card {p : Walk G k // p.start = z ∧ p j = w} ≤ Δ ^ (k - 1) := by
  let f : {p : Walk G k // p.start = z ∧ p j = w} →
      WalkFrom G (j.val - 1) z × WalkFrom G (k - j.val) w := fun p =>
    (⟨p.val.segment 0 (j.val - 1) (by omega), by simpa [Walk.start] using p.property.1⟩,
     ⟨p.val.segment j.val (k - j.val) (by omega), by simpa using p.property.2⟩)
  have hf : Function.Injective f := by
    intro p q h
    apply Subtype.ext
    ext i
    by_cases hi : i.val < j.val
    · have hh := congrArg (fun x : WalkFrom G (j.val - 1) z × WalkFrom G (k - j.val) w =>
          x.1.val ⟨i.val, by omega⟩) h
      simpa [f] using hh
    · have hh := congrArg (fun x : WalkFrom G (j.val - 1) z × WalkFrom G (k - j.val) w =>
          x.2.val ⟨i.val - j.val, by omega⟩) h
      simpa [f, Nat.add_sub_of_le (by omega : j.val ≤ i.val)] using hh
  calc
    _ ≤ Fintype.card (WalkFrom G (j.val - 1) z × WalkFrom G (k - j.val) w) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card (WalkFrom G (j.val - 1) z) *
        Fintype.card (WalkFrom G (k - j.val) w) := Fintype.card_prod _ _
    _ ≤ Δ ^ (j.val - 1) * Δ ^ (k - j.val) :=
      Nat.mul_le_mul (card_walkFrom_le hΔ _ _) (card_walkFrom_le hΔ _ _)
    _ = Δ ^ (k - 1) := by rw [← pow_add]; congr 1; omega

/-- At a specified interior (or terminal) position, at most `Δ^(k-1)` simple
`k`-paths from a prescribed start use a prescribed vertex. -/
theorem card_path_at_le [DecidableRel G.Adj] (hΔ : ∀ v, G.degree v ≤ Δ)
    (z w : V) (j : Fin (k + 1)) (hj : 0 < j.val) :
    Fintype.card {p : Path G k // p.start = z ∧ p j = w} ≤ Δ ^ (k - 1) := by
  calc
    _ ≤ Fintype.card {p : Walk G k // p.start = z ∧ p j = w} := by
      apply Fintype.card_le_of_injective
        (fun p => (⟨p.val.toWalk, p.property⟩ : {p : Walk G k // p.start = z ∧ p j = w}))
      intro p q h
      apply Subtype.ext
      exact Path.ext (fun i => congrArg (fun p : {p : Walk G k // p.start = z ∧ p j = w} =>
        p.val i) h)
    _ ≤ _ := card_walk_at_le hΔ z w j hj


omit [Fintype V] in
/-- A path is determined by three consecutive pieces; overlap at endpoints is harmless. -/
theorem Path.eq_of_three_segments {a b : ℕ} (hab : a + b ≤ k) {p q : Path G k}
    (h₁ : p.prefix a (by omega) = q.prefix a (by omega))
    (h₂ : p.segment a b hab = q.segment a b hab)
    (h₃ : p.segment (a + b) (k - (a + b)) (by omega) =
      q.segment (a + b) (k - (a + b)) (by omega)) : p = q := by
  ext i
  by_cases hi : i.val ≤ a
  · have hh := congrArg (fun r : Path G a => r ⟨i.val, by omega⟩) h₁
    simpa [Path.prefix] using hh
  · by_cases hi' : i.val ≤ a + b
    · have hh := congrArg (fun r : Path G b => r ⟨i.val - a, by omega⟩) h₂
      simpa [Nat.add_sub_of_le (by omega : a ≤ i.val)] using hh
    · have hh := congrArg (fun r : Path G (k - (a + b)) =>
        r ⟨i.val - (a + b), by omega⟩) h₃
      simpa [Nat.add_sub_of_le (by omega : a + b ≤ i.val)] using hh

/-- A prescribed `b`-edge subpath at a prescribed position has at most `Δ^(k-b)`
extensions to a simple `k`-path, with extensions allowed on both sides. -/
theorem card_extensions_le [DecidableRel G.Adj] (hΔ : ∀ v, G.degree v ≤ Δ)
    (a b : ℕ) (hab : a + b ≤ k) (r : Path G b) :
    Fintype.card {p : Path G k // p.segment a b hab = r} ≤ Δ ^ (k - b) := by
  let f : {p : Path G k // p.segment a b hab = r} →
      PathFrom G a r.start × PathFrom G (k - (a + b)) r.finish := fun p =>
    (⟨(p.val.prefix a (by omega)).reverse, by
        have hh := congrArg Path.start p.property
        simpa [Path.prefix, Path.finish] using hh⟩,
     ⟨p.val.segment (a + b) (k - (a + b)) (by omega), by
        have hh := congrArg Path.finish p.property
        simpa using hh⟩)
  have hf : Function.Injective f := by
    intro p q h
    apply Subtype.ext
    apply Path.eq_of_three_segments hab
    · have hh := congrArg
        (fun x : PathFrom G a r.start × PathFrom G (k - (a + b)) r.finish => x.1.val.reverse) h
      simpa [f] using hh
    · exact p.property.trans q.property.symm
    · exact congrArg
        (fun x : PathFrom G a r.start × PathFrom G (k - (a + b)) r.finish => x.2.val) h
  calc
    _ ≤ Fintype.card (PathFrom G a r.start × PathFrom G (k - (a + b)) r.finish) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card (PathFrom G a r.start) *
        Fintype.card (PathFrom G (k - (a + b)) r.finish) := Fintype.card_prod _ _
    _ ≤ Δ ^ a * Δ ^ (k - (a + b)) :=
      Nat.mul_le_mul (card_pathFrom_le hΔ _ _) (card_pathFrom_le hΔ _ _)
    _ = Δ ^ (k - b) := by rw [← pow_add]; congr 1; omega

/-- Finite-family version of the extension bound, suitable for a union bound over bad subpaths. -/
theorem card_extensions_finset_le [DecidableRel G.Adj] (hΔ : ∀ v, G.degree v ≤ Δ)
    (a b : ℕ) (hab : a + b ≤ k) (R : Finset (Path G b)) :
    (Finset.univ.filter fun p : Path G k => p.segment a b hab ∈ R).card ≤
      R.card * Δ ^ (k - b) := by
  apply finset_card_le_mul_of_fibers _ R (fun p => p.segment a b hab) (Δ ^ (k - b))
  · intro p hp
    exact (Finset.mem_filter.mp hp).2
  · intro r hr
    calc
      _ ≤ (Finset.univ.filter fun p : Path G k => p.segment a b hab = r).card := by
        apply Finset.card_le_card
        intro p hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
      _ = Fintype.card {p : Path G k // p.segment a b hab = r} := by rw [Fintype.card_subtype]
      _ ≤ _ := card_extensions_le hΔ a b hab r

/-- Neighbours that can be appended while retaining simplicity. -/
noncomputable def freshNext [DecidableRel G.Adj] (p : Path G k) : Finset V :=
  G.neighborFinset p.finish \ p.vertices

@[simp] theorem mem_freshNext [DecidableRel G.Adj] (p : Path G k) (v : V) :
    v ∈ freshNext p ↔ G.Adj p.finish v ∧ v ∉ p.vertices := by simp [freshNext]

theorem card_freshNext_ge [DecidableRel G.Adj] (p : Path G k) :
    G.degree p.finish - (k + 1) ≤ (freshNext p).card := by
  simpa [freshNext] using Finset.le_card_sdiff p.vertices (G.neighborFinset p.finish)

/-- Append a fresh neighbour to a path in a fixed-start fibre. -/
noncomputable def extendFrom [DecidableRel G.Adj] (z : V)
    (x : Σ p : PathFrom G k z, {v : V // v ∈ freshNext p.val}) : PathFrom G (k + 1) z :=
  ⟨x.1.val.snoc x.2.val ((mem_freshNext _ _).mp x.2.property).1 (by
      intro hv
      apply ((mem_freshNext _ _).mp x.2.property).2
      exact (Path.mem_vertices _ _).mpr hv), by simpa using x.1.property⟩

theorem extendFrom_injective [DecidableRel G.Adj] (z : V) :
    Function.Injective (extendFrom (G := G) (k := k) z) := by
  rintro ⟨p, v⟩ ⟨q, w⟩ h
  have hp : p = q := by
    apply Subtype.ext
    have hh := congrArg (fun r : PathFrom G (k + 1) z => r.val.init) h
    simpa [extendFrom] using hh
  subst q
  have hv : v = w := by
    apply Subtype.ext
    have hh := congrArg (fun r : PathFrom G (k + 1) z => r.val.finish) h
    simpa [extendFrom] using hh
  subst w
  rfl

/-- Greedy path growth gives at least `(d-k)^k` simple paths from each start.
Natural subtraction makes the statement valid without a separate `k ≤ d` assumption. -/
theorem card_pathFrom_ge [DecidableRel G.Adj] (hd : ∀ v, d ≤ G.degree v)
    (k : ℕ) (z : V) : (d - k) ^ k ≤ Fintype.card (PathFrom G k z) := by
  suffices h : ∀ t, t ≤ k → (d - k) ^ t ≤ Fintype.card (PathFrom G t z) from h k le_rfl
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro htk
    have hnext (p : PathFrom G t z) : d - k ≤ Fintype.card {v : V // v ∈ freshNext p.val} := by
      rw [Fintype.card_coe]
      have hh := card_freshNext_ge p.val
      have hg := hd p.val.finish
      omega
    calc
      (d - k) ^ (t + 1) = (d - k) ^ t * (d - k) := pow_succ _ _
      _ ≤ Fintype.card (PathFrom G t z) * (d - k) :=
        Nat.mul_le_mul_right _ (ih (by omega))
      _ = ∑ _p : PathFrom G t z, (d - k) := by simp
      _ ≤ ∑ p : PathFrom G t z, Fintype.card {v : V // v ∈ freshNext p.val} :=
        Finset.sum_le_sum fun p _ => hnext p
      _ = Fintype.card (Σ p : PathFrom G t z, {v : V // v ∈ freshNext p.val}) :=
        Fintype.card_sigma.symm
      _ ≤ Fintype.card (PathFrom G (t + 1) z) :=
        Fintype.card_le_of_injective _ (extendFrom_injective z)

/-- There are at least `n (d-k)^k` simple ordered `k`-paths in a graph of minimum degree `d`. -/
theorem card_path_ge [DecidableRel G.Adj] (hd : ∀ v, d ≤ G.degree v) (k : ℕ) :
    Fintype.card V * (d - k) ^ k ≤ Fintype.card (Path G k) := by
  calc
    _ = ∑ _z : V, (d - k) ^ k := by simp
    _ ≤ ∑ z : V, Fintype.card (PathFrom G k z) :=
      Finset.sum_le_sum fun z _ => card_pathFrom_ge hd k z
    _ = _ := by
      simpa only [Fintype.card_sigma] using
        Fintype.card_congr (Equiv.sigmaFiberEquiv (Path.start : Path G k → V))

/-- For a subfamily, the fixed-position bound still holds. -/
theorem card_filter_at_le [DecidableRel G.Adj] (hΔ : ∀ v, G.degree v ≤ Δ)
    (P : Finset (Path G k)) (z w : V) (hP : ∀ p ∈ P, p.start = z)
    (j : Fin (k + 1)) (hj : 0 < j.val) :
    (P.filter fun p => p j = w).card ≤ Δ ^ (k - 1) := by
  calc
    _ ≤ (Finset.univ.filter fun p : Path G k => p.start = z ∧ p j = w).card := by
      apply Finset.card_le_card
      intro p hp
      obtain ⟨hp, hw⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP p hp, hw⟩
    _ = Fintype.card {p : Path G k // p.start = z ∧ p j = w} := by rw [Fintype.card_subtype]
    _ ≤ _ := card_path_at_le hΔ z w j hj

/-- Equation (1.1) of the manuscript: deleting `Z`, which avoids the start,
destroys at most `|Z| k Δ^(k-1)` paths. The intersection includes terminal vertices. -/
theorem card_meeting_set_le [DecidableRel G.Adj] (hΔ : ∀ v, G.degree v ≤ Δ)
    (P : Finset (Path G k)) (z : V) (hP : ∀ p ∈ P, p.start = z)
    (Z : Finset V) (hz : z ∉ Z) :
    (P.filter fun p => ¬ Disjoint p.vertices Z).card ≤ Z.card * k * Δ ^ (k - 1) := by
  have hsub : (P.filter fun p => ¬ Disjoint p.vertices Z) ⊆
      Z.biUnion (fun w => Finset.univ.biUnion fun j : Fin k => P.filter fun p => p j.succ = w) := by
    intro p hp
    obtain ⟨hp, hint⟩ := Finset.mem_filter.mp hp
    obtain ⟨w, hw, hwZ⟩ := Finset.not_disjoint_iff.mp hint
    obtain ⟨j, hj⟩ := (Path.mem_vertices p w).mp hw
    have hjpos : 0 < j.val := by
      by_contra hh
      have heq : j = 0 := Fin.ext (by change j.val = 0; omega)
      apply hz
      have hwz : w = z := by
        rw [heq] at hj
        exact hj.symm.trans (hP p hp)
      simpa [hwz] using hwZ
    apply Finset.mem_biUnion.mpr
    refine ⟨w, hwZ, Finset.mem_biUnion.mpr ?_⟩
    refine ⟨⟨j.val - 1, by omega⟩, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hp, ?_⟩⟩
    convert hj using 1
    congr 1
    apply Fin.ext
    dsimp
    omega
  calc
    _ ≤ (Z.biUnion (fun w => Finset.univ.biUnion fun j : Fin k => P.filter fun p => p j.succ = w)).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ w ∈ Z, (Finset.univ.biUnion fun j : Fin k => P.filter fun p => p j.succ = w).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ w ∈ Z, ∑ j : Fin k, (P.filter fun p => p j.succ = w).card :=
      Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
    _ ≤ ∑ _w ∈ Z, ∑ _j : Fin k, Δ ^ (k - 1) := by
      apply Finset.sum_le_sum
      intro w _
      exact Finset.sum_le_sum fun j _ => card_filter_at_le hΔ P z w hP j.succ (by simp)
    _ = _ := by simp [Nat.mul_assoc]


omit [Fintype V] in
/-- Splitting at a fixed position is injective. This is the combinatorial reason
that bounded prefix and suffix multiplicities multiply, also for admissible subfamilies. -/
theorem Path.split_injective (a : ℕ) (ha : a ≤ k) :
    Function.Injective (fun p : Path G k =>
      (p.prefix a ha, p.segment a (k - a) (by omega))) := by
  intro p q h
  ext i
  by_cases hi : i.val ≤ a
  · have hh := congrArg (fun r : Path G a × Path G (k - a) => r.1 ⟨i.val, by omega⟩) h
    simpa [Path.prefix] using hh
  · have hh := congrArg (fun r : Path G a × Path G (k - a) =>
        r.2 ⟨i.val - a, by omega⟩) h
    simpa [Nat.add_sub_of_le (by omega : a ≤ i.val)] using hh

omit [Fintype V] in
/-- A subfamily has size at most the product of its numbers of distinct prefixes
and suffixes. No maximum-degree assumption and no goodness assumption is needed. -/
theorem card_le_mul_split_images (P : Finset (Path G k)) (a : ℕ) (ha : a ≤ k) :
    P.card ≤ (P.image fun p => p.prefix a ha).card *
      (P.image fun p => p.segment a (k - a) (by omega)).card := by
  let f := fun p : Path G k => (p.prefix a ha, p.segment a (k - a) (by omega))
  calc
    P.card = (P.image f).card := (Finset.card_image_of_injective _ (Path.split_injective a ha)).symm
    _ ≤ ((P.image fun p => p.prefix a ha) ×ˢ
        (P.image fun p => p.segment a (k - a) (by omega))).card := by
      apply Finset.card_le_card
      rintro x hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
    _ ≤ _ := by rw [Finset.card_product]


@[simp] theorem card_pathFromTo_univ (k : ℕ) (z : V) :
    Fintype.card (PathFromTo G k z Set.univ) = Fintype.card (PathFrom G k z) := by
  apply Fintype.card_congr
  exact {
    toFun := fun p => ⟨p.val, p.property.1⟩
    invFun := fun p => ⟨p.val, p.property, Set.mem_univ _⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

/-- Ready-to-use maximum-degree version of the fixed-start estimate. -/
theorem card_pathFrom_le_maxDegree [DecidableRel G.Adj] (k : ℕ) (z : V) :
    Fintype.card (PathFrom G k z) ≤ G.maxDegree ^ k :=
  card_pathFrom_le G.degree_le_maxDegree k z

/-- Ready-to-use minimum-degree version of the total estimate. -/
theorem card_path_ge_of_minDegree [DecidableRel G.Adj] (hd : d ≤ G.minDegree) (k : ℕ) :
    Fintype.card V * (d - k) ^ k ≤ Fintype.card (Path G k) :=
  card_path_ge (fun v => hd.trans (G.minDegree_le_degree v)) k

omit [Fintype V] in
/-- Sum arbitrary position-specific multiplicity bounds to bound the number of
paths containing a specified internal vertex. -/
theorem card_filter_internal_le_sum (P : Finset (Path G k)) (v : V)
    (B : Fin (k - 1) → ℕ)
    (hB : ∀ j, (P.filter fun p => p ⟨j.val + 1, by omega⟩ = v).card ≤ B j) :
    (P.filter fun p => v ∈ p.internal).card ≤ ∑ j, B j := by
  have hsub : (P.filter fun p => v ∈ p.internal) ⊆
      Finset.univ.biUnion (fun j : Fin (k - 1) => P.filter fun p => p ⟨j.val + 1, by omega⟩ = v) := by
    intro p hp
    obtain ⟨hp, hv⟩ := Finset.mem_filter.mp hp
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hv
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hp, hj⟩⟩
  exact (Finset.card_le_card hsub).trans
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => hB j))

/-- A specified vertex is internal to at most `(k-1) Δ^(k-1)` paths from one start. -/
theorem card_filter_internal_le [DecidableRel G.Adj] (hΔ : ∀ v, G.degree v ≤ Δ)
    (P : Finset (Path G k)) (z v : V) (hP : ∀ p ∈ P, p.start = z) :
    (P.filter fun p => v ∈ p.internal).card ≤ (k - 1) * Δ ^ (k - 1) := by
  have hh := card_filter_internal_le_sum P v (fun _ => Δ ^ (k - 1))
    (fun j => card_filter_at_le hΔ P z v hP ⟨j.val + 1, by omega⟩ (by simp))
  simpa using hh

end Erdos571Proof.Paths
