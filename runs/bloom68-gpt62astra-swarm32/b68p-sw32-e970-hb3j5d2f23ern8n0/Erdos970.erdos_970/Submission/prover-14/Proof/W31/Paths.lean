import Submission.Proof.W31.PassState

/-!
# Finite paths in the passed-prime tree

A path is written in descent order, starting with the prime chosen at the root.
The empty path denotes the root, not a failed edge. All cuts use the real level
and the strict prime endpoint of `W31.PassState`.
-/

namespace Pass31

open Finset Real

/-- Every edge of the indicated list is passed, in order. -/
def Passes (s : State) : List ℕ → Prop
  | [] => True
  | p :: ps => p ∈ s.kids ∧ Passes (s.child p) ps

@[simp] theorem passes_nil (s : State) : Passes s [] := trivial

@[simp] theorem passes_cons {s : State} {p : ℕ} {ps : List ℕ} :
    Passes s (p :: ps) ↔ p ∈ s.kids ∧ Passes (s.child p) ps := Iff.rfl

/-- Embedding of one child branch in the path space of the parent. -/
def consPath (p : ℕ) : List ℕ ↪ List ℕ := ⟨List.cons p, List.cons_injective⟩

@[simp] theorem consPath_apply (p : ℕ) (ps : List ℕ) : consPath p ps = p :: ps := rfl

/-- Finite enumeration of *all* passed paths, including non-maximal paths.
The recursive call is only made on a member of `kids`, so its endpoint decreases. -/
noncomputable def State.paths (s : State) : Finset (List ℕ) :=
  insert [] (s.kids.attach.biUnion fun p => ((s.child p.val).paths).map (consPath p.val))
termination_by s.w
decreasing_by exact (mem_kids.mp p.property).1

/-- Unfolding without subtypes or proof arguments. Different heads give disjoint branches. -/
theorem paths_eq (s : State) : s.paths = insert []
    (s.kids.biUnion fun p => (s.child p).paths.map (consPath p)) := by
  rw [State.paths]
  exact congrArg (insert []) (attach_biUnion (f := fun p => (s.child p).paths.map (consPath p)))

@[simp] theorem nil_notMem_map_consPath (p : ℕ) (S : Finset (List ℕ)) :
    [] ∉ S.map (consPath p) := by simp [mem_map]

@[simp] theorem cons_mem_map_consPath {p q : ℕ} {ps : List ℕ} {S : Finset (List ℕ)} :
    p :: ps ∈ S.map (consPath q) ↔ q = p ∧ ps ∈ S := by
  simp [mem_map, and_left_comm]

@[simp] theorem nil_mem_paths (s : State) : [] ∈ s.paths := by
  rw [paths_eq]; exact mem_insert_self ..

@[simp] theorem cons_mem_paths {s : State} {p : ℕ} {ps : List ℕ} :
    p :: ps ∈ s.paths ↔ p ∈ s.kids ∧ ps ∈ (s.child p).paths := by
  rw [paths_eq]; simp [mem_biUnion, and_left_comm]

/-- Exact logical specification of the finite path space. -/
theorem mem_paths {s : State} {ps : List ℕ} : ps ∈ s.paths ↔ Passes s ps := by
  induction ps generalizing s with
  | nil => simp
  | cons p ps ih => rw [cons_mem_paths, passes_cons, ih]

theorem paths_branches_disjoint (s : State) :
    (s.kids : Set ℕ).PairwiseDisjoint (fun p => (s.child p).paths.map (consPath p)) := by
  intro p _ q _ hpq
  apply disjoint_left.mpr
  rintro _ h h'
  obtain ⟨ps, _, rfl⟩ := mem_map.mp h
  exact hpq (cons_mem_map_consPath.mp h').1.symm

/-- Partition any sum on passed paths by the first prime, treating `[]` separately. -/
theorem sum_paths {M : Type*} [AddCommMonoid M] (s : State) (f : List ℕ → M) :
    ∑ ps ∈ s.paths, f ps = f [] + ∑ p ∈ s.kids, ∑ ps ∈ (s.child p).paths, f (p :: ps) := by
  rw [paths_eq, sum_insert (by simp [mem_biUnion]), sum_biUnion (paths_branches_disjoint s)]
  simp only [sum_map, consPath_apply]

/-- Node count, with precisely one root contribution. -/
theorem paths_card (s : State) :
    s.paths.card = 1 + ∑ p ∈ s.kids, (s.child p).paths.card := by
  simpa using sum_paths s (fun _ => (1 : ℕ))

/-- Order-free list version of `paths_eq`. In particular the `flatMap` has no repetitions. -/
theorem toList_paths_perm (s : State) : s.paths.toList.Perm
    ([] :: s.kids.toList.flatMap fun p => (s.child p).paths.toList.map (p :: ·)) := by
  apply List.perm_of_nodup_nodup_toFinset_eq s.paths.nodup_toList
  · apply List.nodup_cons.mpr
    refine ⟨by simp, List.nodup_flatMap.mpr ⟨fun p _ => ?_, ?_⟩⟩
    · exact (s.child p).paths.nodup_toList.map List.cons_injective
    · apply List.Pairwise.imp _ s.kids.nodup_toList
      intro p q hpq ps h h'
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp h
      obtain ⟨v, _, hq⟩ := List.mem_map.mp h'
      exact hpq (List.cons.inj hq).1.symm
  · ext ps
    cases ps <;> simp [and_left_comm]

/-- Endpoint after following a list. Defined on *all* lists, independent of passage. -/
noncomputable def endState (s : State) : List ℕ → State
  | [] => s
  | p :: ps => endState (s.child p) ps

@[simp] theorem endState_nil (s : State) : endState s [] = s := rfl

@[simp] theorem endState_cons (s : State) (p : ℕ) (ps : List ℕ) :
    endState s (p :: ps) = endState (s.child p) ps := rfl

theorem endState_append (s : State) (ps qs : List ℕ) :
    endState s (ps ++ qs) = endState (endState s ps) qs := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih => exact ih (s.child p)

theorem passes_append {s : State} {ps qs : List ℕ} :
    Passes s (ps ++ qs) ↔ Passes s ps ∧ Passes (endState s ps) qs := by
  induction ps generalizing s with
  | nil => simp
  | cons p ps ih => simp only [List.cons_append, passes_cons, ih, endState_cons, and_assoc]

theorem endState_E (s : State) (ps : List ℕ) : (endState s ps).E = s.E / ps.prod := by
  induction ps generalizing s with
  | nil => simp
  | cons p ps ih => simp [ih, div_div]

theorem endState_w (s : State) (ps : List ℕ) : (endState s ps).w = ps.getLastD s.w := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih => simp only [endState_cons, ih, child_w, List.getLastD_cons]

theorem endState_σ (s : State) (ps : List ℕ) : (endState s ps).σ = (s.σ ^^ ps.length.bodd) := by
  induction ps generalizing s with
  | nil => simp
  | cons p ps ih => simp [ih]

theorem endState_eq (s : State) (ps : List ℕ) :
    endState s ps = ⟨s.E / ps.prod, ps.getLastD s.w, s.σ ^^ ps.length.bodd⟩ := by
  rw [← endState_E, ← endState_w, ← endState_σ]

/-- Compatibility with checking the recursive edges at every list split. -/
theorem passes_iff_split {s : State} {ps : List ℕ} : Passes s ps ↔
    ∀ (u : List ℕ) (p : ℕ) (v : List ℕ), ps = u ++ p :: v → p ∈ (endState s u).kids := by
  constructor
  · rintro h u p v rfl
    exact (passes_cons.mp (passes_append.mp h).2).1
  · induction ps generalizing s with
    | nil => exact fun _ => passes_nil _
    | cons p ps ih =>
      intro h
      exact ⟨h [] p ps rfl, ih fun u q v e => h (p :: u) q v (congrArg (p :: ·) e)⟩

/-- Prefix tests expressed with the original real level, strict endpoint and parity. -/
theorem passes_iff_prefix_checks {s : State} {ps : List ℕ} : Passes s ps ↔
    ∀ (u : List ℕ) (p : ℕ) (v : List ℕ), ps = u ++ p :: v →
      p < u.getLastD s.w ∧ p.Prime ∧ (p : ℝ)^beta (s.σ ^^ u.length.bodd) ≤ s.E / u.prod := by
  simp only [passes_iff_split, mem_kids, endState_w, endState_σ, endState_E]

/-- The real-cutoff list test, without finsets, `State`, or rounding of real levels.
Only the *upper prime endpoint* is rounded when converting to `State`. -/
def RealPasses (x z : ℝ) (σ : Bool) : List ℕ → Prop
  | [] => True
  | p :: ps => (p : ℝ) < z ∧ p.Prime ∧ (p : ℝ)^beta σ ≤ x ∧ RealPasses (x/p) p (!σ) ps

/-- Ceiling a real prime endpoint gives exactly the same recursion, including at integer ties. -/
theorem passes_iff_realPasses (x z : ℝ) (σ : Bool) (ps : List ℕ) :
    Passes ⟨x, ⌈z⌉₊, σ⟩ ps ↔ RealPasses x z σ ps := by
  induction ps generalizing x z σ with
  | nil => rfl
  | cons p ps ih =>
    rw [passes_cons, mem_kids, Nat.lt_ceil]
    have ht : Passes ⟨x/p, p, !σ⟩ ps ↔ RealPasses (x/p) p (!σ) ps := by
      simpa only [Nat.ceil_natCast] using ih (x/p) (p : ℝ) (!σ)
    simp only [State.child, ht, RealPasses, and_assoc]

theorem mem_paths_real_iff (x z : ℝ) (σ : Bool) (ps : List ℕ) :
    ps ∈ (State.mk x ⌈z⌉₊ σ).paths ↔ RealPasses x z σ ps := mem_paths.trans (passes_iff_realPasses ..)

theorem Passes.mem_info {s : State} {ps : List ℕ} (h : Passes s ps) :
    ∀ p ∈ ps, p.Prime ∧ p < s.w := by
  induction ps generalizing s with
  | nil => simp
  | cons q ps ih =>
    obtain ⟨hq, ht⟩ := passes_cons.mp h
    obtain ⟨hqw, hpr, _⟩ := mem_kids.mp hq
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨hpr, hqw⟩
    · obtain ⟨hpp, hpq⟩ := ih ht p hp
      exact ⟨hpp, hpq.trans hqw⟩

theorem Passes.prime {s : State} {ps : List ℕ} (h : Passes s ps) :
    ∀ p ∈ ps, p.Prime := fun p hp => (h.mem_info p hp).1

theorem Passes.lt_w {s : State} {ps : List ℕ} (h : Passes s ps) :
    ∀ p ∈ ps, p < s.w := fun p hp => (h.mem_info p hp).2

theorem Passes.decreasing {s : State} {ps : List ℕ} (h : Passes s ps) :
    ps.Pairwise (· > ·) := by
  induction ps generalizing s with
  | nil => exact .nil
  | cons p ps ih => exact .cons (passes_cons.mp h).2.lt_w (ih (passes_cons.mp h).2)

theorem Passes.nodup {s : State} {ps : List ℕ} (h : Passes s ps) : ps.Nodup := h.decreasing.nodup

theorem Passes.prod_pos {s : State} {ps : List ℕ} (h : Passes s ps) : 0 < ps.prod :=
  List.prod_pos fun p hp => (h.prime p hp).pos

theorem Passes.endState_good {s : State} {ps : List ℕ} (h : Passes s ps) (hs : s.Good) :
    (endState s ps).Good := by
  induction ps generalizing s with
  | nil => exact hs
  | cons p ps ih => exact ih (passes_cons.mp h).2 (good_child (passes_cons.mp h).1)

theorem Passes.endState_good_of_ne_nil {s : State} {ps : List ℕ} (h : Passes s ps) (hn : ps ≠ []) :
    (endState s ps).Good := by
  cases ps with
  | nil => exact (hn rfl).elim
  | cons p ps => exact (passes_cons.mp h).2.endState_good (good_child (passes_cons.mp h).1)

theorem Passes.endState_w_le {s : State} {ps : List ℕ} (h : Passes s ps) : (endState s ps).w ≤ s.w := by
  induction ps generalizing s with
  | nil => exact le_rfl
  | cons p ps ih => exact (ih (passes_cons.mp h).2).trans (mem_kids.mp (passes_cons.mp h).1).1.le

theorem Passes.endState_ell_le {s : State} {ps : List ℕ} (h : Passes s ps) :
    (endState s ps).ell ≤ s.ell := by
  induction ps generalizing s with
  | nil => exact le_rfl
  | cons p ps ih =>
    obtain ⟨hp, ht⟩ := passes_cons.mp h
    apply (ih ht).trans
    rw [ell_child hp]
    exact sub_le_self _ (log_nonneg (by exact_mod_cast (mem_kids.mp hp).2.1.one_le))

/-- Support at the original real level. `1 ≤ s.E` accounts for the empty product. -/
theorem Passes.prod_le {s : State} {ps : List ℕ} (h : Passes s ps) (hE : 1 ≤ s.E) :
    (ps.prod : ℝ) ≤ s.E := by
  have hfin : 1 ≤ (endState s ps).E := by
    by_cases he : ps = []
    · simpa [he] using hE
    · have hg := h.endState_good_of_ne_nil he
      exact le_trans (by exact_mod_cast one_le_two.trans hg.1) hg.2
  rw [endState_E, le_div_iff₀ (by exact_mod_cast h.prod_pos), one_mul] at hfin
  exact hfin

theorem Passes.squarefree_prod {s : State} {ps : List ℕ} (h : Passes s ps) : Squarefree ps.prod :=
  (Nat.squarefree_iff_nodup_primeFactorsList h.prod_pos.ne').2
    ((Nat.primeFactorsList_unique rfl h.prime).nodup_iff.mp h.nodup)

/-- The decreasing prime list is recoverable even if two paths have different roots. -/
theorem Passes.eq_of_prod_eq {s₁ s₂ : State} {ps qs : List ℕ} (h : Passes s₁ ps) (h' : Passes s₂ qs)
    (he : ps.prod = qs.prod) : ps = qs :=
  List.Perm.eq_of_pairwise' h.decreasing h'.decreasing
    ((Nat.primeFactorsList_unique he h.prime).trans (Nat.primeFactorsList_unique rfl h'.prime).symm)

theorem prod_injOn_paths (s : State) : Set.InjOn List.prod (s.paths : Set (List ℕ)) :=
  fun _ hu _ hv he => (mem_paths.mp hu).eq_of_prod_eq (mem_paths.mp hv) he

/-- Nonempty paths do not need a root-level hypothesis for product support. -/
theorem Passes.prod_le_of_ne_nil {s : State} {ps : List ℕ} (h : Passes s ps) (hn : ps ≠ []) :
    (ps.prod : ℝ) ≤ s.E := by
  cases ps with
  | nil => exact (hn rfl).elim
  | cons p ps =>
    obtain ⟨_, hp, hcut⟩ := mem_kids.mp (passes_cons.mp h).1
    exact h.prod_le ((one_le_pow₀ (by exact_mod_cast hp.one_le)).trans hcut)

theorem Passes.eq_reverse_primeFactorsList {s : State} {ps : List ℕ} (h : Passes s ps) :
    ps = ps.prod.primeFactorsList.reverse :=
  List.Perm.eq_of_pairwise' (h.decreasing.imp fun hab => le_of_lt hab)
    (Nat.primeFactorsList_sorted _).reverse.pairwise (List.perm_reverse.mpr
      (Nat.primeFactorsList_unique rfl h.prime))

/-- The same support indexed by ordinary squarefree integers, with no multiplicities. -/
noncomputable def State.pathProducts (s : State) : Finset ℕ := s.paths.image List.prod

theorem mem_pathProducts {s : State} {d : ℕ} :
    d ∈ s.pathProducts ↔ d ≠ 0 ∧ Passes s d.primeFactorsList.reverse := by
  constructor
  · intro hd
    obtain ⟨ps, hps, rfl⟩ := mem_image.mp hd
    have h := mem_paths.mp hps
    exact ⟨h.prod_pos.ne', h.eq_reverse_primeFactorsList ▸ h⟩
  · rintro ⟨hd, h⟩
    exact mem_image.mpr ⟨_, mem_paths.mpr h, by simp [Nat.prod_primeFactorsList hd]⟩

theorem card_pathProducts (s : State) : s.pathProducts.card = s.paths.card :=
  card_image_iff.mpr (prod_injOn_paths s)

theorem sum_pathProducts {M : Type*} [AddCommMonoid M] (s : State) (f : ℕ → M) :
    ∑ d ∈ s.pathProducts, f d = ∑ ps ∈ s.paths, f ps.prod := sum_image (prod_injOn_paths s)

/-- Positive means *phase* `false`. The level interval is closed; both prime-window
bounds are strict. There is no requirement that the path to this node be nonempty. -/
structure Target (t : ℝ) (s : State) : Prop where
  phase : s.σ = false
  le_ell : t ≤ s.ell
  ell_le : s.ell ≤ 1.1*t
  window_lo : 0.44*s.ell < log s.w
  window_hi : log s.w < 0.46*s.ell

theorem target_iff {t : ℝ} {s : State} : Target t s ↔ s.σ = false ∧
    t ≤ s.ell ∧ s.ell ≤ 1.1*t ∧ 0.44*s.ell < log s.w ∧ log s.w < 0.46*s.ell :=
  ⟨fun h => ⟨h.phase, h.le_ell, h.ell_le, h.window_lo, h.window_hi⟩,
   fun ⟨h₁, h₂, h₃, h₄, h₅⟩ => ⟨h₁, h₂, h₃, h₄, h₅⟩⟩

/-- Actual qualifying paths; useful for passing a finite antichain to another module. -/
noncomputable def State.targetPaths (s : State) (t : ℝ) : Finset (List ℕ) := by
  classical exact s.paths.filter fun ps => Target t (endState s ps)

theorem mem_targetPaths {s : State} {t : ℝ} {ps : List ℕ} :
    ps ∈ s.targetPaths t ↔ Passes s ps ∧ Target t (endState s ps) := by
  classical rw [State.targetPaths, mem_filter, mem_paths]

@[simp] theorem nil_mem_targetPaths {s : State} {t : ℝ} : [] ∈ s.targetPaths t ↔ Target t s := by
  rw [mem_targetPaths]; simp

@[simp] theorem cons_mem_targetPaths {s : State} {t : ℝ} {p : ℕ} {ps : List ℕ} :
    p :: ps ∈ s.targetPaths t ↔ p ∈ s.kids ∧ ps ∈ (s.child p).targetPaths t := by
  simp only [mem_targetPaths, passes_cons, endState_cons, and_assoc]

/-- A single node's contribution. -/
noncomputable def targetWeight (t : ℝ) (s : State) : ℝ := by
  classical exact if Target t s then s.E/s.ell^2 else 0

/-- Weighted count at the *exact* end states, not a count of first failures or leaves. -/
noncomputable def F (t : ℝ) (s : State) : ℝ :=
  ∑ ps ∈ s.targetPaths t, (endState s ps).E / (endState s ps).ell^2

theorem F_eq_sum_paths (t : ℝ) (s : State) :
    F t s = ∑ ps ∈ s.paths, targetWeight t (endState s ps) := by
  classical exact sum_filter ..

/-- Product-indexed form, using each squarefree product exactly once. -/
theorem F_eq_sum_pathProducts (t : ℝ) (s : State) : F t s =
    ∑ d ∈ s.pathProducts, targetWeight t (endState s d.primeFactorsList.reverse) := by
  rw [F_eq_sum_paths, sum_pathProducts]
  exact sum_congr rfl fun ps hps => congrArg (fun u => targetWeight t (endState s u))
    (mem_paths.mp hps).eq_reverse_primeFactorsList

/-- On nonnegative real levels all summands are nonnegative (no logarithmic onset needed). -/
theorem F_nonneg (t : ℝ) {s : State} (hE : 0 ≤ s.E) : 0 ≤ F t s := by
  apply sum_nonneg
  intro ps _
  rw [endState_E]
  exact div_nonneg (div_nonneg hE (Nat.cast_nonneg _)) (sq_nonneg _)

theorem Good.F_nonneg {s : State} (hs : s.Good) (t : ℝ) : 0 ≤ F t s :=
  Pass31.F_nonneg t ((Nat.cast_nonneg _).trans hs.2)

/-- Exact recursion at *every* state. The first term is the possible empty path. -/
theorem F_eq_root_add_transfer (t : ℝ) (s : State) :
    F t s = targetWeight t s + s.transfer (F t) := by
  rw [F_eq_sum_paths, sum_paths]
  simp only [endState_nil, endState_cons, State.transfer, F_eq_sum_paths]

theorem F_eq_transfer_of_not_target {s : State} {t : ℝ} (h : ¬ Target t s) :
    F t s = s.transfer (F t) := by
  rw [F_eq_root_add_transfer, targetWeight, if_neg h, zero_add]

/-- Source-free in the interior used by barrier comparison. -/
theorem F_eq_transfer {s : State} {t : ℝ} (h : 1.1*t < s.ell) : F t s = s.transfer (F t) :=
  F_eq_transfer_of_not_target fun ht => h.not_ge ht.ell_le

theorem Target.ell_pos {t : ℝ} {s : State} (h : Target t s) : 0 < s.ell := by
  linarith only [h.window_lo, h.window_hi]

theorem Target.w_pos {t : ℝ} {s : State} (h : Target t s) : 0 < (s.w : ℝ) := by
  apply zero_lt_one.trans
  apply (log_pos_iff (Nat.cast_nonneg _)).mp
  linarith only [h.ell_pos, h.window_lo]

theorem Target.exp_lt_w {t : ℝ} {s : State} (h : Target t s) : exp (0.44*t) < s.w := by
  apply (lt_log_iff_exp_lt h.w_pos).mp
  linarith only [h.le_ell, h.window_lo]

/-- Vanishing at tiny endpoints uses only the monotone prime endpoint, not an upper or
lower bound on the initial level. Equality at the prime threshold is included. -/
theorem targetPaths_eq_empty_of_w_le {s : State} {t : ℝ} (hw : (s.w : ℝ) ≤ exp (0.44*t)) :
    s.targetPaths t = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro ps hps
  obtain ⟨hpass, h⟩ := mem_targetPaths.mp hps
  exact h.exp_lt_w.not_ge ((by exact_mod_cast hpass.endState_w_le : ((endState s ps).w : ℝ) ≤ s.w).trans hw)

theorem F_eq_zero_of_w_le {s : State} {t : ℝ} (hw : (s.w : ℝ) ≤ exp (0.44*t)) : F t s = 0 := by
  simp [F, targetPaths_eq_empty_of_w_le hw]

/-- In particular any fixed natural tiny-endpoint range eventually has identically zero count. -/
theorem exists_F_tiny_onset (W₀ : ℕ) : ∃ T ≥ (1 : ℝ), ∀ t ≥ T, ∀ s : State, s.w ≤ W₀ → F t s = 0 := by
  refine ⟨max 1 ((W₀ : ℝ)/0.44), le_max_left .., ?_⟩
  intro t ht s hw
  have hWt := (div_le_iff₀ (by norm_num : (0 : ℝ) < 0.44)).mp ((le_max_right _ _).trans ht)
  apply F_eq_zero_of_w_le
  linarith only [show (s.w : ℝ) ≤ W₀ by exact_mod_cast hw, hWt, Real.add_one_le_exp (0.44*t)]

/-- No selected path can strictly extend another: even one extra prime costs
at least the log of the final endpoint, more than the entire available slab width. -/
theorem eq_of_prefix_of_mem_targetPaths {s : State} {t : ℝ} {ps qs : List ℕ}
    (hp : ps ∈ s.targetPaths t) (hq : qs ∈ s.targetPaths t) (hpre : ps.IsPrefix qs) : ps = qs := by
  obtain ⟨tail, rfl⟩ := hpre
  cases tail with
  | nil => simp
  | cons p tail =>
    obtain ⟨hpq, h₂⟩ := mem_targetPaths.mp hq
    have h₁ := (mem_targetPaths.mp hp).2
    obtain ⟨hk, ht⟩ := passes_cons.mp (passes_append.mp hpq).2
    rw [endState_append, endState_cons] at h₂
    have hℓ := ht.endState_ell_le
    rw [ell_child hk] at hℓ
    have hw : log (endState ((endState s ps).child p) tail).w ≤ log p :=
      log_le_log h₂.w_pos (by exact_mod_cast ht.endState_w_le)
    exfalso
    linarith only [h₁.ell_le, h₂.le_ell, h₂.ell_pos, h₂.window_lo, hw, hℓ]

theorem targetPaths_antichain (t : ℝ) (s : State) :
    IsAntichain List.IsPrefix (s.targetPaths t : Set (List ℕ)) :=
  fun _ hp _ hq hne hpre => hne (eq_of_prefix_of_mem_targetPaths hp hq hpre)

/-- If the root qualifies, its weight is counted exactly once and nothing below it qualifies. -/
theorem F_of_target {t : ℝ} {s : State} (h : Target t s) : F t s = s.E/s.ell^2 := by
  have he : s.targetPaths t = {[]} := by
    apply eq_singleton_iff_unique_mem.mpr
    refine ⟨nil_mem_targetPaths.mpr h, fun ps hp => ?_⟩
    exact (eq_of_prefix_of_mem_targetPaths (nil_mem_targetPaths.mpr h) hp ⟨ps, rfl⟩).symm
  simp [F, he]

end Pass31
