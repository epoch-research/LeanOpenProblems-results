import Submission.Proof.Work8.GridPaths
import Submission.Proof.Grid15DyadicRow

/-! # Passing actual Rosser paths to the cofactor-box selector

The W31 prefix is in **decreasing** order. We store its last item separately as the
target and retain all previous items as the ordered grid axes. The numerical name of
a term `(ps,j)` is independent of the signed interval origin. There is no loss of
multiplicity for occurrences with different `ps` but a common product `ps.prod*j`.
-/

namespace Box8

open Grid15 Grid15.Box Pass31

/-- Total numerical encoding. The default affects the empty list only; this list is
never an occurrence in the positive antichain when the required lower arity holds. -/
def asTuple (ps : List ℕ) : Tuple := Tuple.ofList (ps.getLastD 0) ps.dropLast

def asPath (t : Tuple) : List ℕ := List.ofFn t.axis ++ [t.last]

def packNames (F : Finset (List ℕ × ℕ)) : Finset (Tuple × ℕ) :=
  F.image fun x => (asTuple x.1,x.2)

def atTuple {M : Type*} (f : List ℕ → ℕ → M) (z : Tuple × ℕ) : M := f (asPath z.1) z.2

@[simp] theorem tuple_last {ps : List ℕ} (hn : ps ≠ []) : (asTuple ps).last = ps.getLast hn := by
  simp [asTuple, Tuple.ofList, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hn]

@[simp] theorem path_tuple {ps : List ℕ} (hn : ps ≠ []) : asPath (asTuple ps) = ps := by
  change List.ofFn ps.dropLast.get ++ [(asTuple ps).last] = _
  rw [List.ofFn_get, tuple_last hn, List.dropLast_append_getLast hn]

theorem tuple_length {ps : List ℕ} (hn : ps ≠ []) : (asTuple ps).n + 1 = ps.length := by
  simpa only [asPath,List.length_append,List.length_ofFn,List.length_singleton] using
    congrArg List.length (path_tuple hn)

@[simp] theorem tuple_product {ps : List ℕ} (hn : ps ≠ []) : (asTuple ps).product = ps.prod := by
  have h := congrArg List.prod (path_tuple hn)
  simp only [asPath, List.prod_append, List.prod_singleton, List.prod_ofFn] at h
  simpa only [Tuple.product, Nat.mul_comm] using h

@[simp] theorem asTuple_step (ps : List ℕ) (j : ℕ) : shiftStep j (asTuple ps).axis = j*ps.dropLast.prod :=
  congrArg (j * ·) (Fin.prod_univ_getElem ps.dropLast)

@[simp] theorem asTuple_modulus {ps : List ℕ} (hn : ps ≠ []) (j : ℕ) :
    (asTuple ps).last * shiftStep j (asTuple ps).axis = ps.prod * j := by
  rw [← tuple_product hn, Tuple.product, shiftStep]
  ring

/-- Reindex a numerical coefficient and the **true** CRT count from named terms to
prime-coordinate tuples. `F` can carry arbitrary extra masks, and no condition on
cross-term equality of `ps.prod*j` is required. -/
theorem sum_path_error (F : Finset (List ℕ × ℕ)) (coef : List ℕ → ℕ → ℝ) (M : ℕ) (x : ℤ)
    (hn : ∀ z ∈ F, z.1 ≠ []) :
    ∑ z ∈ packNames F, atTuple coef z * rowError M x z = ∑ z ∈ F,
      coef z.1 z.2 * ((row (z.1.prod*z.2) x M : ℝ) - (M : ℝ) / (z.1.prod*z.2 : ℕ)) := by
  classical
  unfold packNames
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    rintro ⟨ps,j⟩ hz
    have hne := hn (ps,j) hz
    simp only [atTuple, path_tuple hne, rowError, asTuple_modulus hne]
    rw [← Nat.cast_mul, asTuple_modulus hne]
  · intro z hz e he h
    apply Prod.ext
    · exact (path_tuple (hn z hz)).symm.trans ((congrArg (fun t => asPath t.1) h).trans (path_tuple (hn e he)))
    · exact congrArg (Prod.snd (α := Tuple) (β := ℕ)) h

/-- A root state close to the natural row length still bounds all full dyad prime
samples by `M`. Every passed prime has square at most the initial level. -/
theorem passed_square_le {s : State} {ps : List ℕ} (h : Passes s ps) {p : ℕ} (hp : p ∈ ps) :
    (p : ℝ)^2 ≤ s.E := by
  obtain ⟨first,tail,rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hp)
  obtain ⟨hfirst,ht⟩ := passes_cons.mp h
  obtain ⟨_,hpr,hpow⟩ := mem_kids.mp hfirst
  have hle : p ≤ first := by
    rcases List.mem_cons.mp hp with rfl | hpt
    · rfl
    · exact (ht.lt_w p hpt).le
  have hβ : 2 ≤ beta s.σ := by cases s.σ <;> simp [beta]
  exact (by exact_mod_cast Nat.pow_le_pow_left hle 2 : (p : ℝ)^2 ≤ (first : ℝ)^2).trans
    ((pow_le_pow_right₀ (by exact_mod_cast hpr.one_lt.le) hβ).trans hpow)

/-- Includes target and all sampled axes in the common payload capacity, also if the
actual integral row length is one below the real level. -/
theorem full_bin_le_of_passed {s : State} {ps : List ℕ} (h : Passes s ps) {p q M : ℕ}
    (hp : p ∈ ps) (he : s.E ≤ M+1) (hq : q ∈ Box8.primeDyad p.log2) : q ≤ M := by
  have hbin := (Finset.mem_Ico.mp (Finset.mem_filter.mp hq).1).2
  have hfloor := Nat.pow_log_le_self 2 (h.prime p hp).ne_zero
  rw [← Nat.log2_eq_log_two] at hfloor
  have hsmall : (2^p.log2)*2 ≤ p^2 := by
    rw [pow_two]; exact Nat.mul_le_mul hfloor (h.prime p hp).two_le
  have h := (passed_square_le h hp).trans he
  have h' : p^2 ≤ M+1 := by exact_mod_cast h
  rw [pow_succ] at hbin
  omega

namespace GridPathShape
variable {s : State} {ps : List ℕ} {L T : ℝ} {Hmin Hmax M j : ℕ}

theorem asTuple_fits (g : GridPathShape L T Hmin Hmax s ps) (he : s.E ≤ M+1) :
    (asTuple ps).Fits M Hmax := by
  have hm (p : ℕ) (hp : p ∈ ps) : p ≤ M :=
    full_bin_le_of_passed g.passed hp he (prime_mem_own_dyad (g.passed.prime p hp))
  exact ⟨(tuple_length g.ne_nil).trans_le g.length_hi, tuple_last g.ne_nil ▸ hm _ (List.getLast_mem _),
    fun i => hm _ (List.dropLast_subset ps (List.get_mem _ i))⟩

theorem asTuple_valid (g : GridPathShape L T Hmin Hmax s ps) (hj : 0 < j)
    (hcut : ∀ p ∈ j.primeFactors, p < (endState s ps).w) :
    (asTuple ps).last.Prime ∧ ValidTuple j (asTuple ps).axis ∧
      (asTuple ps).last.Coprime (shiftStep j (asTuple ps).axis) := by
  let a := ps.dropLast
  let q := ps.getLast g.ne_nil
  have hinj : Function.Injective a.get :=
    (List.Nodup.sublist (List.dropLast_sublist ps) g.passed.nodup).injective_get
  have hq : q.Prime := g.passed.prime _ (List.getLast_mem _)
  have hl (i : Fin a.length) : q < a.get i := g.passed.decreasing.rel_dropLast_getLast (List.get_mem a i)
  have hp (i : Fin a.length) : (a.get i).Prime := g.passed.prime _ (List.dropLast_subset ps (List.get_mem a i))
  have away {p : ℕ} (h : p.Prime) (hle : q ≤ p) : p.Coprime j := by
    apply h.coprime_iff_not_dvd.mpr
    intro hpd
    exact (hcut p (h.mem_primeFactors hpd hj.ne')).not_ge (g.end_eq_last.trans_le hle)
  rw [tuple_last g.ne_nil]
  exact ⟨hq, ⟨hinj,hp, fun i => away (hp i) (hl i).le⟩,
    (away hq le_rfl).mul_right ((Nat.coprime_fintype_prod_right_iff (s := a.get)).mpr
      fun i => (Nat.coprime_primes hq (hp i)).mpr (hl i).ne)⟩

end GridPathShape

end Box8
