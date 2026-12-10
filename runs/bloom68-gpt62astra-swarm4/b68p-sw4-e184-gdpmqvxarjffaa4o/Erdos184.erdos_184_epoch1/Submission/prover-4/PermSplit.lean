import FormalConjecturesUtil

/-!
# Splitting permutation orbits at repeated sources

An edge permutation encodes directed closed walks when the source of its successor is
its destination. Swapping two successors with equal sources can split a walk without
breaking this incidence condition.
-/

namespace EG184

open Equiv

variable {E V : Type*}

/-- Number of permutation orbits, including singleton orbits. -/
noncomputable def numOrbs (p : Perm E) : ℕ :=
  Nat.card (Quotient (Perm.SameCycle.setoid p))

/-- Number of descents comparing the source before a turn to the destination after it. -/
def desc [Fintype E] [LinearOrder V] (p : Perm E) (src dst : E → V) : ℕ :=
  (Finset.univ.filter (fun e => dst (p e) < src e)).card

variable [Fintype E] [DecidableEq E]

/-- Transposing two outputs in one orbit cannot join any formerly distinct orbits. -/
private theorem sameCycle_swap_mul_refines (p : Perm E) {a b : E} (hab : p.SameCycle a b)
    {x y : E} (hxy : (swap a b * p).SameCycle x y) : p.SameCycle x y := by
  have hs (w : E) : p.SameCycle w (swap a b w) := by
    rcases eq_or_ne w a with rfl | hwa
    · simpa only [swap_apply_left] using hab
    rcases eq_or_ne w b with rfl | hwb
    · simpa only [swap_apply_right] using hab.symm
    · rw [swap_apply_of_ne_of_ne hwa hwb]
  have step (z : E) : p.SameCycle z ((swap a b * p) z) :=
    (Perm.SameCycle.refl p z).apply_right.trans (hs (p z))
  obtain ⟨n, rfl⟩ := hxy.exists_nat_pow_eq
  clear hxy
  induction n with
  | zero => exact Perm.SameCycle.rfl
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    exact ih.trans (step _)

/-- In the swapped permutation the old orbit segment from `a` up to (but excluding)
`b` closes back at `a`. In particular the two points are now in different orbits. -/
private theorem not_sameCycle_swap_mul (p : Perm E) {a b : E} (hne : a ≠ b)
    (hab : p.SameCycle a b) : ¬ (swap a b * p).SameCycle a b := by
  let q := swap a b * p
  let n := Nat.find hab.exists_nat_pow_eq
  have hend : (p ^ n) a = b := Nat.find_spec hab.exists_nat_pow_eq
  have hmin (i : ℕ) (hi : i < n) : (p ^ i) a ≠ b := Nat.find_min hab.exists_nat_pow_eq hi
  have hn : 0 < n := by
    by_contra! hz
    have : n = 0 := by omega
    exact hne (by simpa [this] using hend)
  have no_return (j : ℕ) (hj : 0 < j) (hjn : j ≤ n) : (p ^ j) a ≠ a := by
    intro heq
    apply hmin (n - j) (by omega)
    calc
      (p ^ (n - j)) a = (p ^ (n - j)) ((p ^ j) a) := by rw [heq]
      _ = (p ^ ((n - j) + j)) a := by rw [pow_add, Perm.mul_apply]
      _ = b := by rwa [Nat.sub_add_cancel hjn]
  let S (x : E) : Prop := ∃ i < n, (p ^ i) a = x
  have ha : S a := ⟨0, hn, rfl⟩
  have closed (x : E) : S x → S (q x) := by
    rintro ⟨i, hi, rfl⟩
    change S (swap a b (p ((p ^ i) a)))
    have hs : p ((p ^ i) a) = (p ^ (i + 1)) a := by rw [pow_succ', Perm.mul_apply]
    rw [hs]
    by_cases hlast : i + 1 = n
    · rwa [hlast, hend, swap_apply_right]
    · have hj : i + 1 < n := by omega
      rw [swap_apply_of_ne_of_ne (no_return _ (by omega) hj.le) (hmin _ hj)]
      exact ⟨i + 1, hj, rfl⟩
  have hpow (k : ℕ) : S ((q ^ k) a) := by
    induction k with
    | zero => exact ha
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply]
      exact closed _ ih
  intro hq
  obtain ⟨k, hk⟩ := hq.exists_nat_pow_eq
  have hb : S b := hk ▸ hpow k
  obtain ⟨i, hi, h⟩ := hb
  exact hmin i hi h

/-- Swapping two distinct points of one orbit on the output side increases the
number of orbits. -/
theorem numOrbs_lt_swap_mul (p : Perm E) {a b : E} (hne : a ≠ b) (hab : p.SameCycle a b) :
    numOrbs p < numOrbs (swap a b * p) := by
  classical
  let q := swap a b * p
  let π : Quotient (Perm.SameCycle.setoid q) → Quotient (Perm.SameCycle.setoid p) :=
    Quotient.map id (fun _ _ h => sameCycle_swap_mul_refines p hab h)
  have hs : Function.Surjective π := Quotient.map_surjective _ Function.surjective_id
  have hn : ¬ Function.Injective π := by
    intro hi
    apply not_sameCycle_swap_mul p hne hab
    apply Quotient.exact (s := Perm.SameCycle.setoid q)
    apply hi
    exact Quotient.sound (s := Perm.SameCycle.setoid p) hab
  simpa only [numOrbs, Nat.card_eq_fintype_card] using
    Fintype.card_lt_of_surjective_not_injective π hs hn

omit [Fintype E] in
/-- Swapping successors that have identical sources preserves the flow condition. -/
private theorem flow_swap_mul (p : Perm E) (src dst : E → V)
    (hflow : ∀ e, src (p e) = dst e) {a b : E} (hs : src a = src b) (e : E) :
    src ((swap a b * p) e) = dst e :=
  (apply_swap_eq_self hs (p e)).trans (hflow e)

/-- At most one new descent can appear in an output swap: only the edge whose
successor changes to one with a smaller destination can become a new descent. -/
theorem desc_swap_mul_le [LinearOrder V] (p : Perm E) (src dst : E → V) (a b : E) :
    desc (swap a b * p) src dst ≤ desc p src dst + 1 := by
  have aux (u v : E) (huv : dst u ≤ dst v) :
      desc (swap u v * p) src dst ≤ desc p src dst + 1 := by
    let D := Finset.univ.filter (fun e => dst (p e) < src e)
    refine le_trans ?_ (Finset.card_insert_le (p.symm v) D)
    apply Finset.card_le_card
    intro e he
    have hd := (Finset.mem_filter.mp he).2
    change dst (swap u v (p e)) < src e at hd
    by_cases hev : p e = v
    · exact Finset.mem_insert.mpr (Or.inl (by simpa using congrArg p.symm hev))
    · apply Finset.mem_insert_of_mem
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      by_cases heu : p e = u
      · rw [heu, swap_apply_left] at hd
        rw [heu]
        exact lt_of_le_of_lt huv hd
      · rwa [swap_apply_of_ne_of_ne heu hev] at hd
  rcases le_total (dst a) (dst b) with hab | hba
  · exact aux a b hab
  · rw [swap_comm a b]
    exact aux b a hba

/-- A flow permutation can be split into walks with no repeated source in a single
orbit. The increase in descents is at most the increase in the number of orbits. -/
theorem exists_split_perm [LinearOrder V] (src dst : E → V) (f : Perm E)
    (hflow : ∀ e, src (f e) = dst e) :
    ∃ g : Perm E, (∀ e, src (g e) = dst e) ∧
      (∀ e e', g.SameCycle e e' → src e = src e' → e = e') ∧
      desc g src dst + numOrbs f ≤ desc f src dst + numOrbs g := by
  classical
  let ok (g : Perm E) : Prop := (∀ e, src (g e) = dst e) ∧
    desc g src dst + numOrbs f ≤ desc f src dst + numOrbs g
  let C := Finset.univ.filter ok
  have hf : f ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hflow, le_rfl⟩
  obtain ⟨g, hg, hmax⟩ := C.exists_max_image numOrbs ⟨f, hf⟩
  have hgok : ok g := (Finset.mem_filter.mp hg).2
  refine ⟨g, hgok.1, ?_, hgok.2⟩
  intro e e' hcy hs
  by_contra hne
  let g' := swap e e' * g
  have horb : numOrbs g < numOrbs g' := numOrbs_lt_swap_mul g hne hcy
  have hd : desc g' src dst ≤ desc g src dst + 1 := desc_swap_mul_le g src dst e e'
  have hg' : g' ∈ C := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, flow_swap_mul g src dst hgok.1 hs, ?_⟩
    have := hgok.2
    omega
  exact (not_lt_of_ge (hmax g' hg')) horb

end EG184
