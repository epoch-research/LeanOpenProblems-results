import Submission.Rotor.Heights

/-!
# Periodicity of the register scan

An excursion is a permutation of states harmonic at the top register. At each
step, the previous harmonic equation recovers the register being overwritten.
-/

namespace ErdosRotor
namespace Heights

variable {R : Type*} [CommRing R] {s : ℕ}

private def harmonicSlice (i : Level s) : Set (State s R) :=
  {u | (2 : R) * u i = below u i + above u i}

private def Adjacent (a b : Level s) : Prop :=
  a.val + 1 = b.val ∨ b.val + 1 = a.val

private lemma update_at (half : R) (i : Level s) (u : State s R) :
    update half i u i = half * (below u i + above u i) := by
  simp [update]

private lemma update_off (half : R) (i : Level s) (u : State s R) {j : Level s}
    (h : j ≠ i) : update half i u j = u j := by
  simp [update, h]

private lemma below_neighbor (u : State s R) {i b : Level s} (h : b.val + 1 = i.val) :
    below u i = u b := by
  rw [below, dif_pos (show 0 < i.val by omega)]
  congr 1
  apply Fin.ext
  change i.val - 1 = b.val
  omega

private lemma above_neighbor (u : State s R) {i b : Level s} (h : i.val + 1 = b.val) :
    above u i = u b := by
  rw [above, dif_pos (show i.val + 1 < 2*s+1 by rw [h]; exact b.isLt)]
  exact congrArg u (Fin.ext h)

private lemma below_agree {u v : State s R} {i b : Level s} (h : b.val + 1 ≠ i.val)
    (hoff : ∀ j, j ≠ b → u j = v j) : below u i = below v i := by
  unfold below
  split
  · apply hoff
    intro e
    have he := congrArg Fin.val e
    change i.val - 1 = b.val at he
    exact h (by omega)
  · rfl

private lemma above_agree {u v : State s R} {i b : Level s} (h : i.val + 1 ≠ b.val)
    (hoff : ∀ j, j ≠ b → u j = v j) : above u i = above v i := by
  unfold above
  split
  · exact hoff _ (fun e => h (congrArg Fin.val e))
  · rfl

private lemma update_harmonic (half : R) (hhalf : (2 : R) * half = 1) (i : Level s)
    (u : State s R) : update half i u ∈ harmonicSlice i := by
  have hb := below_agree (i := i) (b := i) (by omega) (fun _ => update_off half i u)
  have ha := above_agree (i := i) (b := i) (by omega) (fun _ => update_off half i u)
  change (2 : R) * update half i u i = below (update half i u) i + above (update half i u) i
  rw [update_at, hb, ha, ← mul_assoc, hhalf, one_mul]

private lemma update_eq_of_harmonic (half : R) (hhalf : (2 : R) * half = 1)
    {i : Level s} {u : State s R} (hu : u ∈ harmonicSlice i) : update half i u = u := by
  change (2 : R) * u i = below u i + above u i at hu
  funext j
  by_cases h : j = i
  · subst j
    rw [update_at, ← hu, ← mul_assoc, mul_comm half (2 : R), hhalf, one_mul]
  · exact update_off half i u h

private lemma update_eq_of_agree (half : R) {i : Level s} {u v : State s R}
    (hoff : ∀ j, j ≠ i → u j = v j) : update half i u = update half i v := by
  funext j
  by_cases h : j = i
  · subst j
    rw [update_at, update_at, below_agree (by omega) hoff, above_agree (by omega) hoff]
  · rw [update_off half i u h, update_off half i v h, hoff j h]

/-- The value required at `b` to make its neighbor `a` harmonic. -/
private def recover (a b : Level s) (v : State s R) : R :=
  (2 : R) * v a - (if b.val + 1 = a.val then above v a else below v a)

private lemma harmonic_iff_recovered {a b : Level s} (hab : Adjacent a b) {u v : State s R}
    (hoff : ∀ j, j ≠ b → u j = v j) : u ∈ harmonicSlice a ↔ u b = recover a b v := by
  have hne : a ≠ b := by
    rintro rfl
    rcases hab with h | h <;> omega
  change (2 : R) * u a = below u a + above u a ↔ u b = recover a b v
  rw [hoff a hne]
  unfold recover
  rcases hab with h | h
  · rw [if_neg (by omega), above_neighbor u h, below_agree (by omega) hoff,
      eq_sub_iff_add_eq, add_comm (u b)]
    exact eq_comm
  · rw [if_pos h, below_neighbor u h, above_agree (by omega) hoff, eq_sub_iff_add_eq]
    exact eq_comm

private lemma update_bijOn (half : R) (hhalf : (2 : R) * half = 1) {a b : Level s}
    (hab : Adjacent a b) : Set.BijOn (update half b) (harmonicSlice a) (harmonicSlice b) := by
  refine ⟨fun u _ => update_harmonic half hhalf b u, ?_, ?_⟩
  · intro u hu v hv he
    have hoff : ∀ j, j ≠ b → u j = v j := by
      intro j hj
      simpa only [update_off half b u hj, update_off half b v hj] using congrFun he j
    funext j
    by_cases hj : j = b
    · subst j
      exact ((harmonic_iff_recovered hab hoff).mp hu).trans
        ((harmonic_iff_recovered hab (fun _ _ => rfl)).mp hv).symm
    · exact hoff j hj
  · intro v hv
    let u := Function.update v b (recover a b v)
    have hoff : ∀ j, j ≠ b → u j = v j := fun _ hj => Function.update_of_ne hj _ _
    refine ⟨u, (harmonic_iff_recovered hab hoff).mpr (Function.update_self _ _ _), ?_⟩
    exact (update_eq_of_agree half hoff).trans (update_eq_of_harmonic half hhalf hv)

/-- The first `n` levels of a walk, not including its starting level `f 0`. -/
private def steps (f : ℕ → Level s) (n : ℕ) : List (Level s) :=
  (List.finRange n).map fun i => f (i.val + 1)

private lemma scan_steps_succ (half : R) (f : ℕ → Level s) (n : ℕ) (u : State s R) :
    scan half (steps f (n+1)) u = update half (f (n+1)) (scan half (steps f n) u) := by
  have h : steps f (n+1) = steps f n ++ [f (n+1)] := by
    simp [steps, List.finRange_succ_last, List.map_map, Function.comp_def]
  rw [h, scan_append]
  rfl

private lemma scan_steps_bijOn (half : R) (hhalf : (2 : R) * half = 1)
    (f : ℕ → Level s) (n : ℕ) (hf : ∀ k < n, Adjacent (f k) (f (k+1))) :
    Set.BijOn (scan half (steps f n)) (harmonicSlice (f 0)) (harmonicSlice (f n)) := by
  induction n with
  | zero => exact Set.bijOn_id _
  | succ n ih =>
    have hp := ih (fun k hk => hf k (by omega))
    have hb := update_bijOn half hhalf (hf n (Nat.lt_succ_self n))
    have he : scan half (steps f (n+1)) = update half (f (n+1)) ∘ scan half (steps f n) :=
      funext (scan_steps_succ half f n)
    rw [he]
    exact hb.comp hp

private def descLevel (s k : ℕ) : Level s := ⟨2*s - k, by omega⟩
private def ascLevel (s k : ℕ) : Level s := ⟨min k (2*s), by omega⟩

private lemma descLevel_zero (s : ℕ) : descLevel s 0 = top s := rfl

private lemma desc_step (s k : ℕ) (hk : k < 2*s) :
    (descLevel s (k+1)).val + 1 = (descLevel s k).val := by
  change 2*s - (k+1) + 1 = 2*s - k
  omega

private lemma up_eq_steps (s : ℕ) : up s = steps (ascLevel s) (2*s) := by
  unfold up steps
  congr 1
  funext i
  apply Fin.ext
  change i.val + 1 = min (i.val+1) (2*s)
  have hi := i.isLt
  exact (min_eq_left (by omega)).symm

private lemma scan_excursion_bijOn (half : R) (hhalf : (2 : R) * half = 1) (s : ℕ) :
    Set.BijOn (scan half (excursion s)) (harmonicSlice (top s)) (harmonicSlice (top s)) := by
  have hd := scan_steps_bijOn half hhalf (descLevel s) (2*s)
    (fun k hk => Or.inr (desc_step s k hk))
  have hu := scan_steps_bijOn half hhalf (ascLevel s) (2*s) (by
    intro k hk
    refine Or.inl ?_
    change min k (2*s) + 1 = min (k+1) (2*s)
    rw [min_eq_left (show k ≤ 2*s by omega), min_eq_left (show k+1 ≤ 2*s by omega)])
  have hbottom : descLevel s (2*s) = ascLevel s 0 := by
    apply Fin.ext
    simp [descLevel, ascLevel]
  have htop : ascLevel s (2*s) = top s := by
    apply Fin.ext
    simp [ascLevel, top]
  change Set.BijOn (scan half (down s)) (harmonicSlice (descLevel s 0))
    (harmonicSlice (descLevel s (2*s))) at hd
  rw [descLevel_zero, hbottom] at hd
  rw [← up_eq_steps, htop] at hu
  have he : scan half (excursion s) = scan half (up s) ∘ scan half (down s) :=
    funext (scan_append half (down s) (up s))
  rw [he]
  exact hu.comp hd

private def initial (half : R) (s : ℕ) : State s R := update half (top s) (fun _ => 0)

private lemma initial_top (half : R) (s : ℕ) : initial half s (top s) = half := by
  by_cases hs : 0 < 2*s <;> simp [initial, update, below, above, top, hs]

/-- The descending scan multiplies by `half` at each step; the untouched lower
registers retain their initial zero values. -/
private lemma scan_down_from_initial (half : R) (s n : ℕ) (hn : n < 2*s) :
    let u := scan half (steps (descLevel s) n) (initial half s)
    u (descLevel s n) = half^(n+1) ∧ ∀ j : Level s, j.val < (descLevel s n).val → u j = 0 := by
  induction n with
  | zero =>
    change initial half s (descLevel s 0) = half^1 ∧
      ∀ j : Level s, j.val < (descLevel s 0).val → initial half s j = 0
    rw [descLevel_zero, pow_one]
    refine ⟨initial_top half s, fun j hj => update_off half (top s) _ ?_⟩
    exact ne_of_lt (show j < top s from hj)
  | succ n ih =>
    dsimp only
    rw [scan_steps_succ]
    let u := scan half (steps (descLevel s) n) (initial half s)
    let a := descLevel s n
    let b := descLevel s (n+1)
    change update half b u b = half^(n+1+1) ∧
      ∀ j : Level s, j.val < b.val → update half b u j = 0
    obtain ⟨ha, hzero⟩ := ih (by omega)
    have hab : b.val + 1 = a.val := desc_step s n (by omega)
    have hb : 0 < b.val := by
      change 0 < 2*s - (n+1)
      omega
    have hlow : below u b = 0 := by
      rw [below, dif_pos hb]
      exact hzero _ (show b.val - 1 < a.val by omega)
    have hhigh : above u b = half^(n+1) := (above_neighbor u hab).trans ha
    constructor
    · rw [update_at, hlow, zero_add, hhigh]
      exact (pow_succ' half (n+1)).symm
    · intro j hj
      rw [update_off half b u (ne_of_lt (show j < b from hj))]
      exact hzero j (show j.val < a.val by omega)

private lemma scan_initial_tail (half : R) (s : ℕ) (hs : 0 < s) :
    scan half (tail s) (initial half s) (mid s) = half^(s+1) := by
  have hmid : descLevel s s = mid s := by
    apply Fin.ext
    change 2*s - s = s
    omega
  have h := (scan_down_from_initial half s s (by omega)).1
  rw [hmid] at h
  exact h

/-- At multiples of some positive excursion period, the root value is the
same as for the initial descending scan. -/
theorem rootValue_period {R : Type} [CommRing R] [Finite R] (half : R)
    (hhalf : (2 : R) * half = 1) (s : ℕ) (hs : 0 < s) :
    ∃ T : ℕ, 0 < T ∧ ∀ j : ℕ, rootValue half s (T*j) = half^(s+1) := by
  let H := ↥(harmonicSlice (R := R) (top s))
  have he := scan_excursion_bijOn half hhalf s
  let step : H → H := fun u => ⟨scan half (excursion s) u.val, he.mapsTo u.property⟩
  let start : H := ⟨initial half s, update_harmonic half hhalf (top s) _⟩
  have hinj : Function.Injective step := by
    intro u v h
    exact Subtype.ext (he.injOn u.property v.property (congrArg Subtype.val h))
  have hcomm : Function.Semiconj (fun u : H => u.val) step (scan half (excursion s)) :=
    fun _ => rfl
  obtain ⟨T, hT, hper⟩ := hinj.mem_periodicPts start
  refine ⟨T, hT, fun j => ?_⟩
  have hreturn : (scan half (excursion s))^[T*j] (initial half s) = initial half s :=
    ((hper.mul_const j).map hcomm).eq
  rw [rootValue_iterate]
  change scan half (tail s) ((scan half (excursion s))^[T*j] (initial half s)) (mid s) = _
  rw [hreturn]
  exact scan_initial_tail half s hs

end Heights
end ErdosRotor
