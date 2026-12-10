import Submission.Proof.HamTuckerChain

/-! # The parity obstruction

`alt b` counts ordered simplices whose signs alternate starting at `b`.
Its coboundary (over the field of two elements) counts both possible starting
signs. Consequently the relative fundamental chains of nested hemispheres
cannot all have zero alternating count in the top dimension.
-/
namespace HamPartition.Chain
noncomputable section
variable {α : Type*} {n : ℕ}

abbrev All {α : Type*} {n : ℕ} (P : α → Prop) (s : Tup α n) := ∀ i, P (s i)

theorem Carr.and {P Q : Tup α n → Prop} {c : C α n} (hp : Carr P c) (hq : Carr Q c) :
    Carr (fun s => P s ∧ Q s) c := fun s h => ⟨hp s h, hq s h⟩

theorem refine_all {β : Type*} (p : Apex α β) {P : α → Prop} {Q : β → Prop}
    (hp : ∀ k t, All P t → Q (p k t)) (s : Tup α n) (hs : All P s) :
    Carr (All Q) (refine p _ (gen s)) :=
  refine_carrier p (fun _ => All P) (fun _ => All Q) (fun i => i.elim0)
    (fun _ _ h _ hsub i => let ⟨j, e⟩ := hsub i; e ▸ h j)
    (fun _ _ h _ h' => Fin.cases (hp _ _ h) h') s hs

def altVal (sign : α → Bool) : (n : ℕ) → Bool → Tup α n → K
  | 0, _, _ => 1
  | n+1, b, s => if sign (s 0) = b then altVal sign n (!b) (Fin.tail s) else 0

abbrev alt (sign : α → Bool) (n : ℕ) (b : Bool) : C α n →ₗ[K] K := extend (altVal sign n b)

@[simp] theorem alt_cone (sign : α → Bool) (b : Bool) (a : α) (c : C α n) :
    alt sign _ b (cone a c) = if sign a = b then alt sign _ (!b) c else 0 := by
  by_cases h : sign a = b
  · rw [if_pos h]; exact eq_on (alt sign _ b ∘ₗ cone a) (alt sign _ (!b))
      (by simp [altVal, h]) c
  · rw [if_neg h]; exact eq_on (alt sign _ b ∘ₗ cone a) 0 (by simp [altVal, h]) c

theorem alt_bd (sign : α → Bool) (b : Bool) (c : C α (n+1)) :
    alt sign n b (bd n c) = alt sign _ b c + alt sign _ (!b) c := by
  induction n generalizing b with
  | zero =>
    exact eq_on (alt sign _ b ∘ₗ bd 0) (alt sign _ b + alt sign _ (!b))
      (fun s => by cases b <;> cases h : sign (s 0) <;> simp [altVal, h]) c
  | succ n ih =>
    refine eq_on (alt sign (n+1) b ∘ₗ bd (n+1)) (alt sign (n+2) b + alt sign (n+2) (!b)) ?_ c
    intro s
    simp only [LinearMap.comp_apply, LinearMap.add_apply, bd_succ_gen, map_add, alt_cone, ih,
      extend_gen, Bool.not_not]
    change altVal sign (n+1) b (Fin.tail s) + _ = (if sign (s 0) = b then _ else 0) +
      (if sign (s 0) = !b then _ else 0)
    cases b <;> cases sign (s 0) <;> simp <;> rw [add_comm _ (altVal _ _ _ _), ← add_assoc, ZModModule.add_self, zero_add]

theorem altVal_flip (sign : α → Bool) (a : α → α) (s : Tup α n)
    (hs : All (fun x => sign (a x) = ! sign x) s) (b : Bool) :
    altVal sign n b (a ∘ s) = altVal sign n (!b) s := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    have t := ih (Fin.tail s) (fun i => hs i.succ) (!b)
    change altVal sign n (!b) (Fin.tail (a ∘ s)) = _ at t
    simp only [altVal, Function.comp_apply, hs 0, t]
    cases b <;> cases sign (s 0) <;> rfl

/-- Chain of nested hemispheres after an arbitrary equivariant refinement. -/
structure Flag (α : Type*) (a : α → α) where
  chain : ∀ n, C α n
  empty : chain 0 = gen Fin.elim0
  point : bd 0 (chain 1) = chain 0
  boundary : ∀ n, bd (n+1) (chain (n+2)) = chain (n+1) + vert a _ (chain (n+1))

/-- An equivariant subdivision preserves the boundary data exactly. -/
def Flag.sub {a : α → α} (F : Flag α a) (p : Apex α α) (h : ∀ k s, p k (a ∘ s) = a (p k s)) :
    Flag α a where
  chain n := refine p n (F.chain n)
  empty := by rw [F.empty, refine_zero_gen]
  point := by rw [bd_refine, F.point]
  boundary n := by rw [bd_refine, F.boundary, map_add, refine_vert p a a h]

def hemisphere (a : α → α) (axis : ℕ → α) : (n : ℕ) → C α n
  | 0 => gen Fin.elim0
  | 1 => cone (axis 0) (gen Fin.elim0)
  | n+2 => cone (axis (n+1)) (hemisphere a axis (n+1) + vert a _ (hemisphere a axis (n+1)))

def hemisphereFlag (a : α → α) (ha : Function.Involutive a) (axis : ℕ → α) : Flag α a where
  chain := hemisphere a axis
  empty := rfl
  point := by simp [hemisphere]
  boundary n := by
    induction n with
    | zero =>
      change bd 1 (cone _ _) = _
      rw [bd_cone, map_add, bd_vert]
      have h0 : bd 0 (hemisphere a axis 1) = gen Fin.elim0 := bd_cone_zero ..
      rw [h0, extend_gen]
      rw [show a ∘ (Fin.elim0 : Fin 0 → α) = Fin.elim0 from Subsingleton.elim ..,
        ZModModule.add_self, map_zero, add_zero]
    | succ n ih =>
      change bd (n+2) (cone _ _) = _
      rw [bd_cone, map_add, bd_vert, ih, (vert a _).map_add, vert_twice a ha]
      conv_lhs => rhs; arg 2; rhs; rw [add_comm]
      rw [ZModModule.add_self, map_zero, add_zero]

theorem Flag.alternating {a : α → α} (F : Flag α a) (sign : α → Bool) (k : ℕ)
    (h : ∀ j ≤ k, Carr (All fun x => sign (a x) = ! sign x) (F.chain (j+1))) :
    alt sign (k+1) false (F.chain (k+1)) + alt sign (k+1) true (F.chain (k+1)) = 1 := by
  induction k with
  | zero =>
    apply (alt_bd sign false (F.chain 1)).symm.trans
    rw [F.point, F.empty, extend_gen]; rfl
  | succ k ih =>
    apply (alt_bd sign false (F.chain (k+2))).symm.trans
    rw [F.boundary, map_add]
    have e := eval_eq_on (alt sign (k+1) false ∘ₗ vert a _) (alt sign (k+1) true)
      (h k (by omega)) (fun s hs => by
        simp only [LinearMap.comp_apply, extend_gen]
        exact altVal_flip sign a s hs false)
    change _ + (alt sign (k+1) false ∘ₗ vert a _) (F.chain (k+1)) = _
    rw [e]; exact ih (fun j hj => h j (by omega))

end
end HamPartition.Chain
