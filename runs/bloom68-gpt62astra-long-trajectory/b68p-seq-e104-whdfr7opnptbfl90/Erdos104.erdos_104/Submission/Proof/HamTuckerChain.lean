import Mathlib

/-! # Finite mod-two chains for simultaneous bisection

A simplex with `n` vertices is an ordered tuple. We include the empty simplex,
so the boundary of a point is the augmentation. `refine` sends a simplex to
the cone from its chosen apex over the already refined boundary. It is a chain
map for *any* choice of apex. No geometric triangulation theorem is used.
-/

namespace HamPartition.Chain
noncomputable section

abbrev K := ZMod 2
abbrev Tup (α : Type*) (n : ℕ) := Fin n → α
abbrev C (α : Type*) (n : ℕ) := Tup α n →₀ K
variable {α β γ : Type*} {n k : ℕ}

abbrev gen (s : Tup α n) : C α n := Finsupp.single s 1
abbrev extend {E : Type*} [AddCommMonoid E] [Module K E] (f : Tup α n → E) : C α n →ₗ[K] E :=
  Finsupp.linearCombination K f

@[simp] theorem extend_gen {E : Type*} [AddCommMonoid E] [Module K E]
    (f : Tup α n → E) (s : Tup α n) : extend f (gen s) = f s := by
  simp [extend, gen, Finsupp.linearCombination_single]

theorem eq_on {E : Type*} [AddCommMonoid E] [Module K E] (f g : C α n →ₗ[K] E)
    (h : ∀ s, f (gen s) = g (gen s)) (c : C α n) : f c = g c := by
  have eq : f = g := (Finsupp.basisSingleOne (ι := Tup α n) (R := K)).ext h
  rw [eq]

/-- Every simplex occurring with nonzero coefficient has `P`. -/
def Carr (P : Tup α n → Prop) (c : C α n) := ∀ s, c s ≠ 0 → P s

theorem Carr.mono {P Q : Tup α n → Prop} {c : C α n} (hc : Carr P c) (h : ∀ s, P s → Q s) :
    Carr Q c := fun s hs => h s (hc s hs)

theorem carr_gen {P : Tup α n → Prop} {s : Tup α n} (h : P s) : Carr P (gen s) := by
  classical
  intro t ht
  by_contra hn
  have : s ≠ t := fun e => hn (e ▸ h)
  simp [gen, this] at ht

theorem carr_add {P : Tup α n → Prop} {c c' : C α n} (h : Carr P c) (h' : Carr P c') :
    Carr P (c + c') := by
  intro s hs
  by_contra hn
  simp [show c s = 0 from not_ne_iff.mp (fun a => hn (h s a)),
    show c' s = 0 from not_ne_iff.mp (fun a => hn (h' s a))] at hs

theorem carr_map {P : Tup α n → Prop} {Q : Tup β k → Prop} (f : C α n →ₗ[K] C β k)
    {c : C α n} (hc : Carr P c) (hf : ∀ s, P s → Carr Q (f (gen s))) : Carr Q (f c) := by
  classical
  intro t ht
  by_contra hn
  have he := eq_on f (extend fun s => f (gen s)) (by simp) c
  rw [he, Finsupp.linearCombination_apply, Finsupp.sum_apply] at ht
  apply ht
  apply Finset.sum_eq_zero
  intro s hs
  have hz : f (gen s) t = 0 := not_ne_iff.mp (fun a => hn (hf s (hc s (Finsupp.mem_support_iff.mp hs)) t a))
  simp [hz]

theorem eval_eq_on {E : Type*} [AddCommMonoid E] [Module K E] {P : Tup α n → Prop}
    (f g : C α n →ₗ[K] E) {c : C α n} (hc : Carr P c) (h : ∀ s, P s → f (gen s) = g (gen s)) :
    f c = g c := by
  rw [eq_on f (extend fun s => f (gen s)) (by simp), eq_on g (extend fun s => g (gen s)) (by simp)]
  apply Finset.sum_congr rfl
  intro s hs
  change c s • f (gen s) = c s • g (gen s)
  rw [h s (hc s (Finsupp.mem_support_iff.mp hs))]

abbrev cone (a : α) : C α n →ₗ[K] C α (n+1) := extend (fun s => gen (Fin.cons a s))

abbrev vert (f : α → β) (n : ℕ) : C α n →ₗ[K] C β n := extend (fun s => gen (f ∘ s))

@[simp] theorem vert_cone (f : α → β) (a : α) (c : C α n) :
    vert f _ (cone a c) = cone (f a) (vert f _ c) :=
  eq_on ((vert f _) ∘ₗ (cone a)) ((cone (f a)) ∘ₗ (vert f _)) (by simp [Fin.comp_cons]) c

@[simp] theorem vert_twice (f : α → α) (hf : Function.Involutive f) (c : C α n) :
    vert f _ (vert f _ c) = c :=
  eq_on ((vert f _) ∘ₗ (vert f _)) LinearMap.id (fun s => by
    simp only [LinearMap.comp_apply, extend_gen, LinearMap.id_apply]
    congr 1; funext i; exact hf _) c

/-- Augmented simplicial boundary. Over `ZMod 2` the face signs disappear. -/
def bd : (n : ℕ) → C α (n+1) →ₗ[K] C α n
  | 0 => extend fun _ => gen Fin.elim0
  | n+1 => extend fun s => gen (Fin.tail s) + cone (s 0) (bd n (gen (Fin.tail s)))

@[simp] theorem bd_zero_gen (s : Tup α 1) : bd 0 (gen s) = gen Fin.elim0 := by simp [bd]
@[simp] theorem bd_succ_gen (s : Tup α (n+2)) : bd (n+1) (gen s) =
    gen (Fin.tail s) + cone (s 0) (bd n (gen (Fin.tail s))) := by simp [bd]

@[simp] theorem bd_cone_zero (a : α) (c : C α 0) : bd 0 (cone a c) = c :=
  eq_on ((bd 0) ∘ₗ (cone a)) LinearMap.id (fun s => by
    simp only [LinearMap.comp_apply, extend_gen, bd_zero_gen, LinearMap.id_apply]
    congr 1; exact Subsingleton.elim ..) c

@[simp] theorem bd_cone (a : α) (c : C α (n+1)) :
    bd (n+1) (cone a c) = c + cone a (bd n c) :=
  eq_on ((bd _) ∘ₗ (cone a)) (LinearMap.id + cone a ∘ₗ bd n) (by simp) c

@[simp] theorem bd_bd (c : C α (n+2)) : bd n (bd (n+1) c) = 0 := by
  induction n with
  | zero => exact eq_on (bd 0 ∘ₗ bd 1) 0 (by simp [ZModModule.add_self]) c
  | succ n ih => exact eq_on (bd (n+1) ∘ₗ bd (n+2)) 0 (fun s => by
      change bd (n+1) (bd (n+2) (gen s)) = 0
      rw [bd_succ_gen, map_add, bd_cone, ih, map_zero, add_zero, ZModModule.add_self]) c

@[simp] theorem bd_vert (f : α → β) (c : C α (n+1)) : bd n (vert f _ c) = vert f _ (bd n c) := by
  induction n with
  | zero => exact eq_on (bd 0 ∘ₗ vert f 1) (vert f 0 ∘ₗ bd 0) (fun s => by
      simp only [LinearMap.comp_apply, extend_gen, bd_zero_gen]
      congr 1; exact Subsingleton.elim ..) c
  | succ n ih => exact eq_on (bd (n+1) ∘ₗ vert f (n+2)) (vert f (n+1) ∘ₗ bd (n+1)) (fun s => by
      simp only [LinearMap.comp_apply, extend_gen]
      rw [bd_succ_gen (f ∘ s), bd_succ_gen s, map_add, vert_cone, ← ih]
      simp only [extend_gen]; rfl) c

/-- Every vertex of a boundary face is a vertex of the original tuple. -/
theorem carr_bd_gen (s : Tup α (n+1)) : Carr (fun t => ∀ i, ∃ j, t i = s j) (bd n (gen s)) := by
  induction n with
  | zero => rw [bd_zero_gen]; exact carr_gen (fun i => i.elim0)
  | succ n ih =>
    rw [bd_succ_gen]
    refine carr_add (carr_gen (fun i => ⟨i.succ, rfl⟩)) ?_
    refine carr_map (cone (s 0)) (ih (Fin.tail s)) ?_
    intro t ht
    rw [extend_gen]
    apply carr_gen
    exact Fin.cases ⟨0, rfl⟩ fun i => let ⟨j,h⟩ := ht i; ⟨j.succ, h⟩

/-- Subdivision by coning from a chosen point of each nonempty face. -/
abbrev Apex (α β : Type*) := ∀ n, Tup α (n+1) → β

def refine (p : Apex α β) : (n : ℕ) → C α n →ₗ[K] C β n
  | 0 => extend (fun _ => gen Fin.elim0)
  | n+1 => extend (fun s => cone (p n s) (refine p n (bd n (gen s))))

@[simp] theorem refine_zero_gen (p : Apex α β) (s : Tup α 0) :
    refine p 0 (gen s) = gen Fin.elim0 := by simp [refine]
@[simp] theorem refine_succ_gen (p : Apex α β) (s : Tup α (n+1)) :
    refine p _ (gen s) = cone (p n s) (refine p _ (bd n (gen s))) := by simp [refine]

@[simp] theorem bd_refine (p : Apex α β) (c : C α (n+1)) :
    bd n (refine p _ c) = refine p _ (bd n c) := by
  induction n with
  | zero => exact eq_on (bd _ ∘ₗ refine p _) (refine p _ ∘ₗ bd _) (by simp) c
  | succ n ih => exact eq_on (bd _ ∘ₗ refine p _) (refine p _ ∘ₗ bd _) (fun s => by
      simp only [LinearMap.comp_apply, refine_succ_gen, bd_cone, ih, bd_bd, map_zero, add_zero]) c

theorem refine_vert (p : Apex α β) (f : α → α) (g : β → β)
    (h : ∀ k s, p k (f ∘ s) = g (p k s)) (c : C α n) :
    refine p _ (vert f _ c) = vert g _ (refine p _ c) := by
  induction n with
  | zero => exact eq_on (refine p _ ∘ₗ vert f _) (vert g _ ∘ₗ refine p _) (fun s => by
      simp only [LinearMap.comp_apply, extend_gen, refine_zero_gen]
      congr 1; exact Subsingleton.elim ..) c
  | succ n ih => exact eq_on (refine p _ ∘ₗ vert f _) (vert g _ ∘ₗ refine p _) (fun s => by
      simp only [LinearMap.comp_apply, extend_gen, refine_succ_gen, vert_cone, h]
      rw [← extend_gen (fun t => gen (f ∘ t)) s]
      rw [show ∀ c : C α (n+1), bd n (extend (fun t => gen (f ∘ t)) c) = vert f _ (bd n c) from bd_vert f, ih]) c

/-- Carrier induction for subdivision. The cone step may use which original
face is being refined (not just the carrier of the ambient chain). -/
theorem refine_carrier (p : Apex α β) (P : ∀ n, Tup α n → Prop) (Q : ∀ n, Tup β n → Prop)
    (base : Q 0 Fin.elim0)
    (face : ∀ n (s : Tup α (n+1)), P _ s → ∀ (t : Tup α n), (∀ i, ∃ j, t i = s j) → P _ t)
    (step : ∀ n (s : Tup α (n+1)), P _ s → ∀ t : Tup β n, Q _ t → Q _ (Fin.cons (p n s) t))
    (s : Tup α n) (hs : P _ s) : Carr (Q n) (refine p n (gen s)) := by
  induction n with
  | zero => rw [refine_zero_gen]; exact carr_gen base
  | succ n ih =>
    rw [refine_succ_gen]
    refine carr_map (cone (p n s)) (carr_map _ ((carr_bd_gen s).mono (face n s hs)) ih) ?_
    intro t ht
    rw [extend_gen]
    exact carr_gen (step n s hs t ht)

end
end HamPartition.Chain
