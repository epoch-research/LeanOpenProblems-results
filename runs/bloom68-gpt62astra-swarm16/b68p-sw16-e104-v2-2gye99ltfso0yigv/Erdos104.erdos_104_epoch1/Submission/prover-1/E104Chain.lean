import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Two

/-! E104Chain. -/

noncomputable section
open scoped BigOperators
attribute [local instance low] Classical.propDecidable

namespace E104Chain

variable {V W U M : Type*}

abbrev Ch (V : Type*) := Finset V →₀ ZMod 2

def gen (s : Finset V) : Ch V := Finsupp.single s 1

def lift [AddCommMonoid M] [Module (ZMod 2) M] (g : Finset V → M) :
    Ch V →ₗ[ZMod 2] M := Finsupp.linearCombination (ZMod 2) g

@[simp] theorem lift_gen [AddCommMonoid M] [Module (ZMod 2) M] (g : Finset V → M)
    (s : Finset V) : lift g (gen s) = g s := by simp [lift, gen]

@[simp] theorem support_gen (s : Finset V) : (gen s).support = {s} :=
  Finsupp.support_single _ one_ne_zero

theorem coeff_eq_one_of_mem {c : Ch V} {s : Finset V} (hs : s ∈ c.support) : c s = 1 :=
  Fin.eq_one_of_ne_zero _ (Finsupp.mem_support_iff.mp hs)

theorem sum_gen (c : Ch V) : ∑ s ∈ c.support, gen s = c := by
  calc ∑ s ∈ c.support, gen s = ∑ s ∈ c.support, Finsupp.single s (c s) := by
         exact Finset.sum_congr rfl fun s hs ↦ by rw [coeff_eq_one_of_mem hs]; rfl
       _ = c := c.sum_single

theorem chain_ext [AddCommMonoid M] [Module (ZMod 2) M] {a b : Ch V →ₗ[ZMod 2] M}
    (h : ∀ s, a (gen s) = b (gen s)) : a = b := by
  apply LinearMap.ext
  intro c
  conv_lhs => rw [← sum_gen c, map_sum]
  conv_rhs => rw [← sum_gen c, map_sum]
  simp only [h]

@[simp] theorem add_self (c : Ch V) : c + c = 0 := by
  ext s
  exact CharTwo.add_self_eq_zero (c s)

def d : Ch V →ₗ[ZMod 2] Ch V := lift fun s ↦ ∑ v ∈ s, gen (s.erase v)

def cone (v : V) : Ch V →ₗ[ZMod 2] Ch V :=
  lift fun s ↦ if v ∈ s then 0 else gen (insert v s)

def push (f : V → W) : Ch V →ₗ[ZMod 2] Ch W :=
  lift fun s ↦ if Set.InjOn f (s : Set V) then gen (s.image f) else 0

theorem d_gen [inst : DecidableEq V] (s : Finset V) : d (gen s) = ∑ v ∈ s, gen (s.erase v) := by
  cases Subsingleton.elim inst (Classical.decEq V)
  exact lift_gen _ _

theorem cone_gen [inst : DecidableEq V] (v : V) (s : Finset V) :
    cone v (gen s) = if v ∈ s then 0 else gen (insert v s) := by
  cases Subsingleton.elim inst (Classical.decEq V)
  exact lift_gen _ _

theorem push_gen [inst : DecidableEq W] (f : V → W) (s : Finset V) :
    push f (gen s) = if Set.InjOn f (s : Set V) then gen (s.image f) else 0 := by
  cases Subsingleton.elim inst (Classical.decEq W)
  exact lift_gen _ _

@[simp] theorem d_gen_empty : d (gen (∅ : Finset V)) = 0 := by simp [d_gen]

@[simp] theorem d_gen_singleton (v : V) : d (gen {v}) = gen ∅ := by simp [d_gen]

@[simp] theorem push_gen_empty (f : V → W) : push f (gen ∅) = gen ∅ := by simp [push_gen]

theorem d_gen_insert [DecidableEq V] {v : V} {s : Finset V} (hv : v ∉ s) :
    d (gen (insert v s)) = gen s + cone v (d (gen s)) := by
  rw [d_gen, d_gen, Finset.sum_insert hv, Finset.erase_insert hv, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.erase_insert_of_ne (show v ≠ x from fun h ↦ hv (h ▸ hx)), cone_gen,
    if_neg (show v ∉ s.erase x from fun h ↦ hv (Finset.mem_of_mem_erase h))]

theorem d_cone (v : V) (c : Ch V) : d (cone v c) + cone v (d c) = c := by
  suffices h : d.comp (cone v) + (cone v).comp d = LinearMap.id by
    exact LinearMap.congr_fun h c
  apply chain_ext
  intro s
  change d (cone v (gen s)) + cone v (d (gen s)) = gen s
  rw [cone_gen]
  by_cases hv : v ∈ s
  · rw [if_pos hv, map_zero, zero_add, d_gen, map_sum, Finset.sum_eq_single_of_mem v hv]
    · simp [cone_gen, hv]
    · intro x hx hne
      rw [cone_gen, if_pos (Finset.mem_erase_of_ne_of_mem hne.symm hv)]
  · rw [if_neg hv, d_gen_insert hv, add_assoc, add_self, add_zero]

theorem d_cone_eq (v : V) (c : Ch V) : d (cone v c) = c + cone v (d c) := by
  calc d (cone v c) = d (cone v c) + (cone v (d c) + cone v (d c)) := by rw [add_self, add_zero]
       _ = c + cone v (d c) := by rw [← add_assoc, d_cone]

@[simp] theorem d_d (c : Ch V) : d (d c) = 0 := by
  suffices h : (d (V := V)).comp d = 0 by exact LinearMap.congr_fun h c
  apply chain_ext
  intro s
  change d (d (gen s)) = 0
  induction s using Finset.induction_on with
  | empty => simp
  | insert v s hv ih => rw [d_gen_insert hv, map_add, d_cone_eq, ih, map_zero, add_zero, add_self]

theorem push_cone (f : V → W) (v : V) (c : Ch V) :
    push f (cone v c) = cone (f v) (push f c) := by
  suffices h : (push f).comp (cone v) = (cone (f v)).comp (push f) by
    exact LinearMap.congr_fun h c
  apply chain_ext
  intro s
  change push f (cone v (gen s)) = cone (f v) (push f (gen s))
  rw [cone_gen, push_gen]
  by_cases hv : v ∈ s
  · have hm : f v ∈ s.image f := Finset.mem_image_of_mem _ hv
    by_cases hi : Set.InjOn f (s : Set V) <;> simp [hv, hi, cone_gen, hm]
  · have hiff : Set.InjOn f (↑(insert v s) : Set V) ↔
        Set.InjOn f (s : Set V) ∧ f v ∉ s.image f := by
      rw [Finset.coe_insert, Set.injOn_insert hv]
      simp only [← Finset.coe_image, Finset.mem_coe]
    rw [if_neg hv, push_gen]
    simp only [hiff]
    by_cases hi : Set.InjOn f (s : Set V) <;> by_cases hm : f v ∈ s.image f <;>
      simp [hi, hm, cone_gen, Finset.image_insert]

theorem push_comp (g : W → U) (f : V → W) (c : Ch V) :
    push g (push f c) = push (g ∘ f) c := by
  suffices h : (push g).comp (push f) = push (g ∘ f) by exact LinearMap.congr_fun h c
  apply chain_ext
  intro s
  change push g (push f (gen s)) = push (g ∘ f) (gen s)
  rw [push_gen, push_gen]
  by_cases hi : Set.InjOn f (s : Set V)
  · have hiff : Set.InjOn (g ∘ f) (s : Set V) ↔ Set.InjOn g (↑(s.image f) : Set W) := by
      rw [Finset.coe_image, hi.comp_iff]
    simp only [if_pos hi, push_gen, hiff, Finset.image_image]
  · have hne : ¬ Set.InjOn (g ∘ f) (s : Set V) := fun h ↦ hi h.of_comp
    simp [hi, hne]

@[simp] theorem push_id (c : Ch V) : push id c = c := by
  suffices h : push (id : V → V) = LinearMap.id by exact LinearMap.congr_fun h c
  apply chain_ext
  intro s
  simp [push_gen, Set.injOn_id]

theorem mem_support_map (F : Ch V →ₗ[ZMod 2] Ch W) {c : Ch V} {t : Finset W}
    (ht : t ∈ (F c).support) : ∃ s ∈ c.support, t ∈ (F (gen s)).support := by
  have h : F c = ∑ s ∈ c.support, F (gen s) := by conv_lhs => rw [← sum_gen c, map_sum]
  rw [h] at ht
  exact Finset.mem_biUnion.mp (Finsupp.support_finsetSum ht)

theorem mem_support_push [DecidableEq W] {f : V → W} {c : Ch V} {t : Finset W} (ht : t ∈ (push f c).support) :
    ∃ s ∈ c.support, Set.InjOn f (s : Set V) ∧ s.image f = t := by
  obtain ⟨s, hs, hm⟩ := mem_support_map _ ht
  rw [push_gen] at hm
  split at hm
  next hi => exact ⟨s, hs, hi, (by simpa using hm : t = s.image f).symm⟩
  next => simp at hm

theorem mem_support_cone [DecidableEq V] {v : V} {c : Ch V} {t : Finset V} (ht : t ∈ (cone v c).support) :
    ∃ s ∈ c.support, v ∉ s ∧ insert v s = t := by
  obtain ⟨s, hs, hm⟩ := mem_support_map _ ht
  rw [cone_gen] at hm
  split at hm
  next => simp at hm
  next hv => exact ⟨s, hs, hv, (by simpa using hm : t = insert v s).symm⟩

theorem mem_support_d [DecidableEq V] {c : Ch V} {t : Finset V} (ht : t ∈ (d c).support) :
    ∃ s ∈ c.support, ∃ v ∈ s, s.erase v = t := by
  obtain ⟨s, hs, hm⟩ := mem_support_map _ ht
  rw [d_gen] at hm
  obtain ⟨v, hv, h⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hm)
  exact ⟨s, hs, v, hv, (by simpa using h : t = s.erase v).symm⟩

theorem push_d (f : V → W) (c : Ch V) : push f (d c) = d (push f c) := by
  suffices h : (push f).comp d = d.comp (push f) by exact LinearMap.congr_fun h c
  apply chain_ext
  intro s
  change push f (d (gen s)) = d (push f (gen s))
  induction s using Finset.induction_on with
  | empty => simp
  | insert v s hv ih =>
    calc push f (d (gen (insert v s))) = push f (gen s) + cone (f v) (push f (d (gen s))) := by
           rw [d_gen_insert hv, map_add, push_cone]
         _ = d (cone (f v) (push f (gen s))) := by rw [d_cone_eq, ih]
         _ = _ := by rw [← push_cone, cone_gen, if_neg hv]

theorem push_of_injective [DecidableEq W] {f : V → W} (hf : Function.Injective f) (c : Ch V) :
    push f c = c.mapDomain (Finset.image f) := by
  suffices h : push f = Finsupp.lmapDomain (ZMod 2) (ZMod 2) (Finset.image f) by
    exact LinearMap.congr_fun h c
  apply chain_ext
  intro s
  rw [push_gen, if_pos hf.injOn]
  simp [gen]

theorem support_push_of_injective [DecidableEq W] {f : V → W} (hf : Function.Injective f) (c : Ch V) :
    (push f c).support = c.support.image (Finset.image f) := by
  rw [push_of_injective hf, Finsupp.mapDomain_support_of_injective (Finset.image_injective hf)]

theorem push_apply_image [DecidableEq W] {f : V → W} (hf : Function.Injective f) (c : Ch V) (s : Finset V) :
    push f c (s.image f) = c s := by
  rw [push_of_injective hf, Finsupp.mapDomain_apply (Finset.image_injective hf)]

@[simp] theorem push_empty_coeff (f : V → W) (c : Ch V) : push f c ∅ = c ∅ := by
  suffices h : (Finsupp.lapply (∅ : Finset W)).comp (push f) = Finsupp.lapply (∅ : Finset V) by
    exact LinearMap.congr_fun h c
  apply chain_ext
  intro s
  change push f (gen s) ∅ = gen s ∅
  by_cases hs : s = ∅
  · subst s; rw [push_gen_empty]; simp [gen]
  · rw [push_gen]
    split <;> simp [gen, hs]

theorem push_gen_congr {f g : V → W} {s : Finset V} (h : Set.EqOn f g (s : Set V)) :
    push f (gen s) = push g (gen s) := by
  have hi : Set.InjOn f (s : Set V) ↔ Set.InjOn g (s : Set V) :=
    ⟨fun a ↦ a.congr h, fun a ↦ a.congr h.symm⟩
  simp only [push_gen, hi, Finset.image_congr h]

theorem push_congr_on {f g : V → W} {c : Ch V}
    (h : ∀ s ∈ c.support, Set.EqOn f g (s : Set V)) : push f c = push g c := by
  conv_lhs => rw [← sum_gen c, map_sum]
  conv_rhs => rw [← sum_gen c, map_sum]
  exact Finset.sum_congr rfl fun s hs ↦ push_gen_congr (h s hs)

end E104Chain
