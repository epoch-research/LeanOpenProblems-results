import FormalConjecturesUtil

/-! Partition lemmas for the infinite edge Folkman construction. -/
namespace Erdos595Partition
open Function Set

inductive HullTerm : Type
  | base : HullTerm
  | node (h : ℕ → ℕ) (child : ℕ → HullTerm) : HullTerm

def Role := Set HullTerm

private noncomputable def newWitness (c : Role → Role → ℕ) (a : ℕ → Role) (h : ℕ → ℕ) : Role := by
  classical
  exact if H : ∃ (y : Role), ∀ n, a n ≠ y ∧ c (a n) y = h n then H.choose else show Role from (∅ : Set HullTerm)

private theorem newWitness_spec (c : Role → Role → ℕ) (a : ℕ → Role) (h : ℕ → ℕ)
    (H : ∃ y, ∀ n, a n ≠ y ∧ c (a n) y = h n) (n : ℕ) :
    a n ≠ newWitness c a h ∧ c (a n) (newWitness c a h) = h n := by
  classical
  unfold newWitness
  rw [dif_pos H]
  exact H.choose_spec n

private noncomputable def termEval (c : Role → Role → ℕ) : HullTerm → Role
  | .base => (∅ : Set HullTerm)
  | .node h child => newWitness c (fun n ↦ termEval c (child n)) h

theorem triangle_unordered (c : Role → Role → ℕ) :
    ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ c x y = c x z ∧ c x z = c y z := by
  classical
  let e := termEval c
  obtain ⟨b, hb⟩ : ∃ b, ∀ t, e t ≠ b := by
    have hh : ¬ Surjective e := cantor_surjective e
    simpa only [Surjective, not_forall, not_exists] using hh
  let f (n : ℕ) : HullTerm := if H : ∃ t, c (e t) b = n then H.choose else .base
  let h (n : ℕ) := c (e (f n)) b
  let t := HullTerm.node h f
  let k := c (e t) b
  have hcol : h k = k := by
    have H : ∃ t', c (e t') b = k := ⟨t, rfl⟩
    simpa [h, f, dif_pos H] using H.choose_spec
  have hW := newWitness_spec c (fun n ↦ e (f n)) h ⟨b, fun n ↦ ⟨hb _, rfl⟩⟩ k
  change e (f k) ≠ e t ∧ c (e (f k)) (e t) = h k at hW
  exact ⟨e (f k), e t, b, hW.1, hb _, hb _, hW.2, hcol⟩

theorem role_triangle [LinearOrder Role] (d : Role → Role → ℕ) :
    ∃ i j k : Role, i < j ∧ j < k ∧ d i j = d i k ∧ d i k = d j k := by
  let c (x y : Role) := d (min x y) (max x y)
  obtain ⟨x,y,z,nxy,nxz,nyz,h₁,h₂⟩ := triangle_unordered c
  dsimp only [c] at h₁ h₂
  rcases lt_or_gt_of_ne nxy with hxy|hyx <;>
    rcases lt_or_gt_of_ne nxz with hxz|hzx <;>
      rcases lt_or_gt_of_ne nyz with hyz|hzy <;>
        first | solve | exact (False.elim (lt_asymm hxy (lt_trans hyz hzx)))
                      | exact (False.elim (lt_asymm hyx (lt_trans hxz hzy)))
                      | refine ⟨x,y,z,hxy,hyz,?_,?_⟩ <;> grind
                      | refine ⟨x,z,y,hxz,hzy,?_,?_⟩ <;> grind
                      | refine ⟨y,x,z,hyx,hxz,?_,?_⟩ <;> grind
                      | refine ⟨y,z,x,hyz,hzx,?_,?_⟩ <;> grind
                      | refine ⟨z,x,y,hzx,hxy,?_,?_⟩ <;> grind
                      | refine ⟨z,y,x,hzy,hyx,?_,?_⟩ <;> grind

def Index (A : Type*) := Set (Set A)

theorem shift_agree {A : Type*} [LinearOrder (Index A)]
    (c : (a b : Index A) → a < b → A) :
    ∃ (a b d : Index A) (hab : a < b) (hbd : b < d), c a b hab = c b d hbd := by
  classical
  let s (j : Index A) : Set A := {val | ∃ (i : Index A) (h : i < j), c i j h = val}
  obtain ⟨i,j,e,n⟩ : ∃ i j, s i = s j ∧ i ≠ j := by
    have hh : ¬ Injective s := cantor_injective s
    simpa only [Injective, not_forall, exists_prop] using hh
  wlog hij : i < j generalizing i j
  · exact this j i e.symm n.symm (lt_of_le_of_ne (le_of_not_gt hij) n.symm)
  have hj : c i j hij ∈ s j := ⟨i,hij,rfl⟩
  rw [←e] at hj
  obtain ⟨k,hki,eq⟩ := hj
  exact ⟨k,i,j,hki,hij,eq⟩

abbrev Matrix := Role → Role → ℕ
abbrev Coord := Index Matrix

theorem unavoidable_matrix [LinearOrder Role] [LinearOrder Coord]
    (h : (a b : Coord) → a < b → Matrix) :
    ∃ (a b d : Coord) (ab : a < b) (bd : b < d) (i j k : Role),
      i < j ∧ j < k ∧ h a b ab i j = h a b ab i k ∧ h a b ab i k = h b d bd j k := by
  obtain ⟨a,b,d,ab,bd,e⟩ := shift_agree h
  obtain ⟨i,j,k,ij,jk,h₁,h₂⟩ := role_triangle (h a b ab)
  exact ⟨a,b,d,ab,bd,i,j,k,ij,jk,h₁,h₂.trans (congrFun (congrFun e j) k)⟩

end Erdos595Partition
