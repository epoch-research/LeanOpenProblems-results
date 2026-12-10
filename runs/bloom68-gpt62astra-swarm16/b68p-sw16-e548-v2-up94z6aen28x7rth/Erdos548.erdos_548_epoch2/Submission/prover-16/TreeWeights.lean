import Submission.Power

/-! Leaf recurrences for tree homomorphism sums. -/
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open scoped BigOperators Classical
open Finset MvPowerSeries SimpleGraph

namespace Series548
universe u v
variable {A : Type u} {V : Type v} [Fintype A] [Fintype V]

abbrev Rest (x : A) := (({x}ᶜ : Set A) : Type u)
abbrev Del (T : SimpleGraph A) (x : A) : SimpleGraph (Rest x) := T.induce {x}ᶜ

def restrictHom {T : SimpleGraph A} {G : SimpleGraph V} (f : T →g G) (x : A) : Del T x →g G :=
  ⟨fun a ↦ f a.1, fun hab ↦ f.map_rel' (SimpleGraph.induce_adj.mp hab)⟩

def leafEquiv {T : SimpleGraph A} (G : SimpleGraph V) {v p : A} (hvp : T.Adj v p)
    (hu : ∀ a, T.Adj v a → a=p) :
    (T →g G) ≃ Σ f : Del T v →g G, G.neighborSet (f ⟨p,hvp.ne.symm⟩) where
  toFun f := ⟨restrictHom f v, f v, f.map_rel' hvp.symm⟩
  invFun s := {
    toFun a := if ha : a=v then s.2.val else s.1 ⟨a,ha⟩
    map_rel' := by
      intro a b hab
      by_cases ha : a=v
      · subst a
        obtain rfl := hu b hab
        simpa [hvp.ne.symm] using s.2.property.symm
      by_cases hb : b=v
      · subst b
        obtain rfl := hu a hab.symm
        change G.Adj (if h : a=v then _ else s.1 ⟨a,h⟩) (if h : v=v then s.2.1 else _)
        simp only [dif_pos, dif_neg hvp.ne.symm]
        exact s.2.property
      simpa [ha,hb] using s.1.map_rel' (show (Del T v).Adj ⟨a,ha⟩ ⟨b,hb⟩ from hab) }
  left_inv f := by ext a; by_cases ha : a=v <;> simp [ha,restrictHom]
  right_inv := by
    rintro ⟨f,w⟩
    apply Sigma.ext
    · ext a
      have ha : (a:A) ≠ v := a.property
      simp [restrictHom,ha]
    · apply (Subtype.heq_iff_coe_eq ?_).mpr
      · simp
      · intro x
        simp [restrictHom,hvp.ne.symm]


/-- Independent weights at the tree nodes, summed over all edge-respecting maps. -/
def weight {B : Type*} [Fintype B] (g : B → V) (W : B → V → PS V) : PS V :=
  ∏ a, W a (g a)

def mass (T : SimpleGraph A) (G : SimpleGraph V) (W : A → V → PS V) : PS V :=
  ∑ f : T →g G, weight f W

theorem weight_leaf {T : SimpleGraph A} {G : SimpleGraph V} (v : A) (f : T →g G)
    (W : A → V → PS V) :
    weight f W = W v (f v) * weight (restrictHom f v) (fun a x ↦ W a.val x) := by
  unfold weight
  rw [Fintype.prod_eq_mul_prod_compl v]
  congr 1
  exact Finset.prod_subtype _ (by simp) _

theorem mass_leaf {T : SimpleGraph A} {G : SimpleGraph V} {v p : A} (hvp : T.Adj v p)
    (hu : ∀a,T.Adj v a → a=p) (W : A → V → PS V) :
    mass T G W = ∑ f : Del T v →g G,
      weight f (fun a x ↦ W a.val x) * ∑ u ∈ G.neighborFinset (f ⟨p,hvp.ne.symm⟩), W v u := by
  let e := leafEquiv G hvp hu
  calc mass T G W = ∑ s : (Σ f : Del T v →g G, G.neighborSet (f ⟨p,hvp.ne.symm⟩)),
      weight s.1 (fun a x ↦ W a.val x) * W v s.2.val := by
        apply Fintype.sum_equiv e
        intro f
        change weight f W = weight (restrictHom f v) _ * W v (f v)
        rw [weight_leaf v, mul_comm]
       _ = _ := by
        rw [Fintype.sum_sigma]
        apply sum_congr rfl fun f _ ↦ ?_
        dsimp only
        rw [← mul_sum]
        congr 1
        exact (Finset.sum_subtype _ (by simp) _).symm

/-- Number of additional slots on each node; when the node is root, include its parent slot. -/
def nodeWeight (G : SimpleGraph V) (d : A → ℕ) (a : A) (z : V) : PS V :=
  X z * skips G z ^ d a

def deg0 (T : SimpleGraph A) (a : A) := (T.neighborSet a).ncard
lemma deg0_eq (T : SimpleGraph A) (a : A) [Fintype (T.neighborSet a)] : deg0 T a = T.degree a := by
  rw [deg0, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, T.card_neighborSet_eq_degree]

abbrev dUn (T : SimpleGraph A) (x : A) := deg0 T x - 1
abbrev dRt (T : SimpleGraph A) (r x : A) := deg0 T x - if x=r then 0 else 1


theorem deg_leaf {T : SimpleGraph A} {v p : A} (hvp : T.Adj v p)
    (hu : ∀ a, T.Adj v a → a=p) (a : Rest v) :
    T.degree a.val = (Del T v).degree a + if a.val=p then 1 else 0 := by
  have hx := map_neighborFinset_induce (G := T) (s := ({v}ᶜ : Set A)) a
  have he : T.neighborFinset a.val ∩ ({v}ᶜ : Set A).toFinset = (T.neighborFinset a.val).erase v := by
    ext; simp [and_comm]
  rw [he] at hx
  have hcard := congrArg Finset.card hx
  simp only [card_map, T.card_neighborFinset_eq_degree] at hcard
  rw [(Del T v).card_neighborFinset_eq_degree] at hcard
  have hm : v ∈ T.neighborFinset a.val ↔ a.val = p := by
    rw [mem_neighborFinset]
    constructor
    · intro h; exact hu _ h.symm
    · intro h; exact h ▸ hvp.symm
  split_ifs with h
  · have hh := card_erase_add_one (hm.mpr h)
    rw [T.card_neighborFinset_eq_degree] at hh
    omega
  · rw [erase_eq_of_notMem (mt hm.mp h), T.card_neighborFinset_eq_degree] at hcard
    omega

theorem deg0_leaf {T : SimpleGraph A} {v p : A} (hvp : T.Adj v p)
    (hu : ∀ a, T.Adj v a → a=p) (a : Rest v) :
    deg0 T a.val = deg0 (Del T v) a + if a.val=p then 1 else 0 := by
  simpa only [deg0_eq] using deg_leaf hvp hu a

end Series548
