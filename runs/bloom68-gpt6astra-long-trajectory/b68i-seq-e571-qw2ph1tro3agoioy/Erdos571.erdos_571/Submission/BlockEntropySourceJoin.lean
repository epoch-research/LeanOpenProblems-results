import Submission.BlockEntropyWalk

/-!
# Literal one-vertex joins of ordinary finite trees

The vertex set is a disjoint sum, with just the second attachment vertex
removed.  Thus the two pieces have disjoint interiors and exactly one common
vertex.  The stationary factorization below is proved from the degree formula,
not assumed from the individual subtree marginals.
-/

noncomputable section
open scoped Classical

namespace Erdos571.BlockEntropy.Source
open Finset SimpleGraph StationaryTree TreeCut

variable {A B V : Type*}

/-- A fixed enumeration of a deleted-vertex type, independent of concrete
source equality instances. -/
abbrev withoutFintype {B : Type*} [Fintype B] (b : B) : Fintype (Without b) :=
  @Subtype.fintype B (fun w => w ≠ b)
    (fun w => @instDecidableNot (w = b) (Classical.propDecidable (w = b))) ‹Fintype B›

attribute [local instance 2000] withoutFintype

/-- Keep all of the first piece and all but the attachment of the second. -/
abbrev JoinVertex (A : Type*) {B : Type*} (b : B) := A ⊕ Without b

abbrev inLeft (a : A) (b : B) : A → JoinVertex A b := Sum.inl

def inRight (a : A) (b : B) (y : B) : JoinVertex A b :=
  if h : y = b then Sum.inl a else Sum.inr ⟨y, h⟩

@[simp] theorem inRight_root (a : A) (b : B) : inRight a b b = Sum.inl a := by
  simp [inRight]

@[simp] theorem inRight_other (a : A) (b : B) (y : Without b) :
    inRight a b y.val = Sum.inr y := by simp [inRight, y.property]

theorem inRight_injective (a : A) (b : B) : Function.Injective (inRight a b) := by
  intro x y h
  by_cases hx : x = b <;> by_cases hy : y = b
  · exact hx.trans hy.symm
  · simp [inRight, hx, hy] at h
  · simp [inRight, hx, hy] at h
  · simpa [inRight, hx, hy, Subtype.ext_iff] using h

/-- This is the sole overlap; there are no identified interior vertices. -/
theorem overlap_iff (a : A) (b : B) (x : A) (y : B) :
    inLeft a b x = inRight a b y ↔ x = a ∧ y = b := by
  by_cases hy : y = b <;> simp [inLeft, inRight, hy]

/-- Literal edge union at one vertex.  No extra cross edges are added. -/
def joinGraph (S : SimpleGraph A) (T : SimpleGraph B) (a : A) (b : B) :
    SimpleGraph (JoinVertex A b) where
  Adj x y := match x, y with
    | .inl x, .inl y => S.Adj x y
    | .inl x, .inr y => x = a ∧ T.Adj b y.val
    | .inr x, .inl y => y = a ∧ T.Adj x.val b
    | .inr x, .inr y => T.Adj x.val y.val
  symm := ⟨by
    intro x y h
    cases x <;> cases y
    · exact h.symm
    · exact ⟨h.1, h.2.symm⟩
    · exact ⟨h.1, h.2.symm⟩
    · exact h.symm⟩
  loopless := ⟨by intro x; cases x <;> simp⟩

@[simp] theorem join_adj_left (S : SimpleGraph A) (T : SimpleGraph B) (a : A) (b : B)
    (x y : A) : (joinGraph S T a b).Adj (inLeft a b x) (inLeft a b y) ↔ S.Adj x y := Iff.rfl

@[simp] theorem join_adj_right (S : SimpleGraph A) (T : SimpleGraph B) (a : A) (b : B)
    (x y : B) : (joinGraph S T a b).Adj (inRight a b x) (inRight a b y) ↔ T.Adj x y := by
  by_cases hx : x = b <;> by_cases hy : y = b <;>
    simp [inRight, hx, hy, joinGraph]

def leftCopy (S : SimpleGraph A) (T : SimpleGraph B) (a : A) (b : B) :
    Copy S (joinGraph S T a b) :=
  ⟨⟨inLeft a b, fun {_ _} h => h⟩, Sum.inl_injective⟩

def rightCopy (S : SimpleGraph A) (T : SimpleGraph B) (a : A) (b : B) :
    Copy T (joinGraph S T a b) :=
  ⟨⟨inRight a b, fun {_ _} h => (join_adj_right S T a b _ _).mpr h⟩,
    inRight_injective a b⟩

section Degrees
variable [Fintype A] [Fintype B]

theorem degree_left (S : SimpleGraph A) (T : SimpleGraph B) (a : A) (b : B) (x : A) :
    (joinGraph S T a b).degree (Sum.inl x) = S.degree x + if x = a then T.degree b else 0 := by
  rw [degree_eq_sum, Fintype.sum_sum_type, degree_eq_sum]
  simp only [joinGraph]
  congr 1
  by_cases hx : x = a
  · rw [if_pos hx, degree_eq_sum, Fintype.sum_eq_add_sum_subtype_ne _ b]
    simp [hx]
  · simp [hx]

theorem degree_right (S : SimpleGraph A) (T : SimpleGraph B) (a : A) (b : B)
    (y : Without b) : (joinGraph S T a b).degree (Sum.inr y) = T.degree y.val := by
  rw [degree_eq_sum, Fintype.sum_sum_type, degree_eq_sum,
    Fintype.sum_eq_add_sum_subtype_ne (fun x => if T.Adj y.val x then 1 else 0) b]
  simp only [joinGraph]
  congr 1
  by_cases he : T.Adj y.val b <;> simp [he]

theorem sum_degrees_join (S : SimpleGraph A) (T : SimpleGraph B) (a : A) (b : B) :
    (∑ v, (joinGraph S T a b).degree v) = (∑ x, S.degree x) + ∑ y, T.degree y := by
  rw [Fintype.sum_sum_type]
  simp_rw [degree_left, degree_right]
  rw [Finset.sum_add_distrib, Fintype.sum_eq_add_sum_subtype_ne (fun y => T.degree y) b]
  simp only [Finset.sum_ite_eq', mem_univ, if_true]
  simp only [add_assoc]

/-- Gluing trees at one vertex really constructs an ordinary Mathlib tree. -/
theorem join_isTree {S : SimpleGraph A} {T : SimpleGraph B} (hS : S.IsTree) (hT : T.IsTree)
    (a : A) (b : B) : (joinGraph S T a b).IsTree := by
  have hc : (joinGraph S T a b).Connected := by
    apply (connected_iff_exists_forall_reachable _).mpr
    refine ⟨Sum.inl a, ?_⟩
    intro x
    cases x with
    | inl x => exact (hS.connected a x).map (leftCopy S T a b).toHom
    | inr y =>
      have h := (hT.connected b y.val).map (rightCopy S T a b).toHom
      change (joinGraph S T a b).Reachable (inRight a b b) (inRight a b y.val) at h
      simpa only [inRight_root, inRight_other] using h
  apply isTree_iff_connected_and_card.mpr
  refine ⟨hc, ?_⟩
  have hd := sum_degrees_join S T a b
  rw [(joinGraph S T a b).sum_degrees_eq_twice_card_edges,
    S.sum_degrees_eq_twice_card_edges, T.sum_degrees_eq_twice_card_edges] at hd
  have hs := hS.card_edgeFinset
  have ht := hT.card_edgeFinset
  have hb := card_without_add_one b
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card]
  simp only [Fintype.card_sum]
  omega

end Degrees

/-- Restrict an assignment to both pieces, retaining both overlap coordinates. -/
def restrictJoin (a : A) (b : B) (φ : JoinVertex A b → V) : (A → V) × (B → V) :=
  (φ ∘ inLeft a b, φ ∘ inRight a b)

/-- Reconstruction is only used for pairs agreeing at the shared vertex. -/
def assemble (b : B) (x : A → V) (y : B → V) : JoinVertex A b → V :=
  Sum.elim x (fun w => y w.val)

@[simp] theorem assemble_left (a : A) (b : B) (x : A → V) (y : B → V) :
    assemble b x y ∘ inLeft a b = x := rfl

theorem assemble_right (a : A) (b : B) (x : A → V) (y : B → V) (h : x a = y b) :
    assemble b x y ∘ inRight a b = y := by
  funext w
  by_cases hw : w = b <;> simp [Function.comp_def, inRight, assemble, hw, h]

theorem restrictJoin_injective (a : A) (b : B) : Function.Injective (restrictJoin (V := V) a b) := by
  intro φ ψ h
  have hl := congrArg Prod.fst h
  have hr := congrArg Prod.snd h
  funext w
  cases w with
  | inl x => exact congrFun hl x
  | inr y => simpa only [restrictJoin, Function.comp_apply, inRight_other] using congrFun hr y.val

theorem restrictJoin_compatible (a : A) (b : B) (φ : JoinVertex A b → V) :
    (restrictJoin a b φ).1 a = (restrictJoin a b φ).2 b := by
  simp [restrictJoin, inLeft]

theorem restrictJoin_eq_iff (a : A) (b : B) (φ : JoinVertex A b → V)
    (x : A → V) (y : B → V) (h : x a = y b) :
    restrictJoin a b φ = (x,y) ↔ φ = assemble b x y := by
  have hr : restrictJoin a b (assemble b x y) = (x,y) := by
    exact Prod.ext rfl (assemble_right a b x y h)
  rw [← hr]
  exact (restrictJoin_injective a b).eq_iff

section Weight
variable [Fintype A] [Fintype B] [Fintype V] [Nonempty V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem isHom_join (S : SimpleGraph A) (T : SimpleGraph B) (a : A) (b : B)
    (φ : JoinVertex A b → V) :
    IsHom G (joinGraph S T a b) φ ↔
      IsHom G S (φ ∘ inLeft a b) ∧ IsHom G T (φ ∘ inRight a b) := by
  constructor
  · intro h
    exact ⟨fun {_ _} he => h ((leftCopy S T a b).toHom.map_rel he),
      fun {_ _} he => h ((rightCopy S T a b).toHom.map_rel he)⟩
  · rintro ⟨hs, ht⟩ x y h
    cases x with
    | inl x =>
      cases y with
      | inl y => exact hs h
      | inr y =>
        obtain ⟨rfl, he⟩ := h
        simpa only [Function.comp_apply, inRight_root, inRight_other] using ht he
    | inr x =>
      cases y with
      | inl y =>
        obtain ⟨rfl, he⟩ := h
        simpa only [Function.comp_apply, inRight_root, inRight_other] using ht he
      | inr y =>
        simpa only [Function.comp_apply, inRight_other] using ht h

/-- The exact exponent correction at the sole common vertex. -/
theorem degreeProduct_join (hG : ∀ v, 0 < G.degree v)
    (S : SimpleGraph A) (T : SimpleGraph B) (a : A) (b : B) (φ : JoinVertex A b → V) :
    degreeProduct G (joinGraph S T a b) φ =
      degreeProduct G S (φ ∘ inLeft a b) * degreeProduct G T (φ ∘ inRight a b) /
        (G.degree (φ (Sum.inl a)) : ℝ) := by
  have hn (v : V) : (G.degree v : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt (hG v)
  unfold degreeProduct
  rw [Fintype.prod_sum_type]
  simp_rw [degree_left, degree_right]
  have hp (x : A) :
      (G.degree (φ (Sum.inl x)) : ℝ) ^
        (1 - ((S.degree x + if x = a then T.degree b else 0 : ℕ) : ℤ)) =
      (G.degree (φ (inLeft a b x)) : ℝ) ^ (1 - (S.degree x : ℤ)) *
        (if x = a then (G.degree (φ (Sum.inl a)) : ℝ) ^ (-(T.degree b : ℤ)) else 1) := by
    by_cases hx : x = a
    · subst x
      simp only [if_true, Nat.cast_add, degree_eq_natCard, inLeft]
      rw [← zpow_add₀ (by simpa only [degree_eq_natCard] using hn (φ (Sum.inl a)))]
      congr 1
      omega
    · simp [hx, degree_eq_natCard, inLeft]
  simp_rw [hp]
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_ite_eq', mem_univ, if_true]
  rw [Fintype.prod_eq_mul_prod_subtype_ne
    (fun y => (G.degree ((φ ∘ inRight a b) y) : ℝ) ^ (1 - (T.degree y : ℤ))) b]
  simp only [degree_eq_natCard, Function.comp_apply, inRight_root, inRight_other]
  have hz : (G.degree (φ (Sum.inl a)) : ℝ) ^ (-(T.degree b : ℤ)) =
      (G.degree (φ (Sum.inl a)) : ℝ) ^ (1 - (T.degree b : ℤ)) /
        (G.degree (φ (Sum.inl a)) : ℝ) := by
    calc
      _ = (G.degree (φ (Sum.inl a)) : ℝ) ^ ((1 - (T.degree b : ℤ)) - 1) := by congr 1; omega
      _ = _ := by rw [zpow_sub₀ (hn _), zpow_one]
  simp only [degree_eq_natCard] at hz
  rw [hz]
  simp only [inLeft, Function.comp_apply]
  ring

/-- Full stationary atoms factor, with the stationary overlap divided out. -/
theorem weight_join (hG : ∀ v, 0 < G.degree v)
    (S : SimpleGraph A) (T : SimpleGraph B) (a : A) (b : B) (φ : JoinVertex A b → V) :
    weight G (joinGraph S T a b) φ =
      weight G S (φ ∘ inLeft a b) * weight G T (φ ∘ inRight a b) /
        pi G (φ (Sum.inl a)) := by
  unfold weight
  rw [isHom_join, degreeProduct_join G hG]
  by_cases hs : IsHom G S (φ ∘ inLeft a b) <;>
    by_cases ht : IsHom G T (φ ∘ inRight a b) <;> simp only [hs, ht, and_self, if_true, if_false,
      false_and, and_false, zero_mul, mul_zero, zero_div]
  rw [StationaryTree.pi]
  field_simp [ne_of_gt (volume_pos G hG)]

end Weight
end Erdos571.BlockEntropy.Source
