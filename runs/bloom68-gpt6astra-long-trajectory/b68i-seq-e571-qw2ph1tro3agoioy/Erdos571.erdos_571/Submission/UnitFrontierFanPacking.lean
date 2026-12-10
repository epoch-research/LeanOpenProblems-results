import Submission.UnitFrontierBouquet
import Submission.ForestRestorationAssembly

/-!
# Homogeneous fan pattern and physical singleton restoration

The fan is built from the PATTERN `F`, not from its source. The consumed port
is the common nonroot `Y`; a new root `U` is joined to it. Every old nonroot
in every input receives its own fresh role. The source's stem-middle and
shared anchor are not prescribed as those restored roles.
-/

noncomputable section
open scoped Classical
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Erdos571.UnitFrontier
open SimpleGraph Finset StationaryTree TreeCut RootedPacking
open ForestRestoration

variable {I M N V : Type*}

abbrev FanRoot (I M : Type*) := Option (I × M)
abbrev FanInterior (I N : Type*) := Unit ⊕ (Σ _i : I, N)

/-- An input keeps its whole nonport root block, consuming only `none`. -/
def fanAttach (i : I) : Option M → FanRoot I M ⊕ Unit
  | none => .inr ()
  | some r => .inl (some (i,r))

theorem fanAttach_injective (i : I) : Function.Injective (fanAttach (M := M) i) := by
  rintro (_ | r) (_ | s) he <;> simp_all [fanAttach]

abbrev fanInputVertex (i : I) : Option M ⊕ N → FanRoot I M ⊕ FanInterior I N :=
  inputVertex (Ni := fun _ : I => N) (fanAttach (M := M)) i

/-- Exact relabeling of a bouquet of copies of F, followed by one new leaf. -/
def fanEquiv : (FanRoot I M ⊕ FanInterior I N) ≃
    Option (BouquetVertex I (Sum.inl none : Option M ⊕ N)) where
  toFun
    | .inl none => none
    | .inl (some (i,r)) => some (some (i, ⟨.inl (some r), by simp⟩))
    | .inr (.inl _) => some none
    | .inr (.inr ⟨i,a⟩) => some (some (i, ⟨.inr a, by simp⟩))
  invFun
    | none => .inl none
    | some none => .inr (.inl ())
    | some (some (i, ⟨.inl none, h⟩)) => False.elim (h rfl)
    | some (some (i, ⟨.inl (some r), _⟩)) => .inl (some (i,r))
    | some (some (i, ⟨.inr a, _⟩)) => .inr (.inr ⟨i,a⟩)
  left_inv := by rintro ((_ | ⟨i,r⟩) | (⟨⟩ | ⟨i,a⟩)) <;> rfl
  right_inv := by
    intro z
    rcases z with _ | z
    · rfl
    rcases z with _ | ⟨i,⟨z,hz⟩⟩
    · rfl
    rcases z with r | a
    · cases r with
      | none => exact (hz rfl).elim
      | some r => rfl
    · rfl

/-- The parent pattern, with precisely `b*a+1` nonroots and `b*m+1` roots. -/
def fanPattern (F : SimpleGraph (Option M ⊕ N)) (I : Type*) :
    SimpleGraph (FanRoot I M ⊕ FanInterior I N) :=
  (addLeaf (bouquet F (.inl none) I) none).comap fanEquiv

def fanIso (F : SimpleGraph (Option M ⊕ N)) (I : Type*) :
    fanPattern F I ≃g addLeaf (bouquet F (.inl none) I) none where
  toEquiv := fanEquiv
  map_rel_iff' := Iff.rfl

@[simp] theorem fanEquiv_input (i : I) (z : Option M ⊕ N) :
    fanEquiv (fanInputVertex i z) = some (bouquetVertex (.inl none) i z) := by
  rcases z with (_ | r) | a <;>
    simp [fanEquiv, fanInputVertex, inputVertex, coreVertex, fanAttach, bouquetVertex]

/-- Literal input-pattern inclusion into the parent. -/
def fanInputCopy (F : SimpleGraph (Option M ⊕ N)) (i : I) : Copy F (fanPattern F I) :=
  (fanIso F I).symm.toCopy.comp ((addLeafOld (bouquet F (.inl none) I) none).comp
    (bouquetCopy F (.inl none) i))

theorem fanInputCopy_apply (F : SimpleGraph (Option M ⊕ N)) (i : I) (z : Option M ⊕ N) :
    fanInputCopy F i z = fanInputVertex i z := by
  apply (fanIso F I).injective
  change fanEquiv (fanEquiv.symm (some (bouquetVertex (.inl none) i z))) =
    fanEquiv (fanInputVertex i z)
  rw [Equiv.apply_symm_apply]
  exact (fanEquiv_input i z).symm


@[simp] theorem fanInputCopy_port (F : SimpleGraph (Option M ⊕ N)) (i : I) :
    fanInputCopy F i (.inl none) = .inr (.inl ()) := by
  rw [fanInputCopy_apply]
  rfl

@[simp] theorem fanInputCopy_root (F : SimpleGraph (Option M ⊕ N)) (i : I) (r : M) :
    fanInputCopy F i (.inl (some r)) = .inl (some (i,r)) := by
  rw [fanInputCopy_apply]
  rfl

/-- Restored nonroots are fresh pattern roles, never the new root U or core Y. -/
@[simp] theorem fanInputCopy_nonroot (F : SimpleGraph (Option M ⊕ N)) (i : I) (a : N) :
    fanInputCopy F i (.inr a) = .inr (.inr ⟨i,a⟩) := by
  rw [fanInputCopy_apply]
  rfl

theorem fanPattern_tree [Fintype I] [Fintype M] [Fintype N]
    {F : SimpleGraph (Option M ⊕ N)} (hF : F.IsTree) : (fanPattern F I).IsTree :=
  (fanIso F I).isTree_iff.mpr (addLeaf_tree (bouquet_tree hF (.inl none)) none)

theorem fan_root_count [Fintype I] [Fintype M] :
    Fintype.card (FanRoot I M) = Fintype.card I * Fintype.card M + 1 := by simp [FanRoot]

theorem fan_nonroot_count [Fintype I] [Fintype N] :
    Fintype.card (FanInterior I N) = Fintype.card I * Fintype.card N + 1 := by
  simp [FanInterior, add_comm]

/-- Every parent edge is the new unit edge or an edge of a literal input. -/
theorem fan_edges (F : SimpleGraph (Option M ⊕ N)) (a b : FanRoot I M ⊕ FanInterior I N)
    (hab : (fanPattern F I).Adj a b) :
    (a = .inl none ∧ b = .inr (.inl ())) ∨
    (a = .inr (.inl ()) ∧ b = .inl none) ∨
    ∃ i, ∃ z w : Option M ⊕ N,
      fanInputVertex i z = a ∧ fanInputVertex i w = b ∧ F.Adj z w := by
  rcases a with (_ | ⟨i,r⟩) | (⟨⟩ | ⟨i,a⟩) <;>
    rcases b with (_ | ⟨j,s⟩) | (⟨⟩ | ⟨j,b⟩)
  all_goals simp only [fanPattern, SimpleGraph.comap_adj, fanEquiv, addLeaf, bouquet] at hab
  all_goals try contradiction
  · exact Or.inl ⟨rfl,rfl⟩
  · obtain ⟨rfl,h⟩ := hab
    exact Or.inr (Or.inr ⟨i,.inl (some r),.inl (some s),rfl,rfl,h⟩)
  · exact Or.inr (Or.inr ⟨i,.inl (some r),.inl none,rfl,rfl,hab⟩)
  · obtain ⟨rfl,h⟩ := hab
    exact Or.inr (Or.inr ⟨i,.inl (some r),.inr b,rfl,rfl,h⟩)
  · exact Or.inr (Or.inl ⟨rfl,rfl⟩)
  · exact Or.inr (Or.inr ⟨j,.inl none,.inl (some s),rfl,rfl,hab⟩)
  · exact Or.inr (Or.inr ⟨j,.inl none,.inr b,rfl,rfl,hab⟩)
  · obtain ⟨rfl,h⟩ := hab
    exact Or.inr (Or.inr ⟨i,.inr a,.inl (some s),rfl,rfl,h⟩)
  · exact Or.inr (Or.inr ⟨i,.inr a,.inl none,rfl,rfl,hab⟩)
  · obtain ⟨rfl,h⟩ := hab
    exact Or.inr (Or.inr ⟨i,.inr a,.inr b,rfl,rfl,h⟩)

/-- Assemble the genuine parent copy after physical selection. -/
def fanCopy {F : SimpleGraph (Option M ⊕ N)} {G : SimpleGraph V}
    (s : FanRoot I M ⊕ Unit → V) (hs : Function.Injective s)
    (he : G.Adj (s (.inl none)) (s (.inr ())))
    (c : I → Copy F G) (hc : ∀ i, HasRoots (c i) (s ∘ fanAttach i))
    (hd : InternallyDisjoint c)
    (ha : ∀ i, Disjoint (nonrootImage (c i)) (Set.range s)) : Copy (fanPattern F I) G where
  toHom := {
    toFun := assembleMap s c
    map_rel' := by
      intro a b hab
      rcases fan_edges F a b hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨i,z,w,rfl,rfl,hzw⟩
      · exact he
      · exact he.symm
      · rw [assembleMap_input s c fanAttach hc i z, assembleMap_input s c fanAttach hc i w]
        exact (c i).toHom.map_rel hzw }
  injective' := assembleMap_injective s hs c hd ha

/-- The exact homogeneous cutoff. Natural subtraction is explicit. -/
def fanThreshold (b a m u : ℕ) : ℕ := (b*a+1)*u + (b-1)*m - a + 1

theorem fanThreshold_eq_budget (b a m u : ℕ) (hb : 1 ≤ b) (hu : 1 ≤ u) :
    fanThreshold b a m u = inputBudget (1+b*a) u a (b*m+1) (m+1) := by
  have ha : a ≤ (1+b*a)*u := calc
    a ≤ b*a := by simpa using Nat.mul_le_mul_right a hb
    _ ≤ 1+b*a := by omega
    _ ≤ (1+b*a)*u := by simpa using Nat.mul_le_mul_left (1+b*a) hu
  have hm : b*m = (b-1)*m + m := by
    calc
      b*m = ((b-1)+1)*m := by rw [Nat.sub_add_cancel hb]
      _ = _ := by ring
  have he : (b*a+1)*u = (1+b*a)*u := by ring
  unfold fanThreshold inputBudget
  omega

/-- Singleton selected cores restore all `b*u` entire inputs at once. -/
theorem fan_restore [Fintype I] [Fintype M] [Fintype N]
    {F : SimpleGraph (Option M ⊕ N)} {G : SimpleGraph V} {u q : ℕ}
    (hb : 1 ≤ Fintype.card I) (hu : 1 ≤ u)
    (hq : fanThreshold (Fintype.card I) (Fintype.card N) (Fintype.card M) u ≤ q)
    (w : FanRoot I M → V) (y : Fin u → V)
    (hframe : Function.Injective (Sum.elim w y : FanRoot I M ⊕ Fin u → V))
    (hedge : ∀ j, G.Adj (w none) (y j))
    (hamp : ∀ j i, Ample F G (rootsAt (y j) (fun r => w (some (i,r)))) q) :
    Ample (fanPattern F I) G w u := by
  let s : FanRoot I M ⊕ (Fin u × Unit) → V := Sum.elim w (fun z => y z.1)
  have hs : Function.Injective s := by
    rintro (r | ⟨j,⟨⟩⟩) (r' | ⟨k,⟨⟩⟩) he
    · exact congrArg Sum.inl (Sum.inl_injective (hframe he))
    · have hh : (Sum.inl r : FanRoot I M ⊕ Fin u) = .inr k := hframe he
      cases hh
    · have hh : (Sum.inr j : FanRoot I M ⊕ Fin u) = .inl r' := hframe he
      cases hh
    · exact congrArg (fun j => Sum.inr (j,())) (Sum.inr_injective (hframe he))
  let S := univ.image s
  have hS : S.card ≤ u * Fintype.card Unit + Fintype.card (FanRoot I M) := by
    rw [card_image_of_injective _ hs, card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  have hmember (j : Fin u) (z : FanRoot I M ⊕ Unit) : frameMap s j z ∈ S := by
    cases z with
    | inl r => exact mem_image.mpr ⟨.inl r,mem_univ _,rfl⟩
    | inr a => exact mem_image.mpr ⟨.inr (j,a),mem_univ _,rfl⟩
  have hq' : inputBudget (Fintype.card Unit + ∑ _i : I, Fintype.card N) u
      (Fintype.card N) (Fintype.card (FanRoot I M)) (Fintype.card (Option M)) ≤ q := by
    simpa only [Fintype.card_unique, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id,
      fan_root_count, Fintype.card_option, Fintype.card_prod, ← fanThreshold_eq_budget _ _ _ _ hb hu] using hq
  obtain ⟨c,hc,hd,ha⟩ := select_multi_input G (fun _i : I => F) u (Fintype.card Unit)
    (Fintype.card (FanRoot I M)) S
    (fun j => frameMap s j.1 ∘ fanAttach j.2)
    (fun j => (frameMap_injective hs j.1).comp (fanAttach_injective j.2))
    (fun j r => hmember j.1 (fanAttach j.2 r)) hS
    (fun j => by
      have he : frameMap s j.1 ∘ fanAttach j.2 = rootsAt (y j.1) (fun r => w (some (j.2,r))) := by
        funext r; cases r <;> rfl
      rw [he]
      exact (hamp j.1 j.2).mono hq')
  have havoid (j : Fin u) (i : I) :
      Disjoint (nonrootImage (c (j,i))) (Set.range (frameMap s j)) := by
    apply (ha (j,i)).mono_right
    rintro z ⟨r,rfl⟩
    exact hmember j r
  let petals (j : Fin u) : Copy (fanPattern F I) G :=
    fanCopy (frameMap s j) (frameMap_injective hs j) (hedge j)
      (fun i => c (j,i)) (fun i => hc (j,i))
      (fun i k hik => hd (fun h => hik (congrArg Prod.snd h))) (havoid j)
  have hsep (j : Fin u) (i : I) (a : N) (z : FanRoot I M ⊕ (Fin u × Unit)) :
      c (j,i) (.inr a) ≠ s z := by
    intro he
    apply Set.disjoint_left.mp (ha (j,i)) ⟨a,rfl⟩
    exact mem_image.mpr ⟨z,mem_univ _,he.symm⟩
  refine ⟨petals, fun _ _ => rfl, ?_⟩
  apply (internallyDisjoint_iff _).mpr
  intro j k hjk a b he
  rcases a with ⟨⟩ | ⟨i,a⟩ <;> rcases b with ⟨⟩ | ⟨l,b⟩
  · exact hjk (Sum.inr_injective (hframe he))
  · exact hsep k l b (.inr (j,())) he.symm
  · exact hsep j i a (.inr (k,())) he
  · exact Set.disjoint_left.mp (hd (fun h => hjk (congrArg Prod.fst h))) ⟨a,rfl⟩ ⟨b,he.symm⟩

end Erdos571.UnitFrontier
