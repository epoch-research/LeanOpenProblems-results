import Submission.CFSRouteLift
import Submission.CFSPortalDefs

/-! # Assembly of routing resources in the dense regime

Choose a small cut-dense partition and one reservoir in each part. The union of the
reservoirs is small enough that further vertices can be set aside to balance all
cluster pairs. The reservoir routing condition is hereditary in this enlarged
exceptional set.
-/

namespace Erdos184.CFS
open SimpleGraph EG184 Filter

universe u

/-- Asymptotic size budget for the union of the cluster reservoirs. -/
private theorem union_budget : ∀ᶠ n : ℕ in atTop,
    4 * (n : ℝ) ^ (5 / 1000 + 8 / 9 : ℝ) ≤ (n : ℝ) ^ (92 / 100 : ℝ) := by
  let a : ℝ := 5 / 1000 + 8 / 9
  let b : ℝ := 92 / 100
  have hab : 0 < b - a := by norm_num [a,b]
  have hbig := ((tendsto_rpow_atTop hab).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 4
  filter_upwards [hbig, eventually_ge_atTop (1 : ℕ)] with n hn h1
  change 4 ≤ (n : ℝ) ^ (b - a) at hn
  have hpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  calc
    4 * (n : ℝ) ^ a ≤ (n : ℝ) ^ (b - a) * (n : ℝ) ^ a := by gcongr
    _ = (n : ℝ) ^ b := by rw [← Real.rpow_add hpos, sub_add_cancel]

/-- Incidence bound for the sparse intercluster pairs after stripping. -/
abbrev CleanPairs {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {k : ℕ} (bad : Finset V) (cl : V → Fin k) : Prop :=
  ∀ i j v, ⌈(Fintype.card V : ℝ) ^ (7 / 10 : ℝ)⌉₊ *
    ((portalPairs G bad cl i j).filter (fun z ↦ z.1 = v ∨ z.2 = v)).card ≤
    (portalPairs G bad cl i j).card

/-- Capacity comparison of the five-colour sample. -/
abbrev PortalBounds {V : Type*} [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (bad : Finset V) (col : V → Fin 5) (cl : V → Fin k) : Prop :=
  (∀ a, 100 * (monoPairs G bad col cl a).card ≤ 5 * (portalPairs G bad cl a.2.1 a.2.2).card) ∧
   ∀ a, 7 * (portalPairs G bad cl a.2.1 a.2.2).card ≤ 100 * (portalOptions G bad col cl a).card

/-- The data consumed by the dense routing construction. -/
def DenseResources {V : Type*} [Fintype V] (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∃ (k : ℕ) (cl : V → Fin k) (col : V → Fin 5) (bad : Finset V) (U : Fin k → Finset V)
      (wCap eCap lCap : Fin k → ℕ) (R : ℕ),
    (bad.card : ℝ) ≤ (n : ℝ) ^ (99 / 100 : ℝ) ∧ Nonempty (PortalSpace G bad col cl R) ∧
    LocalSupply G bad cl U wCap eCap lCap ∧
    (∀ i, U i ⊆ bad) ∧ (∀ i v, v ∈ U i → cl v = i) ∧
    (∀ i, 2 * (12 + R) ≤ wCap i) ∧ (∀ i, 12 * n * lCap i ≤ eCap i)

open scoped Classical in
theorem resources_of_primitives
    (hpart : ∃ N : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      N ≤ Fintype.card V → (∀ v : V, (Fintype.card V : ℝ) ^ (999 / 1000 : ℝ) ≤ G.degree v) →
      ∃ (k : ℕ) (cl : V → Fin k), (k : ℝ) ≤ (Fintype.card V : ℝ) ^ (5 / 1000 : ℝ) ∧
        ∀ i, (Fintype.card V : ℝ) ^ (99 / 100 : ℝ) ≤ (Fintype.card {v : V // cl v = i} : ℝ) ∧
          ∀ X : Finset {v : V // cl v = i}, X.card * Xᶜ.card ≤
            ⌈(Fintype.card V : ℝ) ^ (1 / 50 : ℝ)⌉₊ * ((G.induce {v | cl v = i}).interedges Xᶜ X).card)
    (hroute : ∀ᶠ n : ℕ in atTop, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      (n : ℝ) ^ (99 / 100 : ℝ) ≤ (Fintype.card V : ℝ) → Fintype.card V ≤ n →
      (∀ X : Finset V, X.card * Xᶜ.card ≤ powerD n * (G.interedges Xᶜ X).card) →
      ∃ S : Finset V, (S.card : ℝ) ≤ 4 * (Fintype.card V : ℝ) ^ (8/9 : ℝ) ∧
        CoreRoute G S (2*(12+portalR n)) (12*n*routeLength n) (routeLength n))
    (hstrip : ∃ N : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      {k : ℕ} (cl : V → Fin k), N ≤ Fintype.card V →
      (k : ℝ) ≤ (Fintype.card V : ℝ) ^ (5/1000 : ℝ) → ∀ U0 : Finset V,
      (U0.card : ℝ) ≤ (Fintype.card V : ℝ) ^ (92/100 : ℝ) →
      ∃ bad : Finset V, U0 ⊆ bad ∧ (bad.card : ℝ) ≤ (Fintype.card V : ℝ) ^ (99/100 : ℝ) ∧
        CleanPairs G bad cl)
    (hcolors : ∃ N : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      {k : ℕ} (cl : V → Fin k), N ≤ Fintype.card V →
      (k : ℝ) ≤ (Fintype.card V : ℝ) ^ (5/1000 : ℝ) → ∀ bad : Finset V,
      CleanPairs G bad cl → ∃ col : V → Fin 5, PortalBounds G bad col cl)
    (hspace : ∃ N : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      {k : ℕ} (cl : V → Fin k), N ≤ Fintype.card V →
      (k : ℝ) ≤ (Fintype.card V : ℝ) ^ (5/1000 : ℝ) → ∀ bad col,
      CleanPairs G bad cl → PortalBounds G bad col cl → Nonempty (PortalSpace G bad col cl (portalR (Fintype.card V)))) :
    ∀ᶠ n : ℕ in atTop, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      Fintype.card V = n → (∀ v, (n : ℝ) ^ (999/1000 : ℝ) ≤ G.degree v) → DenseResources G n := by
  classical
  obtain ⟨N1, hp⟩ := hpart
  obtain ⟨N2, hs⟩ := hstrip
  obtain ⟨N3, hc⟩ := hcolors
  obtain ⟨N4, hSpace⟩ := hspace
  filter_upwards [eventually_ge_atTop N1, eventually_ge_atTop N2,
    eventually_ge_atTop N3, eventually_ge_atTop N4, eventually_ge_atTop (1 : ℕ), hroute,
    union_budget] with n hn1 hn2 hn3 hn4 hn0 hR hbudget
  intro V _ _ G hn hdeg
  subst n
  let n := Fintype.card V
  obtain ⟨k, cl, hk, hclus⟩ := hp G hn1 hdeg
  have has (i : Fin k) : ∃ S : Finset {v : V // cl v = i},
      (S.card : ℝ) ≤ 4 * (Fintype.card {v : V // cl v = i} : ℝ) ^ (8/9 : ℝ) ∧
      CoreRoute (G.induce {v | cl v = i}) S (2*(12+portalR n)) (12*n*routeLength n) (routeLength n) := by
    apply hR _ (hclus i).1 (Fintype.card_subtype_le _)
    intro X
    rw [powerD, show (2 / 100 : ℝ) = 1 / 50 by norm_num]
    convert! (hclus i).2 X using 5
  choose S hSz hGood using has
  let U := fun i ↦ ambientPart cl i (S i)
  let T := Finset.univ.biUnion U
  have hUn (i : Fin k) : ((U i).card : ℝ) ≤ 4 * (n : ℝ) ^ (8/9 : ℝ) := by
    rw [show (U i).card = (S i).card from card_ambientPart ..]
    refine (hSz i).trans ?_
    gcongr
    exact_mod_cast Fintype.card_subtype_le (α := V) (fun v : V ↦ cl v = i)
  have hp0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by dsimp [n]; omega)
  have hT : (T.card : ℝ) ≤ (n : ℝ) ^ (92/100 : ℝ) := by
    calc
      (T.card : ℝ) ≤ ∑ i : Fin k, ((U i).card : ℝ) := by
        exact_mod_cast (Finset.card_biUnion_le (s := Finset.univ) (t := U))
      _ ≤ ∑ _i : Fin k, 4 * (n : ℝ) ^ (8/9 : ℝ) := Finset.sum_le_sum fun i _ ↦ hUn i
      _ = (k : ℝ) * (4 * (n : ℝ) ^ (8/9 : ℝ)) := by simp
      _ ≤ (n : ℝ) ^ (5/1000 : ℝ) * (4 * (n : ℝ) ^ (8/9 : ℝ)) := by gcongr
      _ = 4 * (n : ℝ) ^ (5/1000 + 8/9 : ℝ) := by rw [Real.rpow_add hp0]; ring
      _ ≤ _ := hbudget
  obtain ⟨bad, hTb, hbn, hcl⟩ := hs G cl hn2 hk T hT
  obtain ⟨col,hbound⟩ := hc G cl hn3 hk bad hcl
  have hsp := hSpace G cl hn4 hk bad col hcl hbound
  have hUb : ∀ i, U i ⊆ bad := fun i v hv ↦ hTb (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hv⟩)
  refine ⟨k, cl, col, bad, U, fun _ ↦ 2*(12+portalR n), fun _ ↦ 12*n*routeLength n,
    fun _ ↦ routeLength n, portalR n, hbn, hsp, ?_, hUb, ?_, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  · exact localSupply_of_fibres G cl S bad _ _ _ hUb hGood
  · exact fun i v hv ↦ cl_eq_of_mem_ambientPart cl i (S i) hv

end Erdos184.CFS
