import FormalConjecturesUtil

/-! Keyed portal selection and load bounds. -/

namespace Erdos184.Portal

open Finset Function

variable {J K E W V : Type*} [Fintype J]

/-- A pool for each request key; pools need not be disjoint here. -/
theorem select_per_key [DecidableEq K] (key : J → K) (pool : K → Finset E)
    (cap : ∀ k, Fintype.card {j // key j = k} ≤ (pool k).card) :
    ∃ g : J → E, (∀ j, g j ∈ pool (key j)) ∧
      (∀ ⦃j j'⦄, key j = key j' → g j = g j' → j = j') := by
  classical
  choose f hf using fun k ↦ Function.Embedding.exists_of_card_le_finset (cap k)
  let g (j : J) : E := f (key j) ⟨j, rfl⟩
  have transport (j : J) (k : K) (h : key j = k) : g j = f k ⟨j, h⟩ := by
    subst k
    rfl
  refine ⟨g, fun j ↦ hf _ ⟨⟨j, rfl⟩, rfl⟩, ?_⟩
  intro j j' hk hg
  rw [transport j' (key j) hk.symm] at hg
  exact congrArg Subtype.val ((f (key j)).injective hg)

/-- Choose different portals under two independent fiber witnesses (path id and old edge). -/
theorem select_portals {n : ℕ} (key : J → K) (pool : K → Finset E)
    (pid : J → Fin n) (w : J → W) (mono : K → Finset W)
    (hpid : ∀ ⦃j j'⦄, key j = key j' → pid j = pid j' → j = j')
    (hw : ∀ j, w j ∈ mono (key j))
    (hwi : ∀ ⦃j j'⦄, key j = key j' → w j = w j' → j = j')
    (hcap : ∀ k, min n (mono k).card ≤ (pool k).card)
    (key_of_mem : ∀ ⦃k l e⦄, e ∈ pool k → e ∈ pool l → k = l) :
    ∃ g : J ↪ E, ∀ j, g j ∈ pool (key j) := by
  classical
  obtain ⟨g, hg, hi⟩ := select_per_key key pool (fun k ↦ by
    refine (le_min ?_ ?_).trans (hcap k)
    · simpa only [Fintype.card_fin] using Fintype.card_le_of_injective
        (fun x : {j // key j = k} ↦ pid x.val)
        (fun a b hab ↦ Subtype.ext (hpid (a.property.trans b.property.symm) hab))
    · let f (x : {j // key j = k}) : ↥(mono k) := ⟨w x.val, by simpa only [x.property] using hw x.val⟩
      simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f
        (fun a b hab ↦ Subtype.ext (hwi (a.property.trans b.property.symm) (congrArg Subtype.val hab))))
  exact ⟨⟨g, fun _ _ he ↦ hi (key_of_mem (hg _) (he ▸ hg _)) he⟩, hg⟩

open scoped Classical in
/-- A pool incidence budget is inherited by requests (only within-key injection is used). -/
theorem selected_load_le [Fintype K] (key : J → K) (pool : K → Finset E)
    (g : J → E) (hg : ∀ j, g j ∈ pool (key j))
    (hi : ∀ ⦃j j'⦄, key j = key j' → g j = g j' → j = j')
    (touch : V → E → Prop) (v : V) :
    (univ.filter (fun j ↦ touch v (g j))).card ≤ ∑ k, ((pool k).filter (touch v)).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := key) (t := univ) (by simp)]
  apply Finset.sum_le_sum
  intro k _
  apply Finset.card_le_card_of_injOn g
  · intro j hj
    obtain ⟨ht, hkey⟩ : touch v (g j) ∧ key j = k := by simpa using hj
    exact mem_filter.mpr ⟨hkey ▸ hg j, ht⟩
  · intro a ha b hb hab
    exact hi ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) hab

end Erdos184.Portal
