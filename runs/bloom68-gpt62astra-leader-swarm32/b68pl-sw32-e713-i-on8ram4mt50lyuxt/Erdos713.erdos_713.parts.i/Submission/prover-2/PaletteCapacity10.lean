import Mathlib

/-! Capacitated packing of palettes with individually scarce tokens. -/

namespace Erdos713.PaletteCapacity

open Finset
open scoped Classical

variable {A I V : Type*}

noncomputable def load (use : A → Finset V) (s : Finset A) (v : V) : ℕ :=
  (s.filter (fun a ↦ v ∈ use a)).card

@[simp] theorem load_empty (use : A → Finset V) (v : V) : load use ∅ v = 0 := by
  simp [load]

theorem load_insert (use : A → Finset V) (s : Finset A) (a : A) (ha : a ∉ s) (v : V) :
    load use (insert a s) v = load use s v + if v ∈ use a then 1 else 0 := by
  by_cases hv : v ∈ use a
  · simp [load, filter_insert, hv, ha]
  · simp [load, filter_insert, hv]

/-- Pick at most one offered item per index, meeting every token capacity. At any index
    left unrepresented, every offered item uses a token at capacity. -/
theorem exists_allocation (pool : Finset A) (index : A → I) (use : A → Finset V)
    (cap : V → ℕ) :
    ∃ s ⊆ pool, Set.InjOn index (↑s : Set A) ∧ (∀ v, load use s v ≤ cap v) ∧
      ∀ a ∈ pool, index a ∉ s.image index → ∃ v ∈ use a, load use s v = cap v := by
  classical
  let ok (t : Finset A) := Set.InjOn index (↑t : Set A) ∧ ∀ v, load use t v ≤ cap v
  let fam := pool.powerset.filter ok
  have hne : fam.Nonempty := by
    refine ⟨∅, ?_⟩
    simp [fam, ok]
  obtain ⟨s, hsf, hm⟩ := exists_max_image fam card hne
  have hs := mem_filter.mp hsf
  have hsub := mem_powerset.mp hs.1
  have hsok : ok s := hs.2
  refine ⟨s, hsub, hsok.1, hsok.2, ?_⟩
  intro a ha hi
  have hass : a ∉ s := fun h ↦ hi (mem_image_of_mem index h)
  by_contra! hf
  have hii : Set.InjOn index (↑(insert a s) : Set A) := by
    intro u hu w hw eq
    rw [coe_insert, Set.mem_insert_iff] at hu hw
    rcases hu with rfl | hu <;> rcases hw with rfl | hw
    · rfl
    · exact (hi (eq ▸ mem_image_of_mem index hw)).elim
    · exact (hi (eq ▸ mem_image_of_mem index hu)).elim
    · exact hsok.1 hu hw eq
  have hc : ∀ v, load use (insert a s) v ≤ cap v := by
    intro v
    have h := hsok.2 v
    rw [load_insert use s a hass v]
    by_cases hmem : v ∈ use a
    · simp only [hmem, if_true]
      exact Nat.succ_le_of_lt (lt_of_le_of_ne h (hf v hmem))
    · simpa [hmem] using h
  have hi' : insert a s ∈ fam := mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset ha hsub), hii, hc⟩
  have him := hm _ hi'
  rw [card_insert_of_notMem hass] at him
  omega

/-- Counting an incidence either at its token or at its offered item. -/
theorem sum_load (use : A → Finset V) (s : Finset A) (tokens : Finset V) :
    (∑ v ∈ tokens, load use s v) = ∑ a ∈ s, (tokens ∩ use a).card := by
  classical
  calc
    _ = ∑ a ∈ s, ∑ v ∈ tokens, if v ∈ use a then 1 else 0 := by
      simp only [load, card_filter]
      exact sum_comm
    _ = _ := by
      congr 1; ext a
      rw [← card_filter]
      congr 1

/-- The total load on a token set is at most `k` per assigned item, whenever each
    footprint uses at most `k` tokens in that set. -/
theorem sum_load_le (use : A → Finset V) (s : Finset A) (tokens : Finset V) (k : ℕ)
    (hk : ∀ a ∈ s, (tokens ∩ use a).card ≤ k) :
    ∑ v ∈ tokens, load use s v ≤ s.card * k := by
  rw [sum_load]
  simpa using sum_le_sum hk

theorem blocked_bound (use : A → Finset V) (s : Finset A) (tokens : Finset V) (L k : ℕ)
    (hL : ∀ v ∈ tokens, L ≤ load use s v) (hk : ∀ a ∈ s, (tokens ∩ use a).card ≤ k) :
    tokens.card * L ≤ s.card * k := by
  calc
    _ = ∑ _ ∈ tokens, L := by simp
    _ ≤ _ := sum_le_sum hL
    _ ≤ _ := sum_load_le use s tokens k hk

/-- Dichotomy in the convenient uniform-capacity case. Deleting at most `k * s.card / L`
    saturated tokens ensures that every remaining palette's index is represented in `s`. -/
theorem exists_blocked [Fintype V] (pool : Finset A) (index : A → I) (use : A → Finset V)
    (L k : ℕ) (hk : ∀ a ∈ pool, (use a).card ≤ k) :
    ∃ s ⊆ pool, ∃ B : Finset V,
      Set.InjOn index (↑s : Set A) ∧ (∀ v, load use s v ≤ L) ∧
      B.card * L ≤ s.card * k ∧ ∀ a ∈ pool, Disjoint (use a) B → index a ∈ s.image index := by
  classical
  obtain ⟨s, hs, hinj, hcap, hmax⟩ := exists_allocation pool index use (fun _ ↦ L)
  let B := univ.filter (fun v ↦ load use s v = L)
  refine ⟨s, hs, B, hinj, hcap, blocked_bound use s B L k ?_ ?_, ?_⟩
  · intro v hv
    exact (mem_filter.mp hv).2.ge
  · intro a ha
    exact (card_le_card inter_subset_right).trans (hk a (hs ha))
  · intro a ha hd
    by_contra h
    obtain ⟨v, hv, hsat⟩ := hmax a ha h
    exact disjoint_left.mp hd hv (mem_filter.mpr ⟨mem_univ _, hsat⟩)

variable {R : Type*}

/-- Menu counting: a selected item may occur in menus at at most `mult` roots (two when
    menus are orientations at a simple-graph edge). Summing per-root counts at one token
    therefore costs at most `mult` times its load. -/
theorem menu_count (s : Finset A) (roots : Finset R) (menu : R → Finset A)
    (use : A → Finset V) (z : V) (mult : ℕ) (hsub : ∀ r ∈ roots, menu r ⊆ s)
    (hmulti : ∀ a ∈ s, (roots.filter (fun r ↦ a ∈ menu r)).card ≤ mult) :
    ∑ r ∈ roots, load use (menu r) z ≤ load use s z * mult := by
  classical
  let hit : Finset A := s.filter fun a ↦ z ∈ use a
  have hm : ∀ r ∈ roots, (hit ∩ menu r).card = load use (menu r) z := by
    intro r hr
    unfold load
    congr 1
    ext a
    simp only [hit, mem_inter, mem_filter]
    constructor
    · rintro ⟨⟨_, hz⟩, ha⟩; exact ⟨ha, hz⟩
    · rintro ⟨ha,hz⟩; exact ⟨⟨hsub _ hr ha,hz⟩,ha⟩
  calc
    _ = ∑ r ∈ roots, (hit ∩ menu r).card := sum_congr rfl fun r hr ↦ (hm r hr).symm
    _ = ∑ a ∈ hit, load menu roots a := (sum_load menu roots hit).symm
    _ ≤ ∑ _ ∈ hit, mult := by
      apply sum_le_sum; intro a ha
      exact hmulti _ (mem_filter.mp ha).1
    _ = _ := by simp [load, hit]

/-- Few roots have a specified token unavoidable with substantial probability. -/
theorem persistent_count (s : Finset A) (roots : Finset R) (menu : R → Finset A)
    (use : A → Finset V) (z : V) (mult cutoff : ℕ) (hsub : ∀ r ∈ roots, menu r ⊆ s)
    (hmulti : ∀ a ∈ s, (roots.filter (fun r ↦ a ∈ menu r)).card ≤ mult) :
    (roots.filter (fun r ↦ cutoff ≤ load use (menu r) z)).card * cutoff ≤ load use s z * mult := by
  classical
  let bad := roots.filter (fun r ↦ cutoff ≤ load use (menu r) z)
  have hb : bad ⊆ roots := filter_subset _ _
  calc
    bad.card * cutoff = ∑ _ ∈ bad, cutoff := by simp
    _ ≤ ∑ r ∈ bad, load use (menu r) z := sum_le_sum fun r hr ↦ (mem_filter.mp hr).2
    _ ≤ _ := menu_count s bad menu use z mult (fun r hr ↦ hsub r (hb hr)) fun a ha ↦
      (card_le_card (filter_subset_filter _ hb)).trans (hmulti a ha)

end Erdos713.PaletteCapacity
