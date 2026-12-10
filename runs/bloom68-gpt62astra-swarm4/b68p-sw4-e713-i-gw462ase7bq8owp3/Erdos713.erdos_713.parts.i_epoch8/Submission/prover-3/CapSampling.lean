import Submission.CapSamplingLists

/-! Uniform existence of a clean root screen for the cap template. -/
namespace Cap713.Sample
open SimpleGraph Finset Filter
open scoped Classical
noncomputable section

/-- Every even position is assigned a center. This asks for more edges than required,
but it lets us use a single deterministic rule to select all even positions. -/
def starGroup (i : Ev) : Fin 6 :=
  if h : i.val.2.val / 2 < 6 then ⟨i.val.2.val / 2,h⟩ else 0
lemma even_star (j : Fin 6) (p : Fin 7) : evenPos (starPos j p) := by
  simp [evenPos, starPos]
@[simp] lemma group_star (j : Fin 6) (p : Fin 7) :
    starGroup ⟨starPos j p, even_star j p⟩ = j := by
  apply Fin.ext; simp [starGroup, starPos, j.isLt]

variable {n : ℕ}
def rootPoint (x : Ev → Fin n) (y : Od → Fin n) (p : Pos) : Fin n :=
  if h : evenPos p then x ⟨p,h⟩ else y ⟨p,h⟩
@[simp] lemma root_even (x : Ev → Fin n) (y : Od → Fin n) (i : Ev) : rootPoint x y i.val = x i := by
  simp [rootPoint, i.property]
@[simp] lemma root_odd (x : Ev → Fin n) (y : Od → Fin n) (j : Od) : rootPoint x y j.val = y j := by
  simp [rootPoint, j.property]
lemma split_position (p : Pos) : (∃ i : Ev, p = i.val) ∨ (∃ j : Od, p = j.val) := by
  by_cases h : evenPos p
  · exact Or.inl ⟨⟨p,h⟩,rfl⟩
  · exact Or.inr ⟨⟨p,h⟩,rfl⟩

/-- Assemble the template screen from directed finite-list avoidance. -/
theorem screen_of_lists (G : Graph n) (R : Fin n → Fin n → Prop) (τ γ : ℝ)
    (assist : Fin n → Finset (Fin n)) (ha : ∀ v, assist v ⊆ (hot G γ v).erase v)
    (x : Ev → Fin n) (y : Od → Fin n) (c : Fin 6 ↪ Fin n)
    (hrel : ∀ i j, R (x i) (y j)) (hxy : ∀ i j, y j ∉ fence G (hot G γ (x i)))
    (hyy : ∀ i (j l : Od), j ≠ l → y l ∉ targetBan G τ (x i) (y j) ∨ y j ∉ targetBan G τ (x i) (y l))
    (hxx : ∀ i k, i ≠ k → x k ∉ fence G (leafList G τ γ y (x i)) ∨ x i ∉ fence G (leafList G τ γ y (x k)))
    (hcy : ∀ s j, c s ≠ y j) (hcx : ∀ s i, c s ∉ leafList G τ γ y (x i))
    (hadj : ∀ i, G.Adj (x i) (c (starGroup i))) : Nonempty (Screen G R τ assist) := by
  classical
  have hhot (i : Ev) : hot G γ (x i) ⊆ leafList G τ γ y (x i) :=
    Subset.trans (halo_contains ..) (halo_in_list ..)
  have hon (i : Ev) : x i ∈ leafList G τ γ y (x i) := hhot i (hot_refl ..)
  have hX (i k : Ev) (h : i ≠ k) : x i ≠ x k ∧ ¬G.Adj (x i) (x k) :=
    diff_nonadj_of_avoid G (hon i) (hon k) (hxx i k h)
  have hY (j l : Od) (h : j ≠ l) : y j ≠ y l ∧ ¬G.Adj (y j) (y l) := by
    let i : Ev := ⟨(0,0), rfl⟩
    exact diff_nonadj_of_avoid G (mem_insert_self ..) (mem_insert_self ..) (hyy i j l h)
  have hXY (i : Ev) (j : Od) : x i ≠ y j ∧ ¬G.Adj (x i) (y j) :=
    diff_nonadj_of_avoid G (hot_refl ..) (hot_refl G γ (y j)) (Or.inl (hxy i j))
  have ix : Function.Injective x := by intro i k he; by_contra h; exact (hX i k h).1 he
  have iy : Function.Injective y := by intro i k he; by_contra h; exact (hY i k h).1 he
  have inj : Function.Injective (rootPoint x y) := by
    intro p q he
    rcases split_position p with ⟨i,rfl⟩ | ⟨i,rfl⟩ <;> rcases split_position q with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · exact congrArg Subtype.val (ix (by simpa using he))
    · exact ((hXY i j).1 (by simpa using he)).elim
    · exact ((hXY j i).1 (by simpa using he.symm)).elim
    · exact congrArg Subtype.val (iy (by simpa using he))
  have hh {i k : Ev} (hne : i ≠ k) : x k ∉ halo G γ (hot G γ (x i)) := by
    intro hin
    rcases hxx i k hne with h | h
    · exact h (in_fence _ (halo_in_list _ _ _ _ _ hin))
    · exact h (in_fence _ (halo_in_list _ _ _ _ _ (halo2_flip _ _ hin)))
  have hass {v z : Fin n} (h : z ∈ assist v) : z ∈ hot G γ v := (mem_erase.mp (ha v h)).2
  refine ⟨⟨⟨rootPoint x y,inj⟩, c, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro s p; change c s ≠ rootPoint x y p
    rcases split_position p with ⟨i,rfl⟩ | ⟨j,rfl⟩
    · rw [root_even]; intro h; exact hcx s i (by rw [h]; exact hon i)
    · simpa using hcy s j
  · intro s p _
    change G.Adj (rootPoint x y (starPos s p)) (c s)
    let i : Ev := ⟨starPos s p,even_star ..⟩
    change G.Adj (rootPoint x y i.val) (c s)
    rw [root_even, ← group_star s p]; exact hadj i
  · intro p q; change ¬G.Adj (rootPoint x y p) (rootPoint x y q)
    rcases split_position p with ⟨i,rfl⟩ | ⟨i,rfl⟩ <;> rcases split_position q with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · by_cases h : i = j
      · subst j; exact G.irrefl
      · simpa using (hX i j h).2
    · simpa using (hXY i j).2
    · simpa using fun (h : G.Adj (y i) (x j)) => (hXY j i).2 h.symm
    · by_cases h : i = j
      · subst j; exact G.irrefl
      · simpa using (hY i j h).2
  · simpa only [Function.Embedding.coeFn_mk, root_even, root_odd] using hrel
  · intro i k j l hp
    simp only [Function.Embedding.coeFn_mk, root_even, root_odd]
    by_cases he : i = k
    · subst k
      have hne : j ≠ l := by rintro rfl; exact hp rfl
      rcases hyy i j l hne with h | h
      · exact pools_disjoint_of_avoid G τ (subset_insert ..) (Or.inr h)
      · exact (pools_disjoint_of_avoid G τ (subset_insert ..) (Or.inr h)).symm
    · rcases hxx i k he with h | h
      · exact pools_disjoint_of_avoid G τ (guard_in_list G τ γ y _ j) (Or.inl h)
      · exact (pools_disjoint_of_avoid G τ (guard_in_list G τ γ y _ l) (Or.inl h)).symm
  · intro i j s; simp only [Function.Embedding.coeFn_mk, root_even, root_odd]
    intro h; exact hcx s i (guard_in_list G τ γ y _ j (halo_contains _ _ _ h))
  · intro i k hne; simp only [Function.Embedding.coeFn_mk, root_even]
    apply Finset.disjoint_left.mpr; intro z hi hk
    exact hh hne (mem_biUnion.mpr ⟨z,hass hi,hot_flip _ _ (hass hk)⟩)
  · intro i p; simp only [Function.Embedding.coeFn_mk, root_even]
    rcases split_position p with ⟨k,rfl⟩ | ⟨j,rfl⟩
    · rw [root_even]; intro h
      by_cases he : i = k
      · subst k; exact (mem_erase.mp (ha _ h)).1 rfl
      · exact hh he (halo_contains _ _ _ (hass h))
    · rw [root_odd]; exact fun h => hxy i j (in_fence _ (hass h))
  · intro i s; simp only [Function.Embedding.coeFn_mk, root_even]
    exact fun h => hcx s i (hhot i (hass h))
  · intro i j z hz; simp only [Function.Embedding.coeFn_mk, root_even] at hz
    simp only [Function.Embedding.coeFn_mk, root_odd]
    exact fun h => hxy i j (adj_in_fence _ (hass hz) h)

/-- Uniform clean-screen existence, including hosts with isolated vertices. All constants,
including the cap function, are fixed before the order of the host tends to infinity. -/
theorem eventually_screen (τ γ β a b : ℝ) (hτ : 0 < τ) (hγ : 0 < γ) (hβ : 0 < β)
    (ha : 0 < a) (hb : 0 < b) (K : ℕ) (C : ℝ → ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (G : Graph n) (R : Fin n → Fin n → Prop) (assist : Fin n → Finset (Fin n)),
      (∀ x, 0 < G.degree x → a*Real.sqrt n ≤ G.degree x) → (∀ x, G.degree x ≤ b*Real.sqrt n) →
      (∀ r : ℝ, 0 < r → ∀ x, (hot G r x).card ≤ C r) →
      β*(n:ℝ)^2 ≤ ((univ.filter (fun xy : Fin n × Fin n => R xy.1 xy.2)).card : ℝ) →
      (∀ x y, R x y → t ≤ code G x y ∧ code G x y ≤ K) →
      (∀ x, assist x ⊆ (hot G γ x).erase x) → Nonempty (Screen G R τ assist) := by
  classical
  let ε := β/2*(β/4)^Fintype.card Od
  have hε : 0 < ε := by dsimp [ε]; positivity
  let M := C γ*C γ + Fintype.card Od * (K*C τ*C τ)
  filter_upwards [eventually_columns Od τ γ β b hβ hb K (C τ) (C γ),
    eventually_stars starGroup ε a b hε ha hb M (Fintype.card Od) C] with n hcolumns hstars
  intro G R assist hlo hhi hC hdense hcode hassist
  have hpair (x y : Fin n) (h : R x y) : 0 < (pool G x y).card ∧ (pool G x y).card ≤ K := by
    obtain ⟨hp,hk⟩ := hcode x y h
    have ht : 0 < t := by decide
    have hpos := ht.trans_le hp
    have hne : x ≠ y := by rintro rfl; simp [code] at hpos
    simpa [code,hne] using And.intro hpos hk
  obtain ⟨y,S,hS,hr,hyy⟩ := hcolumns G R hdense (fun x y h => (hpair x y h).2) hhi (hC τ hτ) (hC γ hγ)
  let P := univ.image y
  have hP : size P ≤ Fintype.card Od := by
    unfold size; exact_mod_cast (card_image_le.trans (le_of_eq card_univ) : P.card ≤ Fintype.card Od)
  have hdeg (x : Fin n) (hx : x ∈ S) : a*Real.sqrt n ≤ G.degree x := by
    let j : Od := ⟨(0,1), by decide⟩
    obtain ⟨z,hz⟩ := card_pos.mp (hpair x (y j) (hr x hx j).1).1
    exact hlo x ((G.degree_pos_iff_exists_adj _).mpr ⟨z,(G.mem_neighborFinset _ _).mp (mem_inter.mp hz).1⟩)
  have hlist (x : Fin n) (hx : x ∈ S) : size (leafList G τ γ y x) ≤ M := by
    unfold size; exact_mod_cast leafList_card G τ γ x y (hC τ hτ) (hC γ hγ) (fun j => (hpair _ _ (hr _ hx j).1).2)
  obtain ⟨c,x,hc,hx,hstar,houtside,hxx⟩ := hstars G S P (leafList G τ γ y) hS hP hdeg hhi hlist hC
  exact screen_of_lists G R τ γ assist hassist x y c (fun i j => (hr _ (hx i) j).1)
    (fun i j => (hr _ (hx i) j).2) (fun i => hyy _ (hx i)) hxx
    (fun s j he => hc s (he ▸ mem_image_of_mem y (mem_univ j))) houtside hstar

end
end Cap713.Sample
