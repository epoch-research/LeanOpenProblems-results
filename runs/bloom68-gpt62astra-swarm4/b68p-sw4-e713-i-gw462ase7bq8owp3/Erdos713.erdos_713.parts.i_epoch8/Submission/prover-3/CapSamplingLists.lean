import Submission.CapSamplingStars

/-! Bounded lists that suffice to screen a pool and the helpers of a source. -/
namespace Cap713.Sample
open SimpleGraph Finset Filter
open scoped Classical
noncomputable section

variable {n : ℕ}

def halo (G : Graph n) (r : ℝ) (S : Finset (Fin n)) := S.biUnion (hot G r)
def poolGuard (G : Graph n) (r : ℝ) (x y : Fin n) := halo G r (poolHot G r x y)
def targetBan (G : Graph n) (r : ℝ) (x y : Fin n) := fence G (insert y (poolGuard G r x y))
def leafList {J : Type*} [Fintype J] (G : Graph n) (τ γ : ℝ) (y : J → Fin n) (x : Fin n) :=
  halo G γ (hot G γ x) ∪ univ.biUnion (fun j => poolGuard G τ x (y j))

lemma halo_contains (G : Graph n) (r : ℝ) (S : Finset (Fin n)) : S ⊆ halo G r S :=
  fun z hz => mem_biUnion.mpr ⟨z,hz,hot_refl ..⟩
lemma hot_flip (G : Graph n) (r : ℝ) {x y : Fin n} (h : x ∈ hot G r y) : y ∈ hot G r x := by
  by_cases he : x = y
  · subst y; exact hot_refl ..
  · have hc : code G x y = code G y x := by simp [code, he, (Ne.symm he), pool, inter_comm]
    simpa [hot, he, (Ne.symm he), hc] using h
lemma halo2_flip (G : Graph n) (r : ℝ) {x y : Fin n} (h : x ∈ halo G r (hot G r y)) :
    y ∈ halo G r (hot G r x) := by
  obtain ⟨z,hzy,hxz⟩ := mem_biUnion.mp h
  exact mem_biUnion.mpr ⟨z,hot_flip _ _ hxz,hot_flip _ _ hzy⟩
lemma halo_card (G : Graph n) (r : ℝ) (S : Finset (Fin n)) {C : ℕ}
    (hC : ∀ x, (hot G r x).card ≤ C) : (halo G r S).card ≤ S.card*C :=
  card_biUnion_le_card_mul _ _ _ (fun z _ => hC z)
lemma poolGuard_card (G : Graph n) (r : ℝ) (x y : Fin n) {C K : ℕ}
    (hC : ∀ x, (hot G r x).card ≤ C) (hK : (pool G x y).card ≤ K) :
    (poolGuard G r x y).card ≤ K*C*C :=
  (halo_card _ _ _ hC).trans (Nat.mul_le_mul_right _ ((halo_card _ _ (pool G x y) hC).trans
    (Nat.mul_le_mul_right _ hK)))
lemma leafList_card {J : Type*} [Fintype J] (G : Graph n) (τ γ : ℝ) (x : Fin n) (y : J → Fin n)
    {C D K : ℕ} (hC : ∀ z, (hot G τ z).card ≤ C) (hD : ∀ z, (hot G γ z).card ≤ D)
    (hK : ∀ j, (pool G x (y j)).card ≤ K) :
    (leafList G τ γ y x).card ≤ D*D + Fintype.card J * (K*C*C) := by
  apply (card_union_le ..).trans <| Nat.add_le_add
    ((halo_card _ _ _ hD).trans (Nat.mul_le_mul_right _ (hD x))) ?_
  simpa using card_biUnion_le_card_mul univ (fun j => poolGuard G τ x (y j)) (K*C*C)
    (fun j _ => poolGuard_card _ _ _ _ hC (hK j))
lemma halo_in_list {J : Type*} [Fintype J] (G : Graph n) (τ γ : ℝ) (y : J → Fin n) (x : Fin n) :
    halo G γ (hot G γ x) ⊆ leafList G τ γ y x := subset_union_left
lemma guard_in_list {J : Type*} [Fintype J] (G : Graph n) (τ γ : ℝ) (y : J → Fin n) (x : Fin n) (j : J) :
    poolGuard G τ x (y j) ⊆ leafList G τ γ y x :=
  fun _ hz => mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ _,hz⟩)

/-- If either endpoint of a second pair avoids the neighborhood of the first pair's
two-step list, then the two one-step pool lists are disjoint. -/
lemma pools_disjoint_of_avoid (G : Graph n) (τ : ℝ) {x y u v : Fin n} {L : Finset (Fin n)}
    (hL : poolGuard G τ x y ⊆ L) (ha : u ∉ fence G L ∨ v ∉ fence G L) :
    Disjoint (poolHot G τ x y) (poolHot G τ u v) := by
  apply Finset.disjoint_left.mpr; intro z hz h₂
  obtain ⟨w,hw,hzw⟩ := mem_biUnion.mp h₂
  have hwL := hL (mem_biUnion.mpr ⟨z,hz,hot_flip _ _ hzw⟩)
  obtain ⟨huw,hvw⟩ := mem_inter.mp hw
  rcases ha with h | h
  · exact h (adj_in_fence G hwL ((G.mem_neighborFinset _ _).mp huw))
  · exact h (adj_in_fence G hwL ((G.mem_neighborFinset _ _).mp hvw))

lemma diff_nonadj_of_avoid (G : Graph n) {x y : Fin n} {L D : Finset (Fin n)}
    (hx : x ∈ L) (hy : y ∈ D) (ha : y ∉ fence G L ∨ x ∉ fence G D) : x ≠ y ∧ ¬G.Adj x y := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact ha.elim (fun h => h (in_fence _ hx)) (fun h => h (in_fence _ hy))
  · intro hxy; exact ha.elim (fun h => h (adj_in_fence _ hx hxy.symm)) (fun h => h (adj_in_fence _ hy hxy))

/-- Number of ordered relation pairs, disintegrated over the first root. -/
lemma sum_row_sizes (R : Fin n → Fin n → Prop) :
    (∑ x, size (univ.filter (R x))) = size (univ.filter fun xy : Fin n × Fin n => R xy.1 xy.2) := by
  classical
  unfold size
  norm_cast
  simp only [card_filter, Fintype.sum_prod_type]

/-- At square-root degree, any fixed number of bounded lists costs sublinearly many targets. -/
lemma eventually_linear_fences (b δ : ℝ) (M : ℕ) (_hb : 0 ≤ b) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (M:ℝ)*(1+b*Real.sqrt n) ≤ δ*n := by
  filter_upwards [sqrt_eventually δ (M*(1+b)) hδ,
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1] with n hq hQ
  have hn := Real.sq_sqrt (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  change 1 ≤ Real.sqrt n at hQ
  have h := mul_le_mul_of_nonneg_right hq.le (Real.sqrt_nonneg (n:ℝ))
  have hc := mul_le_mul_of_nonneg_left hQ (Nat.cast_nonneg M : (0:ℝ) ≤ M)
  nlinarith only [h, hc, congrArg (δ * ·) hn]

/-- Select all targets first. Many common predecessors survive. Every individual
predecessor has disjoint screens on its own target pairs. -/
theorem eventually_columns (J : Type*) [Fintype J] (τ γ β b : ℝ) (hβ : 0 < β) (hb : 0 < b)
    (K C D : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (G : Graph n) (R : Fin n → Fin n → Prop),
      β*(n:ℝ)^2 ≤ size (univ.filter fun xy : Fin n × Fin n => R xy.1 xy.2) →
      (∀ x y, R x y → (pool G x y).card ≤ K) → (∀ x, G.degree x ≤ b*Real.sqrt n) →
      (∀ x, (hot G τ x).card ≤ C) → (∀ x, (hot G γ x).card ≤ D) →
      ∃ (y : J → Fin n) (S : Finset (Fin n)), (β/2*(β/4)^Fintype.card J)*n ≤ size S ∧
        (∀ x ∈ S, ∀ j, R x (y j) ∧ y j ∉ fence G (hot G γ x)) ∧
        (∀ x ∈ S, ∀ j l : J, j ≠ l → y l ∉ targetBan G τ x (y j) ∨ y j ∉ targetBan G τ x (y l)) := by
  classical
  let W := 1+K*C*C
  filter_upwards [eventually_linear_fences b (β/4) (D+Fintype.card J * W) hb.le (by positivity),
    eventually_gt_atTop (0:ℕ)] with n hn h₀
  intro G R hdense hK hD hC hD'
  let : Nonempty (Fin n) := ⟨⟨0,h₀⟩⟩
  let Q := Real.sqrt n
  let A (x : Fin n) := univ.filter (R x)
  let S₀ := univ.filter (fun x => β/2*n ≤ size (A x))
  have hS₀ : β/2*n ≤ size S₀ := by
    have hpop := sum_popular (fun x => size (A x)) (show 0 ≤ β/2*n by positivity)
      (fun x => show size (A x) ≤ (n:ℝ) by simpa using size_le_univ (A x))
    simp only [Fintype.card_fin] at hpop
    change _ ≤ (n:ℝ)*(β/2*n) + size S₀ * n at hpop
    rw [← sum_row_sizes R] at hdense
    change β*(n:ℝ)^2 ≤ ∑ x, size (A x) at hdense
    apply (mul_le_mul_iff_left₀ (show (0:ℝ) < n by exact_mod_cast h₀)).mp
    linarith
  let row (x : Fin n) := A x \ fence G (hot G γ x)
  let M : ℝ := W*(1+b*Q)
  have hMQ : 0 ≤ 1+b*Q := by dsimp [Q]; positivity
  have hrow (x) (hx : x ∈ S₀) : β/4 * Fintype.card (Fin n) + Fintype.card J * M ≤ size (row x) := by
    have h₁ := (fence_size G (hot G γ x) _ hD).trans (mul_le_mul_of_nonneg_right
      (show size (hot G γ x) ≤ D by unfold size; exact_mod_cast hD' x) hMQ)
    have h₂ := size_sdiff (S := A x) (T := fence G (hot G γ x))
    have h₃ : β/2*n ≤ size (A x) := (mem_filter.mp hx).2
    change _ ≤ size (row x) at h₂
    change _ ≤ (D:ℝ)*(1+b*Q) at h₁
    simp only [Nat.cast_add, Nat.cast_mul] at hn
    change ((D:ℝ) + Fintype.card J * (W:ℝ))*(1+b*Q) ≤ β/4*n at hn
    simp only [Fintype.card_fin]; dsimp only [M]; linarith
  have hban (x) (_ : x ∈ S₀) (y) (hy : y ∈ row x) : size (targetBan G τ x y) ≤ M := by
    have hR := (mem_filter.mp (mem_sdiff.mp hy).1).2
    have hcard : (insert y (poolGuard G τ x y)).card ≤ W := by
      have hguard := poolGuard_card G τ x y hC (hK x y hR)
      have hle := card_insert_le y (poolGuard G τ x y)
      dsimp [W]; omega
    exact (fence_size _ _ _ hD).trans <| mul_le_mul_of_nonneg_right (by unfold size; exact_mod_cast hcard) hMQ
  obtain ⟨y,S,_,hs,hr,hb'⟩ := select_columns (J := J) S₀ row (targetBan G τ) (β/4) M
    (by positivity) (mul_nonneg (Nat.cast_nonneg _) hMQ) hrow hban
  refine ⟨y,S, ?_, ?_, fun x hx j l h => (hb' x hx j l h).symm⟩
  · calc
      _ = (β/2*n)*(β/4)^Fintype.card J := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hS₀ (by positivity)).trans hs
  · intro x hx j
    exact ⟨(mem_filter.mp (mem_sdiff.mp (hr x hx j)).1).2,(mem_sdiff.mp (hr x hx j)).2⟩

end
end Cap713.Sample
