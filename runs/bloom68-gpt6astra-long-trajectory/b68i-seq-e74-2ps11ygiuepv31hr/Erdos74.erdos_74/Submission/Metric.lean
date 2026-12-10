import Submission.Basic

/-!
# Closed neighborhoods and bounded graph levels

All results work on an arbitrary vertex type. In particular, no finiteness or
connectivity hypothesis is needed. `truncatedLevel G S R` is the distance to `S`,
capped at `R + 1`; vertices not reachable from `S` have level `R + 1`.

The restriction `on G A` retains the ambient vertex type. The intrinsic-ball
lemmas below restrict the witnessing walks, rather than assuming that every
ambient vertex of a restricted graph belongs to its restricting set.
-/

namespace E74

open SimpleGraph

universe u
variable {V : Type u}
variable {G H : SimpleGraph V} {S T A : Set V}
variable {x y : V} {r t R a : ℕ}

/- ## Elementary closed-neighborhood properties -/

theorem self_mem_near (hx : x ∈ S) : x ∈ near G S r :=
  ⟨x, hx, .nil, Nat.zero_le r⟩

/-- Every closed neighborhood contains its starting set, also at radius zero. -/
theorem near_self (G : SimpleGraph V) (S : Set V) (r : ℕ) : S ⊆ near G S r :=
  fun _ hx => self_mem_near hx

@[simp] theorem near_zero (G : SimpleGraph V) (S : Set V) : near G S 0 = S := by
  ext x
  constructor
  · rintro ⟨s, hs, w, hw⟩
    have h : s = x := Walk.eq_of_length_eq_zero (Nat.eq_zero_of_le_zero hw)
    exact h ▸ hs
  · exact self_mem_near

@[simp] theorem mem_near_zero : x ∈ near G S 0 ↔ x ∈ S := by
  rw [near_zero]

@[simp] theorem near_empty (G : SimpleGraph V) (r : ℕ) : near G ∅ r = ∅ := by
  ext x
  simp [near]

@[simp] theorem near_univ (G : SimpleGraph V) (r : ℕ) :
    near G Set.univ r = Set.univ :=
  Set.Subset.antisymm (Set.subset_univ _) (near_self G Set.univ r)

theorem near_mono_radius (hrt : r ≤ t) : near G S r ⊆ near G S t := by
  rintro x ⟨s, hs, w, hw⟩
  exact ⟨s, hs, w, hw.trans hrt⟩

theorem near_mono_set (hST : S ⊆ T) : near G S r ⊆ near G T r := by
  rintro x ⟨s, hs, w, hw⟩
  exact ⟨s, hST hs, w, hw⟩

theorem near_mono_graph (hGH : G ≤ H) : near G S r ⊆ near H S r := by
  rintro x ⟨s, hs, w, hw⟩
  refine ⟨s, hs, w.mapLe hGH, ?_⟩
  simpa only [Walk.length_mapLe] using hw

theorem near_mono (hGH : G ≤ H) (hST : S ⊆ T) (hrt : r ≤ t) :
    near G S r ⊆ near H T t :=
  (near_mono_graph hGH).trans ((near_mono_set hST).trans (near_mono_radius hrt))

/-- An edge increases the required neighborhood radius by at most one. -/
theorem mem_near_of_adj (hx : x ∈ near G S r) (hxy : G.Adj x y) :
    y ∈ near G S (r + 1) := by
  obtain ⟨s, hs, w, hw⟩ := hx
  refine ⟨s, hs, w.concat hxy, ?_⟩
  simpa only [Walk.length_concat] using Nat.add_le_add_right hw 1

/-- Concatenating bounded walks adds their radius bounds. -/
theorem near_near_subset (G : SimpleGraph V) (S : Set V) (r t : ℕ) :
    near G (near G S r) t ⊆ near G S (r + t) := by
  rintro x ⟨y, ⟨s, hs, w, hw⟩, p, hp⟩
  refine ⟨s, hs, w.append p, ?_⟩
  simpa only [Walk.length_append] using Nat.add_le_add hw hp

/- ## Restricting walks and intrinsic balls -/

/-- Every visited vertex is reached by a prefix of the original bounded walk. -/
theorem walk_support_subset_near (hs : x ∈ S) (w : G.Walk x y) (hw : w.length ≤ r) :
    ∀ z ∈ w.support, z ∈ near G S r := by
  classical
  intro z hz
  exact ⟨x, hs, w.takeUntil z hz, (w.length_takeUntil_le_length hz).trans hw⟩

/-- A walk whose support is in `A` can be restricted without changing its length. -/
theorem exists_walk_on_of_support (w : G.Walk x y) (hw : ∀ z ∈ w.support, z ∈ A) :
    ∃ p : (on G A).Walk x y, p.length = w.length := by
  have he : ∀ e ∈ w.edges, e ∈ (on G A).edgeSet := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ v z =>
      exact ⟨w.edges_subset_edgeSet he,
        hw v (w.fst_mem_support_of_mem_edges he),
        hw z (w.snd_mem_support_of_mem_edges he)⟩
  exact ⟨w.transfer (on G A) he, w.length_transfer he⟩

/-- Starting inside `A` is essential: outside `A`, `on G A` still has nil walks. -/
theorem walk_on_end_mem (hx : x ∈ A) (w : (on G A).Walk x y) : y ∈ A := by
  induction w with
  | nil => exact hx
  | cons h w ih => exact ih h.2.2

theorem near_on_subset (hSA : S ⊆ A) : near (on G A) S r ⊆ A := by
  rintro x ⟨s, hs, w, _⟩
  exact walk_on_end_mem (hSA hs) w

/-- A walk of length at most `r ≤ R` from `S` stays in the radius-`R` ball. -/
theorem near_ball_intrinsic_of_le (hrR : r ≤ R) (hx : x ∈ near G S r) :
    x ∈ near (on G (near G S R)) S r := by
  obtain ⟨s, hs, w, hw⟩ := hx
  obtain ⟨p, hp⟩ := exists_walk_on_of_support w
    (walk_support_subset_near hs w (hw.trans hrR))
  exact ⟨s, hs, p, hp.trans_le hw⟩

/-- Closed balls are intrinsic: witnessing walks can be kept inside the ball. -/
theorem near_ball_intrinsic (hx : x ∈ near G S R) :
    x ∈ near (on G (near G S R)) S R :=
  near_ball_intrinsic_of_le le_rfl hx

/-- Restricting to a radius-`R` ball preserves every neighborhood of radius `r ≤ R`. -/
theorem near_on_ball_eq (G : SimpleGraph V) (S : Set V) (hrR : r ≤ R) :
    near (on G (near G S R)) S r = near G S r := by
  apply Set.Subset.antisymm
  · exact near_mono_graph (fun _ _ h => h.1)
  · exact fun _ hx => near_ball_intrinsic_of_le hrR hx

/-- Both endpoints of an edge of the restricted ball are intrinsically near `S`. -/
theorem adj_on_ball_endpoints_intrinsic (hxy : (on G (near G S R)).Adj x y) :
    x ∈ near (on G (near G S R)) S R ∧
      y ∈ near (on G (near G S R)) S R :=
  ⟨near_ball_intrinsic hxy.2.1, near_ball_intrinsic hxy.2.2⟩

/-- The intrinsic bound needed for certificates only concerns nonisolated vertices.
It does not incorrectly assert that all ambient vertices belong to the ball. -/
theorem nonisolated_on_ball_intrinsic (hx : ∃ y, (on G (near G S R)).Adj x y) :
    x ∈ near (on G (near G S R)) S R := by
  obtain ⟨y, hxy⟩ := hx
  exact (adj_on_ball_endpoints_intrinsic hxy).1

/- ## Propagating an edge-Lipschitz level bound -/

/-- An edge-Lipschitz natural-valued function increases by at most a walk's length. -/
theorem walk_level_bound (d : V → ℕ)
    (hd : ∀ {x y}, G.Adj x y → d x ≤ d y + 1) (w : G.Walk x y) :
    d y ≤ d x + w.length := by
  induction w with
  | nil => simp
  | cons h w ih =>
    have hh := hd h.symm
    simp only [Walk.length_cons]
    omega

/-- A bound on the starting set transfers to its closed neighborhood. -/
theorem near_transfer_bound (d : V → ℕ)
    (hd : ∀ {x y}, G.Adj x y → d x ≤ d y + 1)
    (hS : ∀ s ∈ S, d s ≤ a) (hx : x ∈ near G S r) : d x ≤ a + r := by
  obtain ⟨s, hs, w, hw⟩ := hx
  exact (walk_level_bound d hd w).trans (Nat.add_le_add (hS s hs) hw)

/-- The same transfer bound holds for a neighborhood computed in any subgraph. -/
theorem near_transfer_bound_mono (hHG : H ≤ G) (d : V → ℕ)
    (hd : ∀ {x y}, G.Adj x y → d x ≤ d y + 1)
    (hS : ∀ s ∈ S, d s ≤ a) (hx : x ∈ near H S r) : d x ≤ a + r :=
  near_transfer_bound d hd hS (near_mono_graph hHG hx)

/-- In particular, neighborhoods in a same-ambient-type restriction satisfy the bound. -/
theorem near_transfer_bound_on (d : V → ℕ)
    (hd : ∀ {x y}, G.Adj x y → d x ≤ d y + 1)
    (hS : ∀ s ∈ S, d s ≤ a) (hx : x ∈ near (on G A) S r) : d x ≤ a + r :=
  near_transfer_bound_mono (G := G) (H := on G A) (fun _ _ h => h.1) d hd hS hx

/- ## Truncated levels, without connectivity assumptions -/

private theorem level_radius_exists (G : SimpleGraph V) (S : Set V) (R : ℕ) (x : V) :
    ∃ n : ℕ, x ∈ near G S n ∨ R + 1 ≤ n :=
  ⟨R + 1, Or.inr le_rfl⟩

/-- Distance to `S` capped at `R + 1`, including that value for unreachable vertices. -/
noncomputable def truncatedLevel (G : SimpleGraph V) (S : Set V) (R : ℕ) (x : V) : ℕ := by
  classical
  exact Nat.find (level_radius_exists G S R x)

theorem truncatedLevel_le_cap (G : SimpleGraph V) (S : Set V) (R : ℕ) (x : V) :
    truncatedLevel G S R x ≤ R + 1 := by
  classical
  exact Nat.find_min' (level_radius_exists G S R x) (Or.inr le_rfl)

theorem truncatedLevel_spec (G : SimpleGraph V) (S : Set V) (R : ℕ) (x : V) :
    x ∈ near G S (truncatedLevel G S R x) ∨ R + 1 ≤ truncatedLevel G S R x := by
  classical
  exact Nat.find_spec (level_radius_exists G S R x)

theorem truncatedLevel_le_of_mem_near (hx : x ∈ near G S r) :
    truncatedLevel G S R x ≤ r := by
  classical
  exact Nat.find_min' (level_radius_exists G S R x) (Or.inl hx)

/-- Below the cap, levels characterize closed-neighborhood membership exactly. -/
theorem mem_near_iff_truncatedLevel_le (hrR : r ≤ R) :
    x ∈ near G S r ↔ truncatedLevel G S R x ≤ r := by
  constructor
  · exact truncatedLevel_le_of_mem_near
  · intro hx
    rcases truncatedLevel_spec G S R x with h | h
    · exact near_mono_radius hx h
    · omega

@[simp] theorem truncatedLevel_eq_zero_iff
    (G : SimpleGraph V) (S : Set V) (R : ℕ) (x : V) :
    truncatedLevel G S R x = 0 ↔ x ∈ S := by
  simpa only [Nat.le_zero, near_zero] using
    (mem_near_iff_truncatedLevel_le (G := G) (S := S) (x := x) (Nat.zero_le R)).symm

/-- The cap is attained exactly outside the radius-`R` closed neighborhood. -/
theorem truncatedLevel_eq_cap_iff (G : SimpleGraph V) (S : Set V) (R : ℕ) (x : V) :
    truncatedLevel G S R x = R + 1 ↔ x ∉ near G S R := by
  constructor
  · intro h hx
    have := truncatedLevel_le_of_mem_near (R := R) hx
    omega
  · intro hx
    have hcap := truncatedLevel_le_cap G S R x
    have hnot : ¬truncatedLevel G S R x ≤ R := by
      intro h
      exact hx ((mem_near_iff_truncatedLevel_le le_rfl).mpr h)
    omega

theorem truncatedLevel_adj_le (hxy : G.Adj x y) :
    truncatedLevel G S R x ≤ truncatedLevel G S R y + 1 := by
  rcases truncatedLevel_spec G S R y with hy | hy
  · exact truncatedLevel_le_of_mem_near (mem_near_of_adj hy hxy.symm)
  · exact (truncatedLevel_le_cap G S R x).trans (hy.trans (Nat.le_succ _))

/-- Bounded levels for annular induction. No finite-vertex assumption is required. -/
theorem exists_levels (G : SimpleGraph V) (S : Set V) (R : ℕ) :
    ∃ d : V → ℕ,
      (∀ x, d x ≤ R + 1) ∧
      (∀ x, d x = 0 ↔ x ∈ S) ∧
      (∀ {x y}, G.Adj x y → d x ≤ d y + 1) ∧
      (∀ r ≤ R, ∀ x, x ∈ near G S r ↔ d x ≤ r) := by
  refine ⟨truncatedLevel G S R, truncatedLevel_le_cap G S R,
    truncatedLevel_eq_zero_iff G S R, ?_, ?_⟩
  · intro x y hxy
    exact truncatedLevel_adj_le hxy
  · intro r hr x
    exact mem_near_iff_truncatedLevel_le hr

end E74
