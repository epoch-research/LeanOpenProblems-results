import FormalConjecturesUtil

/-! # Clean displacement classes in a twinned unit-circle packet

Each marked unit circle has center `q`, three primaries `a,b,c`, and an opposite lens
point `r=a+b-q` at distance one from `twin c`. After removing a set controlled just by
the maximum number of the `a` on a unit circle, at most four marks per hub have any
given displacement `b-a`. In a large packet with a common hub one can therefore avoid
repetitions in all three of `a`, `b` and `b-a` simultaneously.
-/

open Finset EuclideanGeometry
open scoped EuclideanGeometry

namespace Erdos104.CleanTwin

private theorem two_circles (u v : ℝ²) (huv : u ≠ v) (s : Finset ℝ²)
    (h : ∀ p ∈ s, dist p u = 1 ∧ dist p v = 1) : s.card ≤ 2 := by
  classical
  by_contra! hc
  obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz⟩ := Finset.two_lt_card_iff.mp hc
  let U : Sphere ℝ² := ⟨u, 1⟩
  let V : Sphere ℝ² := ⟨v, 1⟩
  have huv' : U ≠ V := fun e => huv (congrArg Sphere.center e)
  have mem {p : ℝ²} (hp : p ∈ s) : p ∈ U ∧ p ∈ V :=
    ⟨mem_sphere.2 (h p hp).1, mem_sphere.2 (h p hp).2⟩
  exact (eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two (by simp) huv' hxy
    (mem hx).1 (mem hy).1 (mem hz).1 (mem hx).2 (mem hy).2 (mem hz).2).elim
    (fun e => hxz e.symm) (fun e => hyz e.symm)

/-- The centers are the marks themselves, ensuring different marks have different sites. -/
structure Marks where
  sites : Finset ℝ²
  a : ℝ² → ℝ²
  b : ℝ² → ℝ²
  c : ℝ² → ℝ²
  twin : ℝ² → ℝ²
  ab_ne : ∀ q ∈ sites, a q ≠ b q
  c_ne : ∀ q ∈ sites, c q ≠ twin (c q)
  unit_a : ∀ q ∈ sites, dist q (a q) = 1
  unit_b : ∀ q ∈ sites, dist (b q) q = 1
  unit_c : ∀ q ∈ sites, dist q (c q) = 1
  unit_twin : ∀ q ∈ sites, dist (a q + b q - q) (twin (c q)) = 1

namespace Marks

variable (m : Marks)

/-- First unit arm from the source primary. -/
def x (q : ℝ²) : ℝ² := q - m.a q
/-- Second unit arm to the target primary. -/
def y (q : ℝ²) : ℝ² := m.b q - q
/-- Directed displacement, used as an additional matching color. -/
def shift (q : ℝ²) : ℝ² := m.b q - m.a q
/-- Only these marks can violate the four-per-shift bound at a hub. -/
def Bad (q : ℝ²) : Prop := m.c q - m.x q = m.twin (m.c q) - m.y q

noncomputable instance : DecidablePred m.Bad := fun p => Classical.propDecidable (m.Bad p)

private theorem nx {q : ℝ²} (h : q ∈ m.sites) : ‖m.x q‖ = 1 := by
  simpa only [x, ← dist_eq_norm] using m.unit_a q h

private theorem ny {q : ℝ²} (h : q ∈ m.sites) : ‖m.y q‖ = 1 := by
  simpa only [y, ← dist_eq_norm] using m.unit_b q h

theorem x_add_y (q : ℝ²) : m.x q + m.y q = m.shift q := by unfold x y shift; abel

private theorem source_dist {q : ℝ²} (h : q ∈ m.sites) : dist (m.a q) (m.c q - m.x q) = 1 := by
  rw [dist_eq_norm, show m.a q - (m.c q - m.x q) = q - m.c q by unfold x; abel, ← dist_eq_norm]
  exact m.unit_c q h

private theorem source_twin {q : ℝ²} (h : q ∈ m.sites) :
    dist (m.a q) (m.twin (m.c q) - m.y q) = 1 := by
  rw [dist_eq_norm,
    show m.a q - (m.twin (m.c q) - m.y q) = m.a q + m.b q - q - m.twin (m.c q) by unfold y; abel,
    ← dist_eq_norm]
  exact m.unit_twin q h

private theorem a_inj_fixed_x {s : Finset ℝ²} {v : ℝ²} (hf : ∀ q ∈ s, m.x q = v) :
    Set.InjOn m.a (↑s : Set ℝ²) := by
  intro q hq r hr he
  have hx : q - m.a q = r - m.a r := (hf q hq).trans (hf r hr).symm
  rw [he] at hx
  exact sub_left_inj.mp hx

/-- A fixed exceptional hub contributes at most twice the largest on-circle source count. -/
theorem bad_hub_le {s : Finset ℝ²} (hs : s ⊆ m.sites) {p : ℝ²}
    (hh : ∀ q ∈ s, m.c q = p) (hb : ∀ q ∈ s, m.Bad q) {H : ℕ}
    (hpop : ∀ q ∈ s, ((m.sites.image m.a).filter fun w => dist w (m.c q - m.x q) = 1).card ≤ H) :
    s.card ≤ 2 * H := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨q₀,hq₀⟩
  · simp
  have hne := m.c_ne q₀ (hs hq₀)
  rw [hh _ hq₀] at hne
  have hsize : (s.image m.x).card ≤ 2 := by
    apply two_circles 0 (p - m.twin p) (Ne.symm (sub_ne_zero.mpr hne))
    intro v hv
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hv
    have he := hb q hq
    unfold Bad at he
    rw [hh q hq] at he
    refine ⟨by simpa using m.nx (hs hq), ?_⟩
    rw [dist_eq_norm, show m.x q - (p - m.twin p) = m.y q by linear_combination (norm := abel) - he]
    exact m.ny (hs hq)
  calc
    s.card ≤ H * (s.image m.x).card := by
      apply Finset.card_le_mul_card_image s H
      intro v hv
      obtain ⟨qᵥ,hqᵥ,hv⟩ := Finset.mem_image.mp hv
      have hcap := hpop qᵥ hqᵥ
      rw [hh _ hqᵥ, hv] at hcap
      let T := s.filter fun q => m.x q = v
      have hx {q} (hq : q ∈ T) : m.x q = v := (Finset.mem_filter.mp hq).2
      have hT : T ⊆ s := Finset.filter_subset _ _
      apply le_trans (Finset.card_le_card_of_injOn (t := (m.sites.image m.a).filter
        (fun w => dist w (p - v) = 1)) m.a ?_ (m.a_inj_fixed_x (fun _ h => hx h))) hcap
      intro q hq
      refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (hs (hT hq)), ?_⟩
      rw [← hh q (hT hq), ← hx hq]
      exact m.source_dist (hs (hT hq))
    _ ≤ 2 * H := by simpa [mul_comm] using Nat.mul_le_mul_left H hsize

/-- Nonexceptional marks at one hub have uniformly bounded multiplicity per displacement,
independently of the size of each cell or the source-circle concentrations. -/
theorem fiber_le_four {s : Finset ℝ²} (hs : s ⊆ m.sites) {p t : ℝ²}
    (hh : ∀ q ∈ s, m.c q = p) (ht : ∀ q ∈ s, m.shift q = t) (hb : ∀ q ∈ s, ¬m.Bad q) :
    s.card ≤ 4 := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨q₀,hq₀⟩
  · simp
  have ht0 : t ≠ 0 := by
    rw [← ht q₀ hq₀]
    exact sub_ne_zero.mpr (m.ab_ne q₀ (hs hq₀)).symm
  have hsize : (s.image m.x).card ≤ 2 := by
    apply two_circles 0 t ht0.symm
    intro v hv
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hv
    refine ⟨by simpa using m.nx (hs hq), ?_⟩
    rw [dist_eq_norm, ← ht q hq, ← x_add_y, show m.x q - (m.x q + m.y q) = -(m.y q) by abel,
      norm_neg]
    exact m.ny (hs hq)
  calc
    s.card ≤ 2 * (s.image m.x).card := by
      apply Finset.card_le_mul_card_image s 2
      intro v _
      let T := s.filter fun q => m.x q = v
      have hT : T ⊆ s := Finset.filter_subset _ _
      have hx {q} (hq : q ∈ T) : m.x q = v := (Finset.mem_filter.mp hq).2
      have hy {q} (hq : q ∈ T) : m.y q = t-v := by
        rw [← ht q (hT hq), ← x_add_y, ← hx hq]; abel
      change T.card ≤ 2
      rw [← Finset.card_image_of_injOn (m.a_inj_fixed_x (fun _ h => hx h))]
      rcases T.eq_empty_or_nonempty with he | ⟨q₁,hq₁⟩
      · simp [he]
      have hne := hb q₁ (hT hq₁)
      unfold Bad at hne
      rw [hh q₁ (hT hq₁), hx hq₁, hy hq₁] at hne
      apply two_circles _ _ hne
      intro w hw
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hw
      rw [← hh q (hT hq), ← hx hq, ← show m.y q = t - m.x q by rw [hx hq, hy hq]]
      exact ⟨m.source_dist (hs (hT hq)), m.source_twin (hs (hT hq))⟩
    _ ≤ 4 := Nat.mul_le_mul_left 2 hsize


/-- Keep all nonexceptional sites. The deletion count is small if the source has no
large unit-circle concentration; no restriction on where the twins are located is used. -/
theorem prune {H : ℕ}
    (hpop : ∀ o : ℝ², ((m.sites.image m.a).filter fun w => dist w o = 1).card ≤ H) :
    ∃ S ⊆ m.sites,
      m.sites.card ≤ S.card + (m.sites.image m.c).card * (2 * H) ∧
      ∀ (T : Finset ℝ²), T ⊆ S → ∀ p t, (∀ q ∈ T, m.c q = p) →
        (∀ q ∈ T, m.shift q = t) → T.card ≤ 4 := by
  classical
  let B := m.sites.filter m.Bad
  let S := m.sites.filter fun q => ¬m.Bad q
  have hB : B ⊆ m.sites := Finset.filter_subset _ _
  have hS : S ⊆ m.sites := Finset.filter_subset _ _
  refine ⟨S,hS,?_,?_⟩
  · have hc : B.card ≤ (m.sites.image m.c).card * (2 * H) := by
      rw [Finset.card_eq_sum_card_fiberwise (f := m.c) (t := m.sites.image m.c)
        (fun _ h => Finset.mem_image_of_mem _ (hB h))]
      calc
        _ ≤ ∑ _ ∈ m.sites.image m.c, 2 * H := by
          apply Finset.sum_le_sum
          intro p _
          apply m.bad_hub_le (Finset.Subset.trans (Finset.filter_subset _ _) hB)
            (p := p) (fun _ h => (Finset.mem_filter.mp h).2) _ (fun _ _ => hpop _)
          exact fun _ h => (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
        _ = _ := by simp
    have htotal : B.card + S.card = m.sites.card := Finset.card_filter_add_card_filter_not ..
    omega
  · intro T hT p t hp ht
    exact m.fiber_le_four (hT.trans hS) hp ht (fun _ hq => (Finset.mem_filter.mp (hT hq)).2)

end Marks

section Matching
variable {α β γ δ : Type*}

/-- Greedy matching with three arbitrary colors. A color may have larger than unit
multiplicity. No disjointness of the input color types or labels is needed. -/
theorem exists_clean (S : Finset α) (f : α → β) (g : α → γ) (v : α → δ)
    (F G V k : ℕ) [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    (hf : ∀ y, (S.filter fun i => f i = y).card ≤ F)
    (hg : ∀ y, (S.filter fun i => g i = y).card ≤ G)
    (hv : ∀ y, (S.filter fun i => v i = y).card ≤ V)
    (hk : (k - 1) * (F + G + V) < S.card ∨ k = 0) :
    ∃ T ⊆ S, T.card = k ∧ Set.InjOn f T ∧ Set.InjOn g T ∧ Set.InjOn v T := by
  classical
  induction k generalizing S with
  | zero => exact ⟨∅,Finset.empty_subset _,rfl,by simp,by simp,by simp⟩
  | succ k ih =>
    have hk : k * (F+G+V) < S.card := by simpa using hk
    obtain ⟨i,hi⟩ := Finset.card_pos.mp ((Nat.zero_le _).trans_lt hk)
    let b₁ := S.filter fun j => f j = f i
    let b₂ := S.filter fun j => g j = g i
    let b₃ := S.filter fun j => v j = v i
    let B := b₁ ∪ b₂ ∪ b₃
    let S' := S \ B
    have hB : B ⊆ S := Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _)) (Finset.filter_subset _ _)
    have hS : S' ⊆ S := Finset.sdiff_subset
    have hcB : B.card ≤ F+G+V := calc
      _ ≤ (b₁.card+b₂.card)+b₃.card := (Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      _ ≤ _ := Nat.add_le_add (Nat.add_le_add (hf _) (hg _)) (hv _)
    have hcard : S'.card+B.card = S.card := Finset.card_sdiff_add_card_eq_card hB
    obtain ⟨T, hT, hsize, hfi, hgi, hvi⟩ := ih S'
      (fun y => (Finset.card_le_card (Finset.filter_subset_filter _ hS)).trans (hf y))
      (fun y => (Finset.card_le_card (Finset.filter_subset_filter _ hS)).trans (hg y))
      (fun y => (Finset.card_le_card (Finset.filter_subset_filter _ hS)).trans (hv y)) (by
        cases k with
        | zero => exact Or.inr rfl
        | succ k => exact Or.inl (by rw [Nat.succ_sub_one, Nat.succ_mul] at *; omega))
    have avoids (j : α) (hj : j ∈ T) : f j ≠ f i ∧ g j ≠ g i ∧ v j ≠ v i := by
      have hnot : j ∉ B := (Finset.mem_sdiff.mp (hT hj)).2
      simpa [B,b₁,b₂,b₃,(hT.trans hS) hj,not_or,and_assoc] using hnot
    have hi' : i ∉ T := fun h => (avoids i h).1 rfl
    refine ⟨insert i T, Finset.insert_subset hi (hT.trans hS), by simp [hi',hsize], ?_, ?_, ?_⟩
    · rw [Finset.coe_insert, Set.injOn_insert hi']
      exact ⟨hfi,fun ⟨j,hj,he⟩ => (avoids j hj).1 he⟩
    · rw [Finset.coe_insert, Set.injOn_insert hi']
      exact ⟨hgi,fun ⟨j,hj,he⟩ => (avoids j hj).2.1 he⟩
    · rw [Finset.coe_insert, Set.injOn_insert hi']
      exact ⟨hvi,fun ⟨j,hj,he⟩ => (avoids j hj).2.2 he⟩
end Matching

section Rich

/-- Points from a finite primary set on the indicated unit circle. -/
noncomputable def pointsOn (A : Finset ℝ²) (o : ℝ²) : Finset ℝ² := A.filter (dist · o = 1)

/-- Rich circle bound, counting ordered pairs of distinct points. -/
theorem rich_pairs (A R : Finset ℝ²) (h : ℕ) (hh : ∀ o ∈ R, h+1 ≤ (pointsOn A o).card) :
    R.card * h^2 ≤ 2 * A.card^2 := by
  classical
  let inc (o : ℝ²) (p : ℝ² × ℝ²) := dist p.1 o = 1 ∧ dist p.2 o = 1
  have hsize (o : ℝ²) (ho : o ∈ R) : h^2 ≤ (A.offDiag.bipartiteAbove inc o).card := by
    have heq : A.offDiag.bipartiteAbove inc o = (pointsOn A o).offDiag := by
      ext p
      simp only [Finset.bipartiteAbove,inc,pointsOn,Finset.mem_filter,Finset.mem_offDiag]
      tauto
    rw [heq,Finset.offDiag_card, ← Nat.mul_sub_one, sq]
    exact Nat.mul_le_mul (Nat.le_of_succ_le (hh _ ho)) (Nat.le_sub_one_of_lt (hh _ ho))
  calc
    _ ≤ ∑ o ∈ R, (A.offDiag.bipartiteAbove inc o).card := by simpa using Finset.sum_le_sum hsize
    _ = _ := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow inc
    _ ≤ ∑ _ ∈ A.offDiag, 2 := by
      apply Finset.sum_le_sum
      intro p hp
      apply two_circles p.1 p.2 (Finset.mem_offDiag.mp hp).2.2
      intro o ho
      have hh := (Finset.mem_filter.mp ho).2
      change dist p.1 o = 1 ∧ dist p.2 o = 1 at hh
      simpa only [dist_comm o] using hh
    _ ≤ _ := by simp [Finset.offDiag_card, sq]; omega

end Rich

namespace Marks
variable (m : Marks)

/-- The two translated circle centers used to detect exceptional marks. -/
def sourceCenter (q : ℝ²) : ℝ² := m.c q - m.x q
/-- Target analogue of `sourceCenter`. -/
def targetCenter (q : ℝ²) : ℝ² := m.c q + m.y q

private def swap (m : Marks) : Marks where
  sites := m.sites
  a := m.b
  b := m.a
  c := m.c
  twin := m.twin
  ab_ne q h := (m.ab_ne q h).symm
  c_ne := m.c_ne
  unit_a q h := (dist_comm ..).trans (m.unit_b q h)
  unit_b q h := (dist_comm ..).trans (m.unit_a q h)
  unit_c := m.unit_c
  unit_twin q h := by simpa [add_comm (m.b q)] using m.unit_twin q h

private theorem swap_bad {q : ℝ²} (hb : m.Bad q) : m.swap.Bad q := by
  change m.c q - (q-m.b q) = m.twin (m.c q) - (m.a q-q)
  change m.c q - (q-m.a q) = m.twin (m.c q) - (m.b q-q) at hb
  linear_combination (norm := abel) hb

private theorem bad_light_source {s : Finset ℝ²} (hs : s ⊆ m.sites) (hb : ∀ q ∈ s, m.Bad q)
    {h : ℕ} (hlight : ∀ q ∈ s, (pointsOn (m.sites.image m.a) (m.sourceCenter q)).card ≤ h) :
    s.card ≤ (2 * h) * (m.sites.image m.c).card := by
  classical
  apply Finset.card_le_mul_card_image_of_maps_to
    (fun _ hq => Finset.mem_image_of_mem m.c (hs hq))
  intro p _
  apply m.bad_hub_le ((Finset.filter_subset _ _).trans hs) (p := p) (fun _ hq => (Finset.mem_filter.mp hq).2)
  · exact fun _ hq => hb _ (Finset.mem_filter.mp hq).1
  · exact fun _ hq => hlight _ (Finset.mem_filter.mp hq).1

private theorem bad_light_target {s : Finset ℝ²} (hs : s ⊆ m.sites) (hb : ∀ q ∈ s, m.Bad q)
    {h : ℕ} (hlight : ∀ q ∈ s, (pointsOn (m.sites.image m.b) (m.targetCenter q)).card ≤ h) :
    s.card ≤ (2 * h) * (m.sites.image m.c).card := by
  apply m.swap.bad_light_source hs (fun _ hq => m.swap_bad (hb _ hq))
  intro q hq
  change (pointsOn (m.sites.image m.b) (m.c q - (q - m.b q))).card ≤ h
  rw [show m.c q - (q - m.b q) = m.targetCenter q by unfold targetCenter y; abel]
  exact hlight q hq

/-- At most two marked centers for a fixed displacement and a fixed source primary. -/
theorem fixed_shift_le {s : Finset ℝ²} (hs : s ⊆ m.sites) {v : ℝ²} (hv : ∀ q ∈ s, m.shift q = v) :
    s.card ≤ 2 * (m.sites.image m.a).card := by
  classical
  apply Finset.card_le_mul_card_image_of_maps_to (fun _ hq => Finset.mem_image_of_mem m.a (hs hq))
  intro p _
  rcases (s.filter fun q => m.a q = p).eq_empty_or_nonempty with he | ⟨q₀,hq₀⟩
  · simp [he]
  have hne : v ≠ 0 := (hv _ (Finset.mem_filter.mp hq₀).1) ▸
    sub_ne_zero.mpr (m.ab_ne q₀ (hs (Finset.mem_filter.mp hq₀).1)).symm
  apply two_circles p (p+v) (by simpa using hne)
  intro q hq
  have h₁ := (Finset.mem_filter.mp hq).1
  have h₂ := (Finset.mem_filter.mp hq).2
  have he : p + v = m.b q := by rw [← h₂, ← hv q h₁]; unfold shift; abel
  rw [he, ← h₂, dist_comm q (m.b q)]
  exact ⟨m.unit_a q (hs h₁), m.unit_b q (hs h₁)⟩

/-- If the source and target translated circles of every `q` are among two lists,
all the displacements come from the differences of these lists. -/
theorem double_rich_le {s : Finset ℝ²} (hs : s ⊆ m.sites) (A B : Finset ℝ²)
    (hA : ∀ q ∈ s, m.sourceCenter q ∈ A) (hB : ∀ q ∈ s, m.targetCenter q ∈ B) :
    s.card ≤ (2 * (m.sites.image m.a).card) * (B.card * A.card) := by
  classical
  apply le_trans (Finset.card_le_mul_card_image_of_maps_to (f := m.shift) (t := Finset.image₂ (·-·) B A)
    (fun q hq => ?_) (2*(m.sites.image m.a).card) ?_) (Nat.mul_le_mul_left _ (Finset.card_image₂_le ..))
  · intro v _
    exact m.fixed_shift_le ((Finset.filter_subset _ _).trans hs) (fun _ hq => (Finset.mem_filter.mp hq).2)
  · exact Finset.mem_image₂.mpr ⟨_,hB q hq,_,hA q hq, by unfold targetCenter sourceCenter shift x y; abel⟩

private theorem rich_size {P R : Finset ℝ²} {n d h : ℕ} (hp : P.card ≤ n) (hd : n ≤ d*h) (hh : 0<h)
    (hr : ∀ o ∈ R, h+1 ≤ (pointsOn P o).card) : R.card ≤ 2*d^2 := by
  apply Nat.le_of_mul_le_mul_right (c := h^2) _ (by positivity)
  calc
    _ ≤ 2 * P.card^2 := rich_pairs P R h hr
    _ ≤ 2 * (d*h)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hp.trans hd) _)
    _ = _ := by ring

/-- Uniform quantitative exceptional-site estimate. For example, take `h=⌊n/d⌋+1`,
followed by fixed `d` large and then `n` large. No concentration condition is required. -/
theorem exceptional_bound {n d h : ℕ} (ha : (m.sites.image m.a).card ≤ n)
    (hb : (m.sites.image m.b).card ≤ n) (hc : (m.sites.image m.c).card ≤ n)
    (hd : n ≤ d*h) (hh : 0<h) :
    (m.sites.filter m.Bad).card ≤ 4*h*n + 8*d^4*n := by
  classical
  let A := m.sites.image m.a
  let B := m.sites.image m.b
  let X := m.sites.filter m.Bad
  let S := X.filter fun q => (pointsOn A (m.sourceCenter q)).card ≤ h
  let T := X.filter fun q => (pointsOn B (m.targetCenter q)).card ≤ h
  let W := X.filter fun q => h+1 ≤ (pointsOn A (m.sourceCenter q)).card ∧
    h+1 ≤ (pointsOn B (m.targetCenter q)).card
  let R := (m.sites.image m.sourceCenter).filter fun o => h+1 ≤ (pointsOn A o).card
  let U := (m.sites.image m.targetCenter).filter fun o => h+1 ≤ (pointsOn B o).card
  have hX : X ⊆ m.sites := Finset.filter_subset _ _
  have hS : S ⊆ X := Finset.filter_subset _ _
  have hT : T ⊆ X := Finset.filter_subset _ _
  have hW : W ⊆ X := Finset.filter_subset _ _
  have hbad {q} (hq : q ∈ X) : m.Bad q := (Finset.mem_filter.mp hq).2
  have cS := (m.bad_light_source (hS.trans hX) (fun q hq => hbad (hS hq))
    (fun q hq => (Finset.mem_filter.mp hq).2)).trans (Nat.mul_le_mul_left _ hc)
  have cT := (m.bad_light_target (hT.trans hX) (fun q hq => hbad (hT hq))
    (fun q hq => (Finset.mem_filter.mp hq).2)).trans (Nat.mul_le_mul_left _ hc)
  have cR : R.card ≤ 2*d^2 := rich_size ha hd hh fun _ hq => (Finset.mem_filter.mp hq).2
  have cU : U.card ≤ 2*d^2 := rich_size hb hd hh fun _ hq => (Finset.mem_filter.mp hq).2
  have cW : W.card ≤ 2*n*((2*d^2)*(2*d^2)) := by
    apply (m.double_rich_le (hW.trans hX) R U ?_ ?_).trans
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) (Nat.mul_le_mul cU cR))
    · exact fun _ hq => Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (hX (hW hq)), (Finset.mem_filter.mp hq).2.1⟩
    · exact fun _ hq => Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (hX (hW hq)), (Finset.mem_filter.mp hq).2.2⟩
  have cover : X ⊆ S ∪ T ∪ W := by
    intro q hq
    simp only [S,T,W,Finset.mem_union,Finset.mem_filter,hq,true_and]
    omega
  calc
    X.card ≤ _ := Finset.card_le_card cover
    _ ≤ S.card+T.card+W.card := (Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    _ ≤ _ := Nat.add_le_add (Nat.add_le_add cS cT) cW
    _ = _ := by ring

/-- The exceptional mass is little-o of `n²`, uniformly in all the actual marks. -/
theorem exceptional_eventually (k : ℕ) : ∃ n₀, ∀ n ≥ n₀, ∀ m : Marks,
    (m.sites.image m.a).card ≤ n → (m.sites.image m.b).card ≤ n → (m.sites.image m.c).card ≤ n →
    k * (m.sites.filter m.Bad).card ≤ n^2 := by
  let d := 8*k+1
  refine ⟨8*k+16*k*d^4, ?_⟩
  intro n hn m ha hb hc
  have hpos : 0<d := Nat.succ_pos _
  have h₁ : 2*(4*k*(n/d)) ≤ n := calc
    _ = (8*k)*(n/d) := by ring
    _ ≤ d*(n/d) := Nat.mul_le_mul_right _ (Nat.le_succ _)
    _ ≤ n := by simpa [Nat.mul_comm] using Nat.div_mul_le_self n d
  have h₂ : 2*(4*k+8*k*d^4) ≤ n := by convert hn using 1; ring
  have hs : 4*k*(n/d)+4*k+8*k*d^4 ≤ n := by omega
  calc k * (m.sites.filter m.Bad).card
    _ ≤ k*(4*(n/d+1)*n+8*d^4*n) := Nat.mul_le_mul_left _
      (m.exceptional_bound ha hb hc (Nat.le_of_lt (Nat.lt_mul_div_succ n hpos)) (Nat.succ_pos _))
    _ = (4*k*(n/d)+4*k+8*k*d^4)*n := by ring
    _ ≤ n^2 := by simpa [sq] using Nat.mul_le_mul_right _ hs

/-- An `8(k−1)+1`-site visit at a common hub, after pruning `Bad`, contains a clean
matching of size `k`. Repeated endpoints or displacements cannot occur in the output. -/
theorem packet {s : Finset ℝ²} (hs : s ⊆ m.sites) {p : ℝ²} (hubs : ∀ q ∈ s, m.c q = p)
    (ha : ∀ q ∈ s, m.a q ≠ p) (hb : ∀ q ∈ s, m.b q ≠ p) (hg : ∀ q ∈ s, ¬m.Bad q)
    (k : ℕ) (hk : (k-1)*8 < s.card ∨ k=0) :
    ∃ T ⊆ s, T.card = k ∧ Set.InjOn m.a T ∧ Set.InjOn m.b T ∧ Set.InjOn m.shift T := by
  classical
  apply exists_clean s m.a m.b m.shift 2 2 4 k _ _ _ hk
  · intro u
    by_cases hu : u=p
    · subst u
      have he : s.filter (m.a · = p) = ∅ := by simpa using ha
      simp [he]
    · apply two_circles u p hu
      intro q hq
      obtain ⟨hq', rfl⟩ := Finset.mem_filter.mp hq
      rw [← hubs _ hq']
      exact ⟨m.unit_a q (hs hq'), m.unit_c q (hs hq')⟩
  · intro u
    by_cases hu : u=p
    · subst u
      have he : s.filter (m.b · = p) = ∅ := by simpa using hb
      simp [he]
    · apply two_circles u p hu
      intro q hq
      obtain ⟨hq', rfl⟩ := Finset.mem_filter.mp hq
      rw [← hubs _ hq', dist_comm q (m.b q)]
      exact ⟨m.unit_b q (hs hq'), m.unit_c q (hs hq')⟩
  · intro v
    apply m.fiber_le_four ((Finset.filter_subset _ _).trans hs) (p := p) (t := v)
    · exact fun _ hq => hubs _ (Finset.mem_filter.mp hq).1
    · exact fun _ hq => (Finset.mem_filter.mp hq).2
    · exact fun _ hq => hg _ (Finset.mem_filter.mp hq).1

end Marks
end Erdos104.CleanTwin
