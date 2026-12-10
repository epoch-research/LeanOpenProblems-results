import Submission.CatFacts

/-! # Cutting a caterpillar interval at its extended kernel

Each open end of the central interval contributes one ordinary arm. The arm and the kernel
share the adjacent main (the port), but not its tooth or its incident twig vertices.
-/

namespace Erdos571.Cat
open SimpleGraph Finset Function Erdos571.Port

variable {R : Type*} [Fintype R]

private def cutLo (k l a : ℕ) := if l < a then (a-1)*k else a*k
private def cutHi (k u b : ℕ) := if b < u then (b+1)*k else b*k

private lemma cutLo_bounds {k l a : ℕ} (h : l ≤ a) :
    l*k ≤ cutLo k l a ∧ cutLo k l a ≤ a*k := by
  unfold cutLo
  split_ifs with hl
  · exact ⟨Nat.mul_le_mul_right k (by omega), Nat.mul_le_mul_right k (by omega)⟩
  · exact ⟨Nat.mul_le_mul_right k h, le_rfl⟩

private lemma cutHi_bounds {k u b : ℕ} (h : b ≤ u) :
    b*k ≤ cutHi k u b ∧ cutHi k u b ≤ u*k := by
  unfold cutHi
  split_ifs with hr
  · exact ⟨Nat.mul_le_mul_right k (by omega), Nat.mul_le_mul_right k (by omega)⟩
  · exact ⟨le_rfl, Nat.mul_le_mul_right k h⟩

private lemma ordered_sites {k l u a b : ℕ} (hla : l ≤ a) (hab : a ≤ b) (hbu : b ≤ u) :
    l*k ≤ cutLo k l a ∧ cutLo k l a ≤ a*k ∧ a*k ≤ b*k ∧ b*k ≤ cutHi k u b ∧ cutHi k u b ≤ u*k :=
  ⟨(cutLo_bounds hla).1, (cutLo_bounds hla).2, Nat.mul_le_mul_right k hab,
   (cutHi_bounds hbu).1, (cutHi_bounds hbu).2⟩

private lemma part_mono (p : R → ℕ) {k l u lo hi l' u' lo' hi' : ℕ} {pins pins' : Finset ℕ}
    (hl : l' ≤ l) (hu : u ≤ u') (hlo : lo' ≤ lo) (hhi : hi ≤ hi') :
    (part p k l u lo hi pins).verts ⊆ (part p k l' u' lo' hi' pins').verts := by
  intro x hx
  cases x <;> simp only [axis_mem_verts, tooth_mem_verts, twig_mem_verts] at * <;> omega

private lemma reg_mono (p : R → ℕ) {k l u l' u' : ℕ} (hl : l' ≤ l) (hu : u ≤ u') :
    (reg p k l u).verts ⊆ (reg p k l' u').verts :=
  part_mono p hl hu (Nat.mul_le_mul_right k hl) (Nat.mul_le_mul_right k hu)

/-- The extended kernel never leaves the ordinary interval. -/
theorem kernel_verts_subset (p : R → ℕ) {k l u a b : ℕ}
    (hla : l ≤ a) (hab : a ≤ b) (hbu : b ≤ u) :
    (kernel p k l u a b).verts ⊆ (reg p k l u).verts := by
  obtain ⟨hlo, _, _, _, hhi⟩ := ordered_sites (k := k) hla hab hbu
  exact part_mono p hla hbu hlo hhi

/-- The tooth at the first main witnesses nonemptiness, even for a singleton interval. -/
theorem kernel_verts_nonempty (p : R → ℕ) {k l u a b : ℕ} (hab : a ≤ b) :
    (kernel p k l u a b).verts.Nonempty :=
  ⟨.tooth a, (tooth_mem_verts ..).mpr ⟨le_rfl, hab⟩⟩

private abbrev Both (P : Port.Part (Node R)) (x y : Node R) := x ∈ P.verts ∧ y ∈ P.verts

/-- This predicate uses explicit left/right alternatives until we reindex the open ends by `Fin`. -/
private abbrev Covered (p : R → ℕ) (k l u a b : ℕ) (x y : Node R) :=
  Both (kernel p k l u a b) x y ∨
    (l < a ∧ Both (reg p k l (a-1)) x y) ∨ (b < u ∧ Both (reg p k (b+1) u) x y)

private lemma covered_symm {p : R → ℕ} {k l u a b : ℕ} {x y : Node R}
    (h : Covered p k l u a b x y) : Covered p k l u a b y x := by
  rcases h with h | ⟨hl, h⟩ | ⟨hr, h⟩
  · exact .inl h.symm
  · exact .inr (.inl ⟨hl, h.symm⟩)
  · exact .inr (.inr ⟨hr, h.symm⟩)

/-- All vertices belonging to a single marked main (including its axis site) are covered
by the same piece. In particular an edge out to its tooth or twigs cannot straddle the cut. -/
private lemma main_covered (p : R → ℕ) {k l u a b i : ℕ} (hla : l ≤ a) (hbu : b ≤ u)
    (hil : l ≤ i) (hiu : i ≤ u) {x y : Node R} (hxy : Both (reg p k i i) x y) :
    Covered p k l u a b x y := by
  by_cases h₁ : i < a
  · have hs := reg_mono p (k := k) (u := i) hil (show i ≤ a-1 by omega)
    exact .inr (.inl ⟨by omega, hs hxy.1, hs hxy.2⟩)
  by_cases h₂ : b < i
  · have hs := reg_mono p (k := k) (l := i) (show b+1 ≤ i by omega) hiu
    exact .inr (.inr ⟨by omega, hs hxy.1, hs hxy.2⟩)
  have hai : a ≤ i := by omega
  have hib : i ≤ b := by omega
  have hs : (reg p k i i).verts ⊆ (kernel p k l u a b).verts :=
    part_mono p hai hib ((cutLo_bounds hla).2.trans (Nat.mul_le_mul_right k hai))
      ((Nat.mul_le_mul_right k hib).trans (cutHi_bounds hbu).1)
  exact .inl ⟨hs hxy.1, hs hxy.2⟩

/-- An axis edge crosses no gap: each arm's last site is also a kernel site. -/
private lemma axis_covered (p : R → ℕ) {k l u a b x y : ℕ} (hla : l ≤ a) (hbu : b ≤ u)
    (hxl : l*k ≤ x) (hxy : x ≤ y) (hgap : y ≤ x+1) (hyu : y ≤ u*k) :
    Covered p k l u a b (.axis x) (.axis y) := by
  by_cases h : x < cutLo k l a
  · have hl : l < a := by
      by_contra! hn
      have he : a = l := by omega
      simp [cutLo, he] at h
      omega
    have hx : x < (a-1)*k := by simpa [cutLo, hl] using h
    exact .inr (.inl ⟨hl, (axis_mem_verts ..).2 ⟨hxl, by omega⟩,
      (axis_mem_verts ..).2 ⟨by omega, by omega⟩⟩)
  by_cases h' : cutHi k u b < y
  · have hr : b < u := by
      by_contra! hn
      have he : b = u := by omega
      simp [cutHi, he] at h'
      omega
    have hx : (b+1)*k < y := by simpa [cutHi, hr] using h'
    exact .inr (.inr ⟨hr, (axis_mem_verts ..).2 ⟨by omega, by omega⟩,
      (axis_mem_verts ..).2 ⟨by omega, hyu⟩⟩)
  have hx : cutLo k l a ≤ x ∧ y ≤ cutHi k u b := by omega
  exact .inl ⟨(axis_mem_verts ..).2 ⟨hx.1, hxy.trans hx.2⟩,
    (axis_mem_verts ..).2 ⟨hx.1.trans hxy, hx.2⟩⟩

private lemma vertex_covered (p : R → ℕ) {k l u a b : ℕ} (hla : l ≤ a) (hbu : b ≤ u)
    {x : Node R} (hx : x ∈ (reg p k l u).verts) : Covered p k l u a b x x := by
  cases x with
  | axis t =>
    obtain ⟨hl, hu⟩ := (axis_mem_verts ..).mp hx
    exact axis_covered p hla hbu hl le_rfl (Nat.le_succ t) hu
  | tooth i =>
    obtain ⟨hl, hu⟩ := (tooth_mem_verts ..).mp hx
    apply main_covered p hla hbu hl hu
    simp [Both, reg]
  | twig r j =>
    obtain ⟨⟨hl, hu⟩, hj⟩ := (twig_mem_verts ..).mp hx
    apply main_covered p hla hbu hl hu
    simp [Both, reg, hj]

private lemma arc_covered (p : R → ℕ) {k l u a b : ℕ} (hla : l ≤ a) (hbu : b ≤ u)
    {x y : Node R} (hx : x ∈ (reg p k l u).verts) (hy : y ∈ (reg p k l u).verts)
    (he : arc p k x y) : Covered p k l u a b x y := by
  cases x with
  | axis t =>
    cases y with
    | axis s =>
      obtain rfl : s = t+1 := he
      exact axis_covered p hla hbu ((axis_mem_verts ..).mp hx).1 (Nat.le_succ t) le_rfl
        ((axis_mem_verts ..).mp hy).2
    | tooth i =>
      obtain rfl : t = i*k := he
      obtain ⟨hl, hu⟩ := (tooth_mem_verts ..).mp hy
      apply main_covered p hla hbu hl hu
      simp [Both, reg]
    | twig r j =>
      obtain ⟨rfl, rfl⟩ : t = p r*k ∧ j = 0 := he
      obtain ⟨⟨hl, hu⟩, h0⟩ := (twig_mem_verts ..).mp hy
      apply main_covered p hla hbu hl hu
      simp [Both, reg, h0]
  | tooth _ => cases y <;> exact he.elim
  | twig r j =>
    cases y with
    | axis _ | tooth _ => exact he.elim
    | twig s i =>
      obtain ⟨rfl, rfl⟩ : r = s ∧ i = j+1 := he
      obtain ⟨⟨hl, hu⟩, hj⟩ := (twig_mem_verts ..).mp hx
      have hi := ((twig_mem_verts ..).mp hy).2
      apply main_covered p hla hbu hl hu
      simp [Both, reg, hj, hi]

/-- Number only the open sides. `false` is the left side and `true` the right side. -/
private def openEnd (l u a b : ℕ) : Bool → Prop
  | false => l < a
  | true => b < u

private instance decOpenEnd {l u a b : ℕ} : DecidablePred (openEnd l u a b)
  | false => inferInstanceAs (Decidable (l < a))
  | true => inferInstanceAs (Decidable (b < u))

private abbrev Ends (l u a b : ℕ) := {s : Bool // openEnd l u a b s}
private abbrev Idx (l u a b : ℕ) := Fin (Fintype.card (Ends l u a b))

private noncomputable def side {l u a b : ℕ} (i : Idx l u a b) : Bool :=
  ((Fintype.equivFin (Ends l u a b)).symm i).val

private noncomputable def leftIdx {l u a b : ℕ} (h : l < a) : Idx l u a b :=
  Fintype.equivFin (Ends l u a b) ⟨false, h⟩
private noncomputable def rightIdx {l u a b : ℕ} (h : b < u) : Idx l u a b :=
  Fintype.equivFin (Ends l u a b) ⟨true, h⟩

@[simp] private lemma side_left {l u a b : ℕ} (h : l < a) :
    side (leftIdx (u := u) (b := b) h) = false := by simp [side, leftIdx]
@[simp] private lemma side_right {l u a b : ℕ} (h : b < u) :
    side (rightIdx (l := l) (a := a) h) = true := by simp [side, rightIdx]

private lemma all_ends {l u a b : ℕ} {P : Idx l u a b → Prop}
    (pl : ∀ h : l < a, P (leftIdx h)) (pr : ∀ h : b < u, P (rightIdx h)) : ∀ i, P i := by
  intro i
  obtain ⟨⟨(_|_), h⟩, rfl⟩ := (Fintype.equivFin (Ends l u a b)).surjective i
  · exact pl h
  · exact pr h

private lemma pairwise_ends {l u a b : ℕ} {P : Idx l u a b → Idx l u a b → Prop}
    (plr : ∀ hl hr, P (leftIdx hl) (rightIdx hr)) (prl : ∀ hr hl, P (rightIdx hr) (leftIdx hl)) :
    Pairwise P := by
  intro i j hn
  revert hn
  refine all_ends (P := fun t ↦ ∀ z, t ≠ z → P t z) ?_ ?_ i j
  · intro hl
    exact all_ends (fun _ hn ↦ (hn rfl).elim) (fun hr _ ↦ plr hl hr)
  · intro hr
    exact all_ends (fun hl _ ↦ prl hr hl) (fun _ hn ↦ (hn rfl).elim)

private noncomputable def armAt (p : R → ℕ) (k : ℕ) {l u a b : ℕ} (i : Idx l u a b) :=
  if side i then reg p k (b+1) u else reg p k l (a-1)
private noncomputable def mainAt {l u a b : ℕ} (i : Idx l u a b) : ℕ :=
  if side i then b+1 else a-1
private noncomputable def portAt (k : ℕ) {l u a b : ℕ} (i : Idx l u a b) : Node R :=
  .axis (mainAt i * k)
private noncomputable def stemAt (k : ℕ) {l u a b : ℕ} (i : Idx l u a b) : Node R :=
  .axis (if side i then (b+1)*k-1 else (a-1)*k+1)
private noncomputable def anchorAt {l u a b : ℕ} (i : Idx l u a b) : Node R :=
  .tooth (mainAt i)

private lemma kernel_eq (p : R → ℕ) (k l u a b : ℕ) :
    kernel p k l u a b = part p k a b (cutLo k l a) (cutHi k u b) (pinSites k l u a b) := rfl

private lemma left_step {l a : ℕ} (k : ℕ) (hl : l < a) : (a-1)*k + k = a*k := by
  rw [← Nat.succ_mul, show (a-1).succ = a by omega]

private lemma mem_pinSites {k l u a b x : ℕ} : x ∈ pinSites k l u a b ↔
    (l < a ∧ (a-1)*k = x) ∨ (b < u ∧ (b+1)*k = x) := by
  unfold pinSites
  split_ifs <;> simp_all [eq_comm]

omit [Fintype R] in
private lemma exists_port_iff (k l u a b : ℕ) (x : Node R) :
    (∃ i : Idx l u a b, portAt k i = x) ↔
      (l < a ∧ Node.axis ((a-1)*k) = x) ∨ (b < u ∧ Node.axis ((b+1)*k) = x) := by
  constructor
  · rintro ⟨i, hi⟩
    refine all_ends (P := fun j ↦ portAt k j = x → _) ?_ ?_ i hi
    · intro hl he
      exact .inl ⟨hl, by simpa [portAt, mainAt] using he⟩
    · intro hr he
      exact .inr ⟨hr, by simpa [portAt, mainAt] using he⟩
  · rintro (⟨hl, rfl⟩ | ⟨hr, rfl⟩)
    · exact ⟨leftIdx hl, by simp [portAt, mainAt]⟩
    · exact ⟨rightIdx hr, by simp [portAt, mainAt]⟩

private lemma injective_ends {l u a b : ℕ} {X : Type*} {f : Idx l u a b → X}
    (hlr : ∀ hl hr, f (leftIdx hl) ≠ f (rightIdx hr)) : Injective f := by
  have hp := pairwise_ends (P := fun i j ↦ f i ≠ f j) hlr (fun hr hl ↦ (hlr hl hr).symm)
  exact fun _ _ he ↦ by_contra fun hn ↦ hp hn he

private lemma reg_root_iff (p : R → ℕ) {k l u l' u' : ℕ} (hl : l' ≤ l) (hu : u ≤ u')
    {x : Node R} (hx : x ∈ (reg p k l u).verts) :
    x ∈ (reg p k l u).roots ↔ x ∈ (reg p k l' u').roots := by
  cases x <;> simp [reg] at hx ⊢ <;> omega

/-- The two embeddings are not merely indexed disjointly: different ends have different
sites, and even their inward neighbors are different since the subdivision length is ≥ 2. -/
private noncomputable def intervalJoin (p : R → ℕ) {k l u a b : ℕ} (hk : 2 ≤ k)
    (hla : l ≤ a) (hab : a ≤ b) (hbu : b ≤ u) :
    Join (tree p k) (col p k) (reg p k l u) (kernel p k l u a b) (Fintype.card (Ends l u a b)) := by
  have hk' : 0 < k := by omega
  have habk := Nat.mul_le_mul_right k hab
  have hlo := (cutLo_bounds (k := k) hla).2
  have hhi := (cutHi_bounds (k := k) hbu).1
  have rk : (b+1)*k = b*k+k := Nat.succ_mul b k
  have ll (hl : l < a) : l*k ≤ (a-1)*k := Nat.mul_le_mul_right k (by omega)
  have rr (hr : b < u) : (b+1)*k ≤ u*k := Nat.mul_le_mul_right k (by omega)
  have sep : (a-1)*k < (b+1)*k := (Nat.mul_lt_mul_right hk').mpr (by omega)
  have hp : Injective (portAt k : Idx l u a b → Node R) := by
    apply injective_ends
    intro hl hr
    simp [portAt, mainAt, sep.ne]
  have hs : Injective (stemAt k : Idx l u a b → Node R) := by
    apply injective_ends
    intro hl hr
    have := left_step k hl
    simp [stemAt]
    omega
  have ad : Disjoint (reg p k l (a-1)).verts (reg p k (b+1) u).verts := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    cases x <;> simp [reg] at hx hy <;> omega
  have reindex {x y : Node R} (hc : Covered p k l u a b x y) :
      Both (kernel p k l u a b) x y ∨ ∃ i : Idx l u a b, Both (armAt p k i) x y := by
    rcases hc with h | ⟨hl, h⟩ | ⟨hr, h⟩
    · exact .inl h
    · exact .inr ⟨leftIdx hl, by simpa [armAt] using h⟩
    · exact .inr ⟨rightIdx hr, by simpa [armAt] using h⟩
  exact {
    arm := armAt p k
    port := ⟨portAt k, hp⟩
    stem := ⟨stemAt k, hs⟩
    anchor := anchorAt
    k_sub := kernel_verts_subset p hla hab hbu
    a_sub := by
      apply all_ends
      · intro hl
        simp only [armAt, side_left, Bool.false_eq_true, ↓reduceIte]
        exact reg_mono p le_rfl (by omega)
      · intro hr
        simp only [armAt, side_right, ↓reduceIte]
        exact reg_mono p (by omega) le_rfl
    cover := by
      intro x hx
      rcases reindex (vertex_covered p hla hbu hx) with h | ⟨i, h⟩
      · exact .inl h.1
      · exact .inr ⟨i, h.1⟩
    edge_cover := fun _ hx _ hy he ↦ reindex (he.2.elim (arc_covered p hla hbu hx hy)
      (fun h ↦ covered_symm (arc_covered p hla hbu hy hx h)))
    meet := by
      apply all_ends
      · intro hl x
        have := ll hl
        have := left_step k hl
        cases x <;> simp [armAt, portAt, mainAt, reg, kernel_eq, cutLo, hl] <;> omega
      · intro hr x
        have := rr hr
        cases x <;> simp [armAt, portAt, mainAt, reg, kernel_eq, cutHi, hr] <;> omega
    arm_disj := pairwise_ends (fun _ _ ↦ by simpa [armAt] using ad)
      (fun _ _ ↦ by simpa [armAt] using ad.symm)
    k_root := by
      intro x hx
      change _ ↔ _ ∨ ∃ i : Idx l u a b, portAt k i = x
      rw [exists_port_iff]
      cases x <;> simp [kernel_eq, reg, mem_pinSites] at hx ⊢ <;> omega
    a_root := by
      apply all_ends
      · intro hl x
        simp only [armAt, side_left, Bool.false_eq_true, ↓reduceIte]
        exact reg_root_iff p le_rfl (by omega)
      · intro hr x
        simp only [armAt, side_right, ↓reduceIte]
        exact reg_root_iff p (by omega) le_rfl
    port_free := by intro i; simp [portAt, reg]
    stem_mem := by
      apply all_ends
      · intro hl
        have := left_step k hl
        simp [stemAt, kernel_eq, cutLo, hl]
        omega
      · intro hr
        simp [stemAt, kernel_eq, cutHi, hr]
        omega
    stem_unpinned := by
      apply all_ends
      · intro hl
        have := left_step k hl
        simp [stemAt, kernel_eq, mem_pinSites, hl]
        omega
      · intro hr
        simp [stemAt, kernel_eq, mem_pinSites, hr]
        have := Nat.mul_le_mul_right k (Nat.sub_le a 1)
        omega
    stem_edge := by
      apply all_ends
      · intro hl
        apply Adj.symm
        apply adj_of_arc
        simp [portAt, mainAt, stemAt, arc]
      · intro hr
        apply adj_of_arc
        simp [portAt, mainAt, stemAt, arc]
        omega
    anchor_mem := by
      apply all_ends <;> intro h <;> simp [armAt, anchorAt, mainAt, reg] <;> omega
    anchor_root := by
      apply all_ends <;> intro h <;> simp [armAt, anchorAt, mainAt, reg] <;> omega
    anchor_edge := fun i ↦ (adj_of_arc (p := p) (k := k)
      (x := portAt k i) (y := anchorAt i) rfl).symm
    anchor_shore := by
      apply all_ends
      · intro hl
        simp [col, depth, anchorAt, mainAt, stemAt]
      · intro hr
        simp [col, depth, anchorAt, mainAt, stemAt]
        omega
  }

/-- In fact there are one or two ports: exactly the open ends of `[a,b]` in `[l,u]`. -/
theorem exists_kernel_cutCert (p : R → ℕ) {k l u a b n : ℕ} (hk : 2 ≤ k)
    (hla : l ≤ a) (hab : a ≤ b) (hbu : b ≤ u) (hun : u ≤ n) (hopen : l < a ∨ b < u) :
    ∃ C : CutCert (tree p k) (col p k) (InRegions p k n) (reg p k l u) (kernel p k l u a b),
      0 < C.ports ∧ C.ports ≤ 2 := by
  let D := intervalJoin p hk hla hab hbu
  have hk' : 0 < k := by omega
  obtain ⟨_, klo, habk, khi, _⟩ := ordered_sites (k := k) hla hab hbu
  have rk : (b+1)*k = b*k+k := Nat.succ_mul b k
  have core : (Shape (kernel p k l u a b) (tree p k)).Connected :=
    part_connected p (pinSites k l u a b) hk' hab klo khi
  -- Strip only the movable axis sites; the teeth and twigs in the core are untouched.
  have hm (x : Node R) : x ∈ D.scaffold.verts ↔
      x ∈ (kernel p k l u a b).verts ∧ ¬∃ i : Idx l u a b, portAt k i = x := by
    classical
    simp only [Join.scaffold, mem_sdiff, mem_map, mem_univ, true_and]
    rfl
  let lo := if l < a then (a-1)*k+1 else a*k
  let hi := if b < u then (b+1)*k-1 else b*k
  have hlo : lo ≤ a*k := by
    unfold lo
    split_ifs with hl
    · have := left_step k hl
      omega
    · rfl
  have hhi : b*k ≤ hi := by unfold hi; split_ifs <;> omega
  have fixed : (Shape D.scaffold (tree p k)).Connected := by
    apply connected_of_part_mem p hk' hab hlo hhi
    · intro x
      rw [hm, exists_port_iff]
      simp only [kernel_eq, axis_mem_verts, Node.axis.injEq]
      dsimp only [lo, hi, cutLo, cutHi]
      split_ifs <;> omega
    · intro i
      rw [hm, exists_port_iff]
      simp [kernel_eq]
    · intro r j
      rw [hm, exists_port_iff]
      simp [kernel_eq]
  -- The central main at `a*k` witnesses *strict* inclusion for every arm.
  have center : Node.axis (a*k) ∈ (reg p k l u).verts :=
    (axis_mem_verts ..).mpr ⟨Nat.mul_le_mul_right k hla, Nat.mul_le_mul_right k (hab.trans hbu)⟩
  have missing : ∀ i, Node.axis (a*k) ∉ (D.arm i).verts := by
    change ∀ i : Idx l u a b, Node.axis (a*k) ∉ (armAt p k i).verts
    apply all_ends
    · intro hl
      have := left_step k hl
      simp [armAt, reg]
      omega
    · intro hr
      simp [armAt, reg]
      omega
  let C : CutCert (tree p k) (col p k) (InRegions p k n) (reg p k l u) (kernel p k l u a b) := {
    ports := Fintype.card (Ends l u a b)
    glue := D
    core_conn := core
    fixed_conn := fixed
    smaller := fun i ↦ Finset.card_lt_card ((Finset.ssubset_iff_of_subset (D.a_sub i)).mpr
      ⟨.axis (a*k), center, missing i⟩)
    arms := by
      change ∀ i : Idx l u a b, InRegions p k n (armAt p k i)
      apply all_ends
      · intro hl
        exact ⟨l, a-1, by omega, by omega, by simp [armAt]⟩
      · intro hr
        exact ⟨b+1, u, by omega, hun, by simp [armAt]⟩
  }
  refine ⟨C, ?_⟩
  change 0 < Fintype.card (Ends l u a b) ∧ Fintype.card (Ends l u a b) ≤ 2
  refine ⟨Fintype.card_pos_iff.mpr ?_, ?_⟩
  · rcases hopen with hl | hr
    · exact ⟨⟨false, hl⟩⟩
    · exact ⟨⟨true, hr⟩⟩
  · exact Fintype.card_subtype_le (openEnd l u a b)

/-- Cut an ordinary caterpillar region around a nonempty interval of mains with an open side. -/
theorem kernel_cutCert (p : R → ℕ) {k l u a b n : ℕ} (hk : 2 ≤ k)
    (hla : l ≤ a) (hab : a ≤ b) (hbu : b ≤ u) (hun : u ≤ n) (hopen : l < a ∨ b < u) :
    Nonempty (CutCert (tree p k) (col p k) (InRegions p k n) (reg p k l u) (kernel p k l u a b)) :=
  (exists_kernel_cutCert p hk hla hab hbu hun hopen).elim (fun C _ ↦ ⟨C⟩)

end Erdos571.Cat
