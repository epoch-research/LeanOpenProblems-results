import Submission.LowerJoin

/-!
# The classical general Erdős--Szekeres lower construction

The indexed construction uses cup-cap blocks and iterated high joins. It has
`2^k` points and excludes every convex subset of size `k + 2`.
-/
open EuclideanGeometry
namespace Erdos107.Lower

/-- An actual finite family in the real plane, with the indicated size and
upper bounds on cups, caps, and subsets avoiding the two forbidden patterns. -/
def Realizes (N u c h : ℕ) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (p : α → ℝ²),
    Fintype.card α = N ∧ Regular p ∧ Bounds p u c h

lemma realizes_one {u c h : ℕ} (hu : 1 ≤ u) (hc : 1 ≤ c) (hh : 1 ≤ h) :
    Realizes 1 u c h := by
  refine ⟨Unit, inferInstance, fun _ ↦ point 0 0, Fintype.card_unit, ?_, ?_⟩
  · exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ _ _ hlt _ ↦ False.elim (lt_irrefl _ hlt)⟩
  · have he (s : Finset Unit) : s.card ≤ 1 := by simpa using s.card_le_univ
    exact ⟨fun s _ ↦ (he s).trans hu, fun s _ ↦ (he s).trans hc, fun s _ ↦ (he s).trans hh⟩

lemma Realizes.join {N₁ u₁ c₁ h₁ N₂ u₂ c₂ h₂ u c h : ℕ}
    (hp : Realizes N₁ u₁ c₁ h₁) (hq : Realizes N₂ u₂ c₂ h₂)
    (hu₁ : u₁ + 1 ≤ u) (hu₂ : u₂ ≤ u)
    (hc₁ : c₁ ≤ c) (hc₂ : c₂ + 1 ≤ c)
    (hh₁ : h₁ ≤ h) (hh₂ : h₂ ≤ h) (hh : u₁ + c₂ ≤ h) :
    Realizes (N₁ + N₂) u c h := by
  obtain ⟨α, iα, p, hcardp, rp, bp⟩ := hp
  obtain ⟨β, iβ, q, hcardq, rq, bq⟩ := hq
  let := iα
  let := iβ
  obtain ⟨q', hsame, H⟩ := exists_high p q
  refine ⟨α ⊕ β, inferInstance, Sum.elim p q', ?_, H.regular rp (hsame.regular rq), ?_⟩
  · rw [Fintype.card_sum, hcardp, hcardq]
  · exact H.bounds rp (hsame.regular rq) bp (hsame.bounds bq) hu₁ hu₂ hc₁ hc₂ hh₁ hh₂ hh

/-- The ordinary binomial cup-cap construction, with one-based bounds. -/
theorem cupcap (a b : ℕ) :
    Realizes ((a + b).choose a) (a + 1) (b + 1) (a + b + 1) := by
  induction a generalizing b with
  | zero =>
      simpa using (realizes_one (u := 1) (c := b + 1) (h := b + 1)
        (by omega) (by omega) (by omega))
  | succ a ih =>
      induction b with
      | zero =>
          simpa using (realizes_one (u := a + 2) (c := 1) (h := a + 2)
            (by omega) (by omega) (by omega))
      | succ b ihb =>
          have hj := (ih (b + 1)).join ihb
            (u := a + 1 + 1) (c := b + 1 + 1) (h := a + 1 + (b + 1) + 1)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          convert hj using 1
          · rw [show a + 1 + (b + 1) = (a + b + 1) + 1 by omega,
              Nat.choose_succ_succ']
            congr 2; omega

/-- A cap-chain of cup-cap blocks, implemented entirely using high joins. -/
theorem cap_chain (N i : ℕ) (hi : i ≤ N) :
    Realizes (∑ j ∈ Finset.range (i + 1), N.choose j) (i + 1) (N + 1) (N + 1) := by
  induction i with
  | zero =>
      simpa using (realizes_one (u := 1) (c := N + 1) (h := N + 1)
        (by omega) (by omega) (by omega))
  | succ i ih =>
      have he : i + 1 + (N - (i + 1)) = N := by omega
      have hb : Realizes (N.choose (i + 1)) (i + 1 + 1) (N - (i + 1) + 1) (N + 1) := by
        simpa only [he] using cupcap (i + 1) (N - (i + 1))
      have hj := (ih (by omega)).join hb
        (u := i + 1 + 1) (c := N + 1) (h := N + 1)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      simpa only [Finset.sum_range_succ] using hj

/-- A realizable family of `2^N` points, with every obstruction-free subset
of cardinality at most `N+1`. -/
theorem power_realizes (N : ℕ) : Realizes (2 ^ N) (N + 1) (N + 1) (N + 1) := by
  simpa only [Nat.sum_range_choose] using cap_chain N N le_rfl

variable {α : Type*}

lemma Regular.injective {p : α → ℝ²} (hp : Regular p) : Function.Injective p :=
  fun _ _ h ↦ hp.inj (congrArg (fun x : ℝ² ↦ x 0) h)

/-- Sorted nonzero determinants imply the actual geometric general-position property. -/
lemma Regular.nonTrilinear {p : α → ℝ²} (hp : Regular p) :
    NonTrilinear (Set.range p) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _ ⟨c, rfl⟩ hab hbc hac
  have hx_ab : p a 0 ≠ p b 0 := fun h ↦ hab (congrArg p (hp.inj h))
  have hx_bc : p b 0 ≠ p c 0 := fun h ↦ hbc (congrArg p (hp.inj h))
  have hx_ac : p a 0 ≠ p c 0 := fun h ↦ hac (congrArg p (hp.inj h))
  rcases lt_or_gt_of_ne hx_ab with hab | hab
  · rcases lt_or_gt_of_ne hx_bc with hbc | hbc
    · exact noncollinear_of_orient_ne (hp.gp a b c hab hbc)
    · rcases lt_or_gt_of_ne hx_ac with hac | hac
      · simpa only [Set.insert_eq, Set.union_comm, Set.union_left_comm, Set.union_assoc] using
          noncollinear_of_orient_ne (hp.gp a c b hac hbc)
      · simpa only [Set.insert_eq, Set.union_comm, Set.union_left_comm, Set.union_assoc] using
          noncollinear_of_orient_ne (hp.gp c a b hac hab)
  · rcases lt_or_gt_of_ne hx_ac with hac | hac
    · simpa only [Set.insert_eq, Set.union_comm, Set.union_left_comm, Set.union_assoc] using
        noncollinear_of_orient_ne (hp.gp b a c hab hac)
    · rcases lt_or_gt_of_ne hx_bc with hbc | hbc
      · simpa only [Set.insert_eq, Set.union_comm, Set.union_left_comm, Set.union_assoc] using
          noncollinear_of_orient_ne (hp.gp b c a hbc hac)
      · simpa only [Set.insert_eq, Set.union_comm, Set.union_left_comm, Set.union_assoc] using
          noncollinear_of_orient_ne (hp.gp c b a hbc hab)

lemma orient_cycle (a b c : ℝ²) : orient b c a = orient a b c := by
  unfold orient
  ring

lemma orient_swap23 (a b c : ℝ²) : orient a c b = -orient a b c := by
  unfold orient
  ring

lemma orient_swap12 (a b c : ℝ²) : orient b a c = -orient a b c := by
  unfold orient
  ring

/-- A coordinate proof of the closed-triangle containment test. -/
lemma triangle_mem {a b c x : ℝ²} (hd : 0 < orient a b c)
    (ha : 0 ≤ orient b c x) (hb : 0 ≤ orient c a x) (hc : 0 ≤ orient a b x) :
    x ∈ convexHull ℝ ({a, b, c} : Set ℝ²) := by
  let w : Fin 3 → ℝ := ![orient b c x, orient c a x, orient a b x]
  let z : Fin 3 → ℝ² := ![a, b, c]
  have hsum : ∑ i : Fin 3, w i = orient a b c := by
    simp [w, Fin.sum_univ_succ, orient]
    ring
  have hw (i : Fin 3) (_ : i ∈ (Finset.univ : Finset (Fin 3))) : 0 ≤ w i := by
    fin_cases i <;> assumption
  have hz (i : Fin 3) (_ : i ∈ (Finset.univ : Finset (Fin 3))) :
      z i ∈ ({a, b, c} : Set ℝ²) := by
    fin_cases i <;> simp [z]
  have hh := Finset.centerMass_mem_convexHull (Finset.univ : Finset (Fin 3))
    hw (hsum.symm ▸ hd) hz
  have he : (Finset.univ : Finset (Fin 3)).centerMass w z = x := by
    rw [Finset.centerMass, hsum]
    simp only [w, z, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.sum_univ_zero, add_zero]
    ext i
    fin_cases i
    · change (orient a b c)⁻¹ * (orient b c x * a 0 +
        (orient c a x * b 0 + orient a b x * c 0)) = x 0
      field_simp [hd.ne']
      unfold orient
      ring
    · change (orient a b c)⁻¹ * (orient b c x * a 1 +
        (orient c a x * b 1 + orient a b x * c 1)) = x 1
      field_simp [hd.ne']
      unfold orient
      ring
  exact he ▸ hh


/-- Convex independence excludes both bad sorted four-point patterns. -/
lemma good_of_convexIndep {p : α → ℝ²} {s : Finset α}
    (hs : ConvexIndep (p '' (s : Set α))) : Good p s := by
  intro a ha b hb c hc d hd hab hbc hcd
  have hpa : p a ∈ p '' (s : Set α) := ⟨a, ha, rfl⟩
  have hpb : p b ∈ p '' (s : Set α) := ⟨b, hb, rfl⟩
  have hpc : p c ∈ p '' (s : Set α) := ⟨c, hc, rfl⟩
  have hpd : p d ∈ p '' (s : Set α) := ⟨d, hd, rfl⟩
  constructor
  · intro hn hp₁ hp₂ hp₃
    have ht : p b ∈ convexHull ℝ ({p a, p c, p d} : Set ℝ²) := by
      apply triangle_mem hp₂
      · simpa only [orient_cycle] using hp₃.le
      · rw [← orient_cycle (p d) (p a) (p b)]
        exact hp₁.le
      · rw [orient_swap23]
        linarith
    apply hs (p b) hpb
    apply convexHull_mono (t := p '' (s : Set α) \ {p b}) ?_ ht
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff, Set.mem_sdiff,
      Set.mem_singleton_iff]
    refine ⟨⟨hpa, ?_⟩, ⟨hpc, ?_⟩, ⟨hpd, ?_⟩⟩
    · intro he
      exact hab.ne (congrArg (fun v : ℝ² ↦ v 0) he)
    · intro he
      exact hbc.ne (congrArg (fun v : ℝ² ↦ v 0) he.symm)
    · intro he
      exact (hbc.trans hcd).ne (congrArg (fun v : ℝ² ↦ v 0) he.symm)
  · intro hn₁ hn₂ hn₃ hp
    have ht : p c ∈ convexHull ℝ ({p b, p a, p d} : Set ℝ²) := by
      apply triangle_mem
      · rw [orient_swap12]
        linarith
      · rw [orient_swap23]
        linarith
      · rw [← orient_cycle (p d) (p b) (p c)]
        exact hp.le
      · rw [orient_swap12]
        linarith
    apply hs (p c) hpc
    apply convexHull_mono (t := p '' (s : Set α) \ {p c}) ?_ ht
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff, Set.mem_sdiff,
      Set.mem_singleton_iff]
    refine ⟨⟨hpb, ?_⟩, ⟨hpa, ?_⟩, ⟨hpd, ?_⟩⟩
    · intro he
      exact hbc.ne (congrArg (fun v : ℝ² ↦ v 0) he)
    · intro he
      exact (hab.trans hbc).ne (congrArg (fun v : ℝ² ↦ v 0) he)
    · intro he
      exact hcd.ne (congrArg (fun v : ℝ² ↦ v 0) he.symm)


/-- Convert the indexed construction to the geometric finset formulation. -/
theorem Realizes.counterexample {N u c h : ℕ} (H : Realizes N u c h) :
    ∃ s : Finset ℝ², s.card = N ∧ NonTrilinear (s : Set ℝ²) ∧
      ¬ HasConvexNGon (h + 1) (s : Set ℝ²) := by
  classical
  obtain ⟨α, iα, p, hcard, rp, bp⟩ := H
  let := iα
  let s : Finset ℝ² := Finset.univ.image p
  refine ⟨s, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ rp.injective, Finset.card_univ, hcard]
  · simpa only [s, Finset.coe_image, Finset.coe_univ, Set.image_univ] using rp.nonTrilinear
  · rintro ⟨t, htcard, hts, ht⟩
    let v : Finset α := Finset.univ.filter (fun a ↦ p a ∈ t)
    have he : v.image p = t := by
      ext x
      constructor
      · intro hx
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
        exact (Finset.mem_filter.mp ha).2
      · intro hx
        obtain ⟨a, _, hpa⟩ := Finset.mem_image.mp (show x ∈ s from hts hx)
        exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr
          ⟨Finset.mem_univ a, by simpa only [hpa] using hx⟩, hpa⟩
    have hv : ConvexIndep (p '' (v : Set α)) := by
      rw [← Finset.coe_image, he]
      exact ht
    have hvcard : v.card = t.card := by
      rw [← he, Finset.card_image_of_injective _ rp.injective]
    have := bp.good v (good_of_convexIndep hv)
    omega

end Erdos107.Lower

namespace Erdos107

/-- The classical Erdős--Szekeres lower-bound construction for every polygon
size at least three. The vertices are actual points of the real plane. -/
theorem exists_lower_counterexample (n : ℕ) (hn : 3 ≤ n) :
    ∃ s : Finset ℝ², s.card = 2 ^ (n - 2) ∧ NonTrilinear (s : Set ℝ²) ∧
      ¬ HasConvexNGon n (s : Set ℝ²) := by
  have he : n - 2 + 1 + 1 = n := by omega
  simpa only [he] using (Lower.power_realizes (n - 2)).counterexample

/-- The subtraction-free version of the same construction. -/
theorem exists_lower_counterexample_add_three (k : ℕ) :
    ∃ s : Finset ℝ², s.card = 2 ^ (k + 1) ∧ NonTrilinear (s : Set ℝ²) ∧
      ¬ HasConvexNGon (k + 3) (s : Set ℝ²) := by
  simpa only [show k + 1 + 1 + 1 = k + 3 by omega] using
    (Lower.power_realizes (k + 1)).counterexample

end Erdos107
