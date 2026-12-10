import Submission.EG184.Tolerant184Separator
import Submission.EG184.Tolerant184Geodesic

/-! # Deterministic private parts with short mixed-fault-tolerant routing

`exists_tolerant_partition` is the separator/tolerance lemma of §4 of
`eg184-strong-interfaces.md` (mixed-cut and geodesic audit, §2 of the
adversarial audit). Here `h = Fintype.card V`. All graphs, including graphs
of spent edges, are undirected and simple. `Router` returns a simple walk on
**ambient vertex labels**, with edges in `G \ D` and full support in `P \ F`.
The part family is chosen *before* any endpoints or deletions.
-/

open SimpleGraph
open scoped Classical

namespace EG184Work.Tolerant184

variable {V : Type*} [Fintype V]

/-- Private routing specification, independent of how the parts were found.
`F` need not be contained in `P`, and `D` can be a spent graph on the whole
host. Using a walk of `G \ D` records edge avoidance in its type. -/
def Router (G : SimpleGraph V) (P : Finset V) (b L : ℕ) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, x ≠ y →
    ∀ D : SimpleGraph V, D ≤ G → D.maxDegree ≤ b →
    ∀ F : Finset V, F.card ≤ b → x ∉ F → y ∉ F →
      ∃ p : (G \ D).Walk x y, p.IsPath ∧ p.length ≤ L ∧ ∀ z ∈ p.support, z ∈ P \ F

theorem Router.mono_length {G : SimpleGraph V} {P : Finset V} {b L L' : ℕ}
    (r : Router G P b L) (hL : L ≤ L') : Router G P b L' := by
  intro x hx y hy hxy D hDG hD F hF hnx hny
  obtain ⟨p, hp, hlen, hsupp⟩ := r x hx y hy hxy D hDG hD F hF hnx hny
  exact ⟨p, hp, hlen.trans hL, hsupp⟩

/-- The per-survivor degree in the graph where the actual link must be found:
at least `a/3` with no floor loss. This uses only the weaker `a/2` part bound. -/
theorem surviving_degree {G D : SimpleGraph V} {P F : Finset V} {a b : ℕ}
    (hhalf : a ≤ 2 * (G.induce (P : Set V)).minDegree) (hsmall : 12 * b ≤ a)
    (hD : D.maxDegree ≤ b) (hF : F.card ≤ b) (v : (↑(P \ F) : Set V)) :
    a ≤ 3 * ((G \ D).induce (↑(P \ F) : Set V)).degree v := by
  let w : (P : Set V) := ⟨v, (Finset.mem_sdiff.mp v.prop).1⟩
  have h₁ := hhalf.trans (Nat.mul_le_mul_left 2 ((G.induce (P : Set V)).minDegree_le_degree w))
  rw [← degreeInto_eq_induce] at h₁
  change a ≤ 2 * degreeInto G P v.val at h₁
  have h₂ := degreeInto_delete_le G D P F v.val
  have h₃ := (D.degree_le_maxDegree v.val).trans hD
  have h : a ≤ 3 * degreeInto (G \ D) (P \ F) v := by omega
  rw [degreeInto_eq_induce _ _ v] at h
  simpa only [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard] using h

omit [Fintype V] in
/-- Find a geodesic in the allowed induced graph and embed it, without
changing its length or simplicity. The estimate uses the surviving order. -/
theorem exists_induced_link (K : SimpleGraph V) (R : Finset V) {x y : V}
    (hx : x ∈ R) (hy : y ∈ R) {a : ℕ}
    (hr : (K.induce (R : Set V)).Reachable ⟨x, hx⟩ ⟨y, hy⟩)
    (hd : ∀ v : (R : Set V), a ≤ 3 * (K.induce (R : Set V)).degree v) :
    ∃ p : K.Walk x y, p.IsPath ∧ p.length * a < 9 * R.card ∧ ∀ z ∈ p.support, z ∈ R := by
  obtain ⟨p, hpath, hlen⟩ := hr.exists_path_of_dist
  let e : K.induce (R : Set V) ↪g K := Embedding.induce _
  refine ⟨p.map e.toHom, hpath.map (f := e.toHom) e.injective, ?_, ?_⟩
  · change (p.map e.toHom).length * a < _
    rw [Walk.length_map, hlen]
    have hcard : Fintype.card (R : Set V) = R.card := Fintype.card_coe R
    rw [← hcard]
    apply dist_mul_lt_of_third_degree hr
    intro v
    simpa only [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard] using hd v
  · intro z hz
    change z ∈ (p.map e.toHom).support at hz
    rw [Walk.support_map] at hz
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
    exact w.prop

/-- Abstract tolerance plus half-degree in a part suffices for a short router.
In fact the length cap here uses the part's own order. -/
theorem MixedTolerant.router {G : SimpleGraph V} {P : Finset V} {a b : ℕ}
    (ht : MixedTolerant G P b) (ha : 0 < a) (hsmall : 12 * b ≤ a)
    (hhalf : a ≤ 2 * (G.induce (P : Set V)).minDegree) :
    Router G P b (9 * P.card / a) := by
  intro x hx y hy _ D hDG hD F hF hnx hny
  have hx' : x ∈ P \ F := Finset.mem_sdiff.mpr ⟨hx, hnx⟩
  have hy' : y ∈ P \ F := Finset.mem_sdiff.mpr ⟨hy, hny⟩
  have hc := ht D hDG hD F hF
  have hd := surviving_degree (G := G) (D := D) (P := P) (F := F) hhalf hsmall hD hF
  obtain ⟨p, hp, hlen, hsupp⟩ := exists_induced_link (G \ D) (P \ F) hx' hy' (a := a)
    (hc ⟨x, hx'⟩ ⟨y, hy'⟩) (fun v ↦ by
      simpa only [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard] using hd v)
  exact ⟨p, hp, (Nat.le_div_iff_mul_le ha).mpr (hlen.le.trans (Nat.mul_le_mul_left 9
    (Finset.card_le_card Finset.sdiff_subset))), hsupp⟩

/-- Compression-facing certificate. Inherited fields include exact coverage,
pairwise disjointness, nonemptiness, both counts, private degree and mixed
tolerance. The fixed length cap is independent of the part and all requests. -/
structure TolerantPartition (G : SimpleGraph V) (a b : ℕ) (S : Finset V)
    (parts : Finset (Finset V)) : Prop extends Separator G a b S parts where
  router : ∀ P ∈ parts, Router G P b (9 * Fintype.card V / a)

/-- Private parts for any pointwise degree lower bound. This version includes
the empty host and the case `b = 0`. -/
theorem exists_tolerant_partition_of_degree (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : ℕ} (ha : 0 < a)
    (hd : ∀ v, a ≤ G.degree v) (hb : 100 * Fintype.card V * b ≤ a^2) :
    ∃ S parts, TolerantPartition G a b S parts := by
  obtain ⟨S, parts, s⟩ := exists_separator G ha (fun v ↦ by
    simpa only [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard] using hd v) hb
  refine ⟨S, parts, s, ?_⟩
  intro P hP
  obtain ⟨v, _⟩ := s.parts_nonempty P hP
  have horder := (hd v).trans (G.degree_lt_card_verts v).le
  have hsmall : 100 * b ≤ a := by
    apply Nat.le_of_mul_le_mul_right _ ha
    calc
      100 * b * a ≤ 100 * b * Fintype.card V := Nat.mul_le_mul_left _ horder
      _ = 100 * Fintype.card V * b := by ring
      _ ≤ a * a := by simpa [pow_two] using hb
  exact ((s.tolerant P hP).router ha (by omega) (s.half_degree hP)).mono_length
    (Nat.div_le_div_right (Nat.mul_le_mul_left 9 P.card_le_univ))

/-- **Deterministic separator/tolerance lemma** on a finite simple graph of
order `h`. The number of parts is at most `⌊2h/a⌋`, the separator size at most
`⌊2h/a⌋ b`, and each private induced part has minimum degree at least `a/2`
(in fact `24a/25`). Every legal request gets a simple path of length at most
`⌊9h/a⌋`, with all vertices in its own surviving part. -/
theorem exists_tolerant_partition (G : SimpleGraph V) [DecidableRel G.Adj] {a b : ℕ} (ha : 0 < a)
    (hd : a ≤ G.minDegree) (hb : 100 * Fintype.card V * b ≤ a^2) :
    ∃ S parts, TolerantPartition G a b S parts :=
  exists_tolerant_partition_of_degree G ha (fun v ↦ hd.trans (G.minDegree_le_degree v)) hb

/- Nonintegral degree thresholds (as in the exterior application) -/

/-- No loss of slack is required for a real degree lower bound: integer
vertex degrees are at least its **ceiling**, which also increases the allowed
right-hand side of the small-budget hypothesis. -/
theorem exists_tolerant_partition_real (G : SimpleGraph V) [DecidableRel G.Adj]
    {a : ℝ} {b : ℕ} (ha : 0 < a)
    (hd : a ≤ (G.minDegree : ℝ)) (hb : 100 * (Fintype.card V : ℝ) * b ≤ a^2) :
    ∃ S parts, TolerantPartition G ⌈a⌉₊ b S parts := by
  apply exists_tolerant_partition G (Nat.ceil_pos.mpr ha) (Nat.ceil_le.mpr hd)
  exact_mod_cast hb.trans (pow_le_pow_left₀ ha.le (Nat.le_ceil a) 2)

/-- Read out the two count bounds, half-degree and uniform router directly
at the real threshold, taking the floor **after** division. -/
theorem TolerantPartition.real_bounds {G : SimpleGraph V} {a : ℝ} {b : ℕ}
    {S : Finset V} {parts : Finset (Finset V)} (t : TolerantPartition G ⌈a⌉₊ b S parts)
    (ha : 0 < a) :
    parts.card ≤ ⌊2 * (Fintype.card V : ℝ) / a⌋₊ ∧
    S.card ≤ ⌊2 * (Fintype.card V : ℝ) / a⌋₊ * b ∧
    ∀ P ∈ parts, a / 2 ≤ ((G.induce (P : Set V)).minDegree : ℝ) ∧
      Router G P b ⌊9 * (Fintype.card V : ℝ) / a⌋₊ := by
  have hquot (k : ℕ) : k * Fintype.card V / ⌈a⌉₊ ≤ ⌊(k : ℝ) * (Fintype.card V : ℝ) / a⌋₊ := by
    apply Nat.le_floor
    apply (le_div_iff₀ ha).mpr
    calc
      _ ≤ ((k * Fintype.card V / ⌈a⌉₊ : ℕ) : ℝ) * (⌈a⌉₊ : ℝ) := by gcongr; exact Nat.le_ceil a
      _ ≤ _ := by exact_mod_cast Nat.div_mul_le_self (k * Fintype.card V) ⌈a⌉₊
  refine ⟨t.count_le.trans (by simpa using hquot 2),
    t.omitted_le.trans (Nat.mul_le_mul_right b (by simpa using hquot 2)), ?_⟩
  intro P hP
  refine ⟨?_, (t.router P hP).mono_length (by simpa using hquot 9)⟩
  have h : (⌈a⌉₊ : ℝ) ≤ 2 * ((G.induce (P : Set V)).minDegree : ℝ) := by
    exact_mod_cast t.half_degree hP
  linarith [Nat.le_ceil a]

/-- The separator and path-length estimates in audit §2, at `a = s/(2X)`
and `b = ⌊s/X³⌋`. For this deterministic step `400 ≤ X` suffices; no extra
large-order cutoff or lower bound on `b` is necessary. -/
theorem audit_private_parts (G : SimpleGraph V) [DecidableRel G.Adj] {s : ℕ} {X : ℝ} (hs : 0 < s)
    (hh : Fintype.card V ≤ s) (hX : 400 ≤ X) (hd : (s : ℝ) / (2*X) ≤ G.minDegree) :
    let a := (s : ℝ) / (2*X)
    let b := ⌊(s : ℝ) / X^3⌋₊
    ∃ S parts, TolerantPartition G ⌈a⌉₊ b S parts ∧
      (parts.card : ℝ) ≤ 4*X ∧ (S.card : ℝ) ≤ 4*s / X^2 ∧
      ∀ P ∈ parts, Router G P b ⌊18*X⌋₊ := by
  let a := (s : ℝ) / (2*X)
  let b := ⌊(s : ℝ) / X^3⌋₊
  have hXp : 0 < X := by linarith
  have hsp : (0 : ℝ) < s := by exact_mod_cast hs
  have ha : 0 < a := div_pos hsp (by positivity)
  have hb : (b : ℝ) ≤ s / X^3 := Nat.floor_le (by positivity)
  have hh' : (Fintype.card V : ℝ) ≤ s := by exact_mod_cast hh
  have hbudget : 100 * (Fintype.card V : ℝ) * b ≤ a^2 := calc
    _ ≤ 100 * (s : ℝ) * (s / X^3) := by gcongr
    _ = (400 / X) * a^2 := by dsimp [a]; field_simp; ring
    _ ≤ 1 * a^2 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hXp).mpr (by simpa using hX)) (sq_nonneg _)
    _ = _ := one_mul _
  obtain ⟨S, parts, t⟩ := exists_tolerant_partition_real G ha hd hbudget
  obtain ⟨hg, _, hr⟩ := t.real_bounds ha
  have hratio (k : ℕ) : (k : ℝ) * (Fintype.card V : ℝ) / a ≤ 2*k*X := calc
    _ ≤ (k : ℝ) * s / a := by gcongr
    _ = _ := by dsimp [a]; field_simp
  have hcount : (parts.card : ℝ) ≤ 4 * X := calc
    _ ≤ (⌊2 * (Fintype.card V : ℝ) / a⌋₊ : ℝ) := by exact_mod_cast hg
    _ ≤ 2 * (Fintype.card V : ℝ) / a := Nat.floor_le (by positivity)
    _ ≤ _ := by have h := hratio 2; norm_num at h; exact h
  refine ⟨S, parts, t, hcount, ?_, fun P hP ↦ (hr P hP).2.mono_length
    (Nat.floor_mono (by have h := hratio 9; norm_num at h; exact h))⟩
  calc
    (S.card : ℝ) ≤ (parts.card : ℝ) * b := by
      exact_mod_cast t.omitted_per_split.trans (Nat.mul_le_mul_right b (Nat.sub_le _ _))
    _ ≤ (4*X) * ((s : ℝ) / X^3) := mul_le_mul hcount hb (by positivity) (by positivity)
    _ = _ := by field_simp

end EG184Work.Tolerant184
