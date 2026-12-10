import FormalConjecturesUtil
import Submission.FieldRecovery
import Submission.FixedChord
import Submission.GridVariation
import Submission.TwinFiber
import Submission.RecoveryStep
import Submission.PacketCount
import Submission.PacketQuadratic
import Submission.ClassBudget

/-!
# Erdős Problem 104

*References:*
- [erdosproblems.com/104](https://www.erdosproblems.com/104)
- [El84] Elekes, G., *{$n$} points in the plane can determine $n^{3/2}$ unit circles*. Combinatorica
  (1984), 131.
- [Er75h] Erdős, P., *Some problems on elementary geometry*. Austral. Math. Soc. Gaz. (1975), 2-3.
- [Er81d] Erdős, P., *Some applications of graph theory and combinatorial methods to number theory
  and geometry*. Algebraic methods in graph theory, Vol. I, II (Szeged, 1978) (1981), 137-148.
- [Er92e] Erdős, Pál, *Some Unsolved problems in Geometry, Number Theory and Combinatorics*. Eureka
  (1992), 44-48.
- [HaMe86] Harborth, Heiko and Mengersen, Ingrid, *Point sets with many unit circles*. Discrete
  Math. (1986), 193--197.
-/

open Filter
open scoped EuclideanGeometry

namespace Erdos104

open EuclideanGeometry

/-- The number of distinct unit circles containing at least three points of `P`. -/
noncomputable def unitCircleCount (P : Finset ℝ²) : ℕ :=
  Set.ncard {s : Sphere ℝ² | s.radius = 1 ∧ 3 ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard}

/-- The set of unit-circle counts attained by configurations of `n` points in the plane. -/
noncomputable def possibleUnitCircleCounts (n : ℕ) : Set ℕ :=
  {k | ∃ P : Finset ℝ², P.card = n ∧ unitCircleCount P = k}

/-- The maximum number of qualifying unit circles attained by a configuration of `n` points. -/
noncomputable def maxUnitCircleCount (n : ℕ) : ℕ :=
  sSup (possibleUnitCircleCounts n)

/-- Unit circles through two specified distinct points can be covered by a set of size two. -/
private lemma two_point_unit_cover (p q : ℝ²) (hpq : p ≠ q) :
    ∃ C : Finset (Sphere ℝ²), C.card ≤ 2 ∧
      ∀ s : Sphere ℝ², s.radius = 1 → p ∈ s → q ∈ s → s ∈ C := by
  classical
  let S : Set (Sphere ℝ²) := {s | s.radius = 1 ∧ p ∈ s ∧ q ∈ s}
  by_cases hS : S.Nontrivial
  · obtain ⟨a, ha, b, hb, hab⟩ := hS
    refine ⟨{a, b}, by simp [hab], ?_⟩
    intro s hs hsp hsq
    obtain ⟨ha₁, hap, haq⟩ := ha
    obtain ⟨hb₁, hbp, hbq⟩ := hb
    have hne : a.center ≠ b.center := fun h => hab (Sphere.ext h (ha₁.trans hb₁.symm))
    rcases eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (V := ℝ²) finrank_euclideanSpace_fin hpq hne
      ((mem_sphere'.mp hap).trans ha₁) ((mem_sphere'.mp hbp).trans hb₁)
      ((mem_sphere'.mp hsp).trans hs) ((mem_sphere'.mp haq).trans ha₁)
      ((mem_sphere'.mp hbq).trans hb₁) ((mem_sphere'.mp hsq).trans hs) with h | h
    · simp [Sphere.ext h (hs.trans ha₁.symm)]
    · simp [Sphere.ext h (hs.trans hb₁.symm)]
  · by_cases h : S.Nonempty
    · obtain ⟨a, ha⟩ := h
      refine ⟨{a}, by simp, ?_⟩
      intro s hs hsp hsq
      exact Finset.mem_singleton.mpr (Set.not_nontrivial_iff.mp hS ⟨hs, hsp, hsq⟩ ha)
    · exact ⟨∅, by simp, fun s hs hsp hsq => (h ⟨s, hs, hsp, hsq⟩).elim⟩

/-- The set counted by `unitCircleCount` is genuinely finite. -/
lemma finite_qualifying_circles (P : Finset ℝ²) :
    Set.Finite {s : Sphere ℝ² | s.radius = 1 ∧ 3 ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard} := by
  classical
  have hc (z : P.offDiag) := two_point_unit_cover z.1.1 z.1.2 (Finset.mem_offDiag.mp z.2).2.2
  choose C hc₁ hc₂ using hc
  refine (Finset.univ.biUnion C).finite_toSet.subset ?_
  intro s ⟨hs, ht⟩
  obtain ⟨p, ⟨hp, hps⟩, q, ⟨hq, hqs⟩, hpq⟩ := (Set.one_lt_ncard
    (P.finite_toSet.sep (· ∈ s))).mp (by omega : 1 < {p ∈ (P : Set ℝ²) | p ∈ s}.ncard)
  let z : P.offDiag := ⟨(p, q), Finset.mem_offDiag.mpr ⟨hp, hq, hpq⟩⟩
  exact Finset.mem_biUnion.mpr ⟨z, Finset.mem_univ _, hc₂ z s hs hps hqs⟩

/-- Counting pairs on each qualifying circle gives a universal quadratic bound. -/
lemma unitCircleCount_mul_three_le (P : Finset ℝ²) :
    unitCircleCount P * 3 ≤ P.card * (P.card - 1) := by
  classical
  let T := (finite_qualifying_circles P).toFinset
  let r (s : Sphere ℝ²) (z : ℝ² × ℝ²) := z.1 ∈ s ∧ z.2 ∈ s
  have h₁ (s : Sphere ℝ²) (hs : s ∈ T) : 6 ≤ (P.offDiag.bipartiteAbove r s).card := by
    have hs' := ((finite_qualifying_circles P).mem_toFinset.mp hs).2
    have e : P.offDiag.bipartiteAbove r s = (P.filter (· ∈ s)).offDiag := by
      ext z
      simp only [Finset.mem_bipartiteAbove, Finset.mem_offDiag, Finset.mem_filter, r]
      tauto
    have h3 : 3 ≤ (P.filter (· ∈ s)).card := by
      simpa only [← Set.ncard_coe_finset, Finset.coe_filter, Finset.mem_coe] using hs'
    rw [e, Finset.offDiag_card, ← Nat.mul_sub_one]
    exact Nat.le_trans (by decide : 6 ≤ 3 * (3 - 1)) (Nat.mul_le_mul h3 (Nat.sub_le_sub_right h3 1))
  have h₂ (z : ℝ² × ℝ²) (hz : z ∈ P.offDiag) : (T.bipartiteBelow r z).card ≤ 2 := by
    obtain ⟨C, hC, hC'⟩ := two_point_unit_cover z.1 z.2 (Finset.mem_offDiag.mp hz).2.2
    refine (Finset.card_le_card ?_).trans hC
    intro s hs
    obtain ⟨h, h'⟩ := (Finset.mem_bipartiteBelow r).mp hs
    exact hC' s ((finite_qualifying_circles P).mem_toFinset.mp h).1 h'.1 h'.2
  have h := Finset.card_nsmul_le_card_nsmul r h₁ h₂
  have he : T.card = unitCircleCount P := by
    rw [unitCircleCount, Set.ncard_eq_toFinset_card _ (finite_qualifying_circles P)]
  simp only [nsmul_eq_mul, Nat.cast_id, he, Finset.offDiag_card, ← Nat.mul_sub_one] at h
  omega

lemma bddAbove_possibleUnitCircleCounts (n : ℕ) : BddAbove (possibleUnitCircleCounts n) := by
  refine ⟨n * (n - 1), ?_⟩
  intro k ⟨P, hP, hk⟩
  have h := unitCircleCount_mul_three_le P
  rw [hP, hk] at h
  omega

lemma unitCircleCount_le_maxUnitCircleCount (P : Finset ℝ²) :
    unitCircleCount P ≤ maxUnitCircleCount P.card :=
  le_csSup (bddAbove_possibleUnitCircleCounts _) (show unitCircleCount P ∈ possibleUnitCircleCounts P.card from
    ⟨P, rfl, rfl⟩)

lemma conjecture_follows_of_config_bound
    (h : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ P : Finset ℝ², N ≤ P.card →
      (unitCircleCount P : ℝ) ≤ ε * (P.card : ℝ) ^ 2) :
    (fun n : ℕ => (maxUnitCircleCount n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ 2) := by
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  apply Filter.eventually_atTop.2
  refine ⟨N, fun n hn => ?_⟩
  simp only [Real.norm_eq_abs, abs_sq, Nat.abs_cast]
  obtain ⟨P, hP⟩ := Infinite.exists_subset_card_eq ℝ² n
  obtain ⟨Q, hQ, hkQ⟩ := Nat.sSup_mem (s := possibleUnitCircleCounts n)
    ⟨_, ⟨P, hP, rfl⟩⟩ (bddAbove_possibleUnitCircleCounts n)
  rw [maxUnitCircleCount, ← hkQ, ← hQ]
  exact hN Q (hQ ▸ hn)

lemma disproof_follows_of_config_lower
    (c : ℝ) (hc : 0 < c)
    (h : ∀ N : ℕ, ∃ P : Finset ℝ², N ≤ P.card ∧ c * (P.card : ℝ) ^ 2 ≤ (unitCircleCount P : ℝ)) :
    ¬ (fun n : ℕ => (maxUnitCircleCount n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ 2) := by
  intro ho
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (ho.bound (by linarith : 0 < c / 2))
  obtain ⟨P, hP, hP'⟩ := h (N+1)
  have hb := hN P.card (by omega)
  simp only [Real.norm_eq_abs, abs_sq, Nat.abs_cast] at hb
  have hp0 : 0 < (P.card : ℝ) := by exact_mod_cast (show 0 < P.card by omega)
  have hmax : (unitCircleCount P : ℝ) ≤ maxUnitCircleCount P.card := by exact_mod_cast unitCircleCount_le_maxUnitCircleCount P
  nlinarith [mul_pos hc (sq_pos_of_pos hp0)]

/-- A three-coordinate Loomis--Whitney bound with one common bound on all
three projections (a simple form of the graph triangle count bound). -/
lemma triple_pairs_count {α : Type*} (T : Finset (α × α × α)) (E : Finset (α × α))
    (hT : ∀ t ∈ T, (t.1,t.2.1) ∈ E ∧ (t.1,t.2.2) ∈ E ∧ (t.2.1,t.2.2) ∈ E) :
    T.card ^ 2 ≤ E.card ^ 3 := by
  classical
  let K (z : α × α) := T.filter (fun t => (t.1,t.2.1) = z)
  let F (x : α) := E.filter (fun z => z.1 = x)
  let A := E.image Prod.fst ∪ E.image Prod.snd
  have h1 : T.card = ∑ z ∈ E, (K z).card := Finset.card_eq_sum_card_fiberwise
    (f := fun t : α × α × α => (t.1,t.2.1)) (fun x hx => (hT x hx).1)
  have ha : E.card = ∑ x ∈ A, (F x).card := Finset.card_eq_sum_card_fiberwise
    (f := Prod.fst) (fun x hx => Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx))
  have h2 (z : α × α) : (K z).card ≤ (F z.1).card := by
    refine Finset.card_le_card_of_injOn (fun t => (t.1,t.2.2)) ?_ ?_
    · intro t ht
      obtain ⟨ht, h⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨(hT t ht).2.1, by simp [←h]⟩
    · intro t ht u hu he
      have et := (Finset.mem_filter.mp ht).2
      have eu := (Finset.mem_filter.mp hu).2
      have he' : (t.1,t.2.2)=(u.1,u.2.2) := he
      exact Prod.ext (Prod.mk.inj he').1 (Prod.ext (Prod.mk.inj (et.trans eu.symm)).2 (Prod.mk.inj he').2)
  have h3 (z : α × α) : (K z).card ≤ (F z.2).card := by
    refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
    · intro t ht
      obtain ⟨ht, h⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨(hT t ht).2.2, congrArg (fun z : α × α => z.2) h⟩
    · intro t ht u hu he
      have et := (Finset.mem_filter.mp ht).2
      have eu := (Finset.mem_filter.mp hu).2
      exact Prod.ext (congrArg (fun z : α × α => z.1) (et.trans eu.symm)) he
  have h4 : (∑ z ∈ E, (K z).card)^2 ≤ E.card * (∑ z ∈ E, (K z).card ^ 2) := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq E (fun _ => (1:ℕ)) (fun z => (K z).card)
  have h5 : (∑ z ∈ E, (K z).card^2) ≤ E.card * E.card := by
    calc
      _ ≤ ∑ z ∈ E, (F z.1).card * (F z.2).card := Finset.sum_le_sum fun z _ => by
        rw [sq]; exact Nat.mul_le_mul (h2 z) (h3 z)
      _ ≤ ∑ z ∈ A ×ˢ A, (F z.1).card * (F z.2).card := Finset.sum_le_sum_of_subset (by
        intro z hz
        exact Finset.mem_product.mpr ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz),
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz)⟩)
      _ = _ := by rw [Finset.sum_product]; simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← ha]
  calc
    _ = (∑ z ∈ E, (K z).card)^2 := congrArg (fun x : ℕ => x^2) h1
    _ ≤ _ := h4
    _ ≤ E.card * (E.card*E.card) := Nat.mul_le_mul_left _ h5
    _ = _ := by ring

/-- Directed unit-vector pairs summing (after translation by `h`) to the pins `≠ h`.
There are at most two per pin. -/
private lemma unit_summand_edges (P : Finset ℝ²) (h : ℝ²) :
    ∃ E : Finset (ℝ² × ℝ²), E.card ≤ 2 * P.card ∧
      ∀ u v : ℝ², ‖u‖=1 → ‖v‖=1 → h+u+v∈P → h+u+v≠h → (u,v)∈E := by
  classical
  let Q := P.erase h
  have hc (p : Q) := two_point_unit_cover h (p : ℝ²) ((Finset.mem_erase.mp p.property).1.symm)
  choose C hC hCs using hc
  let E₀ (p : Q) := (C p).image (fun s => (s.center-h, (p : ℝ²)-s.center))
  refine ⟨Finset.univ.biUnion E₀, ?_, ?_⟩
  · calc _ ≤ ∑ p : Q, (E₀ p).card := Finset.card_biUnion_le
         _ ≤ ∑ _p : Q, 2 := Finset.sum_le_sum fun p _ => Finset.card_image_le.trans (hC p)
         _ = 2*Q.card := by simp [mul_comm]
         _ ≤ 2*P.card := Nat.mul_le_mul_left _ (Finset.card_le_card (Finset.erase_subset _ _))
  · intro u v hu hv hm hn
    let p : Q := ⟨h+u+v, Finset.mem_erase.mpr ⟨hn, hm⟩⟩
    let s : Sphere ℝ² := ⟨h+u,1⟩
    have hs : s ∈ C p := hCs p s rfl (by simpa [s, mem_sphere, dist_eq_norm] using hu)
      (by simpa [s, p, mem_sphere, dist_eq_norm] using hv)
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, Finset.mem_image.mpr ⟨s, hs, by simp [s,p]⟩⟩

/-- Unit triangles of fixed orthocenter not equal to a vertex have a subquadratic
bound. The assertion uses the vector formula `p + q + r = e + e + h` for an
orthocenter `h` when the circumcenter is `e`. -/
lemma fixed_orthocenter_count (P C : Finset ℝ²) (h : ℝ²)
    (hT : ∀ e ∈ C, ∃ p ∈ P, ∃ q ∈ P, ∃ r ∈ P,
      p ≠ h ∧ q ≠ h ∧ r ≠ h ∧ p+q+r=e+e+h ∧
      dist e p = 1 ∧ dist e q = 1 ∧ dist e r = 1) :
    C.card^2 ≤ (2*P.card)^3 := by
  classical
  obtain ⟨E, hE, hEE⟩ := unit_summand_edges P h
  have ht (e : C) := hT e.1 e.2
  choose p hp q hq r hr hrest using ht
  let f (e : C) : ℝ² × ℝ² × ℝ² := (e.1-p e,e.1-q e,e.1-r e)
  let T := Finset.univ.image f
  have hf (e : C) : h + (f e).1 + (f e).2.1 + (f e).2.2 = (e : ℝ²) := by
    have hsum := (hrest e).2.2.2.1
    dsimp [f]
    abel_nf at *
    linear_combination (norm := abel) -hsum
  have hi : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    simpa only [hf] using congrArg (fun t : ℝ² × ℝ² × ℝ² => h+t.1+t.2.1+t.2.2) hxy
  have hcount : C.card = T.card := by simp [T, Finset.card_image_of_injective _ hi]
  have hpairs (t : ℝ² × ℝ² × ℝ²) (ht : t ∈ T) :
      (t.1,t.2.1)∈E ∧ (t.1,t.2.2)∈E ∧ (t.2.1,t.2.2)∈E := by
    rcases Finset.mem_image.mp ht with ⟨e,-,rfl⟩
    obtain ⟨h1,h2,h3,hS,hp',hq',hr'⟩ := hrest e
    have hS1 : h+(e.1-p e)+(e.1-q e)=r e := by linear_combination (norm := abel) -hS
    have hS2 : h+(e.1-p e)+(e.1-r e)=q e := by linear_combination (norm := abel) -hS
    have hS3 : h+(e.1-q e)+(e.1-r e)=p e := by linear_combination (norm := abel) -hS
    rw [dist_eq_norm] at hp' hq' hr'
    exact ⟨hEE _ _ hp' hq' (hS1 ▸ hr e) (hS1 ▸ h3),
      hEE _ _ hp' hr' (hS2 ▸ hq e) (hS2 ▸ h2),
      hEE _ _ hq' hr' (hS3 ▸ hp e) (hS3 ▸ h1)⟩
  rw [hcount]
  exact (triple_pairs_count T E hpairs).trans (Nat.pow_le_pow_left hE _)

/-- At most twice the number of pins many centers have the prescribed unit
neighbor `h` and another pin distinct from `h`. -/
private lemma count_with_common_pin (P C : Finset ℝ²) (h : ℝ²)
    (hC : ∀ e ∈ C, dist e h = 1 ∧ ∃ p ∈ P, p ≠ h ∧ dist e p = 1) :
    C.card ≤ 2*P.card := by
  classical
  let Q := P.erase h
  have hc (p : Q) := two_point_unit_cover h (p : ℝ²) (Finset.mem_erase.mp p.property).1.symm
  choose S hS hSs using hc
  let D (p : Q) := (S p).image Sphere.center
  have hs : C ⊆ Finset.univ.biUnion D := by
    intro e he
    obtain ⟨heh, p, hp, hph, hep⟩ := hC e he
    let v : Q := ⟨p,Finset.mem_erase.mpr ⟨hph,hp⟩⟩
    let s : Sphere ℝ² := ⟨e,1⟩
    have hmem : s ∈ S v := hSs v s rfl (mem_sphere'.mpr heh) (mem_sphere'.mpr hep)
    exact Finset.mem_biUnion.mpr ⟨v,Finset.mem_univ _, Finset.mem_image.mpr ⟨s,hmem,rfl⟩⟩
  calc C.card ≤ _ := Finset.card_le_card hs
       _ ≤ ∑ v : Q, (D v).card := Finset.card_biUnion_le
       _ ≤ ∑ _v : Q, 2 := Finset.sum_le_sum fun v _ => Finset.card_image_le.trans (hS v)
       _ = 2*Q.card := by simp [mul_comm]
       _ ≤ 2*P.card := Nat.mul_le_mul_left _ (Finset.card_le_card (Finset.erase_subset _ _))

/-- Including right triangles costs only a linear correction in the fixed
orthocenter count. Distinctness is recorded for the first two witnesses. -/
lemma fixed_orthocenter_count_all (P C : Finset ℝ²) (h : ℝ²)
    (hT : ∀ e ∈ C, ∃ p ∈ P, ∃ q ∈ P, ∃ r ∈ P,
      p ≠ q ∧ p+q+r=e+e+h ∧ dist e p = 1 ∧ dist e q = 1 ∧ dist e r = 1) :
    (C.card - 2*P.card)^2 ≤ (2*P.card)^3 := by
  classical
  let B := C.filter (fun e => dist e h = 1)
  have hb : B.card ≤ 2*P.card := by
    apply count_with_common_pin P B h
    intro e he
    obtain ⟨hc,hh⟩ := Finset.mem_filter.mp he
    obtain ⟨p,hp,q,hq,r,-,hne,-,hep,heq,-⟩ := hT e hc
    refine ⟨hh, ?_⟩
    by_cases hph : p = h
    · exact ⟨q,hq, fun hqh => hne (hph.trans hqh.symm), heq⟩
    · exact ⟨p,hp,hph,hep⟩
  have hg : ∀ e ∈ C \ B, ∃ p ∈ P, ∃ q ∈ P, ∃ r ∈ P,
      p ≠ h ∧ q ≠ h ∧ r ≠ h ∧ p+q+r=e+e+h ∧
      dist e p = 1 ∧ dist e q = 1 ∧ dist e r = 1 := by
    intro e he
    obtain ⟨hc,hnb⟩ := Finset.mem_sdiff.mp he
    have hh : dist e h ≠ 1 := fun hh => hnb (Finset.mem_filter.mpr ⟨hc,hh⟩)
    obtain ⟨p,hp,q,hq,r,hr,-,hs,hep,heq,her⟩ := hT e hc
    exact ⟨p,hp,q,hq,r,hr,fun h' => hh (h' ▸ hep), fun h' => hh (h' ▸ heq),
      fun h' => hh (h' ▸ her),hs,hep,heq,her⟩
  have h₁ := fixed_orthocenter_count P (C \ B) h hg
  have h₂ : B ⊆ C := Finset.filter_subset _ _
  rw [Finset.card_sdiff_of_subset h₂] at h₁
  exact (Nat.pow_le_pow_left (Nat.sub_le_sub_left hb _) 2).trans h₁

/-- A positive-density obstruction, if one exists, survives deleting *all* centers
incident to chords in any prescribed finite palette. The density `δ` below is
independent of both the palette and the lower bound on the configuration size. -/
theorem clean_centers_of_not_littleO
    (h : ¬ (fun n : ℕ => (maxUnitCircleCount n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ 2)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (D : Finset ℝ) (N : ℕ), ∃ P C : Finset ℝ²,
      N ≤ P.card ∧ δ * (P.card : ℝ)^2 ≤ C.card ∧ ∀ e ∈ C,
        3 ≤ (P.filter (fun p => dist e p = 1)).card ∧ ¬ FixedChord.HasChordIn P D 1 e := by
  classical
  have hn := mt conjecture_follows_of_config_bound h
  push Not at hn
  obtain ⟨ε, hε, hbad⟩ := hn
  refine ⟨ε/2, half_pos hε, ?_⟩
  intro D N
  obtain ⟨K,hK⟩ := exists_nat_gt ((12 * (D.card : ℝ)^2) / ε^2)
  obtain ⟨P,hP,hP'⟩ := hbad (max N K)
  let T := (finite_qualifying_circles P).toFinset
  let E := T.image Sphere.center
  have hT (s : Sphere ℝ²) (hs : s ∈ T) := (finite_qualifying_circles P).mem_toFinset.mp hs
  have heq : E.card = unitCircleCount P := by
    have hI : Set.InjOn Sphere.center (T : Set (Sphere ℝ²)) :=
      fun s hs t ht eq => Sphere.ext eq ((hT s hs).1.trans (hT t ht).1.symm)
    rw [Finset.card_image_of_injOn hI]
    exact (Set.ncard_eq_toFinset_card _ (finite_qualifying_circles P)).symm
  let B := E.filter (FixedChord.HasChordIn P D 1)
  have hsq := FixedChord.centers_card_sq_le_of_hasChordIn P B D 1 fun _ hz => (Finset.mem_filter.mp hz).2
  have hlarge : 12*(D.card : ℝ)^2 ≤ P.card * ε^2 := by
    exact (div_le_iff₀ (sq_pos_of_pos hε)).mp (hK.le.trans (by exact_mod_cast (le_max_right N K).trans hP))
  have hsqr : (B.card : ℝ)^2 ≤ D.card ^ 2 * (3 * (P.card : ℝ)^3) := by exact_mod_cast hsq
  have hsmall : (B.card : ℝ) ≤ ε/2 * (P.card : ℝ)^2 := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right hlarge (by positivity : 0 ≤ (P.card : ℝ)^3)]
  refine ⟨P, E \ B, (le_max_left N K).trans hP, ?_, ?_⟩
  · rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Nat.cast_sub (Finset.card_le_card (Finset.filter_subset _ _)), heq]
    linarith
  · intro e he
    obtain ⟨hz,hnb⟩ := Finset.mem_sdiff.mp he
    refine ⟨?_, fun hc => hnb (Finset.mem_filter.mpr ⟨hz,hc⟩)⟩
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hr,h3⟩ := hT s hs
    simpa only [← Set.ncard_coe_finset, Finset.coe_filter, Finset.mem_coe, mem_sphere', hr] using h3

/-- If the bound fails, it fails along dense configurations in which *every*
selectable rich-circle chord has transcendental squared length in the real
ultrapower. This property persists along an arbitrary divergent reindexing. -/
theorem transcendental_chord_scenes_of_not_littleO
    (h : ¬ (fun n : ℕ => (maxUnitCircleCount n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ 2)) :
    ∃ (δ : ℝ) (P C : ℕ → Finset ℝ²), 0 < δ ∧
      (∀ n, n ≤ (P n).card ∧ δ * ((P n).card : ℝ)^2 ≤ (C n).card ∧
        ∀ e ∈ C n, 3 ≤ ((P n).filter (fun p => dist e p = 1)).card) ∧
      ∀ (g : ℕ → ℕ), Tendsto g atTop atTop → ∀ (e b c : ℕ → ℝ²),
        (∀ᶠ n in hyperfilter ℕ, e n ∈ C (g n) ∧ b n ∈ P (g n) ∧ c n ∈ P (g n) ∧
          b n ≠ c n ∧ dist (e n) (b n) = 1 ∧ dist (e n) (c n) = 1) →
        Transcendental ℚ (Hyperreal.ofSeq (fun n => dist (b n) (c n) ^ 2)) := by
  classical
  have : Countable (Polynomial ℚ) := (AddMonoidAlgebra.coeff_injective.comp (Polynomial.toFinsuppIso ℚ).injective).countable
  obtain ⟨f, hf⟩ := exists_surjective_nat (Polynomial ℚ)
  let D (n : ℕ) := (Finset.range n).biUnion fun i => ((f i).rootSet_finite ℝ).toFinset
  obtain ⟨δ, hδ, hδ'⟩ := clean_centers_of_not_littleO h
  choose P C hg hsize hclean using fun n => hδ' (D n) n
  refine ⟨δ, P, C, hδ, fun n => ⟨hg n, hsize n, fun _ he => (hclean n _ he).1⟩, ?_⟩
  intro g hgt e b c hE
  let d := fun n => dist (b n) (c n) ^ 2
  let φ : (ℕ → ℝ) →+* Hyperreal := @Germ.coeRingHom ℕ ℝ _ (hyperfilter ℕ : Filter ℕ)
  intro ⟨F,hF,hroot⟩
  obtain ⟨i,rfl⟩ := hf F
  change Polynomial.aeval (φ.toRatAlgHom d) (f i) = 0 at hroot
  rw [Polynomial.aeval_algHom_apply] at hroot
  have hev : ∀ᶠ n in hyperfilter ℕ, (Polynomial.aeval d (f i)) n = 0 := Germ.coe_eq.mp hroot
  have hgn : ∀ᶠ n in hyperfilter ℕ, i < g n :=
    (hgt.eventually (eventually_gt_atTop i)).filter_mono Nat.hyperfilter_le_atTop
  obtain ⟨n, hn, htest, hzero⟩ := (hgn.and (hE.and hev)).exists
  obtain ⟨he,hb,hc,hbc,heb,hec⟩ := htest
  have hz : Polynomial.aeval (d n) (f i) = 0 := by
    rw [show d n = (Pi.evalAlgHom ℚ (fun _ : ℕ => ℝ) n) d from rfl, Polynomial.aeval_algHom_apply]
    exact hzero
  apply (hclean (g n) _ he).2
  exact ⟨b n, hb, c n, hc, hbc, Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hn,
    ((f i).rootSet_finite ℝ).mem_toFinset.mpr (Polynomial.mem_rootSet.mpr ⟨hF,hz⟩)⟩, heb, hec⟩

/-- In an arbitrary growing sequence of configurations, a countable list of
prescribed hyperreal squared lengths can be avoided by removing only
`o(|P|²)` centers. The prescribed lengths may depend on the original scenes. -/
theorem thin_countable_chord_lengths (P C : ℕ → Finset ℝ²)
    (hg : Tendsto (fun n => (P n).card) atTop atTop) (v : ℕ → Hyperreal) :
    ∃ W : ℕ → Finset ℝ², (∀ n, W n ⊆ C n) ∧
      (fun n => (((C n \ W n).card : ℕ) : ℝ)) =o[atTop] (fun n => ((P n).card : ℝ)^2) ∧
      ∀ (e b c : ℕ → ℝ²),
        (∀ᶠ n in hyperfilter ℕ, e n ∈ W n ∧ b n ∈ P n ∧ c n ∈ P n ∧
          b n ≠ c n ∧ dist (e n) (b n) = 1 ∧ dist (e n) (c n) = 1) →
        ∀ i, Hyperreal.ofSeq (fun n => dist (b n) (c n) ^ 2) ≠ v i := by
  classical
  choose y hy using fun i => Hyperreal.ofSeq_surjective (v i)
  let F (n : ℕ) := (Finset.range (n+1)).filter fun k => 3*k^4 ≤ (P n).card
  have hF (n : ℕ) : (F n).Nonempty := ⟨0, by simp [F]⟩
  let k (n : ℕ) := (F n).max' (hF n)
  have hk (n : ℕ) : 3*(k n)^4 ≤ (P n).card := (Finset.mem_filter.mp ((F n).max'_mem (hF n))).2
  have hlim : Tendsto k atTop atTop := by
    apply tendsto_atTop.2
    intro m
    filter_upwards [eventually_ge_atTop m, hg.eventually (eventually_ge_atTop (3*m^4))] with n hn hP
    exact (F n).le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hP⟩)
  let D n := (Finset.range (k n)).image (fun i => y i n)
  let B n := (C n).filter (FixedChord.HasChordIn (P n) (D n) 1)
  let W n := C n \ B n
  have hWB (n : ℕ) : C n \ W n = B n := by
    ext e
    simp [W, B]
  refine ⟨W, fun n => Finset.sdiff_subset, ?_, ?_⟩
  · apply Asymptotics.IsLittleO.of_bound
    intro ε hε
    obtain ⟨m,hm⟩ := exists_nat_gt (1/ε)
    filter_upwards [hlim.eventually (eventually_ge_atTop m)] with n hn
    rw [hWB]
    simp only [Real.norm_eq_abs, Nat.abs_cast, abs_sq]
    have hm' : 1 ≤ (k n : ℝ)*ε := (div_le_iff₀ hε).mp (hm.le.trans (by exact_mod_cast hn))
    have hk' : (3 : ℝ)*(k n : ℝ)^4 ≤ (P n).card := by exact_mod_cast hk n
    have hD : (D n).card ≤ k n := Finset.card_image_le.trans (Finset.card_range _).le
    have hsq := FixedChord.centers_card_sq_le_of_hasChordIn (P n) (B n) (D n) 1 fun _ he => (Finset.mem_filter.mp he).2
    have hsq' : ((B n).card : ℝ)^2 ≤ (k n : ℝ)^2 * (3*((P n).card : ℝ)^3) := by
      exact_mod_cast hsq.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hD 2))
    have hbk : ((B n).card : ℝ) * (k n : ℝ) ≤ ((P n).card : ℝ)^2 := by
      apply le_of_sq_le_sq _ (by positivity)
      nlinarith only [mul_le_mul_of_nonneg_right hsq' (by positivity : 0 ≤ (k n : ℝ)^2),
        mul_le_mul_of_nonneg_right hk' (by positivity : 0 ≤ ((P n).card : ℝ)^3)]
    nlinarith only [mul_le_mul_of_nonneg_left hbk hε.le,
      mul_le_mul_of_nonneg_left hm' (by positivity : 0 ≤ ((B n).card : ℝ))]
  · intro e b c he i hi
    have hyi : ∀ᶠ n in hyperfilter ℕ, dist (b n) (c n)^2 = y i n := Germ.coe_eq.mp (hi.trans (hy i).symm)
    obtain ⟨n, hh, hn, hi'⟩ := (he.and ((hlim.eventually (eventually_gt_atTop i)).filter_mono Nat.hyperfilter_le_atTop |>.and hyi)).exists
    obtain ⟨he,hb,hc,hbc,heb,hec⟩ := hh
    obtain ⟨he,hne⟩ := Finset.mem_sdiff.mp he
    exact hne (Finset.mem_filter.mpr ⟨he, b n, hb, c n, hc, hbc,
      Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hn,hi'.symm⟩, heb, hec⟩)

/-- Any countable subfield of the ultrapower, even one chosen *after* the
input configurations, algebraically captures chords on only a negligible
part of the configurations (in the explicit thinning sense below). -/
theorem thin_algebraic_chords (P C : ℕ → Finset ℝ²)
    (hg : Tendsto (fun n => (P n).card) atTop atTop) (K : Subfield Hyperreal) [Countable K] :
    ∃ W : ℕ → Finset ℝ², (∀ n, W n ⊆ C n) ∧
      (fun n => (((C n \ W n).card : ℕ) : ℝ)) =o[atTop] (fun n => ((P n).card : ℝ)^2) ∧
      ∀ (e b c : ℕ → ℝ²),
        (∀ᶠ n in hyperfilter ℕ, e n ∈ W n ∧ b n ∈ P n ∧ c n ∈ P n ∧
          b n ≠ c n ∧ dist (e n) (b n) = 1 ∧ dist (e n) (c n) = 1) →
        Transcendental K (Hyperreal.ofSeq (fun n => dist (b n) (c n) ^ 2)) := by
  classical
  let S := {x : Hyperreal | IsAlgebraic K x}
  have : Countable S := (Algebraic.countable K Hyperreal).to_subtype
  have : Nonempty S := ⟨⟨1, isAlgebraic_one⟩⟩
  obtain ⟨v,hv⟩ := exists_surjective_nat S
  obtain ⟨W,hW,hr,hch⟩ := thin_countable_chord_lengths P C hg fun i => (v i).val
  refine ⟨W,hW,hr,?_⟩
  intro e b c he hbad
  obtain ⟨i,hi⟩ := hv ⟨_,hbad⟩
  exact hch e b c he i (congrArg Subtype.val hi).symm

/-- From `m` centers on `n` pins one can retain at least `m²/(2n²)` centers in
one disk of radius three. All input pins on any retained circle are in the
concentric disk of radius four. No chord palette or distribution is assumed. -/
theorem rich_disk (P C : Finset ℝ²) (hP : P.Nonempty)
    (hr : ∀ e ∈ C, 2 ≤ (P.filter (fun p => dist e p = 1)).card) :
    ∃ x ∈ P, C.card^2 ≤ 2*P.card^2*(C.filter (fun e => dist e x ≤ 3)).card := by
  classical
  have hx (e : ℝ²) (he : e ∈ C) := Finset.one_lt_card.mp (hr e he)
  choose! p hp d hd hpd using hx
  let T a := C.filter (fun e => p e = a)
  let Q a := P.filter (fun y => dist a y ≤ 2)
  let R (e y : ℝ²) := dist e y ≤ 3
  have hm : ∀ e ∈ C, p e ∈ P := fun e he => (Finset.mem_filter.mp (hp e he)).1
  have h₁ (a : ℝ²) : (T a).card ≤ 2*(Q a).card := by
    apply count_with_common_pin (Q a) (T a) a
    intro e he
    obtain ⟨heC, ha⟩ := Finset.mem_filter.mp he
    subst a
    obtain ⟨_,hp'⟩ := Finset.mem_filter.mp (hp e heC)
    obtain ⟨hd₁,hd₂⟩ := Finset.mem_filter.mp (hd e heC)
    exact ⟨hp', d e, Finset.mem_filter.mpr ⟨hd₁, by linarith [dist_triangle (p e) e (d e), dist_comm (p e) e]⟩, (hpd e heC).symm, hd₂⟩
  have h₂ (a : ℝ²) (e : ℝ²) (he : e ∈ T a) : (Q a).card ≤ (P.bipartiteAbove R e).card := by
    obtain ⟨heC,ha⟩ := Finset.mem_filter.mp he
    subst a
    apply Finset.card_le_card
    intro y hy
    obtain ⟨hy,hy'⟩ := Finset.mem_filter.mp hy
    exact (Finset.mem_bipartiteAbove R).mpr ⟨hy, by dsimp [R]; linarith [(Finset.mem_filter.mp (hp e heC)).2, dist_triangle e (p e) y]⟩
  obtain ⟨x, hxP, hmax⟩ := P.exists_max_image (fun y => (C.bipartiteBelow R y).card) hP
  have hsum : ∑ a ∈ P, (T a).card^2 ≤ 2*∑ e ∈ C, (P.bipartiteAbove R e).card := by
    rw [← Finset.sum_fiberwise_of_maps_to hm (fun e => (P.bipartiteAbove R e).card), Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a _
    calc _ ≤ (T a).card * (2 * (Q a).card) := by rw [sq]; gcongr; apply h₁
         _ = 2*∑ _e ∈ T a, (Q a).card := by simp; ring
         _ ≤ _ := Nat.mul_le_mul_left _ (Finset.sum_le_sum (h₂ a))
  rw [Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow] at hsum
  have hsum' := Finset.sum_le_sum hmax
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq P (fun _ => (1:ℕ)) (fun a => (T a).card)
  have heq : C.card = ∑ a ∈ P, (T a).card := Finset.card_eq_sum_card_fiberwise hm
  simp only [one_mul, one_pow, Finset.sum_const, smul_eq_mul, mul_one, ← heq] at hcs
  simp only [Finset.sum_const, smul_eq_mul] at hsum'
  refine ⟨x,hxP, ?_⟩
  change C.card^2 ≤ 2*P.card^2*(C.bipartiteBelow R x).card
  calc _ ≤ _ := hcs
       _ ≤ P.card * (2*(P.card*(C.bipartiteBelow R x).card)) := Nat.mul_le_mul_left _ (hsum.trans (Nat.mul_le_mul_left _ hsum'))
       _ = _ := by ring

/--
Given $n$ points in $\mathbb{R}^2$ the number of distinct unit circles containing at least three points is $o(n^2)$.
-/
theorem erdos_104 :
    (fun n : ℕ => (maxUnitCircleCount n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ 2) := by
  sorry

end Erdos104

theorem Erdos104.erdos_104.disproof : ¬ (type_of% @Erdos104.erdos_104) := sorry
