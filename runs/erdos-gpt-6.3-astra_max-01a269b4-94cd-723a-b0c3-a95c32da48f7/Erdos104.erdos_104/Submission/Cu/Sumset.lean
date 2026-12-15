import Submission.Cu.Orbit
import Submission.Cu.Splice

/-! The Galois orbits of the three weights obey incompatible sumset identities. -/
noncomputable section
namespace Erdos104.Cu
namespace Sumset

variable {K : Type} [Field K] [CharZero K] {k : Subfield K} {p a b : Pt K}

def Kills (k : Subfield K) (D : Derivation ℚ K K) : Prop := ∀ z ∈ k, D z = 0

/-- Algebraic dependence at a center, in differential form. -/
def Dep (k : Subfield K) (a : Pt K) : Prop :=
  ∀ D : Derivation ℚ K K, Kills k D → D a.1 = 0 → D a.2 = 0

theorem dep_map {x y : K} (h : Alg (Adj k {x}) y) (f : Aut k) : Dep k (f x, f y) := by
  let A := Adj k {x}
  let B := A.map f.toAlgHom.toRingHom
  let e : A →+* B := (f.toAlgHom.toRingHom.comp A.subtype).codRestrict B
    (fun u ↦ Subfield.mem_map.mpr ⟨u, u.2, rfl⟩)
  have h' : Alg B (f y) := h.ringHom_of_comp_eq e f e.injective rfl
  intro D hD hx
  apply (alg_iff_der B _).mp h' D
  rintro _ ⟨u, hu, rfl⟩
  change D (f u) = 0
  induction hu using Subfield.closure_induction with
  | mem u hu =>
    rcases hu with hu | hu
    · rw [show f u = u from f.commutes ⟨u, hu⟩, hD u hu]
    · rw [Set.mem_singleton_iff.mp hu]; exact hx
  | one => rw [map_one, D.map_one_eq_zero]
  | add _ _ _ _ h g => rw [map_add, map_add, h, g, add_zero]
  | neg _ _ h => rw [map_neg, map_neg, h, neg_zero]
  | inv _ _ h => rw [map_inv₀, D.leibniz_inv, h, smul_zero]
  | mul _ _ _ _ h g => rw [map_mul, D.leibniz, h, g, smul_zero, smul_zero, add_zero]

theorem witness {x : K} (hx : ¬ Alg k x) :
    ∃ D : Derivation ℚ K K, Kills k D ∧ D x ≠ 0 := by
  have h := mt (alg_iff_der k x).mpr hx
  push Not at h
  exact h

/-- Vary the first coordinate of the vertex while fixing the center. -/
theorem vary (hp : plane k p) (ha : Dep k a) (hi : onC a p) :
    ∃ D : Derivation ℚ K K, Kills k D ∧ D a.1 = 0 ∧ D p.1 = 1 := by
  obtain ⟨D, hk, hD⟩ := witness hp.2
  have h1 : D p.1 = 0 := hk _ (Subfield.subset_closure (.inr rfl))
  have hd : Kills k D := fun z hz ↦ hk z (Subfield.subset_closure (.inl hz))
  have hx : D a.1 ≠ 0 := by
    intro hx
    unfold onC at hi
    have h := congrArg D hi
    rw [D.leibniz, map_sub, map_sub, h1, hx, ha D hd hx, sub_zero, sub_zero,
      smul_zero, add_zero, D.map_one_eq_zero, smul_eq_mul] at h
    exact mul_ne_zero (left_ne_zero_of_mul_eq_one hi) hD h
  obtain ⟨E, he, hE⟩ := witness hp.1
  let T := D a.1 • E - E a.1 • D
  have ht (z) : T z = D a.1 * E z - E a.1 * D z := rfl
  have ht1 : T p.1 ≠ 0 := by rw [ht, h1, mul_zero, sub_zero]; exact mul_ne_zero hx hE
  refine ⟨(T p.1)⁻¹ • T, fun z hz ↦ ?_, ?_, ?_⟩
  · rw [Derivation.smul_apply, ht z, he z hz, hd z hz, mul_zero, mul_zero, sub_zero, smul_zero]
  · rw [Derivation.smul_apply, ht a.1, mul_comm, sub_self, smul_zero]
  · rw [Derivation.smul_apply, smul_eq_mul, inv_mul_cancel₀ ht1]

/-- An antipodal pair is impossible. On the two centers the derivations below
have constant first-coordinate derivatives. Their bracket therefore annihilates
both centers, contradicting the nonzero mixed derivative of the incidence. -/
theorem not_antipodal (hp : plane k p) (ha : Dep k a) (hb : Dep k b)
    (hi : onC a p) (hj : onC b p) (hu : p.1 - a.1 = -(p.1 - b.1))
    (hv : p.2 - a.2 = -(p.2 - b.2)) : False := by
  obtain ⟨D, hD, da, dp⟩ := vary hp ha hi
  obtain ⟨E, hE, eb, ep⟩ := vary hp hb hj
  have da' := ha D hD da
  have eb' := hb E hE eb
  have db : D b.1 = 1 + 1 := by
    have h := congrArg D hu
    rw [map_sub, map_neg, map_sub, da, dp] at h
    linear_combination -h
  have db' : D b.2 = D p.2 + D p.2 := by
    have h := congrArg D hv
    rw [map_sub, map_neg, map_sub, da'] at h
    linear_combination -h
  have hc : ⁅E, D⁆ b.2 = 0 := by
    apply hb
    · intro z hz
      rw [Derivation.commutator_apply, hD z hz, hE z hz, map_zero, map_zero, sub_zero]
    · rw [Derivation.commutator_apply, eb, db, map_add, E.map_one_eq_zero, map_zero,
        add_zero, sub_zero]
  rw [Derivation.commutator_apply, eb', db', map_zero, sub_zero, map_add] at hc
  let u := p.1 - a.1
  let v := p.2 - a.2
  have du : D u = 1 := by rw [show u = _ from rfl, map_sub, da, dp, sub_zero]
  have eu : E u = -1 := by rw [show u = _ from hu, map_neg, map_sub, eb, ep, sub_zero]
  have edv : E (D v) = 0 := by
    dsimp only [v]; rw [map_sub, da', sub_zero]
    exact (nsmul_eq_zero_iff_right (by decide : 2 ≠ 0)).mp (by rw [two_nsmul]; exact hc)
  change u * v = 1 at hi
  have h := congrArg D hi
  have g := congrArg E hi
  rw [D.leibniz, du, smul_eq_mul, smul_eq_mul, mul_one, D.map_one_eq_zero] at h
  rw [E.leibniz, eu, smul_eq_mul, smul_eq_mul, E.map_one_eq_zero] at g
  have l := congrArg E h
  rw [map_add, E.leibniz, eu, edv, smul_eq_mul, smul_eq_mul, map_zero] at l
  apply right_ne_zero_of_mul_eq_one hi
  linear_combination (h - g + u * l) / 2

abbrev sheets (x : Label k p) := sheet k p x.a
abbrev weight (x : Label k p) := wt p x.a x.v

def act (f : Aut k) (a : Pt K) : Pt K := (f a.1, f a.2)

/-- Simultaneous image of a center and its weight, over the vertex. -/
def Hit (x : Label k p) (q s : Pt K) : Prop :=
  ∃ f : Aut k, f p.1 = p.1 ∧ f p.2 = p.2 ∧ act f x.a = q ∧ act f (weight x) = s

variable {x y z : Label k p} {q r s t : Pt K}

section
omit [CharZero K]

theorem base_mem (x : Label k p) : x.a ∈ sheets x :=
  ⟨AlgEquiv.refl, rfl, rfl, rfl, rfl⟩

theorem Hit.mem (h : Hit x q s) : q ∈ sheets x := by
  obtain ⟨f, h1, h2, rfl, -⟩ := h
  exact ⟨f, h1, h2, rfl, rfl⟩

theorem has_hit (h : q ∈ sheets x) : ∃ s, Hit x q s := by
  obtain ⟨f, h1, h2, h3, h4⟩ := h
  exact ⟨_, f, h1, h2, Prod.ext h3 h4, rfl⟩

theorem sheet_change (h : b ∈ sheet k p a) : sheet k p a = sheet k p b := by
  obtain ⟨f, h1, h2, h3, h4⟩ := h
  ext c
  constructor
  · rintro ⟨g, g1, g2, g3, g4⟩
    refine ⟨f.symm.trans g, ?_, ?_, ?_, ?_⟩
    · rw [AlgEquiv.trans_apply, f.symm_apply_eq.mpr h1.symm, g1]
    · rw [AlgEquiv.trans_apply, f.symm_apply_eq.mpr h2.symm, g2]
    · rw [AlgEquiv.trans_apply, ← h3, f.symm_apply_apply, g3]
    · rw [AlgEquiv.trans_apply, ← h4, f.symm_apply_apply, g4]
  · rintro ⟨g, g1, g2, g3, g4⟩
    exact ⟨f.trans g, by rw [AlgEquiv.trans_apply, h1, g1],
      by rw [AlgEquiv.trans_apply, h2, g2], by rw [AlgEquiv.trans_apply, h3, g3],
      by rw [AlgEquiv.trans_apply, h4, g4]⟩

theorem disjoint_centers (h : sheets x ≠ sheets y) (hq : q ∈ sheets x) (hr : r ∈ sheets y) :
    q ≠ r := by
  rintro rfl
  exact h ((sheet_change hq).trans (sheet_change hr).symm)

end

theorem Hit.direction (h : Hit x q s) :
    Dep k q ∧ onC q p ∧ s.1 ≠ 0 ∧ s.2 = (p.1 - q.1)^2 * s.1 := by
  obtain ⟨f, h1, h2, rfl, rfl⟩ := h
  have inc := x.inc
  unfold onC at inc
  have ne : (weight x).1 ≠ 0 := div_ne_zero (right_ne_zero_of_mul_eq_one inc) x.nv
  have dir : (weight x).2 = (p.1 - x.a.1)^2 * (weight x).1 := by
    change _ / _ = _ * (_ / _)
    rw [← mul_div_assoc, sq, mul_assoc, inc, mul_one]
  refine ⟨dep_map x.curve.dep f, ?_, (map_ne_zero_iff f f.injective).mpr ne, ?_⟩
  · simpa only [onC, act, map_mul, map_sub, h1, h2, map_one] using congrArg f inc
  · simpa only [act, map_mul, map_pow, map_sub, h1] using congrArg f dir

/-- The direction of a weight determines its center, since antipodes are excluded. -/
theorem center_unique (hp : plane k p) (hs : Hit x q s) (ht : Hit y r s) : q = r := by
  obtain ⟨dq, iq, ne, eq⟩ := hs.direction
  obtain ⟨dr, ir, -, er⟩ := ht.direction
  have u := left_ne_zero_of_mul_eq_one iq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (mul_right_cancel₀ ne (eq.symm.trans er)) with h | h
  · unfold onC at iq ir
    rw [← h] at ir
    exact Prod.ext (sub_right_inj.mp h) (sub_right_inj.mp (mul_left_cancel₀ u (iq.trans ir.symm)))
  · apply (not_antipodal hp dq dr iq ir h _).elim
    apply mul_left_cancel₀ u
    rw [show (p.1 - q.1) * (p.2 - q.2) = 1 from iq, h, neg_mul_neg]
    exact Eq.symm ir

/-- The coordinates of a weight are algebraic over the vertex field. -/
theorem weight_alg (x : Label k p) (h1 : Alg (Adj k {p.1,p.2}) x.a.1)
    (h2 : Alg (Adj k {p.1,p.2}) x.a.2) :
    Alg (Adj k {p.1,p.2}) (weight x).1 ∧ Alg (Adj k {p.1,p.2}) (weight x).2 := by
  have diff (D : Derivation ℚ K K) (hd : ∀ z ∈ Adj k {p.1,p.2}, D z = 0) :
      D (weight x).1 = 0 ∧ D (weight x).2 = 0 := by
    have hk : Kills k D := fun z hz ↦ hd z (Subfield.subset_closure (.inl hz))
    have dp : D p.1 = 0 := hd _ (Subfield.subset_closure (.inr (by simp)))
    have dp' : D p.2 = 0 := hd _ (Subfield.subset_closure (.inr (by simp)))
    have da := (alg_iff_der _ _).mp h1 D hd
    have da' := (alg_iff_der _ _).mp h2 D hd
    have dv : D x.v.1 = 0 := dep_map x.vf AlgEquiv.refl D hk da
    have dv' : D x.v.2 = 0 := dep_map x.vs AlgEquiv.refl D hk da
    simp only [weight, wt, vel, div_eq_mul_inv, D.leibniz, D.leibniz_inv, map_add, map_sub,
      dp, dp', da, da', dv, dv', sub_zero, smul_zero, add_zero, and_self]
  exact ⟨(alg_iff_der _ _).mpr fun D hd ↦ (diff D hd).1,
    (alg_iff_der _ _).mpr fun D hd ↦ (diff D hd).2⟩

omit [CharZero K] in
/-- Restricting the automorphism to the stabilizer of the vertex bounds each
coordinate by the roots of its minimal polynomial. -/
theorem root_mem {u : K} (h : Alg (Adj k {p.1,p.2}) u) (f : Aut k)
    (h1 : f p.1 = p.1) (h2 : f p.2 = p.2) :
    f u ∈ (minpoly (Adj k {p.1,p.2}) u).rootSet K := by
  have fix (z) (hz : z ∈ Adj k {p.1,p.2}) : f z = z := by
    induction hz using Subfield.closure_induction with
    | mem z hz =>
      rcases hz with hz | hz
      · exact f.commutes ⟨z, hz⟩
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl
        · exact h1
        · exact h2
    | one => exact map_one f
    | add _ _ _ _ a b => rw [map_add, a, b]
    | mul _ _ _ _ a b => rw [map_mul, a, b]
    | neg _ _ a => rw [map_neg, a]
    | inv _ _ a => rw [map_inv₀, a]
  let g : Aut (Adj k {p.1,p.2}) :=
    { toRingEquiv := f.toRingEquiv, commutes' := fun c ↦ fix c c.2 }
  change g u ∈ _
  exact Polynomial.mem_rootSet.mpr ⟨minpoly.ne_zero h.isIntegral, by
    rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]⟩

def weights (x : Label k p) : Set (Pt K) := {s | ∃ q, Hit x q s}

def away (x : Label k p) (q : Pt K) : Set (Pt K) := {s | ∃ r, r ≠ q ∧ Hit x r s}

theorem weights_finite [IsAlgClosed K] [Uncountable K] [IsAlgClosed k] [Countable k]
    (hp : plane k p) (x : Label k p) : (weights x).Finite := by
  obtain ⟨h1, h2, -⟩ := sheet_info hp x.curve x.inc
  obtain ⟨a, b⟩ := weight_alg x h1 h2
  refine Set.Finite.subset ((Polynomial.rootSet_finite (minpoly (Adj k {p.1,p.2}) (weight x).1) K).prod
    (Polynomial.rootSet_finite (minpoly (Adj k {p.1,p.2}) (weight x).2) K)) ?_
  rintro s ⟨q, f, e1, e2, -, rfl⟩
  exact ⟨root_mem a f e1 e2, root_mem b f e1 e2⟩

section
omit [CharZero K]

theorem act_injective (f : Aut k) : Function.Injective (act f) := by
  intro a b h
  exact Prod.ext (f.injective (congrArg Prod.fst h)) (f.injective (congrArg Prod.snd h))

theorem act_add (f : Aut k) (a b : Pt K) : act f (a + b) = act f a + act f b :=
  Prod.ext (map_add f a.1 b.1) (map_add f a.2 b.2)

theorem agree (x : Label k p) (f g : Aut k) (f1 : f p.1 = p.1) (f2 : f p.2 = p.2)
    (g1 : g p.1 = p.1) (g2 : g p.2 = p.2)
    (h : ∀ z, Alg (Adj k {x.a.1}) z → f z = g z) :
    act f x.a = act g x.a ∧ act f (weight x) = act g (weight x) := by
  have ha : Alg (Adj k {x.a.1}) x.a.1 :=
    isAlgebraic_algebraMap (A := K)
      (⟨_, Subfield.subset_closure (.inr rfl)⟩ : Adj k {x.a.1})
  exact ⟨Prod.ext (h _ ha) (h _ x.curve.dep), by
    simp only [act, weight, wt, vel, map_div₀, map_add, map_mul, map_sub, f1, f2, g1, g2,
      h _ ha, h _ x.curve.dep, h _ x.vf, h _ x.vs]⟩

/-- The restricted sumset relation, keeping track of the third center. -/
def Links (x y z : Label k p) : Prop :=
  ∀ ⦃q r s t⦄, Hit x q s → Hit y r t → q ≠ r →
    ∃ u, u ≠ q ∧ u ≠ r ∧ Hit z u (-(s+t))

theorem Links.swap (h : Links x y z) : Links y x z := by
  intro q r s t hs ht hne
  obtain ⟨u, hr, hq, hw⟩ := h ht hs hne.symm
  exact ⟨u, hq, hr, by rwa [add_comm]⟩

theorem Links.full (h : Links x y z) (he : sheets x ≠ sheets y) (hs : Hit x q s) :
    ∀ t ∈ weights y, -(s+t) ∈ weights z := by
  rintro t ⟨r, ht⟩
  obtain ⟨u, -, -, hu⟩ := h hs ht (disjoint_centers he hs.mem ht.mem)
  exact ⟨u, hu⟩

theorem Links.punctured (h : Links x y z) (hs : Hit x q s) :
    ∀ t ∈ away y q, -(s+t) ∈ away z q := by
  rintro t ⟨r, hne, ht⟩
  obtain ⟨u, hu, -, hw⟩ := h hs ht hne.symm
  exact ⟨u, hu, hw⟩

end

section
variable {G : Type} [AddCommGroup G]

/-- Two opposite inclusions give a bijection by reflection in the negative half-weight. -/
theorem reflect_sum {U V : Finset G} (s : G)
    (f : ∀ t ∈ U, -(s+t) ∈ V) (g : ∀ t ∈ V, -(s+t) ∈ U) :
    U.card • s + (∑ t ∈ U, t) + (∑ t ∈ V, t) = 0 := by
  have h : (∑ t ∈ U, -(s+t)) = ∑ t ∈ V, t :=
    Finset.sum_nbij' (fun t ↦ -(s+t)) (fun t ↦ -(s+t)) f g
      (by intros; abel) (by intros; abel) (fun _ _ ↦ rfl)
  rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_const] at h
  rw [← h, add_neg_cancel]

theorem reflect_unique [IsAddTorsionFree G] {U V : Set G} (hu : U.Finite) (hv : V.Finite)
    (hn : U.Nonempty) {s t : G}
    (fs : ∀ a ∈ U, -(s+a) ∈ V) (gs : ∀ a ∈ V, -(s+a) ∈ U)
    (ft : ∀ a ∈ U, -(t+a) ∈ V) (gt : ∀ a ∈ V, -(t+a) ∈ U) : s = t := by
  have h (b : G) (f : ∀ a ∈ U, -(b+a) ∈ V) (g : ∀ a ∈ V, -(b+a) ∈ U) :=
    reflect_sum (U := hu.toFinset) (V := hv.toFinset) b
      (by simpa only [Set.Finite.mem_toFinset] using f)
      (by simpa only [Set.Finite.mem_toFinset] using g)
  exact nsmul_right_injective (hu.toFinset_nonempty.mpr hn).card_pos.ne'
    (add_right_cancel (add_right_cancel ((h s fs gs).trans (h t ft gt).symm)))

end

variable [IsAlgClosed K] [Uncountable K] [IsAlgClosed k] [Countable k]

theorem link (hp : plane k p) (hxy : x.a ≠ y.a) (hyz : y.a ≠ z.a) (hxz : x.a ≠ z.a)
    (hw : weight x + weight y + weight z = 0)
    (hsize : sheets x = sheets y → 2 < (sheets x).ncard) : Links x y z := by
  have sep := (sep_or_small hp x.curve y.curve x.inc y.inc).resolve_right
    (fun h ↦ (hsize (sheet_change h.2)).not_ge h.1)
  intro q r s t hs ht hne
  obtain ⟨f, f1, f2, rfl, rfl⟩ := hs
  obtain ⟨g, g1, g2, rfl, rfl⟩ := ht
  obtain ⟨σ, σ1, σ2, hx, hy⟩ := splice hp x y hxy sep f g f1 f2 g1 g2 hne
  obtain ⟨ax, wx⟩ := agree x σ f σ1 σ2 f1 f2 hx
  obtain ⟨ay, wy⟩ := agree y σ g σ1 σ2 g1 g2 hy
  refine ⟨act σ z.a, ?_, ?_, σ, σ1, σ2, rfl, ?_⟩
  · rw [← ax]; exact (act_injective σ).ne hxz.symm
  · rw [← ay]; exact (act_injective σ).ne hyz.symm
  · have h := congrArg (act σ) hw
    rw [act_add, act_add, wx, wy, show act σ 0 = 0 from Prod.ext (map_zero σ) (map_zero σ)] at h
    exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h)

/-- When one role is disjoint from both others, its entire orbit of weights
would be constant. -/
theorem isolated (hp : plane k p) (c : Links x y z) (d : Links x z y)
    (xy : sheets x ≠ sheets y) (xz : sheets x ≠ sheets z) : False := by
  obtain ⟨-, -, _, hn, -⟩ := sheet_info hp x.curve x.inc
  obtain ⟨q, hq, hne⟩ := Set.exists_ne_of_one_lt_ncard hn x.a
  obtain ⟨s, hs⟩ := has_hit (x := x) hq
  obtain ⟨t, ht⟩ := has_hit (base_mem x)
  obtain ⟨u, hu⟩ := has_hit (base_mem y)
  have h : s = t := reflect_unique (weights_finite hp y) (weights_finite hp z)
    ⟨u, _, hu⟩ (c.full xy hs) (d.full xz hs) (c.full xy ht) (d.full xz ht)
  exact hne (center_unique hp hs (h.symm ▸ ht))

theorem away_finite (hp : plane k p) (x : Label k p) (q : Pt K) : (away x q).Finite := by
  apply (weights_finite hp x).subset
  rintro _ ⟨r, -, h⟩
  exact ⟨r, h⟩

/-- For a fixed center of one role, apply the same argument away from it. -/
theorem weight_unique (hp : plane k p) (c : Links x y z) (d : Links x z y)
    (hs : Hit x q s) (ht : Hit x q t) : s = t := by
  obtain ⟨-, -, _, hn, -⟩ := sheet_info hp y.curve y.inc
  obtain ⟨r, hr, hne⟩ := Set.exists_ne_of_one_lt_ncard hn q
  obtain ⟨u, hu⟩ := has_hit (x := y) hr
  exact reflect_unique (away_finite hp y q) (away_finite hp z q) ⟨u, r, hne, hu⟩
    (c.punctured hs) (d.punctured hs) (c.punctured ht) (d.punctured ht)

section
omit [IsAlgClosed K] [Uncountable K] [IsAlgClosed k] [Countable k]

def wAt (x : Label k p) (q : Pt K) : Pt K := by
  classical
  exact if h : q ∈ sheets x then (has_hit h).choose else 0

omit [CharZero K] in
theorem wAt_hit (h : q ∈ sheets x) : Hit x q (wAt x q) := by
  rw [wAt, dif_pos h]
  exact (has_hit h).choose_spec

theorem wAt_inj (hp : plane k p) {S : Finset (Pt K)}
    (hs : ∀ u ∈ S, u ∈ sheets x) : Set.InjOn (wAt x) ↑S := by
  intro u hu v hv e
  exact center_unique hp (wAt_hit (hs u hu)) (e.symm ▸ wAt_hit (hs v hv))

end

variable {S : Finset (Pt K)}

open Classical in
theorem mem_image_away (hp : plane k p) (c : Links x y z) (d : Links x z y)
    (hx : ∀ u, u ∈ S ↔ u ∈ sheets x) (q t : Pt K) :
    t ∈ (S.erase q).image (wAt x) ↔ t ∈ away x q := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨hne, hu'⟩ := Finset.mem_erase.mp hu
    exact ⟨u, hne, wAt_hit ((hx u).mp hu')⟩
  · rintro ⟨u, hne, h⟩
    exact ⟨u, Finset.mem_erase.mpr ⟨hne, (hx u).mpr h.mem⟩,
      weight_unique hp c d (wAt_hit h.mem) h⟩

/-- On a common orbit, sum the reflection identity over all centers except `q`.
Reinserting the omitted terms produces the same right side for all three roles. -/
theorem trace_eq (hp : plane k p) (c : Links x y z) (d : Links x z y) (e : Links y z x)
    (hx : ∀ u, u ∈ S ↔ u ∈ sheets x) (hy : ∀ u, u ∈ S ↔ u ∈ sheets y)
    (hz : ∀ u, u ∈ S ↔ u ∈ sheets z) (hq : q ∈ S) :
    S.card • wAt x q + (∑ u ∈ S, wAt y u) + (∑ u ∈ S, wAt z u) =
      wAt x q + wAt y q + wAt z q := by
  classical
  have ey := mem_image_away hp c.swap e hy q
  have ez := mem_image_away hp d.swap e.swap hz q
  have h := wAt_hit ((hx q).mp hq)
  have sum := reflect_sum (U := (S.erase q).image (wAt y)) (V := (S.erase q).image (wAt z))
    (wAt x q) (fun t ht ↦ (ez _).mpr (c.punctured h t ((ey _).mp ht)))
      (fun t ht ↦ (ey _).mpr (d.punctured h t ((ez _).mp ht)))
  have iy := wAt_inj hp (S := S.erase q) (x := y)
    (fun u hu ↦ (hy u).mp (Finset.mem_of_mem_erase hu))
  have iz := wAt_inj hp (S := S.erase q) (x := z)
    (fun u hu ↦ (hz u).mp (Finset.mem_of_mem_erase hu))
  rw [Finset.card_image_of_injOn iy, Finset.sum_image iy, Finset.sum_image iz,
    Finset.sum_erase_eq_sub hq, Finset.sum_erase_eq_sub hq] at sum
  rw [← Finset.card_erase_add_one hq, succ_nsmul]
  apply sub_eq_zero.mp
  convert sum using 1
  abel

theorem trace_diff (hp : plane k p) (c : Links x y z) (d : Links x z y) (e : Links y z x)
    (hx : ∀ u, u ∈ S ↔ u ∈ sheets x) (hy : ∀ u, u ∈ S ↔ u ∈ sheets y)
    (hz : ∀ u, u ∈ S ↔ u ∈ sheets z) (hq : q ∈ S) (hr : r ∈ S) :
    S.card • (wAt x q - wAt x r) =
      (wAt x q - wAt x r) + (wAt y q - wAt y r) + (wAt z q - wAt z r) := by
  rw [nsmul_sub, ← add_sub_add_right_eq_sub _ _ (∑ u ∈ S, wAt y u),
    ← add_sub_add_right_eq_sub _ _ (∑ u ∈ S, wAt z u),
    trace_eq hp c d e hx hy hz hq, trace_eq hp c d e hx hy hz hr]
  abel

theorem collapse {G : Type} [AddCommGroup G] [IsAddTorsionFree G] {n : ℕ} {a b c : G}
    (hn : 3 < n) (ha : n • a = a+b+c) (hb : n • b = b+c+a) (hc : n • c = c+a+b) : a = 0 := by
  have h : n ≠ 0 := by omega
  have ba : b = a := (nsmul_right_inj h).mp (by rw [ha, hb]; abel)
  have ca : c = a := (nsmul_right_inj h).mp (by rw [ha, hc]; abel)
  apply (nsmul_eq_zero_iff_right (show n-3 ≠ 0 by omega)).mp
  rw [sub_nsmul a hn.le, ha, ba, ca]
  abel

/-- If the centers have a common orbit then it has even size and contains
three distinct points. The cyclic difference equations force it to be a singleton. -/
theorem common_case (hp : plane k p) (hxy : x.a ≠ y.a) (hyz : y.a ≠ z.a) (hxz : x.a ≠ z.a)
    (hw : weight x + weight y + weight z = 0) (xy : sheets x = sheets y)
    (xz : sheets x = sheets z) : False := by
  obtain ⟨-, -, hf, _, ⟨m, hm⟩⟩ := sheet_info hp x.curve x.inc
  have my : y.a ∈ sheets x := xy.symm ▸ base_mem y
  have mz : z.a ∈ sheets x := xz.symm ▸ base_mem z
  have hn : 2 < (sheets x).ncard := (Set.two_lt_ncard_iff hf).mpr
    ⟨_, _, _, base_mem x, my, mz, hxy, hxz, hyz⟩
  have c := link hp hxy hyz hxz hw (fun _ ↦ hn)
  have d := link hp hxz hyz.symm hxy ((add_right_comm _ _ _).trans hw) (fun _ ↦ hn)
  have e := link hp hyz hxz.symm hxy.symm ((add_rotate _ _ _).symm.trans hw)
    (fun _ ↦ by rwa [← xy])
  let S := hf.toFinset
  have hx : ∀ u, u ∈ S ↔ u ∈ sheets x := fun _ ↦ hf.mem_toFinset
  have hy : ∀ u, u ∈ S ↔ u ∈ sheets y := by rwa [← xy]
  have hz : ∀ u, u ∈ S ↔ u ∈ sheets z := by rwa [← xz]
  have hc : 3 < S.card := by
    rw [show S.card = (sheets x).ncard from (Set.ncard_eq_toFinset_card _ hf).symm]
    change (sheets x).ncard = m + m at hm
    rw [hm] at hn ⊢
    omega
  have hq := (hx _).mpr (base_mem x)
  have hr := (hx _).mpr my
  have diff := collapse hc (trace_diff hp c d e hx hy hz hq hr)
    (trace_diff hp e c.swap d.swap hy hz hx hq hr)
    (trace_diff hp d.swap e.swap c hz hx hy hq hr)
  exact hxy (wAt_inj hp (S := S) (x := x) (fun u hu ↦ (hx u).mp hu) hq hr
    (sub_eq_zero.mp diff))

theorem isolated_case (hp : plane k p) (hxy : x.a ≠ y.a) (hyz : y.a ≠ z.a) (hxz : x.a ≠ z.a)
    (hw : weight x + weight y + weight z = 0) (xy : sheets x ≠ sheets y)
    (xz : sheets x ≠ sheets z) : False :=
  isolated hp (link hp hxy hyz hxz hw (fun h ↦ (xy h).elim))
    (link hp hxz hyz.symm hxy ((add_right_comm _ _ _).trans hw) (fun h ↦ (xz h).elim)) xy xz

end Sumset

variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K] [Uncountable K]
variable {k : Subfield K} [IsAlgClosed k] [Countable k] {p : Pt K}

open Sumset in
theorem no_label (hp : plane k p) (x y z : Label k p)
    (hxy : x.a ≠ y.a) (hyz : y.a ≠ z.a) (hxz : x.a ≠ z.a)
    (hw : wt p x.a x.v + wt p y.a y.v + wt p z.a z.v = 0) : False := by
  by_cases xy : sheets x = sheets y
  · by_cases xz : sheets x = sheets z
    · exact common_case hp hxy hyz hxz hw xy xz
    · exact isolated_case hp hxz.symm hxy hyz.symm ((add_rotate _ _ _).trans hw)
        (Ne.symm xz) (ne_of_ne_of_eq (Ne.symm xz) xy)
  · by_cases xz : sheets x = sheets z
    · exact isolated_case hp hyz hxz.symm hxy.symm ((add_rotate _ _ _).symm.trans hw)
        (ne_of_ne_of_eq (Ne.symm xy) xz) (Ne.symm xy)
    · exact isolated_case hp hxy hyz hxz hw xy xz

end Erdos104.Cu
