import Submission.HNTop.SectorsRays
import Submission.HNTop.SectorsOrder

/-! # Nonalternation from actual signed tangent germs

No conical decomposition of the whole root neighbourhood is assumed. The
radii witnessing different rays can all be different. Root-connected pieces
of a single closed colour cannot straddle the unit circle of a site of it.
-/
namespace HNTop.Sectors
open Set Filter HNTop.Triangle
open scoped Topology

theorem MonoRay.unique {O : Fin 5 → Set ℂ} {z : ℂ} {t : ℝ} {i j : Fin 5}
    (hi : MonoRay O z t i) (hj : MonoRay O z t j) : i = j := by
  obtain ⟨R,hR,hi⟩ := hi; obtain ⟨S,hS,hj⟩ := hj
  obtain ⟨r,h0,hr⟩ := exists_between (lt_min hR hS)
  exact Set.singleton_injective ((hi r ⟨h0,(lt_min_iff.mp hr).1⟩).symm.trans (hj r ⟨h0,(lt_min_iff.mp hr).2⟩))

/-- Two equally coloured actual short rays on opposite sides force a strict
lune at the test site. Include the root to join the two closed-colour pieces. -/
private theorem conflict {O : Fin 5 → Set ℂ} {z : ℂ} {i : Fin 5} {t u s : ℝ}
    (ho : IsOpen (O i)) (hp : ∀ x ∈ O i, ∀ y ∈ O i, dist x y ≠ 1)
    (hz : i ∈ pal O z) (ht : MonoRay O z t i) (hu : MonoRay O z u i)
    (hts : 0 < Real.sin (s-t)) (hus : Real.sin (s-u) < 0) : i ∉ pal O (z+dir s) := by
  obtain ⟨R,hR,hr⟩ := ht; obtain ⟨S,hS,hs⟩ := hu
  obtain ⟨r,h0,hlt⟩ := exists_between (lt_min hR (lt_min hS hts))
  let seg (v : ℝ) := ray z v '' Icc 0 r
  have root (v : ℝ) : z ∈ seg v := ⟨0,⟨le_rfl,h0.le⟩,ray_zero _ _⟩
  have endp (v : ℝ) : ray z v r ∈ seg v := mem_image_of_mem _ ⟨h0.le,le_rfl⟩
  have conn (v : ℝ) : IsPreconnected (seg v) := isPreconnected_Icc.image _ (continuous_ray z v).continuousOn
  have col (v D : ℝ) (hD : r < D) (hm : ∀ k ∈ Ioo 0 D, pal O (ray z v k) = {i}) : seg v ⊆ closure (O i) := by
    rintro _ ⟨k,hk,rfl⟩
    rcases hk.1.eq_or_lt with h|h
    · simpa [← h] using (show z ∈ closure (O i) from hz)
    · change i ∈ pal O (ray z v k)
      rw [hm k ⟨h,hk.2.trans_lt hD⟩]; simp
  have hc := union_subset (col t R (lt_min_iff.mp hlt).1 hr) (col u S (lt_min_iff.mp (lt_min_iff.mp hlt).2).1 hs)
  apply closed_lune ho hp hc (IsPreconnected.union z (root t) (root u) (conn t) (conn u))
    (Or.inl (endp t)) (Or.inr (endp u))
  change dist (z+dir s) (ray z t r) < 1 ∧ 1 < dist (z+dir s) (ray z u r)
  rw [dist_comm (z+dir s), dist_comm (z+dir s)]
  constructor
  · nlinarith [dist_ray_sq z t r s, dist_nonneg (x := ray z t r) (y := z+dir s),
      mul_neg_of_pos_of_neg h0 (show r-2*Real.sin (s-t)<0 by linarith [(lt_min_iff.mp (lt_min_iff.mp hlt).2).2])]
  · nlinarith [dist_ray_sq z u r s, dist_nonneg (x := ray z u r) (y := z+dir s),
      mul_pos h0 (show 0<r-2*Real.sin (s-u) by linarith)]

/-- Both antipodal choices of test site give the same sign test. Only a
point membership at the test site is used, not an open colour there. -/
theorem same_color_same_side {O : Fin 5 → Set ℂ} {z : ℂ} {i : Fin 5} {t u s : ℝ}
    (ho : IsOpen (O i)) (hp : ∀ x ∈ O i, ∀ y ∈ O i, dist x y ≠ 1)
    (hz : i ∈ pal O z) (ht : MonoRay O z t i) (hu : MonoRay O z u i)
    (hsite : i ∈ pal O (z+dir s) ∨ i ∈ pal O (z+dir (s+Real.pi))) :
    0 ≤ Real.sin (s-t) * Real.sin (s-u) := by
  have one {v : ℝ} (hi : i ∈ pal O (z+dir v)) : 0 ≤ Real.sin (v-t) * Real.sin (v-u) := by
    by_contra! h
    rcases mul_neg_iff.mp h with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact conflict ho hp hz ht hu h1 h2 hi
    · exact conflict ho hp hz hu ht h2 h1 hi
  rcases hsite with h|h
  · exact one h
  · simpa only [add_sub_right_comm s Real.pi, Real.sin_add_pi, neg_mul_neg] using one h

private theorem proj_site {O : Fin 5 → Set ℂ} {z : ℂ} {c d i : Fin 5} {s : ℝ}
    (h : s ∈ PairDir O z c d) (hi : i ∈ ({c,d} : Set _)) :
    i ∈ pal O (z+dir s) ∨ i ∈ pal O (z+dir (s+Real.pi)) := by
  have mem {t : ℝ} (h : Germ O z i t) : i ∈ pal O (z+dir t) := by
    simpa [pal] using h.self_of_nhds
  rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> rcases hi with rfl|rfl
  · exact .inl (mem h1)
  · exact .inl (mem h2)
  · exact .inr (mem h1)
  · exact .inr (mem h2)

private theorem sin_back {s t : ℝ} (h : s<t) (h' : t<s+Real.pi) : Real.sin (s-t)<0 := by
  rw [← neg_sub t s, Real.sin_neg, neg_lt_zero]
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

/-- In particular the two signed half-rays for an `A` direction have opposite
colours when a nonparallel `B` site tests them. The angle `t+π` encodes the
negative half of exactly the same line. -/
theorem opposite_ray_colors {O : Fin 5 → Set ℂ}
    (ho : ∀ i, IsOpen (O i)) (hp : ∀ i, ∀ x ∈ O i, ∀ y ∈ O i, dist x y ≠ 1)
    {z : ℂ} {s t : ℝ} {i j c d : Fin 5} (hz : i ∈ pal O z)
    (hi : i ∈ ({c,d} : Set _)) (hB : s ∈ PairDir O z c d) (hn : Real.sin (s-t) ≠ 0)
    (hp1 : MonoRay O z t i) (hp2 : MonoRay O z (t+Real.pi) j) : i ≠ j := by
  rintro rfl
  have h := same_color_same_side (ho _) (hp _) hz hp1 hp2 (proj_site hB hi)
  rw [← sub_sub, Real.sin_sub_pi] at h
  nlinarith [sq_pos_of_ne_zero hn]

/-- The two projective sets do not even share an antipodal direction: both
would prescribe a singleton from disjoint pairs on the same positive ray. -/
theorem pairDirs_disjoint {O : Fin 5 → Set ℂ} (ho : ∀ i, IsOpen (O i)) (hd : Dense (⋃ i, O i))
    (hp : ∀ i, ∀ x ∈ O i, ∀ y ∈ O i, dist x y ≠ 1) {z : ℂ} {a b c d : Fin 5}
    (cap : pal O z ⊆ ({a,b}:Set _) ∪ {c,d}) (hab : a ≠ b) (hcd : c ≠ d)
    (habn : ¬(planeLink O z).Adj a b) (hcdn : ¬(planeLink O z).Adj c d)
    (hdj : Disjoint ({a,b} : Set _) {c,d}) : Disjoint (PairDir O z a b) (PairDir O z c d) := by
  apply Set.disjoint_left.mpr; intro t hA hB
  obtain ⟨i,hi,H⟩ := monoRay_of_pairDir ho hd hp cap hcd hcdn hA
  obtain ⟨j,hj,K⟩ := monoRay_of_pairDir ho hd hp (by rwa [union_comm] : pal O z ⊆ ({c,d}:Set _) ∪ {a,b}) hab habn hB
  exact Set.disjoint_left.mp hdj hj (H.unique K ▸ hi)

/-- In a `B`-cut chart the two positive tangent rays of flanking `A`s have
one colour: the negative ray of the first `A` has the opposite colour to
both, as seen from the cut. An interior `B` would see opposite sides of the
two positive rays. This forbids every strict cyclic alternation. -/
theorem pairDirs_unlinked {O : Fin 5 → Set ℂ} (ho : ∀ i, IsOpen (O i)) (hd : Dense (⋃ i, O i))
    (hp : ∀ i, ∀ x ∈ O i, ∀ y ∈ O i, dist x y ≠ 1) {z : ℂ} {a b c d : Fin 5}
    (cap : pal O z ⊆ ({a,b}:Set _) ∪ {c,d}) (hcd : c ≠ d) (hcdn : ¬(planeLink O z).Adj c d)
    (hact : ({c,d} : Set _) ⊆ pal O z) : Unlinked (PairDir O z a b) (PairDir O z c d) := by
  intro s hs t ht b₁ hb u hu hst htb hbu hus
  have hneg := sin_back hst (by linarith : t<s+Real.pi)
  have hneg' := sin_back (hst.trans (htb.trans hbu)) hus
  have hpos := Real.sin_pos_of_pos_of_lt_pi (show 0<b₁-t by linarith) (by linarith : b₁-t<Real.pi)
  have hneg'' := sin_back hbu (by linarith : u<b₁+Real.pi)
  have hanti : t+Real.pi ∈ PairDir O z a b := Eq.mpr (pairDir_periodic O z a b t) ht
  obtain ⟨i,hi,Hi⟩ := monoRay_of_pairDir ho hd hp cap hcd hcdn ht
  obtain ⟨j,hj,Hj⟩ := monoRay_of_pairDir ho hd hp cap hcd hcdn hu
  obtain ⟨k,hk,Hk⟩ := monoRay_of_pairDir ho hd hp cap hcd hcdn hanti
  have hik := opposite_ray_colors ho hp (hact hi) hi hs hneg.ne Hi Hk
  have hjk : j ≠ k := by
    rintro rfl
    have h := same_color_same_side (ho _) (hp _) (hact hj) Hj Hk (proj_site hs hj)
    rw [← sub_sub, Real.sin_sub_pi] at h
    exact (mul_neg_of_neg_of_pos hneg' (neg_pos.mpr hneg)).not_ge h
  have hij : i = j := by
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> rcases hk with rfl|rfl <;> simp_all
  subst j
  exact (mul_neg_of_pos_of_neg hpos hneg'').not_ge
    (same_color_same_side (ho _) (hp _) (hact hi) Hi Hj (proj_site hb hi))

#print axioms same_color_same_side
#print axioms pairDirs_unlinked
end HNTop.Sectors
