import Submission.PinnedDot3ST
import Submission.PlanarST

/-! # A pinned ordinary-distance bound in any Euclidean plane

For each fixed reference site `y`, there is at most one site `z ≠ y` for each
perpendicular bisector of `y` and `z`.  We count nonvertical bisectors in affine
graph coordinates, exchange the two axes for the others, then apply planar ST.
-/

namespace Erdos1083.PinnedDistPlane
open Finset PinnedDot3

/-- Squared Euclidean distance in product coordinates. -/
def sqDist (x y : Pt) : ℝ := (x.1-y.1)^2 + (x.2-y.2)^2

private noncomputable def slope (y z : Pt) := -(z.1-y.1)/(z.2-y.2)
private noncomputable def bisector (y z : Pt) : Pt :=
  let m := slope y z
  (m, y.2 - m*y.1 + (1+m^2)/2 * (z.2-y.2))

private lemma slope_spec (y z : Pt) (h : z.2≠y.2) : slope y z * (z.2-y.2) = -(z.1-y.1) := by
  unfold slope; field_simp

private lemma bisector_inj (y z z' : Pt) (h : z.2≠y.2) (h' : z'.2≠y.2)
    (hh : bisector y z = bisector y z') : z=z' := by
  have hs : slope y z = slope y z' := congrArg Prod.fst hh
  have hb := congrArg Prod.snd hh
  change y.2 - slope y z*y.1 + (1+(slope y z)^2)/2*(z.2-y.2) = _ at hb
  change _ = y.2 - slope y z'*y.1 + (1+(slope y z')^2)/2*(z'.2-y.2) at hb
  rw [hs] at hb
  have hy : z.2 = z'.2 := by
    have hm : (1 + (slope y z')^2)*(z.2 - z'.2) = 0 := by linear_combination 2*hb
    exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left (by positivity))
  have ha := slope_spec y z h
  rw [hs,hy,slope_spec y z' h'] at ha
  exact Prod.ext (by linarith) hy

private lemma bisector_inc (y x z : Pt) (h : z.2≠y.2) (he : sqDist x y = sqDist x z) :
    x.2 = (bisector y z).1 * x.1 + (bisector y z).2 := by
  change x.2 = slope y z*x.1 + (y.2-slope y z*y.1+(1+(slope y z)^2)/2*(z.2-y.2))
  unfold sqDist at he
  unfold slope; field_simp [sub_ne_zero.mpr h]
  linear_combination he

/-- Counting a group of selected pairs, after a distance-preserving coordinate
map possibly exchanging the coordinate axes. -/
private lemma graph_injection (W : Finset Pt) (y : Pt) (S : Finset (Pt × Pt))
    (T : Pt → Pt) (hinj : Function.Injective T)
    (hs : ∀ p ∈ S, p.1 ∈ W ∧ p.2 ∈ W ∧ (T p.2).2 ≠ (T y).2 ∧
       sqDist (T p.1) (T y) = sqDist (T p.1) (T p.2))
    {B : ℕ} (hb : PlanarBound W.card B) : S.card ≤ B := by
  classical
  let F : Pt → Pt := fun z => bisector (T y) (T z)
  let P := W.image T; let L := W.image F
  refine le_trans (b := graphCount P L) ?_ (hb P L card_image_le card_image_le)
  apply card_le_card_of_injOn (fun e : Pt × Pt => (T e.1, F e.2))
  · rintro ⟨x,z⟩ he
    obtain ⟨hx,hz,hv,hh⟩ := hs _ he
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ hx, mem_image_of_mem _ hz⟩,
      bisector_inc (T y) (T x) (T z) hv hh⟩
  · rintro ⟨x,z⟩ he ⟨x',z'⟩ he' hh
    obtain ⟨_,_,hv,_⟩ := hs _ he; obtain ⟨_,_,hv',_⟩ := hs _ he'
    have h1 : T x = T x' := congrArg (Prod.fst : Pt × Pt → Pt) hh
    have h2 : F z = F z' := congrArg (Prod.snd : Pt × Pt → Pt) hh
    exact Prod.ext (hinj h1) (hinj (bisector_inj (T y) (T z) (T z') hv hv' h2))

open Classical in
noncomputable def siteColl (W : Finset Pt) (y : Pt) :=
  ((W ×ˢ W).filter fun p => sqDist p.1 y = sqDist p.1 p.2).card

/-- Incidence reduction for fixed reference site. -/
theorem siteColl_le (W : Finset Pt) (y : Pt) {B : ℕ} (hb : PlanarBound W.card B) :
    siteColl W y ≤ W.card + 2*B := by
  classical
  let S := (W ×ˢ W).filter fun p => sqDist p.1 y = sqDist p.1 p.2
  let R := S.filter (fun p => p.2 ≠ y)
  have hsame : (S.filter (fun p => p.2=y)).card ≤ W.card := by
    apply card_le_card_of_injOn Prod.fst
    · intro p hp; exact (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
    · intro p hp q hq hh; exact Prod.ext hh ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
  have h0 : (R.filter (fun p => p.2.2 ≠ y.2)).card ≤ B := by
    apply graph_injection W y _ id Function.injective_id _ hb
    intro p hp
    obtain ⟨hR,hv⟩ := mem_filter.mp hp
    obtain ⟨hS,_⟩ := mem_filter.mp hR
    obtain ⟨hm,he⟩ := mem_filter.mp hS
    exact ⟨(mem_product.mp hm).1,(mem_product.mp hm).2,hv,he⟩
  have h1 : (R.filter (fun p => ¬p.2.2 ≠ y.2)).card ≤ B := by
    apply graph_injection W y _ Prod.swap Prod.swap_injective _ hb
    intro p hp
    obtain ⟨hR,hv⟩ := mem_filter.mp hp
    obtain ⟨hS,hn⟩ := mem_filter.mp hR
    obtain ⟨hm,he⟩ := mem_filter.mp hS
    refine ⟨(mem_product.mp hm).1,(mem_product.mp hm).2,fun hx => hn (Prod.ext hx (not_not.mp hv)),?_⟩
    dsimp [sqDist] at he ⊢; linarith
  change S.card ≤ _
  rw [← S.card_filter_add_card_filter_not (fun p => p.2=y)]
  change _ + R.card ≤ _
  rw [← R.card_filter_add_card_filter_not (fun p => p.2.2≠y.2)]
  omega
private lemma cauchy_colls {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → β) :
    s.card^2 ≤ (s.image f).card * colls s f := by
  classical
  let T := s.image f
  let mass c := (s.filter (fun a => f a = c)).card
  have ht (a) (ha : a ∈ s) : f a ∈ T := mem_image_of_mem _ ha
  have hsum : ∑ c ∈ T, mass c = s.card := by
    dsimp only [mass]
    rw [sum_card_fiberwise_eq_card_filter,filter_eq_self.mpr ht]
  have hs : ∑ c ∈ T, mass c ^ 2 = colls s f := calc
    _ = ∑ c∈T, ∑ a∈s with f a = c, mass (f a) := by
      apply sum_congr rfl
      intro c _
      rw [sum_congr rfl (g := fun _ => mass c) (by
        intro i hi; rw [(mem_filter.mp hi).2])]
      simp [pow_two, mass]
    _ = ∑ a∈s, mass (f a) := sum_fiberwise_of_maps_to ht _
    _ = _ := by
      simp only [colls,card_filter,sum_product,mass]
      apply sum_congr rfl; intro a _; apply sum_congr rfl; intro b _
      simp [eq_comm]
  have q := sq_sum_le_card_mul_sum_sq (s := T) (f := mass)
  simpa [hsum,hs,T] using q

/-- Some fixed site has a polynomial-sized pinned squared-distance palette. -/
theorem pin_sqDist_cube (hp : PlanarST.Partition2D) {W : Finset Pt} (hn : W.Nonempty) :
    ∃ w∈W, W.card^2 ≤ 1061208 * (W.image (sqDist w)).card^3 := by
  classical
  obtain ⟨B,hB,hp,hc⟩ := planarBound_of_dyadic (PlanarST.partitionParameterBound hp)
    (card_ne_zero.mpr hn)
  have hswap : ∑ w∈W, colls W (sqDist w) = ∑ y∈W, siteColl W y := by
    simp only [colls,siteColl,card_filter,sum_product]; exact sum_comm
  obtain ⟨w,hw,h⟩ := Finset.exists_le_of_sum_le (f := fun w => colls W (sqDist w))
    (g := fun _ => W.card + 2*B) hn (by
      rw [hswap]; exact sum_le_sum (fun y _ => siteColl_le W y hp))
  let d := (W.image (sqDist w)).card
  have he : W.card^2 ≤ d*(3*B) := (cauchy_colls W _).trans (Nat.mul_le_mul_left _ (by omega))
  have hf : W.card^4 * W.card^2 ≤ W.card^4*(1061208*d^3) := calc
    _ = (W.card^2)^3 := by ring
    _ ≤ (d*(3*B))^3 := Nat.pow_le_pow_left he _
    _ = (27*d^3)*B^3 := by ring
    _ ≤ (27*d^3)*(34^3*W.card^4) := Nat.mul_le_mul_left _ hc
    _ = _ := by ring
  exact ⟨w,hw,Nat.le_of_mul_le_mul_left hf (pow_pos (card_pos.mpr hn) _)⟩

private def coords (v : EuclideanSpace ℝ (Fin 2)) : Pt := (v 0, v 1)
private lemma coords_inj : Function.Injective coords := by
  intro x y h
  apply PiLp.ext
  intro i; fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

private lemma sqDist_coords (x y : EuclideanSpace ℝ (Fin 2)) :
    sqDist (coords x) (coords y) = dist x y ^ 2 := by
  simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sqDist, coords, sq_abs]

/-- A pinned-distance bound for every nonempty finite set in an arbitrary real
Euclidean plane, using its actual metric. -/
theorem pinned_distance (hp : PlanarST.Partition2D) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 2)
    {W : Finset E} (hn : W.Nonempty) :
    ∃ w∈W, W.card^2 ≤ 1061208 * (W.image (dist w)).card^3 := by
  classical
  let e := ((stdOrthonormalBasis ℝ E).reindex (finCongr hdim)).repr
  let f : E → Pt := fun x => coords (e x)
  have hq (x y : E) : sqDist (f x) (f y) = dist x y ^ 2 :=
    (sqDist_coords _ _).trans (by rw [e.dist_map])
  have hf : Function.Injective f := coords_inj.comp e.injective
  obtain ⟨w,hw,h⟩ := pin_sqDist_cube hp (W:=W.image f) (hn.image _)
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
  have he : ((W.image f).image (sqDist (f z))) = (W.image (dist z)).image (fun d => d^2) := by
    rw [image_image, image_image]
    exact image_congr (fun y _ => hq z y)
  rw [card_image_of_injOn hf.injOn,he] at h
  exact ⟨z,hz,h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left card_image_le _))⟩

end Erdos1083.PinnedDistPlane
