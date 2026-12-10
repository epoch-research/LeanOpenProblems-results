import Submission.E101.Geometry.RankLocalBasic

/-! # Pigeonholing actual central sites, before choosing any physical scale -/
namespace E101.RankLocal
noncomputable section
open Finset RankBill

/-- Lower bound for *both* rank gaps, as a fraction of the side. It does not
involve the mesh parameter `q`. -/
def spacing (d U : ℝ) := d/(40*U)

/-- Conditions on the number of tiles, **not** on the number of wires or on
`h`. The first absorbs the two inward roundings; the second buys a middle
rank beyond the short-oscillation budget in each extension. -/
structure Fine (W : Window) (d U : ℝ) : Prop where
  hd : 0 < d
  hU : 1 ≤ U
  mesh : 4 ≤ spacing d U * W.q
  long : 10*U+1 < d * (spacing d U * W.q / 2)

namespace Fine
variable {W : Window} {d U : ℝ} (f : Fine W d U)
include f in
theorem spacing_pos : 0 < spacing d U := div_pos f.hd (mul_pos (by norm_num) (zero_lt_one.trans_le f.hU))

include f in
theorem mesh_unit : 4*(W.h:ℝ) ≤ spacing d U * W.r := by
  simpa only [Window.r, Nat.cast_mul, mul_assoc] using
    mul_le_mul_of_nonneg_right f.mesh (Nat.cast_nonneg W.h)
end Fine

variable {G : Chart} {W : Window} {F : Finset Addr} {d U : ℝ}

theorem Pass.mass_lower (H : Pass G W F d U) {R : Rect} (hin : Fits R W.triple) :
    (R.cells.card : ℝ) * (d*(W.h:ℝ)^2) ≤ ((occupied F (R.scale W.h)).card:ℝ) := by
  let bit := fun z : Addr => if z ∈ F then (1:ℝ) else 0
  have hb (T : Rect) : T.mass bit = ((occupied F T).card:ℝ) := sum_boole _ _
  rw [← hb, Rect.mass_scale]
  simpa only [Rect.mass, sum_const, nsmul_eq_mul] using
    sum_le_sum (s := R.cells) (f := fun _ => d*(W.h:ℝ)^2)
      (g := fun a => (Rect.tile W.h a).mass bit) (fun a ha => (H.lower a (hin.cells ha)).trans_eq (hb _).symm)

/-- Closed endpoints, including integer addresses on the upper boundary. -/
theorem Pass.short (H : Pass G W F d U) (hU : 0 ≤ U) {p v : Addr}
    (hp : p ∈ (W.S.scale W.h).vertices) (hv : v ∈ (W.S.scale W.h).vertices)
    (h : max (Nat.dist p.1 v.1) (Nat.dist p.2 v.2) ≤ 3*W.h) :
    |(G.count p:ℝ) - G.count v| ≤ 10*U*W.h :=
  short_oscillation G.count_mono W.qpos W.hh hU H.upper hp hv h

/-- Time-extreme occupied addresses on one common middle knot. The time and
rank orders are strict even when there are ties elsewhere on the board. -/
structure Seed (G : Chart) (W : Window) (F : Finset Addr) (d U : ℝ) (p v : Addr) : Prop where
  early_mem : p ∈ occupied F (W.central.scale W.h)
  late_mem : v ∈ occupied F (W.central.scale W.h)
  common : G.count p = G.count v
  forward : (G.point p).1 < (G.point v).1
  wide : spacing d U * W.r ≤ (v.1:ℝ) - p.1
  tall : spacing d U * W.r ≤ (p.2:ℝ) - v.2

/-- The central half contributes at least `d r²/4` bits; at most `5 U r`
counts can occur. Use the *same* extremizing points for the two projections. -/
theorem Pass.exists_seed (H : Pass G W F d U) (f : Fine W d U) : ∃ p v, Seed G W F d U p v := by
  let D := occupied F (W.central.scale W.h)
  let R := W.S.scale W.h
  let sw : Addr := (R.xLo,R.yLo)
  let ne : Addr := (R.xHi,R.yHi)
  have hx : R.xLo ≤ R.xHi := Nat.mul_le_mul_right W.h (Nat.le_add_right ..)
  have hy : R.yLo ≤ R.yHi := Nat.mul_le_mul_right W.h (Nat.le_add_right ..)
  have hsw : sw ∈ R.vertices := Rect.mem_vertices.mpr ⟨⟨le_rfl,hx⟩,le_rfl,hy⟩
  have hne : ne ∈ R.vertices := Rect.mem_vertices.mpr ⟨⟨hx,le_rfl⟩,hy,le_rfl⟩
  have hin {p} (hp : p ∈ D) : p ∈ R.vertices := (W.central_fits.scale W.h).vertices
    ((W.central.scale W.h).cells_subset_vertices (mem_occupied.mp hp).1)
  have site {p} (hp : p ∈ D) := H.sites p (mem_occupied.mp hp).2
  let I := Icc (G.count sw) (G.count ne)
  have hc : G.count sw ≤ G.count ne := G.count_mono ⟨hx,hy⟩
  have hmap (p) (hp : p ∈ D) : G.count p ∈ I := by
    obtain ⟨⟨a,b⟩,c,e⟩ := Rect.mem_vertices.mp (hin hp)
    exact mem_Icc.mpr ⟨G.count_mono ⟨a,c⟩, G.count_mono ⟨b,e⟩⟩
  have rd : 1 ≤ (W.r:ℝ) := Nat.one_le_cast.mpr W.rpos
  have hu : 0 < U := zero_lt_one.trans_le f.hU
  have hosc := square_oscillation G.count_mono W.qpos W.hh hu.le H.upper hne hsw
  have hcardI : (I.card:ℝ) ≤ 5*U*W.r := by
    rw [show I.card = G.count ne + 1 - G.count sw from Nat.card_Icc ..,
      Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    have h := (le_abs_self _).trans hosc
    change (G.count ne:ℝ) - G.count sw ≤ 4*U*W.r at h
    have hur : 1 ≤ U*W.r := by simpa only [one_mul] using mul_le_mul f.hU rd zero_le_one hu.le
    linarith only [h,hur]
  have hbits : d*(W.r:ℝ)^2/4 ≤ (D.card:ℝ) := by
    have hm := H.mass_lower (W.central_fits.trans W.S_fits)
    simp only [Rect.card_cells, Window.central, Rect.square, Nat.add_sub_cancel_left] at hm
    apply le_trans _ hm
    dsimp [Window.r,Window.q]; push_cast; nlinarith only
  let k := spacing d U
  have hk : 0 < k := f.spacing_pos
  have hmass : I.card • (2*k*W.r) ≤ (D.card:ℝ) := by
    rw [nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right hcardI (by positivity : 0 ≤ 2*k*W.r)).trans
    apply le_trans _ hbits
    dsimp [k, spacing]; apply le_of_eq; field_simp; ring
  obtain ⟨c,_,hbig⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmap
    ⟨_, mem_Icc.mpr ⟨le_rfl,hc⟩⟩ hmass
  let K := D.filter (fun p => G.count p = c)
  change 2*k*W.r ≤ (K.card:ℝ) at hbig
  have hone : 1 ≤ k*W.r := by
    have h := f.mesh_unit
    have hh : 1 ≤ (W.h:ℝ) := Nat.one_le_cast.mpr W.hh
    change 4*(W.h:ℝ) ≤ k*W.r at h; linarith
  have hpos : 0 < (K.card:ℝ) := by linarith only [hbig,hone]
  have hn := card_pos.mp (Nat.cast_pos.mp hpos)
  obtain ⟨p,hp,hmin⟩ := K.exists_min_image (fun z => (G.point z).1) hn
  obtain ⟨v,hv,hmax⟩ := K.exists_max_image (fun z => (G.point z).1) hn
  have spec {z} (hz : z ∈ K) : z ∈ D ∧ G.count z = c := mem_filter.mp hz
  have ord {z z'} (hz : z ∈ K) (hz' : z' ∈ K) :=
    G.site_order_le (site (spec hz).1) (site (spec hz').1) ((spec hz).2.trans (spec hz').2.symm)
  have xmap (z) (hz : z ∈ K) : z.1 ∈ Icc p.1 v.1 :=
    mem_Icc.mpr ⟨(ord hp hz (hmin z hz)).1, (ord hz hv (hmax z hz)).1⟩
  have ymap (z) (hz : z ∈ K) : z.2 ∈ Icc v.2 p.2 :=
    mem_Icc.mpr ⟨(ord hz hv (hmax z hz)).2, (ord hp hz (hmin z hz)).2⟩
  have eqcoord {z z'} (hz : z ∈ K) (hz' : z' ∈ K) :=
    G.site_eq_of_coord (site (spec hz).1) (site (spec hz').1) ((spec hz).2.trans (spec hz').2.symm)
  have xc := card_le_card_of_injOn Prod.fst xmap (fun _ h _ h' he => eqcoord h h' (Or.inl he))
  have yc := card_le_card_of_injOn Prod.snd ymap (fun _ h _ h' he => eqcoord h h' (Or.inr he))
  obtain ⟨hx',hy'⟩ := ord hp hv (hmin v hv)
  have span {l r : ℕ} (hlr : l ≤ r) (h : K.card ≤ (Icc l r).card) : k*W.r ≤ (r:ℝ)-l := by
    have h' := Nat.cast_le (α := ℝ).mpr h
    rw [Nat.card_Icc, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at h'
    linarith only [hbig, hone, h']
  have hwide := span hx' xc
  have common := (spec hp).2.trans (spec hv).2.symm
  refine ⟨p,v,(spec hp).1,(spec hv).1,common,(hmin v hv).lt_of_ne ?_,hwide,span hy' yc⟩
  intro eqt
  have eqp := G.site_eq_of_time_eq (site (spec hp).1) (site (spec hv).1) common eqt
  rw [eqp,sub_self] at hwide; linarith only [hone,hwide]

end
end E101.RankLocal
