import Submission.Proof.SecantZoomBase

/-! # Pair-intersection laws on physical lists, and the potential deficit
`hellinger` is the pointwise AM–GM remainder. Summing it gives both
Hölder's budget and total-variation control without a compactness argument.
-/
namespace SecantZoom
noncomputable section
open Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {I J : Type*}

def avg (S : Finset I) (f : I → ℝ) : ℝ := (∑ i ∈ S, f i) / S.card

theorem avg_mono {S : Finset I} {f g : I → ℝ} (h : ∀ i ∈ S, f i ≤ g i) : avg S f ≤ avg S g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg _)
theorem avg_congr {S : Finset I} {f g : I → ℝ} (h : ∀ i ∈ S, f i = g i) : avg S f = avg S g :=
  congrArg (· / (S.card : ℝ)) (sum_congr rfl h)
theorem avg_const {S : Finset I} (hs : S.Nonempty) (c : ℝ) : avg S (fun _ => c) = c := by
  simp [avg,nsmul_eq_mul,ne_of_gt hs.card_pos]
theorem avg_add (S : Finset I) (f g : I → ℝ) : avg S (fun i => f i + g i) = avg S f + avg S g := by simp [avg,sum_add_distrib,add_div]
theorem avg_neg (S : Finset I) (f : I → ℝ) : avg S (fun i => -f i) = -avg S f := by simp [avg,neg_div]
theorem avg_swap (S : Finset I) (T : Finset J) (f : I → J → ℝ) :
    avg S (fun i => avg T (f i)) = avg T (fun j => avg S (fun i => f i j)) := by
  simp only [avg,← sum_div]; rw [sum_comm]; ring
theorem avg_prod (S : Finset I) (T : Finset J) (f : I × J → ℝ) :
    avg (S ×ˢ T) f = avg S (fun i => avg T (fun j => f (i,j))) := by simp [avg,sum_product,← sum_div]; ring
theorem avg_bound {S : Finset I} (hs : S.Nonempty) {f : I → ℝ} {c : ℝ} (h : ∀ i ∈ S, |f i| ≤ c) : |avg S f| ≤ c :=
  abs_le.mpr ⟨(avg_const hs (-c)) ▸ avg_mono (fun i hi => (abs_le.mp (h i hi)).1),
    (avg_const hs c) ▸ avg_mono (fun i hi => (abs_le.mp (h i hi)).2)⟩
theorem avg_witness {S : Finset I} (hs : S.Nonempty) (f : I → ℝ) : ∃ i ∈ S, avg S f ≤ f i := by
  obtain ⟨i,hi,h⟩ := exists_max_image S f hs; exact ⟨i,hi,(avg_mono h).trans_eq (avg_const hs _)⟩

def freq (S : Finset I) (p : I → Prop) [DecidablePred p] : ℝ := (S.filter p).card / (S.card : ℝ)
theorem avg_event (S : Finset I) (p : I → Prop) [DecidablePred p] :
    avg S (fun i => if p i then 1 else 0) = freq S p := by rw [avg,sum_boole]; rfl

def mass (S : Finset I) (z : I → Pt) (u : Pt) := freq S (fun i => z i = u)
theorem integrate {S : Finset I} {z : I → Pt} {U : Finset Pt} (hz : Set.MapsTo z S U) (f : Pt → ℝ) :
    avg S (fun i => f (z i)) = ∑ u ∈ U, mass S z u * f u := by
  unfold avg; rw [← sum_fiberwise_of_maps_to hz, sum_div]; apply sum_congr rfl; intro u _
  rw [sum_congr rfl (g := fun _ => f u) (fun i hi => congrArg f (mem_filter.mp hi).2)]
  simp [mass,freq,nsmul_eq_mul]; ring

def rt (x : ℝ) := x ^ (1/3 : ℝ)
theorem rt_pos {x : ℝ} (hx : 0 < x) : 0 < rt x := Real.rpow_pos_of_pos hx _
theorem rt_nn {x : ℝ} (hx : 0 ≤ x) : 0 ≤ rt x := Real.rpow_nonneg hx _
theorem rt_cube {x : ℝ} (hx : 0 ≤ x) : (rt x)^3 = x := by rw [rt,← Real.rpow_mul_natCast hx]; norm_num
theorem rt_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : rt x ≤ rt y := Real.rpow_le_rpow hx h (by norm_num)

/-- A stable three-factor AM–GM, in homogeneous form. -/
theorem hellinger {w p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hc : w^3 = p*q*r) :
    3*w + (Real.sqrt p-Real.sqrt q)^2 ≤ p+q+r := by
  let t := Real.sqrt p*Real.sqrt q
  have ht : 0 ≤ t := by positivity
  have e : t^2 = p*q := by simp [t,mul_pow,Real.sq_sqrt hp,Real.sq_sqrt hq]
  have le : 3*w ≤ 2*t+r := by
    apply le_of_pow_le_pow_left₀ (n:=3) (by decide) (by positivity)
    rw [mul_pow,hc,← e]; nlinarith only [mul_nonneg (sq_nonneg (r-t)) (show 0 ≤ r+8*t by linarith)]
  dsimp [t] at le; nlinarith only [le,Real.sq_sqrt hp,Real.sq_sqrt hq]

/-- From the deficit to L¹, uniformly over arbitrarily many atoms. -/
theorem variation {U : Finset I} {w p q r : I → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hr : ∀ i, 0 ≤ r i) (hc : ∀ i ∈ U, w i^3 = p i*q i*r i)
    (ps : ∑ i ∈ U, p i ≤ 1) (qs : ∑ i ∈ U, q i ≤ 1) (rs : ∑ i ∈ U, r i ≤ 1) :
    (∑ i ∈ U, |p i-q i|)^2 ≤ 12*(1-∑ i ∈ U, w i) := by
  let f i := Real.sqrt (p i)-Real.sqrt (q i); let g i := Real.sqrt (p i)+Real.sqrt (q i)
  have h := sum_le_sum (fun i hi => hellinger (hp i) (hq i) (hr i) (hc i hi))
  simp only [sum_add_distrib,← mul_sum] at h
  have hg : ∑ i ∈ U, (g i)^2 ≤ 4 := by
    calc _ ≤ ∑ i ∈ U, (2*p i + 2*q i) := sum_le_sum fun i _ => by
          dsimp [g]; nlinarith only [Real.sq_sqrt (hp i),Real.sq_sqrt (hq i),sq_nonneg (f i)]
         _ ≤ _ := by rw [sum_add_distrib,← mul_sum,← mul_sum]; linarith
  have eq (i) : |p i-q i| = |f i| * g i := by
    rw [← abs_of_nonneg (show 0 ≤ g i by positivity), ← abs_mul]; congr 1; dsimp [f,g]; nlinarith only [Real.sq_sqrt (hp i),Real.sq_sqrt (hq i)]
  simp_rw [eq]; apply (sum_mul_sq_le_sq_mul_sq U _ _).trans
  simp only [sq_abs]; have nn : 0 ≤ ∑ i ∈ U, (f i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have := mul_le_mul_of_nonneg_left hg nn; dsimp [f] at this; linarith

structure Grid where
  l : Slopes
  F : Frame
namespace Grid
variable (G : Grid)
abbrev A := G.l.A G.F
abbrev B := G.l.B G.F
def X (p : Pt) := (G.F.j p.2-G.F.i p.1)/(G.l.s p.1-G.l.t p.2)
def ab (p : Pt) : Pt := (G.X p,G.A p.1 (G.X p))
def ac (p : Pt) : Pt := (G.F.v p.2,G.A p.1 (G.F.v p.2))
def bc (p : Pt) : Pt := (G.F.v p.2,G.B p.1 (G.F.v p.2))
def full (L : Lists) (u : Pt) : Lists := ⟨L.a.filter (fun a => G.A a u.1 = u.2),
  L.b.filter (fun b => G.B b u.1 = u.2),L.c.filter (fun c => G.F.v c = u.1)⟩
def Trans (L : Lists) := ∀ a ∈ L.a, ∀ b ∈ L.b, G.l.s a ≠ G.l.t b

theorem factor {p : Pt} (hn : G.l.s p.1 ≠ G.l.t p.2) (x : ℂ) :
    G.A p.1 x-G.B p.2 x = (G.l.s p.1-G.l.t p.2)*(x-G.X p) := by
  dsimp [X,A,B,Slopes.A,Slopes.B]; field_simp [sub_ne_zero.mpr hn]; ring

theorem ab_iff {p u : Pt} (hn : G.l.s p.1 ≠ G.l.t p.2) : G.ab p = u ↔ G.A p.1 u.1 = u.2 ∧ G.B p.2 u.1 = u.2 := by
  have atX : G.A p.1 (G.X p) = G.B p.2 (G.X p) := sub_eq_zero.mp (by simp [G.factor hn])
  constructor
  · rintro rfl; exact ⟨rfl,atX.symm⟩
  rintro ⟨ha,hb⟩; have e := G.factor hn u.1; rw [ha,hb,sub_self] at e
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left (sub_ne_zero.mpr hn)); exact Prod.ext eq.symm (by change G.A _ (G.X p) = _; rw [← eq]; exact ha)

def support (L : Lists) := ((L.a ×ˢ L.b).image G.ab ∪ (L.a ×ˢ L.c).image G.ac) ∪ (L.b ×ˢ L.c).image G.bc

def P (L : Lists) := mass (L.a ×ˢ L.b) G.ab
def Q (L : Lists) := mass (L.a ×ˢ L.c) G.ac
def R (L : Lists) := mass (L.b ×ˢ L.c) G.bc

theorem probabilities {L : Lists} (ha : L.a.Nonempty) (hb : L.b.Nonempty) (hc : L.c.Nonempty) {U : Finset Pt}
    (hu : G.support L ⊆ U) : (∑ u ∈ U, G.P L u) = 1 ∧ (∑ u ∈ U, G.Q L u) = 1 ∧ (∑ u ∈ U, G.R L u) = 1 := by
  have one {S : Finset Pt} {z : Pt → Pt} (hs : S.Nonempty) (hz : S.image z ⊆ U) := integrate (z:=z) (fun _ hi => hz (mem_image_of_mem _ hi)) (fun _ => (1:ℝ))
  exact ⟨by simpa only [P,avg_const (ha.product hb),mul_one] using (one (z:=G.ab) (ha.product hb) (fun _ hi => hu (mem_union_left _ (mem_union_left _ hi)))).symm,
    by simpa only [Q,avg_const (ha.product hc),mul_one] using (one (z:=G.ac) (ha.product hc) (fun _ hi => hu (mem_union_left _ (mem_union_right _ hi)))).symm,
    by simpa only [R,avg_const (hb.product hc),mul_one] using (one (z:=G.bc) (hb.product hc) (fun _ hi => hu (mem_union_right _ hi))).symm⟩

theorem masses {L : Lists} (ht : G.Trans L) (u : Pt) :
    G.P L u = ((G.full L u).a.card:ℝ)*(G.full L u).b.card/(L.a.card*L.b.card) ∧
    G.Q L u = ((G.full L u).a.card:ℝ)*(G.full L u).c.card/(L.a.card*L.c.card) ∧
    G.R L u = ((G.full L u).b.card:ℝ)*(G.full L u).c.card/(L.b.card*L.c.card) := by
  have eq1 : (L.a ×ˢ L.b).filter (fun p => G.ab p = u) = (G.full L u).a ×ˢ (G.full L u).b := by
    ext ⟨a,b⟩; simp only [full,mem_filter,mem_product]; constructor
    · rintro ⟨⟨ha,hb⟩,e⟩; obtain ⟨h1,h2⟩ := (G.ab_iff (ht a ha b hb)).mp e; exact ⟨⟨ha,h1⟩,hb,h2⟩
    · rintro ⟨⟨ha,h1⟩,hb,h2⟩; exact ⟨⟨ha,hb⟩,(G.ab_iff (ht a ha b hb)).mpr ⟨h1,h2⟩⟩
  have pair {A : Finset ℂ} (f : ℂ → ℂ → ℂ) : (A ×ˢ L.c).filter (fun p => ((G.F.v p.2,f p.1 (G.F.v p.2)) : Pt) = u) =
      A.filter (fun a => f a u.1 = u.2) ×ˢ (G.full L u).c := by
    ext ⟨a,c⟩; simp only [mem_filter,full,mem_product,Prod.ext_iff]; aesop
  unfold P Q R mass freq; rw [eq1,show (L.a ×ˢ L.c).filter (fun p => G.ac p = u) = _ from pair G.A,
    show (L.b ×ˢ L.c).filter (fun p => G.bc p = u) = _ from pair G.B]; simp [full]

theorem cube_ratio {L : Lists} (ht : G.Trans L) (u : Pt) :
    ((G.full L u).W / L.W)^3 = G.P L u * G.Q L u * G.R L u := by
  obtain ⟨hp,hq,hr⟩ := G.masses ht u; rw [div_pow,Lists.cube,Lists.cube,hp,hq,hr]
  push_cast [Lists.prod]; simp only [div_eq_mul_inv,mul_inv_rev]; ring

theorem positive_lists {L : Lists} (hw : 0 < L.W) : L.a.Nonempty ∧ L.b.Nonempty ∧ L.c.Nonempty := by
  by_contra! h; have z : L.prod = 0 := by by_cases ha : L.a.Nonempty <;> by_cases hb : L.b.Nonempty <;> simp_all [Lists.prod,← card_pos]
  simp [Lists.W,z] at hw

/-- Works for any set of points, including on reduced tail lists. -/
theorem sum_full (L : Lists) (ht : G.Trans L) (U : Finset Pt) : ∑ u ∈ U, (G.full L u).W ≤ L.W := by
  have sub (u) : (G.full L u).Sub L := ⟨filter_subset ..,filter_subset ..,filter_subset ..⟩
  by_cases hw : 0 < L.W
  · obtain ⟨ha,hb,hc⟩ := positive_lists hw
    let V := G.support L ∪ U
    obtain ⟨hp,hq,hr⟩ := G.probabilities ha hb hc (subset_union_left (s₂:=U))
    have h := sum_le_sum (s:=V) (fun u _ => hellinger (p:=G.P L u) (q:=G.Q L u) (r:=G.R L u) (by unfold P mass freq; positivity) (by unfold Q mass freq; positivity) (by unfold R mass freq; positivity) (G.cube_ratio ht u))
    simp only [sum_add_distrib,← mul_sum] at h; rw [hp,hq,hr] at h
    have hs : 0 ≤ ∑ u ∈ V, (√(G.P L u)-√(G.Q L u))^2 := sum_nonneg fun _ _ => sq_nonneg _
    have hh : (∑ u ∈ V, (G.full L u).W)/L.W ≤ 1 := by rw [sum_div]; linarith
    exact (sum_le_sum_of_subset_of_nonneg subset_union_right (fun u _ _ => (G.full L u).W_nonneg)).trans (by simpa using (div_le_iff₀ hw).mp hh)
  · have hz : L.W = 0 := le_antisymm (le_of_not_gt hw) L.W_nonneg
    simpa [hz] using sum_le_sum (s:=U) (g:=fun _ => L.W) (fun u _ => Lists.W_mono (sub u))
end Grid
end
end SecantZoom
