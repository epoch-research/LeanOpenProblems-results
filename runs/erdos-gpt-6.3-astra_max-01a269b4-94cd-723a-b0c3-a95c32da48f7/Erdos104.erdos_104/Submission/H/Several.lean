import Submission.H.Support

noncomputable section
namespace Erdos104.H
open Erdos104 D A M W T Z Filter Topology
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}

namespace SeveralAux

lemma cover (hn : ¬ Several z) (r : R) : ∃ x y : ℝ, ∀ m, Seen z r m → m = x ∨ m = y := by
  obtain ⟨x,hx⟩ := sight z r
  by_cases h : ∃ y, Seen z r y ∧ x ≠ y
  · obtain ⟨y,hy,hxy⟩ := h
    refine ⟨x,y,fun m hm => ?_⟩
    by_contra! he
    exact hn ⟨r,x,y,m,hxy,he.1.symm,he.2.symm,hx,hy,hm⟩
  · exact ⟨x,x,fun m hm => Or.inl (by_contra fun hne => h ⟨m,hm,Ne.symm hne⟩)⟩

/-- A closed set of slopes carrying a positive fraction of the local triples
must contain a seen slope. The bounded positions give a common intercept bound. -/
lemma detect {S : ℕ → System} {B : ℝ} (hB : 0 < B) (r : R) {K : Set ℝ} (hc : IsClosed K)
    (hS : ∀ᶠ i in z.U, ∀ e ∈ S i, e ∈ (z.atI i).E ∧ ‖(z.atI i).pt e‖ ≤ 2 ∧
      (z.atI i).m (v e r) ∈ K)
    (hm : ∀ᶠ i in z.U, (k i : ℝ)^2 ≤ B * (S i).card) : ∃ m ∈ K, Seen z r m := by
  let H := (a.K + 1) * 2 + 1
  have ht : Thick (fun l : Line z => l.Active ∧ l.role = r ∧ |l.b| ≤ H ∧ l.m ∈ K) := by
    refine ⟨fun i => TwoAux.vertices (S i) r, TwoAux.population hB
      (hS.mono fun _ h e he => ⟨(h e he).1,(h e he).2.1⟩) hm r, ?_⟩
    intro l hl
    obtain ⟨e,he⟩ := Time.choose (t := z.time) (hl.mono fun _ h => Finset.mem_image.mp h)
    have hδ : (a.K + 1) * 2 < H := lt_add_one _
    obtain ⟨ha,hr,hb⟩ := TwoAux.on_line (e := e) (l := l) (r := r)
      (tendsto_const_nhds (x := (0 : Pt))) hδ (by
        filter_upwards [he,hS] with i hi hs
        obtain ⟨h1,h2,_⟩ := hs _ hi.1
        exact ⟨h1,h2,by simpa using h2,hi.2⟩)
    refine ⟨ha,hr,(show |l.b| < H by simpa [closedTo] using hb).le,hc.mem_of_tendsto l.slope ?_⟩
    filter_upwards [he,hS] with i hi hs
    rw [← hi.2]
    exact (hs _ hi.1).2.2
  have ho : Observed (fun l : Line z => l.m) := ⟨fun i => (z.atI i).m, fun l => l.slope⟩
  have hk : IsCompact (Set.Icc (-a.K) a.K ∩ K) := isCompact_Icc.inter_right hc
  obtain ⟨m,⟨_,hmK⟩,hm'⟩ := locate ho ht hk (fun l h => ⟨abs_le.mp l.mag,h.2.2.2⟩)
  refine ⟨m,hmK,H,fun δ hd => (hm' δ hd).mono ?_⟩
  rintro l ⟨⟨ha,hr,hb,_⟩,hl⟩
  exact ⟨ha,hr,hb,by simpa [Real.dist_eq] using hl⟩

def bad (w : View a) (S : System) (r : R) (x y ε : ℝ) : System :=
  S.filter fun e => ε ≤ |w.m (v e r) - x| ∧ ε ≤ |w.m (v e r) - y|

lemma exceptions {S : ℕ → System}
    (hS : ∀ᶠ i in z.U, ∀ e ∈ S i, e ∈ (z.atI i).E ∧ ‖(z.atI i).pt e‖ ≤ 2)
    {r : R} {x y : ℝ} (hc : ∀ m, Seen z r m → m = x ∨ m = y)
    {ε B : ℝ} (he : 0 < ε) (hB : 0 < B) :
    ∀ᶠ i in z.U, B * (bad (z.atI i) (S i) r x y ε).card ≤ (k i : ℝ)^2 := by
  by_contra hn
  have hk : IsClosed {m : ℝ | ε ≤ |m - x| ∧ ε ≤ |m - y|} :=
    (isClosed_le continuous_const (continuous_id.sub continuous_const).abs).inter
      (isClosed_le continuous_const (continuous_id.sub continuous_const).abs)
  obtain ⟨m,hK,hm⟩ := detect (z := z) (S := fun i => bad (z.atI i) (S i) r x y ε)
    hB r hk (by
      filter_upwards [hS] with i hi e h
      obtain ⟨hs,hk'⟩ := Finset.mem_filter.mp h
      exact ⟨(hi e hs).1,(hi e hs).2,hk'⟩)
    ((Ultrafilter.eventually_not.mpr hn).mono fun _ h => (lt_of_not_ge h).le)
  rcases hc m hm with rfl | rfl <;> simp [he.not_ge] at hK

/-- Discard at most half the population in the three exceptional sets, then
choose one of the eight patterns of slope neighborhoods. -/
lemma select (w : View a) (S : System) (x y : R → ℝ) {u A ε : ℝ} (hA : 0 < A)
    (hm : u ≤ A * S.card)
    (hs : ∀ r : R, 6 * A * (bad w S r (x r) (y r) ε).card ≤ u) :
    ∃ G ⊆ S, ∃ m : R → ℝ, u ≤ 16 * A * G.card ∧
      ∀ e ∈ G, ∀ r, |w.m (v e r) - m r| ≤ ε := by
  classical
  let D (r : R) := bad w S r (x r) (y r) ε
  let T := S \ Finset.univ.biUnion D
  have ht : S.card ≤ T.card + ∑ r, (D r).card :=
    Finset.card_le_card_sdiff_add_card.trans (Nat.add_le_add_left Finset.card_biUnion_le _)
  have ht' : (S.card : ℝ) ≤ T.card + ∑ r, ((D r).card : ℝ) := by exact_mod_cast ht
  have hd : 6 * A * (∑ r, ((D r).card : ℝ)) ≤ 3 * u := by
    rw [Finset.mul_sum]
    simpa [R,nsmul_eq_mul] using Finset.sum_le_card_nsmul Finset.univ
      (fun r => 6 * A * ((D r).card : ℝ)) u (fun r _ => hs r)
  have hm' : u ≤ 2 * A * T.card := by
    linarith only [hm, hd, mul_le_mul_of_nonneg_left ht' hA.le]
  let c (e : Edge) (r : R) : Bool := decide (|w.m (v e r) - x r| < ε)
  have hb : (Finset.univ : Finset (R → Bool)).card • ((T.card : ℝ) / 8) ≤ (T.card : ℝ) := by
    norm_num [nsmul_eq_mul,Fintype.card_fun,R]
    linarith
  obtain ⟨j,_,hj⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (f := c) (s := T) (fun _ _ => Finset.mem_univ _) Finset.univ_nonempty hb
  refine ⟨T.filter (fun e => c e = j), (Finset.filter_subset _ _).trans Finset.sdiff_subset,
    fun r => if j r then x r else y r, ?_, ?_⟩
  · linarith only [hm', mul_le_mul_of_nonneg_left hj hA.le]
  intro e he r
  obtain ⟨ht,hc⟩ := Finset.mem_filter.mp he
  rw [← hc]
  by_cases hx : |w.m (v e r) - x r| < ε
  · simpa [c,hx] using hx.le
  · have hy : |w.m (v e r) - y r| < ε := by
      by_contra! h
      obtain ⟨he,hn⟩ := Finset.mem_sdiff.mp ht
      exact hn (Finset.mem_biUnion.mpr ⟨r,Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨he,le_of_not_gt hx,h⟩⟩)
    simpa [c,hx] using hy.le

/-- All vertices are in the same bounded zone, while slimness forces the
number of vertices to grow with the square root of the number of marks. -/
lemma sizes {w : View a} (hw : w.e ∈ w.E) {G : System}
    (hs : ∀ e ∈ G, e ∈ w.E ∧ ‖w.pt e‖ ≤ 2) {B L t : ℝ} (hB : 0 < B) (hL : 0 < L)
    (hm : t^2 ≤ B * G.card) (hl : ((w.zone (giant a * 2)).card : ℝ) ≤ L * t)
    {n : ℕ} (hn : B * (n : ℝ)^2 ≤ t^2) : Large (1 / (B * L^2)) G ∧ n ≤ N G := by
  have hr (r : R) : (G.image fun e => idx e r).card ≤ (w.zone (giant a * 2)).card := by
    refine Finset.card_le_card_of_injOn (fun j => (r,j)) ?_ (fun _ _ _ _ h => congrArg Prod.snd h)
    intro j hj
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hj
    exact TwoAux.in_zone hw (hs e he).1 (hs e he).2 r
  have hN : (N G : ℝ) ≤ L * t :=
    (Nat.cast_le.mpr (max_le (hr 0) (max_le (hr 1) (hr 2)))).trans hl
  constructor
  · rw [Large,div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
    calc
      _ ≤ (L*t)^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hN _
      _ = L^2 * t^2 := mul_pow _ _ _
      _ ≤ L^2 * (B * G.card) := mul_le_mul_of_nonneg_left hm (sq_nonneg _)
      _ = _ := by ring
  · have hsub : G ⊆ w.E := fun e he => (hs e he).1
    have h := ratio_bounds (w.page.marks.slim.sub hsub)
    have hn' : (n : ℝ)^2 ≤ G.card := le_of_mul_le_mul_left (hn.trans hm) hB
    exact_mod_cast le_of_sq_le_sq (hn'.trans (h.1.trans h.2)) (Nat.cast_nonneg _)

end SeveralAux

open SeveralAux in
theorem alternatives (z : Lens Y C F) : Several z ∨ Few a := by
  refine or_iff_not_imp_left.mpr fun hn => ?_
  choose x y hc using cover hn
  obtain ⟨L,hL,hLines⟩ := z.lines (giant a * 2)
  have hL' := zero_lt_one.trans_le hL
  let A := z.bound 1
  have hA : 0 < A := zero_lt_one.trans_le (z.factor 1)
  let B := 16 * A
  have hB : 0 < B := by unfold B; positivity
  refine ⟨1 / (B * L^2), by positivity, fun n ε hε => ?_⟩
  let S (i : ℕ) := cut (F (parent i)) (z.atI i).page.n.p
    (Metric.closedBall ((z.atI i).page.n.p (z.e i)) (z.r i))
  have hS : ∀ᶠ i in z.U, (k i : ℝ)^2 ≤ A * (S i).card ∧
      ∀ e ∈ S i, e ∈ (z.atI i).E ∧ ‖(z.atI i).pt e‖ ≤ 2 := by
    filter_upwards [z.check] with i hi
    have hm := (hi.2.2.2.2.1 1 le_rfl).1
    rw [Nat.cast_one,div_one] at hm
    refine ⟨hm,fun e he => ?_⟩
    obtain ⟨he,hd⟩ := mem_cut.mp he
    refine ⟨hi.1 he,?_⟩
    rw [View.pt,Z.scaled]
    exact (Metric.mem_closedBall.mp hd).trans (show z.r i ≤ 2 * z.r i by linarith [z.pos i])
  have hbad : ∀ᶠ i in z.U, ∀ r, 6 * A * (bad (z.atI i) (S i) r (x r) (y r) ε).card ≤
      (k i : ℝ)^2 := eventually_all.mpr fun r =>
    exceptions (hS.mono fun _ h => h.2) (hc r) hε (by positivity)
  have hbig : ∀ᶠ i in z.U, B * (n : ℝ)^2 ≤ (k i : ℝ)^2 :=
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp Y.t.big).eventually_ge_atTop _
  obtain ⟨i,hw,⟨hm,hs⟩,hb,hl,hk,he⟩ :=
    (z.good.and (hS.and (hbad.and (hLines.and (hbig.and (z.small.eventually_le_const hε)))))).exists
  obtain ⟨G,hG,m,hsize,hclose⟩ := select (z.atI i) (S i) x y hA hm hb
  have hsub : G ⊆ (z.atI i).E := fun e h => (hs e (hG h)).1
  obtain ⟨hd,hn⟩ := sizes (w := z.atI i) hw (fun e he => hs e (hG he)) hB hL' hsize hl hk
  exact ⟨(z.atI i).page.b,G,m,hsub.trans (z.atI i).page.sub,he,hd,hn,hclose⟩

end Erdos104.H
