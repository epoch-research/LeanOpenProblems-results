import Submission.H.Base

noncomputable section
namespace Erdos104.H
open Erdos104 D A M W T Z Filter Topology

namespace CutAux
variable {a : Frame}

/-- Keep only the lines meeting the chosen marks, so the cost of all pairs
is controlled by the density in this subset. -/
lemma page {δ : ℝ} (hd : 0 < δ) (b : Scene a) (he : 4*b.ε*a.K ≤ 1)
    {S : System} (hs : S ⊆ b.E) (hS : Large δ S) :
    ∃ p : Page a, p.E = S ∧ (p.n.P.card : ℝ) ≤ max 1 (9/δ) * S.card := by
  obtain ⟨n,hl,hm,hp,hc⟩ := W.lay b he
  have hsub : verts S ⊆ verts b.E := by
    intro l h
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp h
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hi
    exact vertex (hs he) i
  have hL : verts S ⊆ n.L := hl.symm ▸ hsub
  have pairs_sub {l r : V} (h : (l,r) ∈ pairs (verts S)) : (l,r) ∈ n.P := by
    obtain ⟨hl,hr,hne⟩ := mem_pairs.mp h
    exact mem_pairs.mpr ⟨hL hl,hL hr,hne⟩
  let m : Net (ChartD a.K) := ⟨verts S,n.x,n.symm,
    fun l r c d h h' => n.cross l r c d (pairs_sub h) (pairs_sub h')⟩
  have hm' : Marks m S := ⟨hm.slim.sub hs,fun _ h => vertex h,
    fun e h => hm.hit e (hs h),hm.unique.mono hs⟩
  obtain ⟨rows⟩ := T.order m.P (fun p => (m.x p).1)
  refine ⟨⟨b,he,m,S,rows,hs,hm',fun e h => hp e (hs h),hsub,
    fun l c d h h' => hc l c d (pairs_sub h) (pairs_sub h')⟩,rfl,?_⟩
  have hcount : (m.L.card : ℝ) ≤ 3 * (N S : ℝ) := by exact_mod_cast Z.verts_card S
  calc
    (m.P.card : ℝ) ≤ ((m.L ×ˢ m.L).card : ℝ) := Nat.cast_le.mpr (Finset.card_filter_le _ _)
    _ = (m.L.card : ℝ)^2 := by rw [Finset.card_product, Nat.cast_mul, pow_two]
    _ ≤ (3 * (N S : ℝ))^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hcount _
    _ = 9/δ * (δ * (N S : ℝ)^2) := by field_simp; ring
    _ ≤ 9/δ * S.card := mul_le_mul_of_nonneg_left hS (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)

lemma vertex_bound {G : System} {L : Finset V} (h : ∀ e ∈ G, ∀ i, v e i ∈ L) :
    N G ≤ L.card := by
  have hi (i : R) : (G.image fun e => idx e i).card ≤ L.card := by
    refine le_trans (Finset.card_le_card (show G.image (fun e => idx e i) ⊆ L.image Prod.snd from ?_))
      Finset.card_image_le
    intro l hl
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hl
    exact Finset.mem_image_of_mem Prod.snd (h e he i)
  exact max_le (hi 0) (max_le (hi 1) (hi 2))

/-- Count vertices in the unit ball using the cost of the larger patch. -/
lemma select (p : Page a) {k j : ℕ} {A : ℕ → ℝ} (hA : 1 ≤ A 1) (hk : 2 ≤ k)
    (hj : 1 ≤ j) (hr : giant a * max (giant a * 2) (giant a) ≤ (j : ℝ))
    (u : Window p.n p.E (fun _ => 1) k A) :
    ∃ G ⊆ p.E, (k:ℝ)^2 ≤ A 1 * G.card ∧ (N G : ℝ) ≤ (A 1 * A j) * k := by
  let w : View a := ⟨p,u.e,u.r,u.hr⟩
  have hw : w.e ∈ w.E := u.he
  let G := cut p.E p.n.p (Metric.closedBall (p.n.p u.e) u.r)
  have hp := (u.low 1 le_rfl).1
  rw [Nat.cast_one,div_one] at hp
  refine ⟨G,fun _ he => (mem_cut.mp he).1,hp,?_⟩
  have hG : N G ≤ (w.zone (giant a * 2)).card := by
    apply vertex_bound
    intro e he i
    obtain ⟨he,hn⟩ := mem_cut.mp he
    refine TwoAux.in_zone hw he ?_ i
    rw [View.pt,scaled]
    exact (Metric.mem_closedBall.mp hn).trans (show u.r ≤ 2 * u.r by linarith [u.hr])
  let H := giant a * max (giant a * 2) (giant a)
  have high : ((w.patch H).card : ℝ) ≤ A j * k^2 := by
    have hu := u.high j hj
    simp only [price,Finset.sum_const,nsmul_eq_mul,mul_one] at hu
    refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) hu
    intro t ht
    obtain ⟨ht,hd⟩ := mem_cut.mp ht
    rw [Metric.mem_closedBall,dist_zero_right] at hd
    exact mem_cut.mpr ⟨ht,Metric.mem_closedBall.mpr (((scaled w t H).mp hd).trans
      (mul_le_mul_of_nonneg_right hr w.pos.le))⟩
  have hpos : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  apply le_of_mul_le_mul_right _ hpos
  calc
    _ ≤ ((w.zone (giant a * 2)).card : ℝ) * k :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hG) hpos.le
    _ ≤ A 1 * ((w.patch H).card : ℝ) :=
      CountAux.count_zone w hw (Finset.Subset.refl w.E) hA hp (giant a * 2)
    _ ≤ A 1 * (A j * (k:ℝ)^2) := mul_le_mul_of_nonneg_left high (zero_le_one.trans hA)
    _ = _ := by ring

end CutAux

/-- Dense sets of marks admit uniformly bounded dense subsets above any
given minimum size. The density is fixed before choosing the window scale. -/
theorem cut_size (a : Frame) {δ : ℝ} (hd : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ n : ℕ, ∃ M L : ℕ, ∀ (b : Scene a), 4*b.ε*a.K ≤ 1 →
    ∀ S ⊆ b.E, Large δ S → L ≤ N S → ∃ G ⊆ S, n ≤ N G ∧ G.card ≤ M ∧ Large η G := by
  have hD : 1 ≤ ChartD a.K :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ a.hk)
  obtain ⟨A,hA,win⟩ := W.window hD (le_max_left 1 (9/δ))
  obtain ⟨j,hj⟩ := exists_nat_gt (max 1 (giant a * max (giant a * 2) (giant a)))
  have hj₁ : 1 ≤ j := Nat.one_le_cast.mp ((le_max_left _ _).trans hj.le)
  let C := A 1 * A j
  have hA₁ := zero_lt_one.trans_le (hA 1)
  have hC : 0 < C := mul_pos hA₁ (zero_lt_one.trans_le (hA j))
  refine ⟨1 / (C^2 * A 1),by positivity,?_⟩
  intro n
  obtain ⟨k,hk⟩ := exists_nat_gt (max 2 (A 1 * (n:ℝ)^2))
  have hk₂ : 2 ≤ k := Nat.ofNat_le_cast.mp ((le_max_left _ _).trans hk.le)
  have hk₁ : 1 ≤ (k:ℝ) := Nat.one_le_cast.mpr (by omega)
  have hnk : A 1 * (n:ℝ)^2 ≤ (k:ℝ)^2 :=
    ((le_max_right _ _).trans hk.le).trans (le_self_pow₀ hk₁ (by decide))
  obtain ⟨M,hM⟩ := exists_nat_gt ((C * k)^2)
  refine ⟨M,2*k^2,?_⟩
  intro b he S hs hS hN
  obtain ⟨p,hp,hprice⟩ := CutAux.page hd b he hs hS
  subst S
  obtain ⟨u⟩ := win p.marks (fun _ => 1) (fun _ _ => le_rfl) (by simpa using hprice)
    k hk₂ (hN.trans (D.Labels.N_le_card _))
  obtain ⟨G,hG,hlow,hcount⟩ := CutAux.select p (hA 1) hk₂ hj₁ ((le_max_right _ _).trans hj.le) u
  obtain ⟨h₁,h₂⟩ := D.ratio_bounds (p.marks.slim.sub hG)
  have hcard := h₁.trans h₂
  have hsq : (N G : ℝ)^2 ≤ (C * k)^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hcount _
  refine ⟨G,hG,?_,Nat.cast_le.mp (hcard.trans (hsq.trans hM.le)),?_⟩
  · exact Nat.cast_le.mp (le_of_sq_le_sq
      ((le_of_mul_le_mul_left (hnk.trans hlow) hA₁).trans hcard) (Nat.cast_nonneg _))
  · unfold Large
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
    calc
      _ ≤ (C * k)^2 := hsq
      _ = C^2 * (k:ℝ)^2 := mul_pow _ _ _
      _ ≤ C^2 * (A 1 * G.card) := mul_le_mul_of_nonneg_left hlow (sq_nonneg _)
      _ = _ := by ring

end Erdos104.H
