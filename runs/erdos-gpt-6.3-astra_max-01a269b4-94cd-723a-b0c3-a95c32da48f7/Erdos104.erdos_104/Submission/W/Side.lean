import Submission.W.Tree

/-! Counting crossings outside a small subcell. -/
noncomputable section
namespace Erdos104.W
open Erdos104 D A M

namespace SideAux
open Finset

lemma mass_diff {α : Type} (t : Finset α) (p : α → Pt) (S Q : Set Pt) :
    mass t p S - mass t p (S ∩ Q) = mass t p (S \ Q) := by
  classical
  have hs : cut t p (S ∩ Q) ⊆ cut t p S := by
    intro a ha
    obtain ⟨ha, h, -⟩ := mem_cut.mp ha
    exact mem_cut.mpr ⟨ha, h⟩
  have he : cut t p (S \ Q) = cut t p S \ cut t p (S ∩ Q) := by
    ext a
    simp only [mem_sdiff, mem_cut, Set.mem_inter_iff, Set.mem_sdiff]
    tauto
  unfold mass
  rw [he, card_sdiff_of_subset hs, Nat.cast_sub (card_le_card hs)]

variable {D L k m r : ℝ} {n : Net D} {E F : System} {S Q : Set Pt}

lemma marks_le (hn : Marks n E) (T : Set Pt) : mass E n.p T ≤ mass n.P n.x T := by
  unfold mass
  refine Nat.cast_le.mpr (card_le_card_of_injOn (fun e => (v e 0, v e 1)) ?_ ?_)
  · intro e he
    obtain ⟨he,hp⟩ := mem_cut.mp he
    exact mem_cut.mpr ⟨hn.pair he (by decide : (0:R) ≠ 1), hp⟩
  · intro e he f hf h
    exact hn.unique (mem_cut.mp he).1 (mem_cut.mp hf).1 (congrArg n.x h)

/-- If little crossing mass escapes Q, any set containing the part of a
large ball inside Q carries many marks. -/
lemma substantial (hn : Marks n E) {B : Set Pt} (hl : m^2 ≤ mass E n.p B) (hb : B ⊆ S)
    (hsmall : mass n.P n.x (S \ Q) < m^2/2) (T : Set Pt) (ht : B ∩ Q ⊆ T) :
    m^2/2 < mass E n.p T := by
  classical
  have hs : cut E n.p B ⊆ cut E n.p T ∪ cut E n.p (S \ Q) := by
    intro e he
    obtain ⟨he,hp⟩ := mem_cut.mp he
    apply mem_union.mpr
    by_cases h : n.p e ∈ Q
    · exact Or.inl (mem_cut.mpr ⟨he,ht ⟨hp,h⟩⟩)
    · exact Or.inr (mem_cut.mpr ⟨he,hb hp,h⟩)
  have hc : mass E n.p B ≤ mass E n.p T + mass E n.p (S \ Q) := by
    unfold mass
    rw [← Nat.cast_add]
    exact Nat.cast_le.mpr ((card_le_card hs).trans (card_union_le _ _))
  linarith only [hl, hc, marks_le hn (S \ Q), hsmall]

/-- In particular Q has a witness in the annulus about each marked center. -/
lemma annulus (hd : 1 ≤ D) (hL : 1 ≤ L) (hk : 0 < k) (hM : 2*k ≤ m)
    (hn : Marks n E) {e : Edge} (hr : 0 < r) (hlo : hits n E e r ≤ k^2)
    (hhi : m^2 ≤ hits n E e (L*r)) (hb : Metric.closedBall (n.p e) (10*D*L*r) ⊆ S)
    (hsmall : mass n.P n.x (S \ Q) < m^2/2) :
    m^2/2 < mass E n.p (S ∩ Q) ∧ ∃ y ∈ Q, r < dist y (n.p e) ∧ dist y (n.p e) ≤ L*r := by
  have hi : Metric.closedBall (n.p e) (L*r) ⊆ S := by
    refine Set.Subset.trans (Metric.closedBall_subset_closedBall ?_) hb
    calc
      L*r ≤ (10*D)*(L*r) := le_mul_of_one_le_left (by positivity) (by linarith only [hd])
      _ = 10*D*L*r := by ring
  have hmany := substantial hn hhi hi hsmall
  refine ⟨hmany (S ∩ Q) (fun _ h => ⟨hi h.1,h.2⟩), ?_⟩
  have hnot : ¬ (Metric.closedBall (n.p e) (L*r) ∩ Q) ⊆ Metric.closedBall (n.p e) r := by
    intro h
    change mass E n.p (Metric.closedBall (n.p e) r) ≤ k^2 at hlo
    linarith only [hmany _ h, hlo, pow_le_pow_left₀ (by positivity) hM 2, sq_nonneg k]
  obtain ⟨y, ⟨hy,hq⟩, hny⟩ := Set.not_subset.mp hnot
  exact ⟨y,hq,lt_of_not_ge (fun h => hny (Metric.mem_closedBall.mpr h)), Metric.mem_closedBall.mp hy⟩

lemma two_miss (H : R → Prop) (h : ∀ i j, i ≠ j → H i → H j → False) :
    ∃ i j : R, i ≠ j ∧ ¬H i ∧ ¬H j := by
  by_cases h0 : H 0
  · exact ⟨1,2,by decide,h 0 1 (by decide) h0,h 0 2 (by decide) h0⟩
  by_cases h1 : H 1
  · exact ⟨0,2,by decide,h0,h 1 2 (by decide) h1⟩
  exact ⟨0,1,by decide,h0,h1⟩

/-- At most one line at e can meet Q. Cross the two remaining lines with
lines of the opposite roles at any mark f in Q. -/
lemma two_crossings (hd : 1 ≤ D) (hL : 1 ≤ L) (hn : Marks n E) {e f : Edge}
    (he : e ∈ E) (hf : f ∈ E) (hfq : n.p f ∈ Q)
    (hr : 0 < r) (hb : Metric.closedBall (n.p e) (10*D*L*r) ⊆ S)
    (hdiam : ∀ a ∈ Q, ∀ b ∈ Q, 10*D*L*dist a b ≤ r)
    {y : Pt} (hy : y ∈ Q) (hfar : r < dist y (n.p e)) (hnear : dist y (n.p e) ≤ L*r) :
    ∃ i j : R, i ≠ j ∧ (v e i, v f j) ∈ cut n.P n.x (S \ Q) ∧
      (v e j, v f i) ∈ cut n.P n.x (S \ Q) := by
  have tiny {a b : Pt} (ha : a ∈ Q) (hb : b ∈ Q) :
      dist a b ≤ r/2 ∧ D * dist a b ≤ r/2 := by
    have h₁ := le_mul_of_one_le_left (dist_nonneg (x := a) (y := b)) hd
    have h₂ := le_mul_of_one_le_right (dist_nonneg.trans h₁) hL
    constructor <;> linarith only [h₁,h₂,hdiam a ha b hb,hr]
  let H (i : R) := ∃ b, (v e i,b) ∈ n.P ∧ n.x (v e i,b) ∈ Q
  have single : ∀ i j, i ≠ j → H i → H j → False := by
    rintro i j hij ⟨b,hb',h₁⟩ ⟨d,hd',h₂⟩
    have hc := n.cross _ _ _ _ hb' hd' hij
    rw [hn.hit e he i j hij] at hc
    exact hfar.not_ge ((dist_triangle y (n.x (v e i,b)) (n.p e)).trans
      ((add_le_add (tiny hy h₁).1 (hc.trans (tiny h₁ h₂).2)).trans_eq (add_halves r)))
  have close : D * dist (n.p e) (n.p f) ≤ 10*D*L*r := by
    rw [show 10*D*L*r = D*(10*L*r) by ring]
    apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hd)
    linarith only [dist_triangle_left (n.p e) (n.p f) y, hnear, (tiny hy hfq).1,
      le_mul_of_one_le_left hr.le hL, hr]
  have good (i j : R) (hij : i ≠ j) (hi : ¬H i) : (v e i,v f j) ∈ cut n.P n.x (S \ Q) := by
    have hp : (v e i, v f j) ∈ n.P := mem_pairs.mpr ⟨hn.line e he i,hn.line f hf j,hij⟩
    refine mem_cut.mpr ⟨hp,hb ?_,fun hq => hi ⟨_,hp,hq⟩⟩
    have hc := n.cross _ _ _ _ (hn.pair he hij) (hn.pair hf hij.symm) hij
    rw [hn.hit e he i j hij, hn.hit f hf j i hij.symm] at hc
    rw [Metric.mem_closedBall, dist_comm]
    exact hc.trans close
  obtain ⟨i,j,hij,hi,hj⟩ := two_miss H single
  exact ⟨i,j,hij,good i j hij hi,good j i hij.symm hj⟩

/-- An ordered pair of crossings encodes both marks: intersect their first
lines to recover the first position, and their second lines for the second.
The roles may be chosen separately for every pair of marks. -/
lemma product_bound (hn : Marks n E) (hs : F ⊆ E) {H : System} (ht : H ⊆ E)
    {T : Finset Pair} (h : ∀ e ∈ F, ∀ f ∈ H, ∃ i j : R,
      i ≠ j ∧ (v e i,v f j) ∈ T ∧ (v e j,v f i) ∈ T) :
    (F.card : ℝ) * H.card ≤ (T.card : ℝ)^2 := by
  classical
  let decode (z : Pair × Pair) := (n.x (z.1.1,z.2.1), n.x (z.1.2,z.2.2))
  have hc : (F.image n.p ×ˢ H.image n.p).card ≤ (T ×ˢ T).card := by
    apply card_le_card_of_surjOn decode
    rintro ⟨p,q⟩ hpq
    obtain ⟨hp,hq⟩ := mem_product.mp hpq
    change p ∈ F.image n.p at hp
    change q ∈ H.image n.p at hq
    obtain ⟨e,he,rfl⟩ := mem_image.mp hp
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hq
    obtain ⟨i,j,hij,ha,hb⟩ := h e he f hf
    exact ⟨((v e i,v f j),(v e j,v f i)),mem_product.mpr ⟨ha,hb⟩,
      Prod.ext (hn.hit e (hs he) i j hij) (hn.hit f (ht hf) j i hij.symm)⟩
  rw [card_product, card_image_of_injOn (hn.unique.mono hs),
    card_image_of_injOn (hn.unique.mono ht), card_product] at hc
  rw [pow_two]
  exact_mod_cast hc

lemma numeric {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 0 < k)
    (hM : 2*k ≤ m) (hc : a ≤ k^2)
    (h : b < m^2/2 → m^2/2 < t ∧ a*t ≤ b^2) : m*a ≤ 100*k*b := by
  have hm : 0 < m := by linarith only [hk,hM]
  rcases lt_or_ge b (m^2/2) with hs | hl
  · obtain ⟨ht,hp⟩ := h hs
    have h' : m^2*a ≤ 2*b^2 := by
      linarith only [mul_le_mul_of_nonneg_left ht.le ha,hp]
    refine le_of_sq_le_sq ?_ (by positivity)
    calc
      (m*a)^2 = m^2*a*a := by ring
      _ ≤ 2*b^2*k^2 := mul_le_mul h' hc ha (by positivity)
      _ ≤ (100*k*b)^2 := by linarith only [mul_nonneg (sq_nonneg k) (sq_nonneg b)]
  · linarith only [mul_le_mul_of_nonneg_left hc hm.le,
      mul_le_mul_of_nonneg_left hM (mul_nonneg hk.le hm.le),
      mul_le_mul_of_nonneg_left hl hk.le, mul_nonneg hk.le hb]

end SideAux

open SideAux in
theorem side {D L k m : ℝ} (hd : 1 ≤ D) (hL : 1 ≤ L) (hk : 0 < k) (hM : 2*k ≤ m)
    {n : Net D} {E : System} (hn : Marks n E) {S Q : Set Pt}
    {F : System} (hs : F ⊆ E) (hf : F.Nonempty) (hF : ∀ e ∈ F, n.p e ∈ S)
    (hc : (F.card:ℝ) ≤ k^2)
    (h : ∀ e ∈ F, ∃ r : ℝ, 0 < r ∧ hits n E e r ≤ k^2 ∧ m^2 ≤ hits n E e (L*r) ∧
      Metric.closedBall (n.p e) (10*D*L*r) ⊆ S ∧ ∀ a ∈ Q, ∀ b ∈ Q, 10*D*L*dist a b ≤ r) :
    m * F.card ≤ 100*k * (mass n.P n.x S - mass n.P n.x (S ∩ Q)) := by
  rw [mass_diff]
  refine numeric (t := mass E n.p (S ∩ Q)) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hk hM hc ?_
  intro hsmall
  choose r hr hlo hhi hb hdiam using h
  have local_info (e : Edge) (he : e ∈ F) :=
    annulus hd hL hk hM hn (hr e he) (hlo e he) (hhi e he) (hb e he) hsmall
  obtain ⟨e₀,he₀⟩ := hf
  have hnS : Marks n (cut E n.p S) := hn.sub (fun _ he => (mem_cut.mp he).1)
  have hsS : F ⊆ cut E n.p S := fun e he => mem_cut.mpr ⟨hs he,hF e he⟩
  refine ⟨(local_info e₀ he₀).1, product_bound hnS hsS (H := cut E n.p (S ∩ Q))
    (T := cut n.P n.x (S \ Q)) ?_ ?_⟩
  · intro f hf
    obtain ⟨hf,hfs,-⟩ := mem_cut.mp hf
    exact mem_cut.mpr ⟨hf,hfs⟩
  intro e he f hf
  obtain ⟨y,hy,hfar,hnear⟩ := (local_info e he).2
  obtain ⟨hf,-,hfq⟩ := mem_cut.mp hf
  exact two_crossings hd hL hn (hs he) hf hfq (hr e he) (hb e he) (hdiam e he) hy hfar hnear

end Erdos104.W
