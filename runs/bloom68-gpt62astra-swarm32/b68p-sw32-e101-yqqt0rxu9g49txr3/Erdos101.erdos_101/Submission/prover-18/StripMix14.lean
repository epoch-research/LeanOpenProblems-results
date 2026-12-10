import Submission.StripCritical14
import Submission.StripLattice14

/-! Finite transverse strip interlock on the lattice. The line name types may
be infinite, slopes may repeat, and the good/bad sets and the separating cut
may all depend on the configuration and the two root sites. -/

namespace Erdos101.StripMix

open StripLattice
abbrev Site := ℤ × ℤ

structure Roster (α : Type*) (l : ℕ) where
  slope : α → ℝ
  offset : α → ℝ
  active : Set α
  near : Site → Finset α
  mem_near : ∀ x i, i ∈ near x ↔ i ∈ active ∧ hits (slope i) (offset i) l x

namespace Roster
variable {α : Type*} {l : ℕ}

def count (A : Roster α l) (x : Site) : ℝ := (A.near x).card
@[simp] lemma count_nonneg (A : Roster α l) (x : Site) : 0 ≤ A.count x := Nat.cast_nonneg _

noncomputable def pick (A : Roster α l) (T : Set α) : Roster α l := by
  classical
  exact ⟨A.slope, A.offset, A.active ∩ T, fun x => (A.near x).filter (· ∈ T),
    fun x i => by simp [A.mem_near, and_assoc, and_comm]⟩

lemma count_pick_le (A : Roster α l) (T : Set α) (x : Site) :
    (A.pick T).count x ≤ A.count x := by
  classical
  unfold count pick; push_cast
  exact_mod_cast Finset.card_le_card (Finset.filter_subset (· ∈ T) (A.near x))

lemma count_pick_add (A : Roster α l) (T : Set α) (x : Site) :
    (A.pick T).count x + (A.pick Tᶜ).count x = A.count x := by
  classical
  simp only [count, pick, Set.mem_compl_iff, ← Nat.cast_add]
  norm_cast
  exact Finset.card_filter_add_card_filter_not (s := A.near x) (· ∈ T)

noncomputable def seen (A : Roster α l) (c : Site) (r : ℕ) : Finset α := by
  classical exact (box c r).biUnion A.near

lemma mem_seen (A : Roster α l) (c : Site) (r : ℕ) (i : α) :
    i ∈ A.seen c r ↔ i ∈ A.active ∧ (sites c r (A.slope i) (A.offset i) l).Nonempty := by
  classical
  simp only [seen, Finset.mem_biUnion, A.mem_near, Finset.Nonempty, mem_sites]
  grind only

lemma area_eq (c : Site) (r : ℕ) : Crit14.area r = ((box c r).card : ℝ) := by
  simp [Crit14.area]
lemma area_le_nine {r : ℕ} (hr : 0 < r) : Crit14.area r ≤ 9 * (r : ℝ)^2 := by
  have h : (1:ℝ) ≤ r := by exact_mod_cast hr
  unfold Crit14.area
  nlinarith [sq_nonneg ((r:ℝ)-1)]
lemma sq_le_area (r : ℕ) : (r:ℝ)^2 ≤ Crit14.area r := by
  unfold Crit14.area
  nlinarith [Nat.cast_nonneg (α := ℝ) r, sq_nonneg (r:ℝ)]

lemma double_count (A : Roster α l) (c : Site) (r : ℕ) :
    ∑ x ∈ box c r, A.count x =
    ∑ i ∈ A.seen c r, ((sites c r (A.slope i) (A.offset i) l).card : ℝ) := by
  classical
  let S := A.seen c r
  have fx (x) (hx : x ∈ box c r) : (S.filter (fun i => hits (A.slope i) (A.offset i) l x)) = A.near x := by
    ext i; simp only [Finset.mem_filter, A.mem_near, S, A.mem_seen]
    constructor
    · rintro ⟨⟨ha,_⟩,hh⟩; exact ⟨ha,hh⟩
    · rintro ⟨ha,hh⟩; exact ⟨⟨ha,x,mem_sites.mpr ⟨hx,hh⟩⟩,hh⟩
  calc
    _ = ∑ x ∈ box c r, ∑ i ∈ S, (if hits (A.slope i) (A.offset i) l x then (1:ℝ) else 0) := by
      apply Finset.sum_congr rfl; intro x hx; rw [Finset.sum_boole, fx x hx, count]
    _ = _ := by rw [Finset.sum_comm]; simp only [Finset.sum_boole, sites, S]

lemma many_seen (A : Roster α l) (P : Set Site) (c : Site) {r : ℕ} {a : ℝ}
    (hr : 0 < r) (hl : 0 < l) (ha : 0 ≤ a) (hP : Crit14.area r / 10 ≤ Crit14.mass P c r)
    (hcount : ∀ x ∈ P, a * l ≤ A.count x) : a / 90 * r ≤ ((A.seen c r).card : ℝ) := by
  classical
  let B := box c r
  let P₀ := B.filter (· ∈ P)
  have hm : Crit14.mass P c r = (P₀.card : ℝ) := by rfl
  rw [hm] at hP
  have h₁ : (r:ℝ)^2 / 10 * (a * l) ≤ ∑ x ∈ B, A.count x := calc
    _ ≤ P₀.card * (a * l) := mul_le_mul_of_nonneg_right (le_trans (by linarith [sq_le_area r]) hP) (by positivity)
    _ = ∑ _x ∈ P₀, a * l := by simp
    _ ≤ ∑ x ∈ P₀, A.count x := Finset.sum_le_sum (fun x hx => hcount x (Finset.mem_filter.mp hx).2)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) (fun x _ _ => A.count_nonneg x)
  have h₂ : ∑ x ∈ B, A.count x ≤ (A.seen c r).card * (9 * (r:ℝ) * l) := by
    rw [show B = box c r by rfl, A.double_count]
    exact (Finset.sum_le_sum (fun i _ => card_sites_le_scaled c (A.slope i) (A.offset i) hr hl)).trans_eq (by simp)
  have h₃ : (a / 90 * (r:ℝ)) * (9 * r * l) ≤ (A.seen c r).card * (9 * (r:ℝ) * l) := by
    calc
      _ = (r:ℝ)^2 / 10 * (a * l) := by ring
      _ ≤ _ := le_trans h₁ h₂
  exact le_of_mul_le_mul_right h₃ (by positivity)

lemma mixed_double_count {β : Type*} (A : Roster α l) (B : Roster β l) (c : Site) (r R : ℕ) :
    ∑ i ∈ A.seen c r, ∑ j ∈ B.seen c r,
        ((commonSites c R (A.slope i) (A.offset i) (B.slope j) (B.offset j) l).card : ℝ) ≤
      ∑ x ∈ box c R, A.count x * B.count x := by
  classical
  let S := A.seen c r
  let T := B.seen c r
  let f (i : α) (x : Site) := if hits (A.slope i) (A.offset i) l x then (1:ℝ) else 0
  let g (j : β) (x : Site) := if hits (B.slope j) (B.offset j) l x then (1:ℝ) else 0
  have hfg (i : α) (j : β) :
     ((commonSites c R (A.slope i) (A.offset i) (B.slope j) (B.offset j) l).card : ℝ) =
       ∑ x ∈ box c R, f i x * g j x := by
    have hcar : commonSites c R (A.slope i) (A.offset i) (B.slope j) (B.offset j) l =
      (box c R).filter (fun x => hits (A.slope i) (A.offset i) l x ∧ hits (B.slope j) (B.offset j) l x) := by
      ext; simp only [mem_commonSites, Finset.mem_filter]
    rw [hcar, ← Finset.sum_boole]
    apply Finset.sum_congr rfl; intro x _
    simp only [f, g]; split_ifs <;> simp_all
  rw [show (∑ i ∈ A.seen c r, ∑ j ∈ B.seen c r, _) =
      ∑ i ∈ S, ∑ j ∈ T, ∑ x ∈ box c R, f i x * g j x from by simp only [S, T, hfg]]
  calc
    _ = ∑ x ∈ box c R, (∑ i ∈ S, f i x) * (∑ j ∈ T, g j x) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      simp_rw [Finset.sum_comm (s := T) (t := box c R)]; rw [Finset.sum_comm]
    _ ≤ _ := by
      apply Finset.sum_le_sum; intro x _
      simp only [f, g, Finset.sum_boole, count]
      apply mul_le_mul _ _ (by positivity) (by positivity)
      · apply Nat.cast_le.mpr; apply Finset.card_le_card; intro i hi
        obtain ⟨h, hh⟩ := Finset.mem_filter.mp hi
        exact (A.mem_near ..).2 ⟨((A.mem_seen ..).1 h).1, hh⟩
      · apply Nat.cast_le.mpr; apply Finset.card_le_card; intro j hj
        obtain ⟨h, hh⟩ := Finset.mem_filter.mp hj
        exact (B.mem_near ..).2 ⟨((B.mem_seen ..).1 h).1, hh⟩

end Roster

section Interlock
variable {α β : Type*} {l : ℕ}

structure Transverse (A : Roster α l) (B : Roster β l) (M δ : ℝ) : Prop where
  left : ∀ i ∈ A.active, |A.slope i| ≤ M
  right : ∀ j ∈ B.active, |B.slope j| ≤ M
  apart : ∀ i ∈ A.active, ∀ j ∈ B.active, δ ≤ |A.slope i - B.slope j|

lemma Transverse.pick {A : Roster α l} {B : Roster β l} {M δ : ℝ}
    (h : Transverse A B M δ) (T : Set α) (U : Set β) :
    Transverse (A.pick T) (B.pick U) M δ :=
  ⟨fun i hi => h.left i hi.1, fun j hj => h.right j hj.1,
    fun i hi j hj => h.apart i hi.1 j hj.1⟩

noncomputable def gain (M δ K a : ℝ) : ℝ := (a / 90)^2 / (9 * (interlockConst M δ K : ℝ)^3)

lemma gain_pos (M δ K a : ℝ) (ha : 0 < a) : 0 < gain M δ K a := by
  have : (0:ℝ) < interlockConst M δ K := Nat.cast_pos.mpr (interlockConst_pos ..)
  unfold gain; positivity

theorem forced_mixed_cost (A : Roster α l) (B : Roster β l) (c : Site) {r : ℕ}
    (P N : Set Site) {M δ K a : ℝ} (hδ : 0 < δ) (ha : 0 ≤ a) (hAB : Transverse A B M δ)
    (hr : 0 < r) (hl : minWidth M ≤ l) (hlr : (l:ℝ) ≤ K*r)
    (hP : Crit14.area r / 10 ≤ Crit14.mass P c r) (hN : Crit14.area r / 10 ≤ Crit14.mass N c r)
    (hA : ∀ x ∈ P, a*l ≤ A.count x) (hB : ∀ x ∈ N, a*l ≤ B.count x) :
    gain M δ K a * (l:ℝ)^2 * Crit14.area (interlockConst M δ K * r) ≤
     ∑ x ∈ box c (interlockConst M δ K * r), A.count x * B.count x := by
  classical
  let C := interlockConst M δ K
  have hC : 0 < C := interlockConst_pos ..
  have hC' : (0:ℝ) < C := Nat.cast_pos.mpr hC
  have hl' := (minWidth_pos M).trans_le hl
  have h₁ := A.many_seen P c hr hl' ha hP hA
  have h₂ := B.many_seen N c hr hl' ha hN hB
  have harea := Roster.area_le_nine (Nat.mul_pos hC hr)
  rw [Nat.cast_mul] at harea
  have hg' : 0 ≤ gain M δ K a := by unfold gain; positivity
  calc
    _ ≤ gain M δ K a * (l:ℝ)^2 * (9 * ((C:ℝ)*r)^2) := by gcongr
    _ = (a / 90 * r) * (a / 90 * r) * ((l:ℝ)^2 / C) := by
      change (a / 90)^2 / (9 * (C:ℝ)^3) * _ * _ = _
      field_simp
    _ ≤ (A.seen c r).card * (B.seen c r).card * ((l:ℝ)^2 / C) := by gcongr
    _ = ∑ _i ∈ A.seen c r, ∑ _j ∈ B.seen c r, ((l:ℝ)^2 / C) := by simp [mul_assoc]
    _ ≤ ∑ i ∈ A.seen c r, ∑ j ∈ B.seen c r,
        ((commonSites c (C*r) (A.slope i) (A.offset i) (B.slope j) (B.offset j) l).card : ℝ) := by
      apply Finset.sum_le_sum; intro i hi
      apply Finset.sum_le_sum; intro j hj
      obtain ⟨hai, hsi⟩ := (A.mem_seen ..).1 hi
      obtain ⟨haj, hsj⟩ := (B.mem_seen ..).1 hj
      exact commonSites_lower_bound hδ (hAB.left _ hai) (hAB.right _ haj) (hAB.apart _ hai _ haj)
        hl hlr hsi hsj
    _ ≤ _ := A.mixed_double_count B ..

noncomputable def tolerance (M δ K a Λ : ℝ) : ℝ := min (a/16) (gain M δ K (a/2) / (2*(Λ+1)))
lemma tolerance_pos (M δ K a Λ : ℝ) (ha : 0 < a) (hΛ : 0 ≤ Λ) : 0 < tolerance M δ K a Λ := by
  have hg := gain_pos M δ K (a/2) (by positivity)
  exact lt_min (by positivity) (by positivity)

noncomputable def badCost (A : Roster α l) (B : Roster β l) (Bad : Set Site)
    (e : Site) (r : ℕ) : ℝ := by
  classical exact ∑ x ∈ box e r, if x ∈ Bad then A.count x * B.count x else 0

structure GoodCut (A : Roster α l) (B : Roster β l) (P : Set α) (Q : Set β)
    (Plus Minus Bad : Set Site) (a Λ τ : ℝ) : Prop where
  disjoint : Disjoint Plus Minus
  cover : (Plus ∪ Minus)ᶜ ⊆ Bad
  lowerA : ∀ x ∈ Plus, a*l ≤ A.count x
  lowerB : ∀ x ∈ Minus, a*l ≤ B.count x
  upperA : ∀ x ∈ Plus, A.count x ≤ Λ*l
  upperB : ∀ x ∈ Minus, B.count x ≤ Λ*l
  wrongPA : ∀ x ∈ Plus, (A.pick Pᶜ).count x ≤ τ*l
  wrongPB : ∀ x ∈ Plus, (B.pick Qᶜ).count x ≤ τ*l
  wrongMA : ∀ x ∈ Minus, (A.pick P).count x ≤ τ*l
  wrongMB : ∀ x ∈ Minus, (B.pick Q).count x ≤ τ*l

lemma GoodCut.upper {A : Roster α l} {B : Roster β l} {P : Set α} {Q : Set β}
    {Plus Minus Bad : Set Site} {a Λ τ : ℝ}
    (h : GoodCut A B P Q Plus Minus Bad a Λ τ) (hΛ : 0 ≤ Λ) (hτ : 0 ≤ τ) (e : Site) (r : ℕ) :
    ∑ x ∈ box e r, (A.pick P).count x * (B.pick Qᶜ).count x ≤
    Λ*τ*(l:ℝ)^2*Crit14.area r + badCost A B Bad e r := by
  classical
  have hpoint (x : Site) : (A.pick P).count x * (B.pick Qᶜ).count x ≤
      Λ*τ*(l:ℝ)^2 + (if x ∈ Bad then A.count x*B.count x else 0) := by
    split_ifs with hb
    · exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul (A.count_pick_le ..) (B.count_pick_le ..)
        (Roster.count_nonneg ..) (A.count_nonneg x))
    · rw [add_zero]
      have hPM : x ∈ Plus ∪ Minus := by by_contra hx; exact hb (h.cover hx)
      rcases hPM with hx|hx
      · calc
          _ ≤ (Λ * l) * (τ * l) := mul_le_mul ((A.count_pick_le ..).trans (h.upperA x hx))
            (h.wrongPB x hx) (Roster.count_nonneg ..) (by positivity)
          _ = _ := by ring
      · calc
          _ ≤ (τ * l) * (Λ * l) := mul_le_mul (h.wrongMA x hx) ((B.count_pick_le ..).trans (h.upperB x hx))
             (Roster.count_nonneg ..) (by positivity)
          _ = _ := by ring
  calc
    _ ≤ ∑ x ∈ box e r, (Λ*τ*(l:ℝ)^2 + (if x ∈ Bad then A.count x*B.count x else 0)) :=
        Finset.sum_le_sum (fun x _ => hpoint x)
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Roster.area_eq, badCost]; ring

theorem incompatible_roots {A : Roster α l} {B : Roster β l} {M δ K a Λ : ℝ}
    (ha : 0 < a) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hAB : Transverse A B M δ)
    {P : Set α} {Q : Set β} {Plus Minus Bad : Set Site} {c d : Site} {r₀ : ℕ}
    (hr₀ : 0 < r₀) (hl : minWidth M ≤ l) (hK : 0 ≤ K) (hlr : (l:ℝ) ≤ K*r₀)
    (h : GoodCut A B P Q Plus Minus Bad a Λ (tolerance M δ K a Λ))
    (hc : ∀ x ∈ box c r₀, x ∉ Bad → x ∈ Plus) (hd : ∀ x ∈ box d r₀, x ∉ Bad → x ∈ Minus)
    (hb : ∀ e, e = c ∨ e = d → ∀ R, r₀ ≤ R → Crit14.mass Bad e R ≤ Crit14.area R / 100)
    (hcost : ∀ e, e = c ∨ e = d → ∀ R, r₀ ≤ R →
      badCost A B Bad e R ≤ tolerance M δ K a Λ * (l:ℝ)^2 * Crit14.area R) : False := by
  classical
  let τ := tolerance M δ K a Λ
  have hτ : 0 < τ := tolerance_pos _ _ _ _ _ ha hΛ
  have hg := gain_pos M δ K (a/2) (by positivity)
  have h0 : τ ≤ a/16 := min_le_left ..
  have hsmall : τ ≤ a/2 := by linarith
  have hstrict : (Λ+1)*τ < gain M δ K (a/2) := by
    have hε : τ ≤ gain M δ K (a/2) / (2*(Λ+1)) := min_le_right ..
    rw [le_div_iff₀ (show 0 < 2*(Λ+1) by positivity)] at hε
    linarith
  obtain ⟨e,R,he,hR,hP,hN⟩ := Crit14.exists_good_sign_counts_of_pure Plus Minus Bad c d hr₀
    h.disjoint h.cover hc hd hb
  let C := interlockConst M δ K
  have hCR : r₀ ≤ C*R := le_trans hR (Nat.le_mul_of_pos_left R (interlockConst_pos ..))
  have hlow := forced_mixed_cost (A.pick P) (B.pick Qᶜ) e Plus Minus hδ (show 0 ≤ a/2 by positivity)
    (hAB.pick ..) (hr₀.trans_le hR) hl (hlr.trans (by gcongr)) hP hN
    (fun x hx => by linarith [A.count_pick_add P x, h.lowerA x hx, h.wrongPA x hx,
      mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg (α := ℝ) l)])
    (fun x hx => by linarith [B.count_pick_add Q x, h.lowerB x hx, h.wrongMB x hx,
      mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg (α := ℝ) l)])
  have hu := le_trans (le_trans hlow (h.upper hΛ hτ.le e (C*R)))
    (add_le_add_right (hcost e he (C*R) hCR) _)
  have hpos : 0 < (l:ℝ)^2 * Crit14.area (C*R) := by
    have := Nat.cast_pos (α := ℝ).mpr ((minWidth_pos M).trans_le hl)
    exact mul_pos (by positivity) (Crit14.area_pos _)
  apply (not_le.mpr (mul_lt_mul_of_pos_right hstrict hpos))
  change gain M δ K (a/2) * _ ≤ (Λ+1)*tolerance M δ K a Λ * _
  calc
    _ = gain M δ K (a/2) * (l:ℝ)^2 * Crit14.area (C*R) := by ring
    _ ≤ _ := hu
    _ = _ := by ring

noncomputable def Roster.half (A : Roster α l) (c : Site) : Finset α :=
  (A.near c).filter (fun i => hits (A.slope i) (A.offset i) (l/2) c)

theorem half_mem {A : Roster α l} {c : Site} {i : α} :
    i ∈ A.half c ↔ i ∈ A.active ∧ hits (A.slope i) (A.offset i) (l/2) c := by
  simp only [Roster.half, Finset.mem_filter, A.mem_near]
  refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ?_⟩,h.2⟩⟩
  exact h.2.trans (Nat.cast_le.mpr (Nat.div_le_self ..))

theorem innerRadius_pos {M : ℝ} (hl : minWidth M ≤ l) : 0 < innerRadius M l :=
  Nat.div_pos hl (minWidth_pos M)

theorem width_le_innerRadius {M : ℝ} (hl : minWidth M ≤ l) :
    (l:ℝ) ≤ (2 * (minWidth M : ℝ)) * innerRadius M l := by
  have hr := innerRadius_pos hl
  have h := Nat.lt_mul_div_succ l (minWidth_pos M)
  change l < minWidth M * (innerRadius M l + 1) at h
  exact_mod_cast (h.le.trans (Nat.mul_le_mul_left _ (show innerRadius M l + 1 ≤ 2 * innerRadius M l by omega))).trans_eq (by ring : _ = 2 * minWidth M * innerRadius M l)

theorem half_subset_near (A : Roster α l) (M : ℝ) (hm : ∀ i ∈ A.active, |A.slope i| ≤ M)
    {x c : Site} (hx : x ∈ box c (innerRadius M l)) : A.half c ⊆ A.near x := by
  obtain ⟨ht, hy⟩ := mem_box_real.mp hx
  intro i hi; obtain ⟨hai, hhi⟩ := half_mem.mp hi
  apply (A.mem_near ..).mpr; refine ⟨hai, ?_⟩
  have hs : (slopeFactor M : ℝ) * innerRadius M l ≤ (l:ℝ)/2 := by
    have h := Nat.mul_div_le l (minWidth M)
    change 2 * slopeFactor M * innerRadius M l ≤ l at h
    have hr : 2*(slopeFactor M:ℝ)*innerRadius M l ≤ l := by exact_mod_cast h
    linarith
  have h₂ : ((l/2 : ℕ):ℝ) ≤ (l:ℝ)/2 := by
    have h' : 2 * ((l/2 : ℕ):ℝ) ≤ l := by exact_mod_cast Nat.mul_div_le l 2
    linarith
  calc
    _ ≤ |A.offset i + A.slope i * c.1 - c.2| + |A.slope i| * |(x.1:ℝ)-c.1| + |(x.2:ℝ)-c.2| :=
      residual_le ..
    _ ≤ (l:ℝ)/2 + |A.slope i| * innerRadius M l + innerRadius M l :=
      add_le_add (add_le_add (hhi.trans h₂) (mul_le_mul_of_nonneg_left ht (abs_nonneg _))) hy
    _ = (l:ℝ)/2 + (|A.slope i|+1)*innerRadius M l := by ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right (slope_add_one_le (hm _ hai)) (Nat.cast_nonneg (α := ℝ) (innerRadius M l))
      linarith

lemma overlap_le (A : Roster α l) (T : Set α) {x y : Site} (s : Finset α)
    (hx : s ⊆ A.near x) (hy : s ⊆ A.near y) :
    (s.card:ℝ) ≤ (A.pick Tᶜ).count x + (A.pick T).count y := by
  classical
  have h : s ⊆ (A.pick Tᶜ).near x ∪ (A.pick T).near y := by
    intro i hi
    by_cases ht : i ∈ T
    · obtain ⟨ha,hh⟩ := (A.mem_near y i).1 (hy hi)
      exact Finset.mem_union_right _ (((A.pick T).mem_near y i).2 ⟨⟨ha,ht⟩,hh⟩)
    · obtain ⟨ha,hh⟩ := (A.mem_near x i).1 (hx hi)
      exact Finset.mem_union_left _ (((A.pick Tᶜ).mem_near x i).2 ⟨⟨ha,ht⟩,hh⟩)
  unfold Roster.count
  exact_mod_cast (Finset.card_le_card h).trans (Finset.card_union_le ..)

theorem incompatible_half_roots {A : Roster α l} {B : Roster β l} {M δ a Λ : ℝ}
    (ha : 0 < a) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hAB : Transverse A B M δ)
    {P : Set α} {Q : Set β} {Plus Minus Bad : Set Site} {c d : Site} (hl : minWidth M ≤ l)
    (h : GoodCut A B P Q Plus Minus Bad a Λ (tolerance M δ (2*minWidth M) a Λ))
    (hc : c ∈ Plus) (hd : d ∈ Minus)
    (hcore : ∀ e, e=c ∨ e=d → a/4*l ≤ ((A.half e).card : ℝ))
    (hb : ∀ e, e = c ∨ e = d → ∀ R, innerRadius M l ≤ R → Crit14.mass Bad e R ≤ Crit14.area R / 100)
    (hcost : ∀ e, e = c ∨ e = d → ∀ R, innerRadius M l ≤ R →
      badCost A B Bad e R ≤ tolerance M δ (2*minWidth M) a Λ * (l:ℝ)^2 * Crit14.area R) : False := by
  let τ := tolerance M δ (2*minWidth M) a Λ
  have hl' := (minWidth_pos M).trans_le hl
  have hlr : (0:ℝ) < l := by exact_mod_cast hl'
  have h0 : τ ≤ a/16 := min_le_left ..
  have hstrict : τ*l + τ*l < a/4*l := by
    nlinarith [mul_le_mul_of_nonneg_right h0 hlr.le, mul_pos ha hlr]
  apply incompatible_roots ha hΛ hδ hAB (innerRadius_pos hl) hl (by positivity) (width_le_innerRadius hl) h _ _ hb hcost
  · intro x hx hgood
    by_contra hi
    have hneg : x ∈ Minus := by by_contra hn; exact hgood (h.cover (fun hs => hs.elim hi hn))
    have hov := overlap_le A P (A.half c) (fun _ hi => (Finset.mem_filter.mp hi).1) (half_subset_near A M hAB.left hx)
    exact (not_le.mpr hstrict) <| (hcore c (Or.inl rfl)).trans <| hov.trans <| add_le_add (h.wrongPA _ hc) (h.wrongMA _ hneg)
  · intro x hx hgood
    by_contra hi
    have hpos : x ∈ Plus := by by_contra hp; exact hgood (h.cover (fun hs => hs.elim hp hi))
    have hov := overlap_le A P (A.half d) (half_subset_near A M hAB.left hx) (fun _ hi => (Finset.mem_filter.mp hi).1)
    exact (not_le.mpr hstrict) <| (hcore d (Or.inr rfl)).trans <| hov.trans <| add_le_add (h.wrongPA _ hpos) (h.wrongMA _ hd)

noncomputable def Roster.wrong (A : Roster α l) (T : Set α) (V : Set Site) (x : Site) : ℝ := by
  classical exact (((A.near x).filter (fun i => ¬ (i ∈ T ↔ x ∈ V))).card : ℝ)

lemma wrong_eq (A : Roster α l) (T : Set α) (V : Set Site) (x : Site) [Decidable (x ∈ V)] :
    A.wrong T V x = (if x ∈ V then (A.pick Tᶜ).count x else (A.pick T).count x) := by
  classical
  by_cases h : x ∈ V <;> simp [Roster.wrong, h, Roster.pick, Roster.count]

lemma wrong_pick_le (A : Roster α l) (I T : Set α) (V : Set Site) (x : Site) :
    (A.pick I).wrong T V x ≤ A.wrong T V x := by
  classical
  unfold Roster.wrong Roster.pick
  exact Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset ..)))

structure Super (A : Roster α l) (B : Roster β l) (Bad : Set Site) (M a τ : ℝ) (e : Site) : Prop where
  good : e ∉ Bad
  half : a/4*l ≤ ((A.half e).card : ℝ)
  bad : ∀ R, innerRadius M l ≤ R → Crit14.mass Bad e R ≤ Crit14.area R/100
  cost : ∀ R, innerRadius M l ≤ R → badCost A B Bad e R ≤ τ*(l:ℝ)^2*Crit14.area R

theorem test_agrees {A : Roster α l} {B : Roster β l} {M δ a Λ : ℝ}
    (ha : 0 < a) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hAB : Transverse A B M δ) (hl : minWidth M ≤ l)
    {Bad : Set Site} {c d : Site}
    (hc : Super A B Bad M a (tolerance M δ (2*minWidth M) a Λ) c)
    (hd : Super A B Bad M a (tolerance M δ (2*minWidth M) a Λ) d)
    (hcounts : ∀ x ∉ Bad, (a*l ≤ A.count x ∧ A.count x ≤ Λ*l) ∧ (a*l ≤ B.count x ∧ B.count x ≤ Λ*l))
    {T : Set α} {U : Set β} {V : Set Site}
    (hw : ∀ x ∉ Bad, A.wrong T V x ≤ tolerance M δ (2*minWidth M) a Λ * l ∧
                     B.wrong U V x ≤ tolerance M δ (2*minWidth M) a Λ * l) : c ∈ V ↔ d ∈ V := by
  classical
  let τ := tolerance M δ (2*minWidth M) a Λ
  have hcut : GoodCut A B T U (V \ Bad) (Vᶜ \ Bad) Bad a Λ τ := by
    constructor
    · exact Set.disjoint_left.mpr (fun _ hx hy => hy.1 hx.1)
    · intro x hx
      by_contra hb; exact hx (by by_cases hv : x ∈ V <;> simp [hv,hb])
    · exact fun x hx => (hcounts x hx.2).1.1
    · exact fun x hx => (hcounts x hx.2).2.1
    · exact fun x hx => (hcounts x hx.2).1.2
    · exact fun x hx => (hcounts x hx.2).2.2
    · intro x hx; simpa only [wrong_eq, if_pos hx.1] using (hw x hx.2).1
    · intro x hx; simpa only [wrong_eq, if_pos hx.1] using (hw x hx.2).2
    · intro x hx; simpa only [wrong_eq, if_neg hx.1] using (hw x hx.2).1
    · intro x hx; simpa only [wrong_eq, if_neg hx.1] using (hw x hx.2).2
  have hnot {p q : Site} (hp : Super A B Bad M a τ p) (hq : Super A B Bad M a τ q)
      (hplus : p ∈ V) (hneg : q ∉ V) : False := by
    exact incompatible_half_roots ha hΛ hδ hAB hl hcut ⟨hplus,hp.good⟩ ⟨hneg,hq.good⟩
      (fun _ hw => hw.elim (fun he => he ▸ hp.half) (fun he => he ▸ hq.half))
      (fun _ hw => hw.elim (fun he => he ▸ hp.bad) (fun he => he ▸ hq.bad))
      (fun _ hw => hw.elim (fun he => he ▸ hp.cost) (fun he => he ▸ hq.cost))
  exact ⟨fun h => by_contra (hnot hc hd h), fun h => by_contra (hnot hd hc h)⟩

theorem interlock (F : Roster α l) (I J : Set α) {M δ a Λ : ℝ}
    (ha : 0 < a) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hAB : Transverse (F.pick I) (F.pick J) M δ)
    (hl : minWidth M ≤ l) (Bad : Set Site) (equiv : Site → Site → Prop)
    (hcounts : ∀ x ∉ Bad, (a*l ≤ (F.pick I).count x ∧ (F.pick I).count x ≤ Λ*l) ∧
                          (a*l ≤ (F.pick J).count x ∧ (F.pick J).count x ≤ Λ*l))
    (sep : ∀ c d, ¬ equiv c d → c ∉ Bad → d ∉ Bad → ∃ (T : Set α) (V : Set Site),
      ¬ (c ∈ V ↔ d ∈ V) ∧ ∀ x ∉ Bad, F.wrong T V x ≤ tolerance M δ (2*minWidth M) a Λ * l)
    (c d : Site) (hc : Super (F.pick I) (F.pick J) Bad M a (tolerance M δ (2*minWidth M) a Λ) c)
    (hd : Super (F.pick I) (F.pick J) Bad M a (tolerance M δ (2*minWidth M) a Λ) d) : equiv c d := by
  by_contra h
  obtain ⟨T,V,hne,hw⟩ := sep c d h hc.good hd.good
  exact hne <| test_agrees ha hΛ hδ hAB hl hc hd hcounts (T:=T) (U:=T) (V:=V)
    (fun x hx => ⟨(wrong_pick_le ..).trans (hw x hx), (wrong_pick_le ..).trans (hw x hx)⟩)

end Interlock
end Erdos101.StripMix
