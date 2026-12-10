import FormalConjecturesUtil

/-!
Sharp lower-bound configurations for the Erdős–Szekeres polygon problem.

To form the high sum of two configurations, translate the second sufficiently far to the
right and then sufficiently far up. A convex subconfiguration meeting both sides must be
a cup on the left and a cap on the right.
-/

open Filter EuclideanGeometry
namespace Erdos107.Lower

noncomputable section

private abbrev Pt := ℝ²

/-- Twice oriented area. -/
private def turn (a b c : Pt) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

private theorem turn_cycle (a b c : Pt) : turn b c a = turn a b c := by unfold turn; ring

private theorem turn_rev (a b c : Pt) : turn c b a = -(turn a b c) := by unfold turn; ring

private theorem turn_shift (a b c t : Pt) : turn (a+t) (b+t) (c+t) = turn a b c := by
  simp [turn, PiLp.add_apply]

private theorem collinear_turn_eq_zero {a b c : Pt} (h : Collinear ℝ {a,b,c}) :
    turn a b c = 0 := by
  rw [collinear_iff_of_mem (by simp : a ∈ ({a,b,c} : Set Pt))] at h
  obtain ⟨v, hv⟩ := h
  obtain ⟨r, hr⟩ := hv b (by simp)
  obtain ⟨s, hs⟩ := hv c (by simp)
  rw [hr, hs]
  simp [turn, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, vadd_eq_add]
  ring

private theorem triangular {a b c x : Pt} {s : Set Pt}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (h₁ : 0 < turn a b x) (h₂ : 0 < turn b c x) (h₃ : 0 < turn c a x) :
    x ∈ convexHull ℝ s := by
  let D := turn a b c
  have hsum : turn a b x + turn b c x + turn c a x = D := by unfold D turn; ring
  have hD : 0 < D := by linarith
  let w : Fin 3 → ℝ := ![turn b c x / D, turn c a x / D, turn a b x / D]
  let v : Fin 3 → Pt := ![a,b,c]
  have hw (i) : 0 ≤ w i := by fin_cases i <;> simp [w] <;> positivity
  have hw1 : ∑ i, w i = 1 := by
    simp [w, Fin.sum_univ_succ, ← add_div, add_comm, add_left_comm]
    field_simp
    linarith
  have hvm (i) : v i ∈ convexHull ℝ s := by
    apply subset_convexHull
    fin_cases i <;> simp_all [v]
  have h := (convex_convexHull ℝ s).sum_mem (t := Finset.univ)
    (fun i _ => hw i) hw1 (fun i _ => hvm i)
  convert h using 1
  ext i
  simp [w, v, Fin.sum_univ_succ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  fin_cases i <;> simp <;> field_simp [ne_of_gt hD] <;> unfold D turn <;> ring

/-- The four-point obstruction needed for high sums, recorded via signs so it is
immediate to transport the size bounds under translation. -/
private def Poly (S : Finset Pt) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
    (0 < turn a b d → 0 < turn a c d → 0 < turn b c d → 0 ≤ turn a b c) ∧
    (turn a b c < 0 → turn a b d < 0 → turn a c d < 0 → turn b c d ≤ 0)

private theorem convex_poly (S : Finset Pt) (h : ConvexIndep (S : Set Pt)) : Poly S := by
  intro a ha b hb c hc d hd
  constructor
  · intro h₁ h₂ h₃
    by_contra! h₄
    have hdistinct : a ≠ b ∧ c ≠ b ∧ d ≠ b := by
      refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> simp [turn, mul_comm] at *
    apply h b hb
    apply triangular (a:=a) (b:=c) (c:=d)
    · exact ⟨ha, hdistinct.1⟩
    · exact ⟨hc, hdistinct.2.1⟩
    · exact ⟨hd, hdistinct.2.2⟩
    · unfold turn at *; linarith only [h₄]
    · rwa [turn_cycle b c d]
    · rwa [←turn_cycle d a b]
  · intro h₁ h₂ h₃
    by_contra! h₄
    have hdistinct : b ≠ c ∧ a ≠ c ∧ d ≠ c := by
      refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> simp [turn, mul_comm] at *
    apply h c hc
    apply triangular (a:=b) (b:=a) (c:=d)
    · exact ⟨hb, hdistinct.1⟩
    · exact ⟨ha, hdistinct.2.1⟩
    · exact ⟨hd, hdistinct.2.2⟩
    · unfold turn at *; linarith only [h₁]
    · unfold turn at *; linarith only [h₃]
    · rwa [←turn_cycle d b c]


private structure General (P : Finset Pt) : Prop where
  xinj : ∀ {a}, a ∈ P → ∀ {b}, b ∈ P → a 0 = b 0 → a = b
  ok : ∀ {a}, a ∈ P → ∀ {b}, b ∈ P → ∀ {c}, c ∈ P →
    a 0 < b 0 → b 0 < c 0 → turn a b c ≠ 0

private theorem General.nontri {P} (h : General P) : NonTrilinear (P : Set Pt) := by
  intro a ha b hb c hc hab hbc hac hcol
  have hdet := collinear_turn_eq_zero hcol
  have hxy := lt_or_gt_of_ne (mt (h.xinj ha hb) hab)
  have hyz := lt_or_gt_of_ne (mt (h.xinj hb hc) hbc)
  have hxz := lt_or_gt_of_ne (mt (h.xinj ha hc) hac)
  rcases hxy with hxy | hxy <;> rcases hyz with hyz | hyz <;> rcases hxz with hxz | hxz <;>
    first | linarith only [hxy,hyz,hxz] |
      (apply h.ok ha hb hc hxy hyz) | (apply h.ok ha hc hb hxz hyz) |
      (apply h.ok hb ha hc hxy hxz) | (apply h.ok hb hc ha hyz hxz) |
      (apply h.ok hc ha hb hxz hxy) | (apply h.ok hc hb ha hyz hxy)
  all_goals unfold turn at *; linarith only [hdet]

private def Cup (S : Finset Pt) : Prop :=
  ∀ ⦃a⦄, a ∈ S → ∀ ⦃b⦄, b ∈ S → ∀ ⦃c⦄, c ∈ S →
    a 0 < b 0 → b 0 < c 0 → 0 ≤ turn a b c

private def Cap (S : Finset Pt) : Prop :=
  ∀ ⦃a⦄, a ∈ S → ∀ ⦃b⦄, b ∈ S → ∀ ⦃c⦄, c ∈ S →
    a 0 < b 0 → b 0 < c 0 → turn a b c ≤ 0

private theorem Cup.mono {S T} (h : Cup S) (ht : T ⊆ S) : Cup T :=
  fun _ ha _ hb _ hc => h (ht ha) (ht hb) (ht hc)

private theorem Cap.mono {S T} (h : Cap S) (ht : T ⊆ S) : Cap T :=
  fun _ ha _ hb _ hc => h (ht ha) (ht hb) (ht hc)

private theorem Poly.mono {S T} (h : Poly S) (ht : T ⊆ S) : Poly T :=
  fun a ha b hb c hc d hd => h a (ht ha) b (ht hb) c (ht hc) d (ht hd)

/-- Upper bounds on the sizes of cups, caps, and polygons in a configuration. -/
private structure Bounds (P : Finset Pt) (u d m : ℕ) : Prop where
  general : General P
  cup : ∀ {S}, S ⊆ P → Cup S → S.card ≤ u
  cap : ∀ {S}, S ⊆ P → Cap S → S.card ≤ d
  poly : ∀ {S}, S ⊆ P → Poly S → S.card ≤ m

private theorem Bounds.weaken {P u d m u' d' m'} (h : Bounds P u d m) (hu : u ≤ u')
    (hd : d ≤ d') (hm : m ≤ m') : Bounds P u' d' m' where
  general := h.general
  cup hs hS := (h.cup hs hS).trans hu
  cap hs hS := (h.cap hs hS).trans hd
  poly hs hS := (h.poly hs hS).trans hm

private def translate (v : Pt) (P : Finset Pt) : Finset Pt := P.image (· + v)

private theorem translate_card (v P) : (translate v P).card = P.card :=
  Finset.card_image_of_injective P (add_left_injective v)

private theorem Bounds.shift {P u d m} (h : Bounds P u d m) (v : Pt) :
    Bounds (translate v P) u d m := by
  classical
  have hsplit : ∀ S ⊆ translate v P, ∃ T ⊆ P, S = translate v T := by
    intro S hs
    use S.image (· - v)
    constructor
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.1 (hs ha)
      simpa using hb
    · simp [Erdos107.Lower.translate, Finset.image_image, Function.comp_def]
  have hin (S : Finset Pt) (x : Pt) (hx : x ∈ S) : x + v ∈ translate v S :=
    Finset.mem_image_of_mem _ hx
  refine ⟨⟨?_,?_⟩, ?_, ?_, ?_⟩
  · rintro a ha b hb hab
    obtain ⟨a, haP, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨b, hbP, rfl⟩ := Finset.mem_image.1 hb
    simp only [PiLp.add_apply, add_left_inj] at hab ⊢
    exact h.general.xinj haP hbP hab
  · rintro a ha b hb c hc hab hbc
    obtain ⟨a, haP, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨b, hbP, rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨c, hcP, rfl⟩ := Finset.mem_image.1 hc
    simp only [PiLp.add_apply, add_lt_add_iff_right] at hab hbc
    simpa only [turn_shift] using h.general.ok haP hbP hcP hab hbc
  · intro S hs hc
    obtain ⟨S, hSP, rfl⟩ := hsplit S hs
    rw [translate_card]
    refine h.cup hSP fun a ha b hb c hc' h₁ h₂ => ?_
    simpa only [turn_shift] using hc (hin _ _ ha) (hin _ _ hb) (hin _ _ hc')
      (by simpa [PiLp.add_apply] using h₁) (by simpa [PiLp.add_apply] using h₂)
  · intro S hs hc
    obtain ⟨S, hSP, rfl⟩ := hsplit S hs
    rw [translate_card]
    refine h.cap hSP fun a ha b hb c hc' h₁ h₂ => ?_
    simpa only [turn_shift] using hc (hin _ _ ha) (hin _ _ hb) (hin _ _ hc')
      (by simpa [PiLp.add_apply] using h₁) (by simpa [PiLp.add_apply] using h₂)
  · intro S hs hc
    obtain ⟨S, hSP, rfl⟩ := hsplit S hs
    rw [translate_card]
    refine h.poly hSP fun a ha b hb c hc' d hd => ?_
    simpa only [turn_shift] using hc _ (hin _ _ ha) _ (hin _ _ hb) _ (hin _ _ hc') _ (hin _ _ hd)


/-- All bridging slopes are steeper than all internal slopes incident with the bridge. -/
private structure High (P Q : Finset Pt) : Prop where
  right : ∀ {a}, a ∈ P → ∀ {b}, b ∈ Q → a 0 < b 0
  up : ∀ {a}, a ∈ P → ∀ {b}, b ∈ P → ∀ {c}, c ∈ Q → a 0 < b 0 → 0 < turn a b c
  down : ∀ {a}, a ∈ P → ∀ {b}, b ∈ Q → ∀ {c}, c ∈ Q → b 0 < c 0 → turn a b c < 0

private theorem exists_high (P Q : Finset Pt) : ∃ v, High P (translate v Q) := by
  have horiz : ∀ᶠ X : ℝ in atTop, ∀ a ∈ P, ∀ b ∈ Q, a 0 < b 0 + X := by
    simp only [eventually_all_finset]
    intro a _ b _
    filter_upwards [eventually_gt_atTop (a 0 - b 0)] with X h using by linarith
  obtain ⟨X,hX⟩ := horiz.exists
  let v (y : ℝ) : Pt := WithLp.toLp 2 ![X,y]
  have v0 (y : ℝ) : v y 0 = X := rfl
  have v1 (y : ℝ) : v y 1 = y := rfl
  have hu : ∀ᶠ y : ℝ in atTop, ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ Q, a 0 < b 0 →
      0 < turn a b (c + v y) := by
    simp only [eventually_all_finset]
    intro a _ b _ c _
    by_cases hab : a 0 < b 0
    · filter_upwards [eventually_gt_atTop (((b 1 - a 1)*X - turn a b c)/(b 0 - a 0))] with y hy _
      have h := (div_lt_iff₀ (sub_pos.2 hab)).1 hy
      simp only [turn, PiLp.add_apply, v0, v1] at *
      linarith only [h]
    · exact Eventually.of_forall fun _ h => (hab h).elim
  have hd : ∀ᶠ y : ℝ in atTop, ∀ a ∈ P, ∀ b ∈ Q, ∀ c ∈ Q, b 0 < c 0 →
      turn a (b + v y) (c + v y) < 0 := by
    simp only [eventually_all_finset]
    intro a _ b _ c _
    by_cases hbc : b 0 < c 0
    · filter_upwards [eventually_gt_atTop ((turn a b c + (c 1 - b 1)*X)/(c 0 - b 0))] with y hy _
      have h := (div_lt_iff₀ (sub_pos.2 hbc)).1 hy
      simp only [turn, PiLp.add_apply, v0, v1] at *
      linarith only [h]
    · exact Eventually.of_forall fun _ h => (hbc h).elim
  obtain ⟨y,hyu,hyd⟩ := (hu.and hd).exists
  refine ⟨v y, ⟨?_,?_,?_⟩⟩
  · intro a ha b hb
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.1 hb
    exact hX a ha z hz
  · intro a ha b hb c hc
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.1 hc
    exact hyu a ha b hb z hz
  · intro a ha b hb c hc hbc
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.1 hc
    exact hyd a ha x hx z hz (by simpa only [PiLp.add_apply, add_lt_add_iff_right] using hbc)

private theorem High.disjoint {P Q} (h : High P Q) : Disjoint P Q :=
  Finset.disjoint_left.2 fun _ ha hb => (h.right ha hb).false

private theorem High.general {P Q} (h : High P Q) (hP : General P) (hQ : General Q) :
    General (P ∪ Q) := by
  constructor
  · intro a ha b hb hab
    simp only [Finset.mem_union] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb <;>
      first | exact hP.xinj ha hb hab | exact hQ.xinj ha hb hab |
        exact ((h.right ha hb).ne hab).elim | exact ((h.right hb ha).ne hab.symm).elim
  · intro a ha b hb c hc hab hbc
    simp only [Finset.mem_union] at ha hb hc
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;>
      first | exact hP.ok ha hb hc hab hbc | exact hQ.ok ha hb hc hab hbc |
        exact (h.up ha hb hc hab).ne' | exact (h.down ha hb hc hbc).ne |
        exact ((h.right hb ha).asymm hab).elim | exact ((h.right hc hb).asymm hbc).elim

private theorem bound_union {A B : Finset Pt} {F : Finset Pt → Prop} {w : ℕ}
    (hl : ∀ {S}, S ⊆ A → F S → S.card ≤ w) (hr : ∀ {S}, S ⊆ B → F S → S.card ≤ w)
    (hm : ∀ {L R}, L ⊆ A → R ⊆ B → L.Nonempty → R.Nonempty → F (L ∪ R) → L.card+R.card ≤ w)
    {S : Finset Pt} (hS : S ⊆ A ∪ B) (hc : F S) : S.card ≤ w := by
  classical
  let L := S ∩ A
  let R := S ∩ B
  have hL : L ⊆ A := Finset.inter_subset_right
  have hR : R ⊆ B := Finset.inter_subset_right
  have he : L ∪ R = S := by
    rw [←Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hS]
  rcases L.eq_empty_or_nonempty with h | h
  · rw [h, Finset.empty_union] at he
    exact hr (he ▸ hR) hc
  rcases R.eq_empty_or_nonempty with h' | h'
  · rw [h', Finset.union_empty] at he
    exact hl (he ▸ hL) hc
  rw [←he] at hc ⊢
  exact (Finset.card_union_le ..).trans (hm hL hR h h' hc)

private theorem High.bounds {A B u d m u' d' m'} (h : High A B)
    (hA : Bounds A u d m) (hB : Bounds B u' d' m') :
    Bounds (A ∪ B) (max (u+1) u') (max d (d'+1)) (max (max m m') (u+d')) := by
  classical
  constructor
  · exact h.general hA.general hB.general
  · apply bound_union (fun hs hc => (hA.cup hs hc).trans (by omega))
      (fun hs hc => (hB.cup hs hc).trans (by omega))
    intro L R hL hR hLn hRn hS
    obtain ⟨a, ha⟩ := hLn
    have hu := hA.cup hL (hS.mono Finset.subset_union_left)
    have hr : R.card ≤ 1 := by
      apply Finset.card_le_one.2
      intro b hb c hc
      have aux {x y : Pt} (hx : x ∈ R) (hy : y ∈ R) (hxy : x 0 < y 0) : False :=
        (h.down (hL ha) (hR hx) (hR hy) hxy).not_ge <| hS (Finset.mem_union_left _ ha)
          (Finset.mem_union_right _ hx) (Finset.mem_union_right _ hy) (h.right (hL ha) (hR hx)) hxy
      rcases lt_trichotomy (b 0) (c 0) with hh | hh | hh
      · exact (aux hb hc hh).elim
      · exact hB.general.xinj (hR hb) (hR hc) hh
      · exact (aux hc hb hh).elim
    omega
  · apply bound_union (fun hs hc => (hA.cap hs hc).trans (by omega))
      (fun hs hc => (hB.cap hs hc).trans (by omega))
    intro L R hL hR hLn hRn hS
    obtain ⟨a, ha⟩ := hRn
    have hd := hB.cap hR (hS.mono Finset.subset_union_right)
    have hl : L.card ≤ 1 := by
      apply Finset.card_le_one.2
      intro b hb c hc
      have aux {x y : Pt} (hx : x ∈ L) (hy : y ∈ L) (hxy : x 0 < y 0) : False :=
        (h.up (hL hx) (hL hy) (hR ha) hxy).not_ge <| hS (Finset.mem_union_left _ hx)
          (Finset.mem_union_left _ hy) (Finset.mem_union_right _ ha) hxy (h.right (hL hy) (hR ha))
      rcases lt_trichotomy (b 0) (c 0) with hh | hh | hh
      · exact (aux hb hc hh).elim
      · exact hA.general.xinj (hL hb) (hL hc) hh
      · exact (aux hc hb hh).elim
    omega
  · apply bound_union (fun hs hc => (hA.poly hs hc).trans (by omega))
      (fun hs hc => (hB.poly hs hc).trans (by omega))
    intro L R hL hR hLn hRn hS
    have hu : L.card ≤ u := by
      obtain ⟨r,hr⟩ := hRn
      refine hA.cup hL fun a ha b hb c hc hab hbc => ?_
      exact (hS a (Finset.mem_union_left _ ha) b (Finset.mem_union_left _ hb)
        c (Finset.mem_union_left _ hc) r (Finset.mem_union_right _ hr)).1
        (h.up (hL ha) (hL hb) (hR hr) hab) (h.up (hL ha) (hL hc) (hR hr) (hab.trans hbc))
        (h.up (hL hb) (hL hc) (hR hr) hbc)
    have hd : R.card ≤ d' := by
      obtain ⟨l,hl⟩ := hLn
      refine hB.cap hR fun a ha b hb c hc hab hbc => ?_
      exact (hS l (Finset.mem_union_left _ hl) a (Finset.mem_union_right _ ha)
        b (Finset.mem_union_right _ hb) c (Finset.mem_union_right _ hc)).2
        (h.down (hL hl) (hR ha) (hR hb) hab) (h.down (hL hl) (hR ha) (hR hc) (hab.trans hbc))
        (h.down (hL hl) (hR hb) (hR hc) hbc)
    omega


private def Realize (N u d m : ℕ) := ∃ P : Finset Pt, P.card = N ∧ Bounds P u d m

private theorem Realize.weaken {N N' u d m u' d' m'} (h : Realize N u d m)
    (hN : N = N') (hu : u ≤ u') (hd : d ≤ d') (hm : m ≤ m') : Realize N' u' d' m' := by
  obtain ⟨P,hP,hb⟩ := h
  exact ⟨P,hP.trans hN,hb.weaken hu hd hm⟩

private theorem Realize.one : Realize 1 1 1 1 := by
  classical
  refine ⟨{0},by simp,⟨⟨?_,?_⟩,?_,?_,?_⟩⟩
  · simp
  · simp
  all_goals intro S h _; simpa using Finset.card_le_card h

private theorem Realize.join {N M u d m u' d' m'} (hP : Realize N u d m)
    (hQ : Realize M u' d' m') :
    Realize (N+M) (max (u+1) u') (max d (d'+1)) (max (max m m') (u+d')) := by
  obtain ⟨P,hP',hP⟩ := hP
  obtain ⟨Q,hQ',hQ⟩ := hQ
  obtain ⟨v,hv⟩ := exists_high P Q
  exact ⟨P ∪ translate v Q, by rw [Finset.card_union_of_disjoint hv.disjoint,
    translate_card,hP',hQ'], hv.bounds hP (hQ.shift v)⟩

/-- The binomial building blocks with bounded cup and cap lengths. -/
private theorem blocks (a b : ℕ) : Realize ((a+b).choose a) (a+1) (b+1) (a+b+1) := by
  induction a generalizing b with
  | zero => exact Realize.one.weaken (by simp) (by omega) (by omega) (by omega)
  | succ a ih =>
    induction b with
    | zero => exact Realize.one.weaken (by simp) (by omega) (by omega) (by omega)
    | succ b ih' =>
      refine ((ih (b+1)).join ih').weaken ?_ (by omega) (by omega) (by omega)
      rw [show a.succ + b.succ = (a+b+1).succ by omega, Nat.choose_succ_succ]
      congr 2; omega

/-- Join the binomial blocks with increasing cup capacity. -/
private theorem partial_block_sum (k i : ℕ) (hi : i ≤ k) :
    ∃ d, Realize (∑ j ∈ Finset.range (i+1), k.choose j) (i+1) d (k+1) := by
  induction i with
  | zero => exact ⟨k+1, by simpa using blocks 0 k⟩
  | succ i ih =>
    obtain ⟨d, hd⟩ := ih (by omega)
    have hb := blocks (i+1) (k - (i+1))
    have hk : i+1+(k-(i+1)) = k := by omega
    rw [hk] at hb
    exact ⟨_, (hd.join hb).weaken (Finset.sum_range_succ _ _).symm (by omega) (le_refl _) (by omega)⟩

/-- A general-position configuration of each cardinality up to the sharp lower bound, avoiding
a convex `(k+2)`-gon. -/
theorem configuration (k M : ℕ) (hM : M ≤ 2^k) :
    ∃ P : Finset ℝ², P.card = M ∧ NonTrilinear (P : Set ℝ²) ∧ ¬ HasConvexNGon (k+2) P := by
  classical
  obtain ⟨d,P,hP,hb⟩ := partial_block_sum k k (le_refl _)
  rw [Nat.sum_range_choose] at hP
  obtain ⟨S,hS,hs⟩ := Finset.exists_subset_card_eq (s:=P) (n:=M) (by omega)
  refine ⟨S,hs, Set.Triplewise.mono (show (S:Set Pt) ⊆ P from hS) hb.general.nontri, ?_⟩
  rintro ⟨T,hT,hTS,hpol⟩
  have := hb.poly ((show T ⊆ S from hTS).trans hS) (convex_poly _ hpol)
  omega

end
end Erdos107.Lower
