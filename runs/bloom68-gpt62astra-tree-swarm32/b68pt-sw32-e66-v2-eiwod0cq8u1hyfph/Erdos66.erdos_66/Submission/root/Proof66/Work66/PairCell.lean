import Submission.Proof66.Work66.Local

/-! # Guarded cell-pair packing
For two pinned cell states and a fixed sum, the solutions inject into the product
of the finite field fibers on their shared slots. The guards determine all
relevant carries and the earlier cell determines the high quotient. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
open Finset
namespace E66.Layout.PairCell

variable {L : Layout}

/-- Crops and the later cell number may be restricted externally; only the earlier
cell number and the two states are needed for this packing bound. -/
structure Fit (L : Layout) (i j n h : ℕ) (left : L.State i) (right : L.State j)
    (a : ℕ) : Prop where
  le_n : a ≤ n
  cell : L.cell i a = h
  stateL : L.want i a = left
  stateR : L.want j (n-a) = right
  eligL : L.eligible i a
  eligR : L.eligible j (n-a)

variable {i j n h a a' : ℕ} {w : L.State i} {v : L.State j}

private theorem M_step (L : Layout) (s : ℕ) : L.M (s+1) = L.M s * (L.slot s).size :=
  prod_range_succ _ _

private theorem M_dvd (L : Layout) {s t : ℕ} (ht : s ≤ t) : L.M s ∣ L.M t :=
  prod_dvd_prod_of_subset _ _ _ (range_mono ht)

private theorem archive {z z' k : ℕ} (eq : L.want k z = L.want k z') :
    z ≡ z' [MOD L.D k] :=
  congrArg (fun o : L.State k => o.1.val) eq

private theorem observations {z z' k : ℕ} (eq : L.want k z = L.want k z')
    {s : ℕ} (hs : s ∈ L.active k) :
    (L.slot s).obs (L.tag k z) (L.dig s z) = (L.slot s).obs (L.tag k z') (L.dig s z') :=
  congrArg (fun o : L.State k => o.2 ⟨s, hs⟩) eq

private theorem gx_congr {l : Slot} {u v z z' : ℕ} (eq : l.obs u z = l.obs v z') :
    l.gx z = l.gx z' := congrArg (fun o : l.Obs => o.1.1.val) eq

private theorem gy_congr {l : Slot} {u v z z' : ℕ} (eq : l.obs u z = l.obs v z') :
    l.gy z = l.gy z' := congrArg (fun o : l.Obs => o.1.2.val) eq

private theorem col_congr {l : Slot} {u v z z' : ℕ} (eq : l.obs u z = l.obs v z') :
    l.col u (l.x z) = l.col v (l.x z') := congrArg (fun o : l.Obs => o.2.val) eq

private theorem low_mods (e : Fit L i j n h w v a) (f : Fit L i j n h w v a') :
    a ≡ a' [MOD L.M (max (L.bot i) (L.bot j))] ∧
    n-a ≡ n-a' [MOD L.M (max (L.bot i) (L.bot j))] := by
  have ea := archive (e.stateL.trans f.stateL.symm)
  have eb := archive (e.stateR.trans f.stateR.symm)
  have en : a+(n-a) = a'+(n-a') := by rw [Nat.add_sub_of_le e.le_n, Nat.add_sub_of_le f.le_n]
  by_cases ij : L.bot j ≤ L.bot i
  · rw [max_eq_left ij]
    exact ⟨ea, Nat.ModEq.add_left_cancel ea (en ▸ Nat.ModEq.refl _)⟩
  · rw [max_eq_right (by omega)]
    exact ⟨Nat.ModEq.add_right_cancel eb (en ▸ Nat.ModEq.refl _), eb⟩

private theorem qsum_of_low {m x y x' y' : ℕ} (hm : 0 < m) (en : x+y=x'+y')
    (ex : x%m=x'%m) (ey : y%m=y'%m) : x/m + y/m = x'/m + y'/m := by
  have eq := congrArg (·/m) en
  rw [Nat.add_div hm, Nat.add_div hm, ex, ey] at eq
  omega

/-- One known guard in the two operands of a fixed sum pins the sum of the
quotients *above* it. This uses the guard size ≥ 2 (the hidden carry is one bit). -/
private theorem qsum_of_guard {m g x y x' y' : ℕ} (hm : 0 < m) (hg : 1 < g)
    (en : x+y = x'+y') (ex : x/m%g=x'/m%g) (ey : y/m%g=y'/m%g) :
    x/(m*g)+y/(m*g) = x'/(m*g)+y'/(m*g) := by
  let c := if m ≤ x%m+y%m then 1 else 0
  let d := if m ≤ x'%m+y'%m then 1 else 0
  have hc : c < g := by dsimp [c]; split <;> omega
  have hd : d < g := by dsimp [d]; split <;> omega
  have qeq : x/m+y/m+c=x'/m+y'/m+d := by
    have eq := congrArg (·/m) en
    rwa [Nat.add_div hm, Nat.add_div hm] at eq
  have smod : x/m+y/m ≡ x'/m+y'/m [MOD g] := Nat.ModEq.add ex ey
  have cmod : c ≡ d [MOD g] := Nat.ModEq.add_left_cancel smod (qeq ▸ Nat.ModEq.refl _)
  have cd := cmod.eq_of_lt_of_lt hc hd
  have qs : x/m+y/m=x'/m+y'/m := by omega
  have eq := congrArg (·/g) qs
  rw [Nat.add_div (by omega : 0 < g), Nat.add_div (by omega : 0 < g), ex, ey] at eq
  simp only [Nat.div_div_eq_div_mul] at eq
  omega

private theorem extract (m A B C z : ℕ) :
    (z/m % (A*B*C) / A) % B = z/(m*A) % B := by
  rw [Nat.mul_assoc, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod, Nat.div_div_eq_div_mul]

private theorem extract_x (L : Layout) (s z : ℕ) :
    (L.slot s).x (L.dig s z) = z/L.M s % (L.slot s).p := by
  rw [Layout.dig, Slot.x, Nat.mod_mod_of_dvd]
  unfold Slot.size
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _

private theorem extract_gx (L : Layout) (s z : ℕ) :
    (L.slot s).gx (L.dig s z) = z/(L.M s*(L.slot s).p) % (L.slot s).S := by
  unfold Layout.dig Slot.gx Slot.size
  rw [Nat.mul_assoc ((L.slot s).p*(L.slot s).S)]
  exact extract ..

private theorem extract_y (L : Layout) (s z : ℕ) :
    (L.slot s).y (L.dig s z) = z/(L.M s*((L.slot s).p*(L.slot s).S)) % (L.slot s).p := by
  unfold Layout.dig Slot.y Slot.size
  rw [Nat.div_div_eq_div_mul]
  exact extract ..

private theorem extract_gy (L : Layout) (s z : ℕ) :
    (L.slot s).gy (L.dig s z) = z/(L.M s*((L.slot s).p*(L.slot s).S*(L.slot s).p)) % (L.slot s).S := by
  unfold Layout.dig Slot.gy Slot.size
  simp only [Nat.div_div_eq_div_mul]
  rw [Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, Nat.mod_mod]

private theorem qsum_x (e : Fit L i j n h w v a) (f : Fit L i j n h w v a')
    {s : ℕ} (hs : s ∈ L.active i ∩ L.active j) :
    a/L.M s + (n-a)/L.M s = a'/L.M s+(n-a')/L.M s := by
  have hs' : max (L.bot i) (L.bot j) ≤ s ∧ s < i ∧ s < j := by
    simp only [Layout.active, mem_inter, mem_Ico] at hs
    exact ⟨max_le hs.1.1 hs.2.1, hs.1.2, hs.2.2⟩
  have en : a+(n-a) = a'+(n-a') := by rw [Nat.add_sub_of_le e.le_n, Nat.add_sub_of_le f.le_n]
  by_cases hbot : s = max (L.bot i) (L.bot j)
  · subst s
    obtain ⟨ha, hb⟩ := low_mods e f
    exact qsum_of_low (L.M_pos _) en ha hb
  · cases s with
    | zero => omega
    | succ t =>
      have hti : t ∈ L.active i := by simp only [Layout.active, mem_Ico]; omega
      have htj : t ∈ L.active j := by simp only [Layout.active, mem_Ico]; omega
      have e1 := gy_congr (observations (e.stateL.trans f.stateL.symm) hti)
      have e2 := gy_congr (observations (e.stateR.trans f.stateR.symm) htj)
      simp only [extract_gy] at e1 e2
      have hw := L.M_pos t
      have hp := (L.slot t).hp
      have hS := (L.slot t).hS
      have hm : 0 < L.M t*((L.slot t).p*(L.slot t).S*(L.slot t).p) := by positivity
      simpa only [M_step, Slot.size, Nat.mul_assoc] using qsum_of_guard hm hS en e1 e2

private theorem qsum_y (e : Fit L i j n h w v a) (f : Fit L i j n h w v a')
    {s : ℕ} (hs : s ∈ L.active i ∩ L.active j) :
    a/(L.M s*((L.slot s).p*(L.slot s).S))+(n-a)/(L.M s*((L.slot s).p*(L.slot s).S)) =
    a'/(L.M s*((L.slot s).p*(L.slot s).S))+(n-a')/(L.M s*((L.slot s).p*(L.slot s).S)) := by
  have en : a+(n-a) = a'+(n-a') := by rw [Nat.add_sub_of_le e.le_n, Nat.add_sub_of_le f.le_n]
  have e1 := gx_congr (observations (e.stateL.trans f.stateL.symm) ((mem_inter.mp hs).1))
  have e2 := gx_congr (observations (e.stateR.trans f.stateR.symm) ((mem_inter.mp hs).2))
  simp only [extract_gx] at e1 e2
  have hM := L.M_pos s
  have hp := (L.slot s).hp
  have hm : 0 < L.M s*(L.slot s).p := by positivity
  simpa only [Nat.mul_assoc] using qsum_of_guard hm (L.slot s).hS en e1 e2


private def X (L : Layout) (s a : ℕ) := (L.slot s).x (L.dig s a)
private def Y (L : Layout) (s a : ℕ) := (L.slot s).y (L.dig s a)

private theorem xy_target (e : Fit L i j n h w v a) (f : Fit L i j n h w v a')
    {s : ℕ} (hs : s ∈ L.active i ∩ L.active j) :
    (X L s a + X L s (n-a))%(L.slot s).p = (X L s a' + X L s (n-a'))%(L.slot s).p ∧
    (Y L s a + Y L s (n-a))%(L.slot s).p = (Y L s a' + Y L s (n-a'))%(L.slot s).p := by
  simp only [X, Y, extract_x, extract_y, ← Nat.add_mod]
  exact ⟨congrArg (·%(L.slot s).p) (qsum_x e f hs), congrArg (·%(L.slot s).p) (qsum_y e f hs)⟩

private def rootFi (L : Layout) (i j n a s : ℕ) := (L.slot s).roots (L.tag i a)
    (L.tag j (n-a)) ((X L s a + X L s (n-a))%(L.slot s).p)
    ((Y L s a + Y L s (n-a))%(L.slot s).p)

private def coord (L : Layout) (n a s : ℕ) : ℕ × ℕ := (X L s a, X L s (n-a))

private theorem coord_mem (e : Fit L i j n h w v a) (f : Fit L i j n h w v a')
    (hi : L.J i ∣ L.D i) (hj : L.J j ∣ L.D j)
    {s : ℕ} (hs : s ∈ L.active i ∩ L.active j) : coord L n a s ∈ rootFi L i j n a' s := by
  obtain ⟨xt,yt⟩ := xy_target e f hs
  have t1 : L.tag i a = L.tag i a' := (archive (e.stateL.trans f.stateL.symm)).of_dvd hi
  have t2 : L.tag j (n-a) = L.tag j (n-a') := (archive (e.stateR.trans f.stateR.symm)).of_dvd hj
  have y1 : Y L s a = (L.slot s).val (L.tag i a) (X L s a) := e.eligL s (mem_inter.mp hs).1
  have y2 : Y L s (n-a) = (L.slot s).val (L.tag j (n-a)) (X L s (n-a)) := e.eligR s (mem_inter.mp hs).2
  have xlt (b : ℕ) : X L s b < (L.slot s).p := Nat.mod_lt _ ((L.slot s).hp.trans' Nat.zero_lt_one)
  simp only [coord, rootFi, Slot.roots, mem_filter, mem_product, mem_range]
  exact ⟨⟨xlt _, xlt _⟩, xt, (by simpa only [y1,y2,t1,t2] using yt)⟩

private theorem dig_formula (L : Layout) (s a : ℕ) :
    L.dig s a = X L s a + (L.slot s).p * ((L.slot s).gx (L.dig s a) +
    (L.slot s).S * (Y L s a + (L.slot s).p * (L.slot s).gy (L.dig s a))) := by
  simp only [X,Y,extract_x,extract_y,extract_gx,extract_gy, ← Nat.div_div_eq_div_mul]
  unfold Layout.dig Slot.size
  conv_lhs => rw [show (L.slot s).p*(L.slot s).S*(L.slot s).p*(L.slot s).S =
    (L.slot s).p*((L.slot s).S*((L.slot s).p*(L.slot s).S)) by ac_rfl,
    Nat.mod_mul, Nat.mod_mul, Nat.mod_mul]

private theorem coord_injective (e : Fit L i j n h w v a) (f : Fit L i j n h w v a')
    (ij : i ≤ j) (hi : L.J i ∣ L.D i)
    (eq : ∀ s∈L.active i ∩ L.active j, coord L n a s = coord L n a' s) : a = a' := by
  have hbot := (low_mods e f).1
  have t1 : L.tag i a = L.tag i a' := (archive (e.stateL.trans f.stateL.symm)).of_dvd hi
  have hdig (s : ℕ) (hs : s ∈ L.active i ∩ L.active j) : L.dig s a = L.dig s a' := by
    have xeq : X L s a = X L s a' := congrArg Prod.fst (eq s hs)
    have obs := observations (e.stateL.trans f.stateL.symm) (mem_inter.mp hs).1
    have yeq : Y L s a = Y L s a' := by
      calc Y L s a = (L.slot s).val (L.tag i a) (X L s a) := e.eligL s (mem_inter.mp hs).1
           _ = (L.slot s).val (L.tag i a') (X L s a') := by rw [t1, xeq]
           _ = _ := (f.eligL s (mem_inter.mp hs).1).symm
    rw [dig_formula, dig_formula L s a', xeq, yeq, gx_congr obs, gy_congr obs]
  have hlow (t : ℕ) (ht : t ≤ i) : a ≡ a' [MOD L.M t] := by
    induction t with
    | zero => exact hbot.of_dvd (M_dvd _ (Nat.zero_le _))
    | succ s ih =>
      by_cases hb : s < max (L.bot i) (L.bot j)
      · exact hbot.of_dvd (M_dvd _ hb)
      · have hsi : s ∈ L.active i := by simp only [Layout.active, mem_Ico]; omega
        have hsj : s ∈ L.active j := by simp only [Layout.active, mem_Ico]; omega
        have heq := hdig s (mem_inter.mpr ⟨hsi,hsj⟩)
        have hi : a% L.M s = a'% L.M s := ih (by omega)
        unfold Nat.ModEq
        rw [M_step, Nat.mod_mul, Nat.mod_mul, hi]
        unfold Layout.dig at heq
        rw [heq]
  have top : a / L.M i = a' / L.M i := e.cell.trans f.cell.symm
  have low : a % L.M i = a' % L.M i := hlow i le_rfl
  calc a = a%L.M i + L.M i*(a/L.M i) := (Nat.mod_add_div _ _).symm
       _ = _ := by rw [low,top,Nat.mod_add_div]

/-- **Cell pair bound.** For a sum and a pair of states, the number of solutions
inside one left cell is at most `2 ^ (# shared slots)`, if every root fiber has at
most two ordered pairs. There is no assumption of proximity of stages or their
bottom cutoffs. The right quotient may be restricted arbitrarily. -/
theorem card_le_pow (ij : i ≤ j) (hi : L.J i ∣ L.D i) (hj : L.J j ∣ L.D j)
    (T : Finset ℕ) (fit : ∀ a∈T, Fit L i j n h w v a)
    (bound : ∀ s ∈ L.active i ∩ L.active j, ∀ u < L.J i, ∀ v < L.J j, ∀ dx dy, ((L.slot s).roots u v dx dy).card ≤ 2) :
    T.card ≤ 2^(L.active i ∩ L.active j).card := by
  classical
  obtain hT | ⟨a0,ha⟩ := T.eq_empty_or_nonempty
  · simp [hT]
  let I := L.active i ∩ L.active j
  have inj : Function.Injective (fun a : T => fun s : I =>
      (⟨coord L n a s, coord_mem (fit a a.2) (fit a0 ha) hi hj s.2⟩ : rootFi L i j n a0 s)) := by
    intro a b heq
    apply Subtype.ext
    apply coord_injective (fit a a.2) (fit b b.2) ij hi
    intro s hs
    exact congrArg Subtype.val (congrFun heq (⟨s,hs⟩ : I))
  have card := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_coe, Fintype.card_pi] at card
  calc T.card ≤ ∏ s : I, (rootFi L i j n a0 s).card := card
       _ ≤ ∏ _s : I, 2 := prod_le_prod' (fun s _ => bound s s.property _ (Nat.mod_lt _ (L.hJ i)) _ (Nat.mod_lt _ (L.hJ j)) _ _)
       _ = _ := by simp [I]

/-- **Good cell matching.** As soon as one represented pair has a regular fiber
on every shared slot, the pinned cell-pair has at most one representation. -/
theorem card_le_one (ij : i ≤ j) (hi : L.J i ∣ L.D i) (hj : L.J j ∣ L.D j)
    (T : Finset ℕ) (fit : ∀ a∈T, Fit L i j n h w v a)
    (good : ∀ a∈T, L.regularPair i j a (n-a)) : T.card ≤ 1 := by
  apply card_le_one_iff.mpr
  intro a b ha hb
  have e := fit a ha
  have f := fit b hb
  apply coord_injective e f ij hi
  intro s hs
  have reg := good b hb s hs
  change Set.InjOn (fun q : ℕ×ℕ => (L.slot s).col (L.tag i b) q.1)
    (rootFi L i j n b s : Set (ℕ×ℕ)) at reg
  apply reg (coord_mem e f hi hj hs) (coord_mem f f hi hj hs)
  have t := (archive (e.stateL.trans f.stateL.symm)).of_dvd hi
  change L.tag i a = L.tag i b at t
  change (L.slot s).col (L.tag i b) (X L s a) = (L.slot s).col (L.tag i b) (X L s b)
  rw [← t]
  simpa only [X, t] using col_congr (observations (e.stateL.trans f.stateL.symm) (mem_inter.mp hs).1)

end E66.Layout.PairCell
