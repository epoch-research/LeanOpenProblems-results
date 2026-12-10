import FormalConjecturesUtil

/-!
# Pinning a Hopf family of rich circles

The planar bound below uses a one-shot point–line partition. Each nonvertical root
direction and each label defines a query point; the distinct projected sites are the
lines. This choice of duality allows the partition parameter to be tuned using only
the number of root directions.
-/
namespace Erdos1083.HopfFiberMass

abbrev Plane := Fin 2 → ℝ
abbrev dot (a z : Plane) : ℝ := a 0 * z 0 + a 1 * z 1
abbrev det (a z : Plane) : ℝ := a 0 * z 1 - a 1 * z 0

theorem unit_slice (A : Finset Plane) (hunit : ∀ a ∈ A, dot a a = 1)
    (v : Plane) (hv : v ≠ 0) (t : ℝ) : (A.filter fun a ↦ dot a v = t).card ≤ 2 := by
  classical
  let F := A.filter fun a ↦ dot a v = t
  obtain hEmp | ⟨p, hp⟩ := F.eq_empty_or_nonempty
  · change F.card ≤ _; simp [hEmp]
  have hv2 : v 0 * v 0 + v 1 * v 1 ≠ 0 := by
    intro h; apply hv; ext i; fin_cases i <;> simp <;> nlinarith [sq_nonneg (v 1), sq_nonneg (v 0)]
  have hval {a} (ha : a ∈ F) : dot a v = t ∧ dot a a = 1 :=
    ⟨(Finset.mem_filter.mp ha).2, hunit _ (Finset.mem_filter.mp ha).1⟩
  have hs {a} (ha : a ∈ F) : det a v ^ 2 = dot v v - t^2 := by
    obtain ⟨e1,e2⟩ := hval ha
    rw [← e1, ← one_mul (dot v v), ← e2]; dsimp [dot, det]; ring
  calc
    F.card ≤ ({det p v, -det p v} : Finset ℝ).card := by
      apply Finset.card_le_card_of_injOn (fun a ↦ det a v)
      · intro a ha
        simpa using (sq_eq_sq_iff_eq_or_eq_neg.mp ((hs ha).trans (hs hp).symm))
      · intro a ha b hb e
        have he : dot a v = dot b v := (hval ha).1.trans (hval hb).1.symm
        change det a v = det b v at e
        ext i
        fin_cases i
        · change a 0 = b 0
          apply mul_right_cancel₀ hv2
          linear_combination (v 0 * he + v 1 * e)
        · change a 1 = b 1
          apply mul_right_cancel₀ hv2
          linear_combination (v 1 * he - v 0 * e)
    _ ≤ 2 := Finset.card_le_two

/-- The rectangular dot-product image on a circle already contains at least half its
cardinality whenever the other set contains a nonzero vector. -/
theorem card_le_twice_palette (A : Finset Plane) (S : Finset ℝ)
    (hunit : ∀ a ∈ A, dot a a = 1) (v : Plane) (hv : v ≠ 0)
    (hS : ∀ a ∈ A, dot a v ∈ S) : A.card ≤ 2*S.card :=
  Finset.card_le_mul_card_image_of_maps_to hS _ fun t _ ↦ unit_slice A hunit v hv t

/-- Interface of the planar one-shot partition bound on finite point sets and
nonvertical graph lines encoded by slope/intercept. -/
def PartitionBound : Prop :=
  ∀ (P : Finset Plane) (T : Finset (ℝ × ℝ)) (j : ℕ),
    (∑ l ∈ T, (P.filter fun p ↦ p 1 = l.1 * p 0 + l.2).card) ≤
    P.card + (24 * 2^j + 1)*T.card + P.card*(P.card/(2^j)^2)

private theorem pin_count {m s q U I : ℕ} (hm : 128 ≤ m) (hms : m ≤ 2*s)
    (hq : q ≤ m*s) (hlow : m * U ≤ 2*I+2*U)
    (hhigh : ∀ j : ℕ, I ≤ q + (24 * 2^j + 1) * U + q * (q / (2^j)^2)) :
    m * U ≤ 300000*s^2 := by
  let j := Nat.log 2 (m/128)
  let B := 2^j
  have hB0 : 0 < B := by positivity
  have hBl : 128 * B ≤ m := by
    rw [mul_comm]; apply (Nat.le_div_iff_mul_le (by decide : 0 < 128)).1
    exact Nat.pow_log_le_self 2 (by omega)
  have hBu : m ≤ 256 * B := by
    have e := Nat.lt_pow_succ_log_self (b := 2) (by decide) (m/128)
    rw [pow_succ] at e; change m/128 < B * 2 at e; omega
  let h := q*(q/B^2)
  have hAbs : m * U ≤ 4*(q+h) := by
    have hp := hhigh j
    change I ≤ q + (24*B+1)*U+h at hp
    have hcoef : 4*(24*B+2) ≤ m := by omega
    nlinarith [Nat.mul_le_mul_right U hcoef]
  have hsmallq : q ≤ 2*s^2 := by nlinarith [Nat.mul_le_mul_right s hms]
  have hh : h ≤ 65536*s^2 := by
    apply Nat.le_of_mul_le_mul_left (c := B^2) _ (by positivity)
    calc B^2 * h = q * ((q/B^2) * B^2) := by dsimp [h]; ring
         _ ≤ q*q := by gcongr; exact Nat.div_mul_le_self _ _
         _ ≤ (256*B*s)*(256*B*s) := by gcongr <;> exact hq.trans (Nat.mul_le_mul_right s hBu)
         _ = B^2 * (65536*s^2) := by ring
  nlinarith

/-- `A` is the cloud of roots on one unit circle, `Z` a set of distinct projected
sites. Every pair produces a member of the common dot palette `S`. -/
theorem planar_dot_bound (hPP : PartitionBound) (A Z : Finset Plane) (S : Finset ℝ)
    (hm : 128 ≤ A.card) (hunit : ∀ a ∈ A, dot a a = 1) (hms : A.card ≤ 2*S.card)
    (hdot : ∀ a ∈ A, ∀ z ∈ Z, dot a z ∈ S) : A.card * Z.card ≤ 300000 * S.card^2 := by
  classical
  let D := A.filter fun a ↦ a 1 ≠ 0
  let Q (a : Plane) (k : ℝ) : Plane := ![a 0/a 1,k/a 1]
  let X := (D ×ˢ S).image fun x ↦ Q x.1 x.2
  let ln (z : Plane) : ℝ × ℝ := (z 0,z 1)
  let T := Z.image ln
  have hT : T.card = Z.card := by
    apply Finset.card_image_of_injOn
    intro a _ b _ e; ext i; fin_cases i
    · exact congrArg Prod.fst e
    · exact congrArg Prod.snd e
  let I := ∑ l ∈ T, (X.filter fun p ↦ p 1 = l.1*p 0 + l.2).card
  apply pin_count (q := X.card) (I := I) hm hms
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_product]; exact Nat.mul_le_mul_right S.card (Finset.card_filter_le A _)
  · have hvert : (A.filter fun a ↦ a 1 = 0).card ≤ 2 := by
      have h := unit_slice A hunit ![0,1] (by intro e; have := congrFun e 1; norm_num at this) 0
      simpa [dot] using h
    have hD : A.card ≤ D.card + 2 := by
      have e := A.card_filter_add_card_filter_not (fun a ↦ a 1 = 0)
      change (A.filter fun a ↦ a 1 = 0).card + D.card = A.card at e; omega
    have hline (l) (hl : l ∈ T) : D.card ≤ 2*(X.filter fun p ↦ p 1 = l.1*p 0 + l.2).card := by
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hl
      let pt (a : Plane) := Q a (dot a z)
      apply Finset.card_le_mul_card_image_of_maps_to (f := pt)
      · intro a ha
        obtain ⟨haA,ha1⟩ := Finset.mem_filter.mp ha
        apply Finset.mem_filter.mpr
        constructor
        · exact Finset.mem_image.mpr ⟨(a,dot a z),Finset.mem_product.mpr ⟨ha,hdot a haA z hz⟩,rfl⟩
        · change dot a z / a 1 = z 0 * (a 0/a 1) + z 1
          dsimp only [dot]; field_simp
      · intro p _
        refine (Finset.card_le_card (t := A.filter fun a ↦ dot a ![1,-p 0] = 0) ?_).trans
          (unit_slice A hunit _ (by intro e; have := congrFun e 0; norm_num at this) _)
        intro a ha
        obtain ⟨ha,e⟩ := Finset.mem_filter.mp ha
        obtain ⟨haA,ha1⟩ := Finset.mem_filter.mp ha
        have e0 := congrFun e 0
        change a 0 / a 1 = p 0 at e0
        rw [div_eq_iff ha1] at e0
        apply Finset.mem_filter.mpr ⟨haA,?_⟩
        simp [dot, e0]; ring
    have eqsum := Finset.sum_le_sum hline
    rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at eqsum
    change T.card * D.card ≤ 2*I at eqsum
    rw [hT, mul_comm Z.card] at eqsum
    nlinarith [Nat.mul_le_mul_right Z.card hD]
  · intro j; simpa [hT] using hPP X T j

/-- For each distinct pinned base parameter `d`, except the orthogonal (`d=-1`) level,
one fiber with this parameter gives at least `m` distinct projected sites; these are
disjoint across the different parameters by testing the squared projection radius. -/
theorem projection_card {ι : Type*} (W : Finset ι) (F : ι → Finset Plane)
    (z : ι → Plane → Plane) (d : ι → ℝ) (m : ℕ) (hm : ∀ j ∈ W, m ≤ (F j).card)
    (hunit : ∀ j ∈ W, ∀ x ∈ F j, 2 * dot (z j x) (z j x) = 1 + d j)
    (hinj : ∀ j ∈ W, d j ≠ -1 → Set.InjOn (z j) ↑(F j)) :
    m * (W.image d).card ≤ (W.biUnion fun j ↦ (F j).image (z j)).card + m := by
  classical
  let R := W.image d
  let Z := W.biUnion fun j ↦ (F j).image (z j)
  let test := fun v : Plane ↦ 2*dot v v - 1
  have per (c) (hc : c ∈ R.erase (-1)) : m ≤ (Z.filter fun v ↦ test v = c).card := by
    obtain ⟨hc, hcR⟩ := Finset.mem_erase.mp hc
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hcR
    refine (hm j hj).trans ?_
    apply Finset.card_le_card_of_injOn (z j) _ (hinj j hj hc)
    intro x hx
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_image_of_mem _ hx⟩, ?_⟩
    dsimp [test]; linarith [hunit j hj x hx]
  have hs := Finset.sum_le_sum per
  rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_card_fiberwise_eq_card_filter] at hs
  have hs' := hs.trans (Finset.card_filter_le Z _)
  have hR : R.card ≤ (R.erase (-1)).card + 1 := by
    by_cases e : (-1:ℝ) ∈ R
    · rw [Finset.card_erase_add_one e]
    · simp [Finset.erase_eq_of_notMem e]
  change m * R.card ≤ Z.card + m
  nlinarith [Nat.mul_le_mul_left m hR]

/-- Fixed absolute factor converting the pinned base estimate to a whole-family
incidence estimate. This deliberately overestimates a square root of an integer. -/
abbrev massConstant : ℕ := 1061208 * 300004^2

/-- All fibers of a coherent Hopf family have unit parameters. `d i j` represents
the dot of their free base poles, and `proj i j` computes projection from the `j`-th
fiber into the chart of the `i`-th. Only one lower bound for the number of base dot
levels and planar point–line partitioning are used here. -/
theorem fixed_family_bound {ι : Type*} (hPP : PartitionBound) (W : Finset ι)
    (F : ι → Finset Plane) (d : ι → ι → ℝ) (proj : ι → ι → Plane → Plane) (S : Finset ℝ)
    {m : ℕ} (h128 : 128 ≤ m) (hm : ∀ j ∈ W, m ≤ (F j).card)
    (hunit : ∀ j ∈ W, ∀ x ∈ F j, dot x x = 1) (hrefl : ∀ i ∈ W, d i i = 1)
    (hnorm : ∀ i ∈ W, ∀ j ∈ W, ∀ x ∈ F j, 2 * dot (proj i j x) (proj i j x) = 1 + d i j)
    (hinj : ∀ i ∈ W, ∀ j ∈ W, d i j ≠ -1 → Set.InjOn (proj i j) ↑(F j))
    (hdot : ∀ i ∈ W, ∀ j ∈ W, ∀ a ∈ F i, ∀ x ∈ F j, dot a (proj i j x) ∈ S)
    (hpin : W.Nonempty → ∃ i ∈ W, W.card^2 ≤ 1061208 * (W.image (d i)).card^3) :
    W.card * m^3 ≤ massConstant * S.card^3 := by
  classical
  rcases W.eq_empty_or_nonempty with e | e
  · simp [e]
  obtain ⟨i, hi, hpin⟩ := hpin e
  let Z := W.biUnion fun j ↦ (F j).image (proj i j)
  let R := W.image (d i)
  have hR : m * R.card ≤ Z.card + m := projection_card W F (proj i) (d i) m hm
    (hnorm i hi) (hinj i hi)
  have ⟨x,hx⟩ : (F i).Nonempty := Finset.card_pos.mp (by have := hm i hi; omega)
  let v := proj i i x
  have hv : v ≠ 0 := by
    intro e
    have h := hnorm i hi i hi x hx
    change 2*dot v v = _ at h
    norm_num [hrefl i hi,e,dot] at h
  have hsmall := card_le_twice_palette (F i) S (hunit i hi) v hv
    (fun a ha ↦ hdot i hi i hi a ha x hx)
  have hZ := planar_dot_bound hPP (F i) Z S (h128.trans (hm i hi)) (hunit i hi) hsmall (by
    intro a ha z hz
    obtain ⟨j, hj, h⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
    exact hdot i hi j hj a ha p hp)
  have hS : m ≤ 2*S.card := (hm i hi).trans hsmall
  have hRR : m^2 * R.card ≤ 300004 * S.card^2 := by
    calc m^2 * R.card = m * (m*R.card) := by ring
         _ ≤ m * (Z.card+m) := by gcongr
         _ = m*Z.card + m^2 := by ring
         _ ≤ 300000*S.card^2 + (2*S.card)^2 := by
           exact add_le_add ((Nat.mul_le_mul_right _ (hm i hi)).trans hZ) (Nat.pow_le_pow_left hS _)
         _ = _ := by ring
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (Nat.zero_le _)
  calc (W.card*m^3)^2 = m^6 * W.card^2 := by ring
       _ ≤ m^6 * (1061208*R.card^3) := by gcongr
       _ = 1061208 * (m^2*R.card)^3 := by ring
       _ ≤ 1061208 * (300004*S.card^2)^3 := by gcongr
       _ ≤ (massConstant*S.card^3)^2 := by unfold massConstant; ring_nf; gcongr; decide

/-- A hereditary cubic cardinality tail implies a quadratic bound on the total mass
in all large fibers, not just a single dyadic richness bin. -/
theorem heavy_mass_of_cubic_tail {ι : Type*} (W : Finset ι) (w : ι → ℕ) {M C : ℕ}
    (hM : 0 < M) (hcount : ∀ t ≥ M, (W.filter fun i ↦ t ≤ w i).card * t^3 ≤ C) :
    M^2 * (∑ i ∈ W with M ≤ w i, w i) ≤ 4*C := by
  classical
  let G (m : ℕ) := W.filter fun i ↦ m ≤ w i
  have aux (k m) (hk : ∀ i ∈ W, w i < m * 2^k) (hm : M ≤ m) :
      m^2 * (∑ i ∈ G m, w i) ≤ 4*C := by
    induction k generalizing m with
    | zero =>
      have e : G m = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr; intro i hi
        obtain ⟨hW,hp⟩ := Finset.mem_filter.mp hi
        have := hk _ hW; omega
      simp [e]
    | succ k ih =>
      have sub : G (2*m) ⊆ G m := by
        intro i hi
        obtain ⟨hW, hw⟩ := Finset.mem_filter.mp hi
        exact Finset.mem_filter.mpr ⟨hW, by omega⟩
      have hk' : ∀ i ∈ W, w i < (2*m)*2^k := by
        intro i hi
        calc w i < m * 2^(k+1) := hk i hi
             _ = (2*m)*2^k := by rw [pow_succ]; ring
      have hlarge := ih (2*m) hk' (by omega)
      have hlo := hcount m hm
      change (G m).card * m^3 ≤ C at hlo
      have hlight : (∑ i ∈ G m \ G (2*m), w i) ≤ (G m).card * (2*m) := by
        calc (∑ i ∈ G m \ G (2*m), w i) ≤ ∑ _ ∈ G m \ G (2*m), 2*m := by
               apply Finset.sum_le_sum; intro i hi
               obtain ⟨hi,hno⟩ := Finset.mem_sdiff.mp hi
               have hW := (Finset.mem_filter.mp hi).1
               by_contra! e; exact hno (Finset.mem_filter.mpr ⟨hW,e.le⟩)
             _ ≤ (G m).card * (2*m) := by
               simp only [Finset.sum_const, nsmul_eq_mul]
               exact Nat.mul_le_mul_right _ (Finset.card_mono (Finset.sdiff_subset))
      have hdecomp := Finset.sum_sdiff sub (f := w)
      rw [← hdecomp]
      nlinarith [Nat.mul_le_mul_left (m^2) hlight]
  apply aux (W.sum w + 1) M _ le_rfl
  intro i hi
  have hw := Finset.single_le_sum (f := w) (fun _ _ ↦ Nat.zero_le _) hi
  have hp := Nat.lt_two_pow_self (n := W.sum w+1)
  have hh := Nat.mul_le_mul_right (2^(W.sum w+1)) (by omega : 1 ≤ M)
  exact (hw.trans_lt ((Nat.lt_succ_self _).trans hp)).trans_le (by simpa only [one_mul] using hh)

end Erdos1083.HopfFiberMass
