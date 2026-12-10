import Submission.SCBounds
import Submission.SCSeparator

/-! # One step of the vertex-cover exponent iteration

The reduction and the deletion of long cycles each spend only a linear amount
of the budget. The surviving graph can be localized to supports with few marked
vertices, so that the old power bound on each support becomes a linear charge
per marked vertex there.
-/

namespace EG.SC

variable {V : Type*} [DecidableEq V]

private theorem card_le_verts_mul_cover {E : Finset (Sym2 V)} {Y : Finset V}
    (hc : cover E Y) : E.card ≤ (verts E).card * Y.card := by
  have h : E ⊆ (verts E ×ˢ Y).image (fun p : V × V ↦ s(p.1,p.2)) := by
    intro edge hedge
    obtain ⟨y, hy, hye⟩ := hc edge hedge
    obtain ⟨x, hxy⟩ := Sym2.mem_iff_exists.mp hye
    rw [Sym2.eq_swap (a := y) (b := x)] at hxy
    subst edge
    have hx : x ∈ verts E := Finset.mem_biUnion.mpr
      ⟨s(x,y), hedge, Sym2.mem_toFinset.mpr (Sym2.mem_mk_left x y)⟩
    exact Finset.mem_image.mpr ⟨(x,y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩
  exact (Finset.card_le_card h).trans (Finset.card_image_le.trans_eq (Finset.card_product ..))

private theorem cost_split {E F : Finset (Sym2 V)} (h : F ⊆ E) :
    cost E ≤ cost F + cost (E \ F) := calc
  cost E = cost (F ∪ (E \ F)) := congrArg cost (Finset.union_sdiff_of_subset h).symm
  _ ≤ _ := cost_union_le Finset.disjoint_sdiff

/-- On a small marked support the nonlinear cost has a uniform price per mark.
This estimate includes supports with no marks and the exponent `e = 0`. -/
private theorem local_power {m q : ℕ} {e : ℝ} (hm : m ≤ 3*q) (he : 0 ≤ e) :
    (m : ℝ) ^ (1 + e) ≤ (3 * (q : ℝ)) ^ e * m := by
  have hm' : (m : ℝ) ≤ 3 * (q : ℝ) := by exact_mod_cast hm
  rw [Real.rpow_one_add' (Nat.cast_nonneg m) (by linarith), mul_comm (m : ℝ)]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (Nat.cast_nonneg m) hm' he)
    (Nat.cast_nonneg m)

/-- With `L` the rounded reduction scale and `q = L+1`, the price per mark
contributes at most the new power of the global cover size. -/
private theorem cutoff_charge {t a e : ℝ} (ht : 1 ≤ t) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (he : 0 ≤ e) :
    (3 * ((⌈(1 + t)^a⌉₊ + 1 : ℕ) : ℝ))^e * t ≤ 18^e * t^(1 + a*e) := by
  have ht₀ : 0 ≤ t := zero_le_one.trans ht
  have hscale : (1 + t)^a ≤ 2 * t^a := calc
    (1 + t)^a ≤ (2 * t)^a := Real.rpow_le_rpow (by linarith) (by linarith) ha
    _ = (2 : ℝ)^a * t^a := Real.mul_rpow (by norm_num) ht₀
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num) ha')
      (Real.rpow_nonneg ht₀ a)
  have hround := Nat.ceil_lt_add_one (show 0 ≤ (1 + t)^a by positivity)
  have htpow := Real.one_le_rpow ht ha
  have hq : ((⌈(1 + t)^a⌉₊ + 1 : ℕ) : ℝ) ≤ 6 * t^a := by push_cast; linarith
  have h3q : 3 * ((⌈(1 + t)^a⌉₊ + 1 : ℕ) : ℝ) ≤ 18 * t^a := by linarith only [hq]
  calc
    _ ≤ (18 * t^a)^e * t := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (by positivity) h3q he) ht₀
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : 0 ≤ (18 : ℝ)) (Real.rpow_nonneg ht₀ a),
        ← Real.rpow_mul ht₀, Real.rpow_one_add' ht₀ (by positivity : 1 + a*e ≠ 0)]
      ring

/-- A reduction at density power `a`, followed by peeling and weighted
localization, contracts the excess cover exponent from `e` to `a*e`. -/
theorem budget_step {V : Type*} [DecidableEq V] {C : ℕ} {a e : ℝ}
    (hr : Reduces V C a) (hp : Peels V) (ha : 0 < a) (ha' : a < 1) (he : 0 ≤ e)
    (hbudget : Budget V e) : Budget V (a*e) := by
  classical
  obtain ⟨A, hA, hB⟩ := hbudget
  let K := max (3 * (C : ℝ) + 2*A) (2*A*18^e)
  have hK : 0 ≤ K := (show 0 ≤ 3 * (C : ℝ) + 2*A by positivity).trans (le_max_left ..)
  refine ⟨K, hK, ?_⟩
  intro E Y hs hc
  let X := verts E
  let n := X.card
  let t := Y.card
  change (cost E : ℝ) ≤ K * ((n : ℝ) + (t : ℝ)^(1 + a*e))
  have hcnt : E.card ≤ n*t := card_le_verts_mul_cover hc
  by_cases hz : t = 0
  · have hzero : cost E = 0 := Nat.eq_zero_of_le_zero (by simpa [hz] using (cost_le_card E).trans hcnt)
    rw [hzero, Nat.cast_zero]
    exact mul_nonneg hK (add_nonneg (Nat.cast_nonneg n) (Real.rpow_nonneg (Nat.cast_nonneg t) _))
  have ht : (1 : ℝ) ≤ t := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
  obtain ⟨F, hFE, hred, hcard⟩ := hr E n t hs le_rfl hcnt
  let L := ⌈(1 + (t : ℝ))^a⌉₊
  let q := L + 1
  have hL : 0 < L := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by positivity) _)
  obtain ⟨H, hHF, hpeel, hcirc⟩ := hp F L hL
  have hpaid : (cost (F \ H) : ℝ) ≤ 2 * (C : ℝ) * n := by
    apply le_of_mul_le_mul_right (a := (L : ℝ)) _ (Nat.cast_pos.mpr hL)
    calc
      (cost (F \ H) : ℝ) * L ≤ 2 * (F.card : ℝ) := by exact_mod_cast hpeel
      _ ≤ 2 * ((C : ℝ) * n * (1 + (t : ℝ))^a) := mul_le_mul_of_nonneg_left hcard (by norm_num)
      _ ≤ 2 * ((C : ℝ) * n * L) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)) (by norm_num)
      _ = _ := by ring
  have hHE : H ⊆ E := hHF.trans hFE
  have hHX : verts H ⊆ X := Finset.biUnion_subset_biUnion_of_subset_left _ hHE
  let b := A * (3 * (q : ℝ))^e
  have hb : 0 ≤ b := mul_nonneg hA (Real.rpow_nonneg (by positivity) _)
  have hH := weighted_factor H X Y L q A b hHX le_rfl hA hb hcirc (by
    intro D hD Z _ hZ hm
    have hDE : D ⊆ E := hD.trans hHE
    have hsimple : simple D := fun x hx ↦ hs x (hDE hx)
    have hcover : cover D (Z ∩ Y) := by
      intro edge hedge
      obtain ⟨y, hy, hye⟩ := hc edge (hDE hedge)
      have hyZ : y ∈ Z := hZ (Finset.mem_biUnion.mpr ⟨edge, hedge, Sym2.mem_toFinset.mpr hye⟩)
      exact ⟨y, Finset.mem_inter.mpr ⟨hyZ, hy⟩, hye⟩
    have hn : ((verts D).card : ℝ) ≤ Z.card := by exact_mod_cast Finset.card_le_card hZ
    calc
      (cost D : ℝ) ≤ _ := hB D (Z ∩ Y) hsimple hcover
      _ ≤ A * (Z.card + (3 * (q : ℝ))^e * (Z ∩ Y).card) :=
        mul_le_mul_of_nonneg_left (add_le_add hn (local_power hm he)) hA
      _ = _ := by dsimp only [b]; ring)
  have hXY : ((X ∩ Y).card : ℝ) ≤ t := by
    exact_mod_cast Finset.card_le_card (Finset.inter_subset_right : X ∩ Y ⊆ Y)
  have hmarked : (3 * (q : ℝ))^e * (t : ℝ) ≤ 18^e * (t : ℝ)^(1 + a*e) :=
    cutoff_charge ht ha.le ha'.le he
  have hHcost : (cost H : ℝ) ≤ 2*A*(n : ℝ) + (2*A*18^e) * (t : ℝ)^(1 + a*e) := calc
    _ ≤ _ := hH
    _ ≤ 2*A*(n : ℝ) + 2*b*(t : ℝ) := add_le_add_right (mul_le_mul_of_nonneg_left hXY (by positivity)) _
    _ = 2*A*(n : ℝ) + (2*A)*((3 * (q : ℝ))^e * t) := by dsimp only [b]; ring
    _ ≤ 2*A*(n : ℝ) + (2*A)*(18^e * (t : ℝ)^(1 + a*e)) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hmarked (by positivity)) _
    _ = _ := by ring
  have hE_split : (cost E : ℝ) ≤ (cost F : ℝ) + (cost (E \ F) : ℝ) := by
    exact_mod_cast cost_split hFE
  have hF_split : (cost F : ℝ) ≤ (cost H : ℝ) + (cost (F \ H) : ℝ) := by
    exact_mod_cast cost_split hHF
  have hred' : (cost (E \ F) : ℝ) ≤ (C : ℝ) * n := by exact_mod_cast hred
  calc
    (cost E : ℝ) ≤ (cost H : ℝ) + (cost (F \ H) : ℝ) + (cost (E \ F) : ℝ) :=
      hE_split.trans (add_le_add_left hF_split _)
    _ ≤ (2*A*(n : ℝ) + (2*A*18^e) * (t : ℝ)^(1 + a*e)) + 2*(C : ℝ)*n + (C : ℝ)*n :=
      add_le_add (add_le_add hHcost hpaid) hred'
    _ = (3*(C : ℝ) + 2*A)*(n : ℝ) + (2*A*18^e) * (t : ℝ)^(1 + a*e) := by ring
    _ ≤ K * (n : ℝ) + K * (t : ℝ)^(1 + a*e) := add_le_add
      (mul_le_mul_of_nonneg_right (le_max_left ..) (Nat.cast_nonneg n))
      (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg (Nat.cast_nonneg t) _))
    _ = _ := (mul_add ..).symm

end EG.SC
