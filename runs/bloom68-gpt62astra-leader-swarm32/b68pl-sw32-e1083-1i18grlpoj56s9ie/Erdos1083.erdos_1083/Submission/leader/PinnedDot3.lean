import FormalConjecturesUtil

/-! # Dot-product palettes pinned at a point of a 2-sphere

For a fixed endpoint `y`, the other endpoints `z` have distinct projective
normals `y-z`: a line through a sphere point has at most one further intersection.
A common generic projective chart turns the great-circle incidences into planar
point-line incidences. Counting once for each `y`, then Cauchy–Schwarz at a pin,
gives a pinned bound from any planar finite incidence bound.
-/

namespace Erdos1083.PinnedDot3
open Finset Polynomial

abbrev Vec := Fin 3 → ℝ
abbrev Pt := ℝ × ℝ

def dot (x y : Vec) : ℝ := x 0 * y 0 + x 1 * y 1 + x 2 * y 2

private def pF (t : ℝ) (x : Vec) : Vec :=
  ![x 0 + t^3*x 1, x 1, t^2*x 0 + t*x 1 + x 2]
private def lF (t : ℝ) (v : Vec) : Vec :=
  ![-(v 0-t^2*v 2), -v 2, v 1-t*v 2-t^3*(v 0-t^2*v 2)]
private noncomputable def proj (v : Vec) : Pt := (v 0/v 2, v 1/v 2)

private lemma proj_eq {v w : Vec} (hv : v 2 ≠ 0) (hw : w 2 ≠ 0)
    (h : proj v = proj w) : v = (v 2/w 2) • w := by
  have ha := congrArg Prod.fst h
  have hb := congrArg Prod.snd h
  change v 0 / v 2 = w 0 / w 2 at ha
  change v 1 / v 2 = w 1 / w 2 at hb
  have h0 := (div_eq_div_iff hv hw).mp ha
  have h1 := (div_eq_div_iff hv hw).mp hb
  funext i
  fin_cases i <;> simp only [Pi.smul_apply, smul_eq_mul]
  · change v 0 = v 2 / w 2 * w 0
    field_simp [hw]; linear_combination h0
  · change v 1 = v 2 / w 2 * w 1
    field_simp [hw]; linear_combination h1
  · change v 2 = v 2 / w 2 * w 2
    field_simp

private lemma pF_inv {t k : ℝ} {x x' : Vec} (h : pF t x = k • pF t x') : x = k • x' := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [pF] at h0 h1 h2
  funext i
  fin_cases i <;> simp only [Pi.smul_apply, smul_eq_mul]
  · change x 0 = k*x' 0
    linear_combination h0 - t^3 * h1
  · exact h1
  · change x 2 = k*x' 2
    linear_combination h2 - t^2 * h0 + (t^5-t)*h1

private lemma lF_inv {t k : ℝ} {x x' : Vec} (h : lF t x = k • lF t x') : x = k • x' := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  change -(x 0 - t^2*x 2) = k * (-(x' 0 - t^2*x' 2)) at h0
  change -x 2 = k * (-x' 2) at h1
  change x 1 - t*x 2 - t^3*(x 0 - t^2*x 2) = k * (x' 1 - t*x' 2 - t^3*(x' 0-t^2*x' 2)) at h2
  funext i
  fin_cases i <;> simp only [Pi.smul_apply, smul_eq_mul]
  · change x 0 = k*x' 0
    linear_combination -h0 - t^2*h1
  · change x 1 = k*x' 1
    linear_combination h2 - t^3*h0 - t*h1
  · change x 2 = k*x' 2
    linear_combination -h1

private lemma proj_inc {t : ℝ} {x v : Vec} (hp : pF t x 2 ≠0) (hl : lF t v 2 ≠0)
    (hh : dot x v = 0) : (proj (pF t x)).2 =
      (proj (lF t v)).1 * (proj (pF t x)).1 + (proj (lF t v)).2 := by
  change (pF t x 1)/(pF t x 2) = (lF t v 0)/(lF t v 2)*((pF t x 0)/(pF t x 2)) + (lF t v 1)/(lF t v 2)
  field_simp [hp,hl]
  simp [pF,lF]
  unfold dot at hh
  linear_combination hh

private lemma ppoly_ne {v : Vec} (hv : v ≠ 0) :
    monomial 2 (v 0) + monomial 1 (v 1) + monomial 0 (v 2) ≠ 0 := by
  intro h
  apply hv
  funext i
  fin_cases i
  · simpa [coeff_monomial] using congrArg (fun F : ℝ[X] ↦ F.coeff 2) h
  · simpa [coeff_monomial] using congrArg (fun F : ℝ[X] ↦ F.coeff 1) h
  · simpa [coeff_monomial] using congrArg (fun F : ℝ[X] ↦ F.coeff 0) h

private lemma lpoly_ne {v : Vec} (hv : v ≠ 0) :
    monomial 0 (v 1) - monomial 1 (v 2) - monomial 3 (v 0) + monomial 5 (v 2) ≠ 0 := by
  intro h
  apply hv
  funext i
  fin_cases i
  · simpa [coeff_monomial] using congrArg (fun F : ℝ[X] ↦ F.coeff 3) h
  · simpa [coeff_monomial] using congrArg (fun F : ℝ[X] ↦ F.coeff 0) h
  · simpa [coeff_monomial] using congrArg (fun F : ℝ[X] ↦ F.coeff 5) h

private lemma exists_frame (P N : Finset Vec) (hP : ∀x∈P, x ≠ 0) (hN : ∀v∈N, v ≠ 0) :
    ∃ t : ℝ, (∀ x ∈ P, pF t x 2 ≠ 0) ∧ ∀ v ∈ N, lF t v 2 ≠ 0 := by
  classical
  let p (v : Vec) : ℝ[X] := monomial 2 (v 0) + monomial 1 (v 1) + monomial 0 (v 2)
  let l (v : Vec) : ℝ[X] := monomial 0 (v 1) - monomial 1 (v 2) - monomial 3 (v 0) + monomial 5 (v 2)
  obtain ⟨t,ht⟩ := ((P.biUnion (fun x ↦ (p x).roots.toFinset)) ∪ N.biUnion (fun v ↦ (l v).roots.toFinset)).exists_notMem
  refine ⟨t, ?_, ?_⟩
  · intro x hx h
    apply ht
    apply mem_union_left
    apply mem_biUnion.mpr ⟨x,hx,?_⟩
    rw [Multiset.mem_toFinset, mem_roots (ppoly_ne (hP x hx))]
    simpa [p, IsRoot, pF, eval_monomial, mul_comm] using h
  · intro v hv h
    apply ht
    apply mem_union_right
    apply mem_biUnion.mpr ⟨v,hv,?_⟩
    rw [Multiset.mem_toFinset, mem_roots (lpoly_ne (hN v hv))]
    simp [IsRoot,eval_monomial]
    simp [lF] at h
    linear_combination h

/-- Number of planar point-line incidences, line `(m,c)` meaning `y=m*x+c`. -/
noncomputable def graphCount (P L : Finset Pt) : ℕ :=
  ((P ×ˢ L).filter (fun e => e.1.2 = e.2.1 * e.1.1 + e.2.2)).card

/-- Orthogonality on unit vectors `P` and nonparallel nonzero normals `N` reduces to one
planar incidence problem. Antipodal points cost a factor of at most 2. -/
theorem projective_incidences (P N : Finset Vec) (unit : ∀ x ∈ P, dot x x = 1)
    (hn : ∀ v ∈ N, v ≠ 0) (hr : ∀ v ∈ N, ∀ w ∈ N, ∀ k : ℝ, v = k • w → v = w) :
    ∃ A B : Finset Pt, A.card ≤ P.card ∧ B.card ≤ N.card ∧
      ((P ×ˢ N).filter (fun e => dot e.1 e.2 = 0)).card ≤ 2 * graphCount A B := by
  classical
  have hp0 (x) (hx : x∈P) : x ≠ 0 := by intro hz; simpa [hz, dot] using unit x hx
  obtain ⟨t,hp,hl⟩ := exists_frame P N hp0 hn
  let a x := proj (pF t x); let b v := proj (lF t v)
  let A := P.image a; let B := N.image b
  let Inc := ((A ×ˢ B).filter (fun e => e.1.2 = e.2.1 * e.1.1 + e.2.2))
  refine ⟨A,B,card_image_le,card_image_le,?_⟩
  change _ ≤ 2 * Inc.card
  rw [mul_comm, ← Fintype.card_bool, ← card_univ, ← card_product]
  let φ (e : Vec × Vec) := ((a e.1,b e.2),decide (0 < pF t e.1 2))
  apply Finset.card_le_card_of_injOn φ
  · rintro ⟨x,v⟩ h
    simp only [Finset.mem_coe,mem_filter,mem_product] at h
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem a h.1.1,
      mem_image_of_mem b h.1.2⟩, proj_inc (hp x h.1.1) (hl v h.1.2) h.2⟩, mem_univ _⟩
  · rintro ⟨x,v⟩ h ⟨y,w⟩ h' he
    simp only [Finset.mem_coe,mem_filter,mem_product] at h h'
    have hx : a x = a y := congrArg (fun s => s.1.1) he
    have hv : b v = b w := congrArg (fun s => s.1.2) he
    have hs : (0 < pF t x 2) ↔ (0 < pF t y 2) := by
      have hh : decide (0 < pF t x 2) = decide (0 < pF t y 2) := congrArg Prod.snd he
      simpa using hh
    let k := pF t x 2 / pF t y 2
    have hk : 0 < k := by
      rcases lt_or_gt_of_ne (hp x h.1.1) with hneg|hpos
      · exact div_pos_of_neg_of_neg hneg (lt_of_le_of_ne (le_of_not_gt (hs.not.mp (not_lt_of_ge hneg.le))) (hp y h'.1.1))
      · exact div_pos hpos (hs.mp hpos)
    have hx' : x = k • y := pF_inv (proj_eq (hp x h.1.1) (hp y h'.1.1) hx)
    have hv' := lF_inv (proj_eq (hl v h.1.2) (hl w h'.1.2) hv)
    have hsqr : k^2 = 1 := calc
      _ = k^2 * dot y y := by rw [unit y h'.1.1,mul_one]
      _ = dot (k • y) (k • y) := by simp [dot]; ring
      _ = 1 := hx' ▸ unit x h.1.1
    have h1 : k = 1 := by nlinarith
    exact Prod.ext (by simpa [h1] using hx') (hr _ h.1.2 _ h'.1.2 _ hv')

private lemma dot_sub_self (v w : Vec) : dot (v-w) (v-w) = dot v v - 2*dot v w + dot w w := by
  simp [dot]; ring

private lemma selfdot_pos {v : Vec} (hv : v ≠0) : 0 < dot v v := by
  by_contra! h
  apply hv
  unfold dot at h
  funext i
  fin_cases i
  · change v 0 = 0
    nlinarith [sq_nonneg (v 0),sq_nonneg (v 1),sq_nonneg (v 2)]
  · change v 1 = 0
    nlinarith [sq_nonneg (v 0),sq_nonneg (v 1),sq_nonneg (v 2)]
  · change v 2 = 0
    nlinarith [sq_nonneg (v 0),sq_nonneg (v 1),sq_nonneg (v 2)]

private lemma dot_smul (v w : Vec) (k : ℝ) : dot v (k • w) = k*dot v w := by simp [dot]; ring
private lemma selfdot_smul (v : Vec) (k : ℝ) : dot (k • v) (k • v) = k^2*dot v v := by
  simp [dot]; ring

private lemma normals_unique {y z z' : Vec} (hy : dot y y = 1) (hz : dot z z = 1)
    (hz' : dot z' z' = 1) (hne : z ≠ y) (hne' : z' ≠ y) {k : ℝ}
    (h : y-z = k • (y-z')) : z=z' := by
  let v := y-z'
  have hv : v ≠ 0 := sub_ne_zero.mpr hne'.symm
  have hvp := selfdot_pos hv
  have h0 : k ≠ 0 := by
    rintro rfl
    rw [zero_smul] at h
    exact hne.symm (sub_eq_zero.mp h)
  have he1 : dot (y-v) (y-v)=1 := by simpa [v] using hz'
  have he2 : dot (y-(k • v)) (y-(k • v)) = 1 := by
    change dot (y-k • (y-z')) (y-k • (y-z')) = _
    simpa [← h] using hz
  rw [dot_sub_self,hy] at he1
  rw [dot_sub_self,hy,dot_smul,selfdot_smul] at he2
  have he3 : k*(k-1)*dot v v=0 := by linear_combination he2 - k*he1
  have hk1 : k = 1 := by
    rcases mul_eq_zero.mp ((mul_eq_zero.mp he3).resolve_right hvp.ne') with h'|h'
    · contradiction
    · linarith
  exact sub_right_inj.mp (by simpa [hk1] using h : y-z = y-z')

/-- A uniform bound for planar point-line incidences on two input sets of size at most `m`.
This can be instantiated, for example, by the Szemerédi–Trotter theorem at equal sizes. -/
def PlanarBound (m B : ℕ) : Prop := ∀ P L : Finset Pt, P.card ≤ m → L.card ≤ m → graphCount P L ≤ B

/-- Ordered isosceles pairs `w,z` testing a fixed site `y` (including `z=y`). -/
noncomputable def siteColls (W : Finset Vec) (y : Vec) : ℕ :=
  ((W ×ˢ W).filter fun p => dot p.1 y = dot p.1 p.2).card

open Classical in
/-- Reduction of the fixed-site isosceles pair count to unweighted planar ST. -/
theorem siteColls_le {W : Finset Vec} (unit : ∀ x ∈ W, dot x x = 1)
    {y : Vec} (hy : y ∈ W) {B : ℕ} (hB : PlanarBound W.card B) :
    siteColls W y ≤ W.card + 2*B := by
  classical
  let N := (W.erase y).image (y - ·)
  have hn : ∀v∈N, v ≠0 := by
    intro v hv
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
    exact sub_ne_zero.mpr (ne_of_mem_erase hz).symm
  have hr : ∀v∈N, ∀w∈N, ∀k:ℝ, v=k • w → v=w := by
    intro v hv w hw k hh
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
    obtain ⟨z',hz',rfl⟩ := mem_image.mp hw
    have eq := normals_unique (unit _ hy) (unit _ (mem_of_mem_erase hz))
      (unit _ (mem_of_mem_erase hz')) (ne_of_mem_erase hz) (ne_of_mem_erase hz') hh
    simp [eq]
  obtain ⟨A, L, h1,h2,hinc⟩ := projective_incidences W N unit hn hr
  have hcap : L.card ≤ W.card := h2.trans (card_image_le.trans (card_le_card (erase_subset _ _)))
  let M := (W ×ˢ W).filter fun p => dot p.1 y = dot p.1 p.2
  have hsame : (M.filter (fun p => p.2 = y)).card ≤ W.card := by
    apply card_le_card_of_injOn Prod.fst
    · rintro ⟨x,z⟩ hx
      simp [M] at hx; exact hx.1.1.1
    · rintro ⟨x,z⟩ hx ⟨x',z'⟩ hx' he
      simp only [mem_coe,mem_filter] at hx hx'
      exact Prod.ext he (hx.2.trans hx'.2.symm)
  have hdiff : (M.filter (fun p => p.2 ≠ y)).card ≤
      ((W×ˢN).filter (fun e => dot e.1 e.2=0)).card := by
    apply card_le_card_of_injOn (fun p : Vec × Vec => (p.1, y-p.2))
    · rintro ⟨x,z⟩ hx
      simp only [M,mem_coe,mem_filter,mem_product] at hx
      apply mem_filter.mpr
      refine ⟨mem_product.mpr ⟨hx.1.1.1, mem_image_of_mem _ (mem_erase.mpr ⟨hx.2,hx.1.1.2⟩)⟩, ?_⟩
      change dot x (y-z) = _
      have hh := hx.1.2
      change dot x y = dot x z at hh
      simp [dot] at *
      linear_combination hh
    · rintro ⟨x,z⟩ _ ⟨x',z'⟩ _ he
      have ha : x = x' := congrArg (Prod.fst : Vec × Vec → Vec) he
      have hb : y-z = y-z' := congrArg (Prod.snd : Vec × Vec → Vec) he
      exact Prod.ext ha (sub_right_inj.mp hb)
  change M.card ≤ _
  rw [← M.card_filter_add_card_filter_not (fun p => p.2=y)]
  exact Nat.add_le_add hsame (hdiff.trans (hinc.trans (Nat.mul_le_mul_left _ (hB A L h1 hcap))))

/-- Number of ordered collisions in an arbitrary finite map. -/
noncomputable def colls {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → β) : ℕ :=
  ((s ×ˢ s).filter (fun p => f p.1 = f p.2)).card

private lemma cauchy_colls {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → β) :
    s.card^2 ≤ (s.image f).card * colls s f := by
  classical
  let T := s.image f
  let mass c := (s.filter (fun a => f a = c)).card
  have ht (a) (ha : a ∈ s) : f a ∈ T := mem_image_of_mem _ ha
  have hsum : ∑ c ∈ T, mass c = s.card := by
    dsimp only [mass]
    rw [sum_card_fiberwise_eq_card_filter,filter_eq_self.mpr ht]
  have hs : ∑ c ∈ T, mass c ^ 2 = colls s f := calc
    _ = ∑ c∈T, ∑ a∈s with f a = c, mass (f a) := by
      apply sum_congr rfl
      intro c _
      rw [sum_congr rfl (g := fun _ => mass c) (by
        intro i hi; rw [(mem_filter.mp hi).2])]
      simp [pow_two, mass]
    _ = ∑ a∈s, mass (f a) := sum_fiberwise_of_maps_to ht _
    _ = _ := by
      simp only [colls,card_filter,sum_product,mass]
      apply sum_congr rfl; intro a _; apply sum_congr rfl; intro b _
      simp [eq_comm]
  have q := sq_sum_le_card_mul_sum_sq (s := T) (f := mass)
  simpa [hsum,hs,T] using q

private lemma sum_colls {W : Finset Vec} :
    ∑ w ∈ W, colls W (dot w) = ∑ y ∈ W, siteColls W y := by
  classical
  simp only [colls,siteColls,card_filter,sum_product]
  rw [sum_comm]

/-- Pinned dot-product bound in a form avoiding rounding and fractional powers. -/
theorem exists_pin {W : Finset Vec} (hW : W.Nonempty) (unit : ∀ x ∈ W, dot x x = 1)
    {B : ℕ} (hB : PlanarBound W.card B) :
    ∃ w∈W, W.card^2 ≤ (W.image (dot w)).card * (W.card + 2*B) := by
  classical
  obtain ⟨w, hw, hw'⟩ := Finset.exists_le_of_sum_le (f := fun w => colls W (dot w))
    (g := fun _ => W.card + 2*B) hW (by
      rw [sum_colls]; exact sum_le_sum (fun _ hy => siteColls_le unit hy hB))
  exact ⟨w,hw,(cauchy_colls W _).trans (Nat.mul_le_mul_left _ hw')⟩

/-- With the equal-size Szemerédi–Trotter exponent, some pin sees Ω(n^(2/3)) dot products,
with a completely explicit constant transfer. -/
theorem exists_pin_cube {W : Finset Vec} (hW : W.Nonempty) (unit : ∀ x ∈ W, dot x x = 1)
    {B C : ℕ} (hB : PlanarBound W.card B) (hm : W.card ≤ B) (hst : B^3 ≤ C*W.card^4) :
    ∃ w∈W, W.card^2 ≤ 27*C*(W.image (dot w)).card^3 := by
  classical
  obtain ⟨w,hw,h⟩ := exists_pin hW unit hB
  let d := (W.image (dot w)).card
  have h' : W.card^2 ≤ d*(3*B) := h.trans (Nat.mul_le_mul_left _ (by omega))
  have hs : W.card^4 * W.card^2 ≤ W.card^4*(27*C*d^3) := calc
    _ = (W.card^2)^3 := by ring
    _ ≤ (d*(3*B))^3 := Nat.pow_le_pow_left h' _
    _ = (27*d^3)*B^3 := by ring
    _ ≤ (27*d^3)*(C*W.card^4) := Nat.mul_le_mul_left _ hst
    _ = W.card^4*(27*C*d^3) := by ring
  refine ⟨w,hw,?_⟩
  exact Nat.le_of_mul_le_mul_left hs (pow_pos (card_pos.mpr hW) _)

end Erdos1083.PinnedDot3
