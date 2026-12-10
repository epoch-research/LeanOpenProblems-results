import Submission.DistanceEstimateImports
import Submission.HopfClassInterface
import Submission.PhysicalRows
import Submission.GnomonicLineCap

/-! # Spherical3 Line Eventual and its supporting estimates -/

section File_PinnedDot3
/-  # Dot-product palettes pinned at a point of a 2-sphere -/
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
noncomputable def graphCount (P L : Finset Pt) : ℕ :=
  ((P ×ˢ L).filter (fun e => e.1.2 = e.2.1 * e.1.1 + e.2.2)).card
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
def PlanarBound (m B : ℕ) : Prop := ∀ P L : Finset Pt, P.card ≤ m → L.card ≤ m → graphCount P L ≤ B
noncomputable def siteColls (W : Finset Vec) (y : Vec) : ℕ :=
  ((W ×ˢ W).filter fun p => dot p.1 y = dot p.1 p.2).card
open Classical in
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
theorem exists_pin {W : Finset Vec} (hW : W.Nonempty) (unit : ∀ x ∈ W, dot x x = 1)
    {B : ℕ} (hB : PlanarBound W.card B) :
    ∃ w∈W, W.card^2 ≤ (W.image (dot w)).card * (W.card + 2*B) := by
  classical
  obtain ⟨w, hw, hw'⟩ := Finset.exists_le_of_sum_le (f := fun w => colls W (dot w))
    (g := fun _ => W.card + 2*B) hW (by
      rw [sum_colls]; exact sum_le_sum (fun _ hy => siteColls_le unit hy hB))
  exact ⟨w,hw,(cauchy_colls W _).trans (Nat.mul_le_mul_left _ hw')⟩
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
end File_PinnedDot3

section File_PinnedDot3ST
/-  # Transfer of the planar partition incidence inequality to pinned spherical dot products -/
namespace Erdos1083.PinnedDot3
open Finset
def DyadicLineBound : Prop := ∀ (P : Finset (Fin 2 → ℝ)) (L : Finset Pt) (r : ℕ),
    ∑ l ∈ L, (P.filter (fun p => p 1 = l.1 * p 0 + l.2)).card ≤
    P.card + (24*2^r+1)*L.card + P.card*(P.card/(2^r)^2)
private def coord (p : Pt) : Fin 2 → ℝ := ![p.1,p.2]
private lemma coord_inj : Function.Injective coord := by
  intro p q h
  exact Prod.ext (congrFun h 0) (congrFun h 1)
private lemma graphCount_eq (P L : Finset Pt) : graphCount P L =
    ∑ l∈L, ((P.image coord).filter (fun p => p 1 = l.1 * p 0 + l.2)).card := by
  classical
  rw [graphCount,card_filter,sum_product,sum_comm]
  apply sum_congr rfl; intro l _
  rw [card_filter,sum_image coord_inj.injOn]
  rfl
theorem planarBound_of_dyadic (hst : DyadicLineBound) {m : ℕ} (hm : m ≠ 0) :
    ∃ B ≥ m, PlanarBound m B ∧ B^3 ≤ 34^3 * m^4 := by
  classical
  let r := Nat.log 8 m
  let R := 2^r
  have hpow : R^3 = 8^r := by
    change (2^r)^3 = 8^r
    rw [← pow_mul, mul_comm r 3, pow_mul]; rfl
  have hpowL : R^3 ≤ m := hpow ▸ Nat.pow_log_le_self 8 hm
  have hpowU := Nat.lt_pow_succ_log_self (by decide : 1 < 8) m
  change m < 8^(r+1) at hpowU
  rw [pow_succ, ← hpow] at hpowU
  have hR : 0 < R := Nat.two_pow_pos _
  have hv : m / R^2 ≤ 8*R := Nat.div_le_of_le_mul (by nlinarith [hpowU])
  refine ⟨34*m*R, by nlinarith, ?_, ?_⟩
  · intro P L hp hl
    have h := hst (P.image coord) L r
    rw [← graphCount_eq,card_image_of_injOn coord_inj.injOn] at h
    change graphCount P L ≤ P.card + (24*R+1)*L.card + P.card*(P.card/R^2) at h
    have h' : P.card/R^2 ≤ 8*R := (Nat.div_le_div_right hp).trans hv
    calc graphCount P L ≤ _ := h
         _ ≤ m+(24*R+1)*m + m*(8*R) := by gcongr
         _ ≤ _ := by nlinarith
  · calc (34*m*R)^3 = 34^3 * m^3 * R^3 := by ring
         _ ≤ 34^3 * m^3 * m := Nat.mul_le_mul_left _ hpowL
         _ = _ := by ring
theorem pinned_of_dyadicLineBound (hst : DyadicLineBound) {W : Finset Vec}
    (hW : W.Nonempty) (unit : ∀x∈W, dot x x = 1) :
    ∃ w∈W, W.card^2 ≤ 1061208 * (W.image (dot w)).card^3 := by
  obtain ⟨B, h1, h2,h3⟩ := planarBound_of_dyadic hst (card_ne_zero.mpr hW)
  exact exists_pin_cube hW unit h2 h1 h3
end Erdos1083.PinnedDot3
end File_PinnedDot3ST

section File_CurveCover3
/-  Adaptive complementary cuts covering any finite three-dimensional point -/
namespace Erdos1083.CurveCover3
open Finset MvPolynomial
variable {K σ : Type*} [Field K]
theorem box_vanisher [Fintype σ] (P : Finset (σ → K)) (b : σ → ℕ)
    (h : P.card < ∏ i, (b i + 1)) :
    ∃ p : MvPolynomial σ K, p ≠ 0 ∧ (∀ i, p.degreeOf i ≤ b i) ∧
      ∀ x ∈ P, eval x p = 0 := by
  classical
  let I := (i : σ) → Fin (b i + 1)
  let m : I → σ →₀ ℕ := fun e => Finsupp.equivFunOnFinite.symm (fun i => (e i).val)
  have hminj : Function.Injective m := by
    intro x y he
    funext i
    apply Fin.ext
    exact congrFun (congrArg (fun z : σ →₀ ℕ => Finsupp.equivFunOnFinite z) he) i
  let val : I → P → K := fun e x => eval x.val (monomial (m e) 1)
  have hd : ¬ LinearIndependent K val := by
    intro hi
    have hi' := hi.fintype_card_le_finrank
    simp [I, Fintype.card_pi] at hi'
    omega
  rcases Fintype.not_linearIndependent_iff.mp hd with ⟨c, hc, i, hi⟩
  let p : MvPolynomial σ K := ∑ e, monomial (m e) (c e)
  refine ⟨p, ?_, ?_, ?_⟩
  · intro h0
    have hcc : coeff (m i) p = c i := by
      dsimp [p]
      rw [coeff_sum, Fintype.sum_eq_single i]
      · simp [coeff_monomial]
      · intro j hj
        rw [coeff_monomial, if_neg (hminj.ne hj)]
    rw [h0, coeff_zero] at hcc
    exact hi hcc.symm
  · intro j
    apply (degreeOf_sum_le ..).trans
    apply Finset.sup_le; intro e he
    by_cases hce : c e = 0
    · simp [hce]
    · rw [degreeOf_monomial_eq _ _ hce]
      change ((e j).val : ℕ) ≤ b j
      exact Nat.le_of_lt_succ (e j).isLt
  · intro x hx
    have hxv := congrFun hc (⟨x,hx⟩ : P)
    simpa [p, val, eval_monomial, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hxv
theorem totalDegree_le_sum [Fintype σ] (p : MvPolynomial σ K) :
    p.totalDegree ≤ ∑ i, p.degreeOf i := by
  apply Finset.sup_le; intro m hm
  rw [Finsupp.sum_fintype m _ (by simp)]
  exact sum_le_sum fun i _ => monomial_le_degreeOf i hm
theorem irreducible_cover (p : MvPolynomial σ K) (hp : p ≠ 0) :
    ∃ F : Finset (MvPolynomial σ K),
      (∀ f ∈ F, Irreducible f) ∧ (∑ f ∈ F, f.totalDegree) ≤ p.totalDegree ∧
      ∀ x, eval x p = 0 → ∃ f ∈ F, eval x f = 0 := by
  classical
  induction p using WfDvdMonoid.induction_on_irreducible with
  | zero => exact False.elim (hp rfl)
  | unit p hu =>
    refine ⟨∅, by simp, by simp, ?_⟩
    intro x hx
    exact False.elim ((hu.map (eval x)).ne_zero hx)
  | mul p f hp₀ hf ih =>
    rcases ih hp₀ with ⟨F,hF,hd,hZ⟩
    refine ⟨insert f F, ?_, ?_, ?_⟩
    · intro g hg; rcases mem_insert.mp hg with rfl | hg
      · exact hf
      · exact hF g hg
    · rw [totalDegree_mul_of_isDomain hf.ne_zero hp₀]
      by_cases hfin : f ∈ F
      · rw [insert_eq_of_mem hfin]; omega
      · rw [sum_insert hfin]; omega
    · intro x hx
      rw [map_mul, mul_eq_zero] at hx
      rcases hx with hx | hx
      · exact ⟨f, mem_insert_self .., hx⟩
      · rcases hZ x hx with ⟨g,hg,hgx⟩
        exact ⟨g, mem_insert_of_mem hg, hgx⟩
private theorem positive_degree_of_irreducible {p : MvPolynomial σ K} (hi : Irreducible p) :
    0 < p.totalDegree := by
  by_contra! hh
  have he := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hh)
  have hc : coeff 0 p ≠ 0 := by
    intro h; rw [h, map_zero] at he; exact hi.ne_zero he
  exact hi.not_isUnit (he ▸ (isUnit_iff_ne_zero.mpr hc).map (C (σ := σ)))
theorem complementary_cut (r : ℕ) (hr : 0 < r) (P : Finset (Fin 3 → K))
    (f : MvPolynomial (Fin 3) K) (hf : Irreducible f) (hd : f.totalDegree ≤ 3*r) :
    ∃ g : MvPolynomial (Fin 3) K, g ≠ 0 ∧ ¬ f ∣ g ∧ (∀ x ∈ P, eval x g = 0) ∧
      r * (f.totalDegree * g.totalDegree) ≤ 15 * r^2 * f.totalDegree + 9 * P.card := by
  classical
  obtain ⟨i,_,hmax⟩ := Finset.exists_max_image (univ : Finset (Fin 3))
    (fun i => f.degreeOf i) univ_nonempty
  let w := f.degreeOf i
  have h3 : f.totalDegree ≤ 3 * w := (totalDegree_le_sum f).trans (by
    simpa [w] using univ.sum_le_card_nsmul (fun j => f.degreeOf j) w hmax)
  have hw0 : 0 < w := by have := positive_degree_of_irreducible hf; omega
  have hw : w ≤ 3*r := (degreeOf_le_totalDegree f i).trans hd
  let q := P.card / (r*w)
  have hq₀ : 0 ≤ (q : ℤ) := by positivity
  let b : Fin 3 → ℕ := fun j => if j = i then w-1 else r+q
  have hprod : (∏ j, (b j + 1)) = w*(r+q+1)^2 := by
    have hw' : w-1+1 = w := by omega
    rw [Fin.prod_univ_three]; dsimp only [b]
    fin_cases i <;> simp +decide [hw', pow_two] <;> ring
  have hcard : P.card < ∏ j, (b j + 1) := calc
    _ < (r*w)*(q+1) := Nat.lt_mul_div_succ _ (by positivity)
    _ = w * (r * (q+1)) := by ring
    _ ≤ w*(r+q+1)^2 := by rw [pow_two]; gcongr <;> omega
    _ = _ := hprod.symm
  obtain ⟨g,hg,hdeg,hvan⟩ := box_vanisher P b hcard
  have hn : ¬f ∣ g := by
    rintro ⟨u,rfl⟩
    have hu : u ≠ 0 := by intro h; simp [h] at hg
    have hv := hdeg i
    rw [degreeOf_mul_eq hf.ne_zero hu] at hv
    simp only [b, if_true] at hv
    change w + _ ≤ w-1 at hv
    omega
  have hgt : g.totalDegree ≤ 15*r + 3*q := calc
    g.totalDegree ≤ ∑ j, g.degreeOf j := totalDegree_le_sum g
    _ ≤ ∑ j, b j := sum_le_sum fun j _ => hdeg j
    _ ≤ 3*(w+r+q) := by
      apply le_trans (univ.sum_le_card_nsmul b (w+r+q) ?_) (by simp)
      intro j _; dsimp [b]; split_ifs <;> omega
    _ ≤ _ := by omega
  have hquot : r*w*q ≤ P.card := by simpa [q, mul_comm] using Nat.div_mul_le_self P.card (r*w)
  refine ⟨g,hg,hn,hvan, ?_⟩
  calc
    _ ≤ r * (f.totalDegree * (15*r+3*q)) := by gcongr
    _ = 15 * r^2 * f.totalDegree + 3 * (r * f.totalDegree * q) := by ring
    _ ≤ 15 * r^2 * f.totalDegree + 3 * (r * (3*w) * q) := by gcongr
    _ = 15 * r^2 * f.totalDegree + 9 * (r*w*q) := by ring
    _ ≤ _ := by gcongr
theorem exists_proper_cuts (P : Finset (Fin 3 → K)) (r : ℕ) (hr : 0 < r)
    (hP : P.card ≤ r^3) :
    ∃ (F : Finset (MvPolynomial (Fin 3) K))
      (g : MvPolynomial (Fin 3) K → MvPolynomial (Fin 3) K)
      (bag : MvPolynomial (Fin 3) K → Finset (Fin 3 → K)),
      (∀ f ∈ F, Irreducible f ∧ g f ≠ 0 ∧ ¬ f ∣ g f) ∧
      (∀ f ∈ F, ∀ x ∈ bag f, eval x f = 0 ∧ eval x (g f) = 0) ∧
      (∀ x, x ∈ P ↔ ∃ f ∈ F, x ∈ bag f) ∧
      (∑ f ∈ F, (bag f).card) = P.card ∧
      (∑ f ∈ F, f.totalDegree * (g f).totalDegree) ≤ 54*r^2 := by
  classical
  have hbox : P.card < ∏ _ : Fin 3, (r + 1) := by
    simp only [prod_const, card_univ, Fintype.card_fin]
    nlinarith
  obtain ⟨p,hp,hdeg,hvan⟩ := box_vanisher P (fun _ => r) hbox
  have hd₀ : p.totalDegree ≤ 3 * r := (totalDegree_le_sum p).trans (by
    simpa using univ.sum_le_card_nsmul (fun i => p.degreeOf i) r (fun i _ => hdeg i))
  obtain ⟨F,hF,hdegF,hzeros⟩ := irreducible_cover p hp
  let choose : (Fin 3 → K) → MvPolynomial (Fin 3) K := fun x =>
    if hx : x ∈ P then Classical.choose (hzeros x (hvan x hx)) else 0
  have hchoose x (hx : x ∈ P) : choose x ∈ F ∧ eval x (choose x) = 0 := by
    simpa [choose, hx] using Classical.choose_spec (hzeros x (hvan x hx))
  let bag := fun f => P.filter fun x => choose x = f
  have hsum : (∑ f ∈ F, (bag f).card) = P.card := by
    simpa [bag] using sum_fiberwise_of_maps_to (fun x hx => (hchoose x hx).1) (fun _ => (1 : ℕ))
  have hdf (f) (hf' : f ∈ F) : f.totalDegree ≤ 3 * r :=
    (single_le_sum (f := fun p : MvPolynomial (Fin 3) K => p.totalDegree) (by simp) hf').trans
      (hdegF.trans hd₀)
  let g : MvPolynomial (Fin 3) K → MvPolynomial (Fin 3) K := fun f =>
    if hf : f ∈ F then Classical.choose (complementary_cut r hr (bag f) f (hF f hf) (hdf f hf))
    else 0
  have hg f (hf : f ∈ F) : g f ≠ 0 ∧ ¬f ∣ g f ∧ (∀ x ∈ bag f, eval x (g f) = 0) ∧
      r * (f.totalDegree * (g f).totalDegree) ≤ 15*r^2 * f.totalDegree + 9*(bag f).card := by
    simpa [g, hf] using Classical.choose_spec (complementary_cut r hr (bag f) f (hF f hf) (hdf f hf))
  refine ⟨F,g,bag,fun f hf => ⟨hF f hf, (hg f hf).1, (hg f hf).2.1⟩, ?_, ?_, hsum, ?_⟩
  · intro f hf x hx
    have hxP := (mem_filter.mp hx).1
    have hef : choose x = f := (mem_filter.mp hx).2
    exact ⟨hef ▸ (hchoose x hxP).2, (hg f hf).2.2.1 x hx⟩
  · intro x; constructor
    · intro hx; exact ⟨choose x, (hchoose x hx).1, mem_filter.mpr ⟨hx, rfl⟩⟩
    · rintro ⟨f,_,hx⟩; exact (mem_filter.mp hx).1
  · apply Nat.le_of_mul_le_mul_left (c := r) _ hr
    calc
      _ = ∑ f ∈ F, r * (f.totalDegree * (g f).totalDegree) := by rw [mul_sum]
      _ ≤ ∑ f ∈ F, (15*r^2 * f.totalDegree + 9*(bag f).card) :=
        sum_le_sum fun f hf => (hg f hf).2.2.2
      _ = 15*r^2 * (∑ f ∈ F, f.totalDegree) + 9*P.card := by
        rw [sum_add_distrib, ←mul_sum, ←mul_sum, hsum]
      _ ≤ 15*r^2 * (3*r) + 9*r^3 := by gcongr; exact hdegF.trans hd₀
      _ = _ := by ring
private theorem weight_biUnion_le {α ι : Type*} [DecidableEq ι]
    (A : Finset α) (S : α → Finset ι) (w : ι → ℕ) :
    ∑ i ∈ A.biUnion S, w i ≤ ∑ a ∈ A, ∑ i ∈ S a, w i := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    have hu := sum_union_inter (s₁ := S a) (s₂ := s.biUnion S) (f := w)
    omega
theorem exists_curve_bags {ι : Type*} [Nonempty ι] [DecidableEq K] (deg : ι → ℕ)
    (liesOn : ι → (Fin 3 → K) → Prop) (P : Finset (Fin 3 → K))
    (r : ℕ) (hr : 0 < r) (hP : P.card ≤ r^3)
    (hbezout : ∀ f g : MvPolynomial (Fin 3) K, Irreducible f → g ≠ 0 → ¬ f ∣ g →
      ∃ S : Finset ι, (∑ i ∈ S, deg i) ≤ f.totalDegree * g.totalDegree ∧
        ∀ x ∈ P, eval x f = 0 → eval x g = 0 → ∃ i ∈ S, liesOn i x) :
    ∃ (S : Finset ι) (bag : ι → Finset (Fin 3 → K)),
      (∑ i ∈ S, deg i) ≤ 54*r^2 ∧ (∑ i ∈ S, (bag i).card) = P.card ∧
      P = S.biUnion bag ∧ ∀ i ∈ S, ∀ x ∈ bag i, liesOn i x := by
  classical
  obtain ⟨F,g,pop,hcut,hzero,hcover,_,hdeg⟩ := exists_proper_cuts P r hr hP
  let S : MvPolynomial (Fin 3) K → Finset ι := fun f => if hf : f ∈ F then
    Classical.choose (hbezout f (g f) (hcut f hf).1 (hcut f hf).2.1 (hcut f hf).2.2) else ∅
  have hs f (hf : f ∈ F) :
      (∑ i ∈ S f, deg i) ≤ f.totalDegree * (g f).totalDegree ∧
        ∀ x ∈ P, eval x f = 0 → eval x (g f) = 0 → ∃ i ∈ S f, liesOn i x := by
    simpa [S, hf] using Classical.choose_spec (hbezout f (g f) (hcut f hf).1
      (hcut f hf).2.1 (hcut f hf).2.2)
  let U := F.biUnion S
  have hw x (hx : x ∈ P) : ∃ i ∈ U, liesOn i x := by
    rcases (hcover x).mp hx with ⟨f,hf,hy⟩
    rcases (hs f hf).2 x hx (hzero f hf x hy).1 (hzero f hf x hy).2 with ⟨i,hi,hix⟩
    exact ⟨i, mem_biUnion.mpr ⟨f,hf,hi⟩, hix⟩
  let pick : (Fin 3 → K) → ι := fun x => if hx : x ∈ P then Classical.choose (hw x hx)
    else Classical.ofNonempty
  have hpick x (hx : x ∈ P) : pick x ∈ U ∧ liesOn (pick x) x := by
    simpa [pick,hx] using Classical.choose_spec (hw x hx)
  let bag := fun i => P.filter fun x => pick x = i
  refine ⟨U, bag, (weight_biUnion_le F S deg).trans ((sum_le_sum fun f hf =>
    (hs f hf).1).trans hdeg), ?_, ?_, ?_⟩
  · simpa [bag] using sum_fiberwise_of_maps_to (fun x hx => (hpick x hx).1) (fun _ => (1 : ℕ))
  · ext x; constructor
    · intro hx; exact mem_biUnion.mpr ⟨pick x,(hpick x hx).1, mem_filter.mpr ⟨hx,rfl⟩⟩
    · intro hx; rcases mem_biUnion.mp hx with ⟨_,_,hy⟩; exact (mem_filter.mp hy).1
  · intro i _ x hx
    exact (mem_filter.mp hx).2 ▸ (hpick x (mem_filter.mp hx).1).2
end Erdos1083.CurveCover3
end File_CurveCover3

section File_RadialAggregation
/-  Finite incidence aggregation used in the radial direction estimate. All -/
open Finset
namespace Erdos1083.Radial
variable {α ι β γ : Type*}
private def hit [DecidableEq α] (s : Finset α) (x : α) : ℕ := if x ∈ s then 1 else 0
private theorem sum_hit [DecidableEq α] (A s : Finset α) (hs : s ⊆ A) :
    ∑ x ∈ A, hit s x = s.card := by
  simp [hit, inter_eq_right.mpr hs]
private theorem hit_mul [DecidableEq α] (a b : Finset α) (x : α) :
    hit a x * hit b x = hit (a ∩ b) x := by
  by_cases ha : x ∈ a <;> by_cases hb : x ∈ b <;> simp [hit, ha, hb]
theorem heavy_host_packing [DecidableEq α]
    (A : Finset α) (K : Finset ι) (host : ι → Finset α) (T U : ℕ)
    (hs : ∀ k ∈ K, host k ⊆ A) (hlarge : ∀ k ∈ K, T ≤ (host k).card)
    (hpair : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → (host i ∩ host j).card ≤ U)
    (hscale : 2 * A.card * U ≤ T ^ 2) :
    ∑ i ∈ K, (host i).card ≤ 2 * A.card := by
  classical
  let S := ∑ i ∈ K, (host i).card
  let d x := ∑ i ∈ K, hit (host i) x
  have hS : ∑ x ∈ A, d x = S := by
    dsimp [d, S]
    rw [sum_comm]
    exact sum_congr rfl fun i hi => sum_hit A (host i) (hs i hi)
  have hsquare : ∑ x ∈ A, (d x)^2 = ∑ i ∈ K, ∑ j ∈ K, (host i ∩ host j).card := by
    dsimp [d]
    simp_rw [pow_two, sum_mul, mul_sum, hit_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    rw [sum_comm]
    exact sum_congr rfl fun j hj => sum_hit A _ (inter_subset_left.trans (hs i hi))
  have hsecond : ∑ x ∈ A, (d x)^2 ≤ S + K.card ^ 2 * U := by
    rw [hsquare]
    calc
      _ ≤ ∑ i ∈ K, ∑ j ∈ K, ((if j = i then (host i).card else 0) + U) := by
        apply sum_le_sum; intro i hi; apply sum_le_sum; intro j hj
        by_cases he : j = i
        · simp [he]
        · simpa [he] using hpair i hi j hj (Ne.symm he)
      _ = _ := by simp [sum_add_distrib, sum_ite_eq', S, pow_two, mul_assoc]
  have hc := (sq_sum_le_card_mul_sum_sq (s := A) (f := d)).trans (Nat.mul_le_mul_left _ hsecond)
  rw [hS] at hc
  have hKT : K.card * T ≤ S := by simpa [S] using K.card_nsmul_le_sum (fun i => (host i).card) T hlarge
  have hf : 2 * (A.card * (K.card ^ 2 * U)) ≤ S ^ 2 := calc
    _ = K.card ^ 2 * (2 * A.card * U) := by ring
    _ ≤ K.card ^ 2 * T ^ 2 := Nat.mul_le_mul_left _ hscale
    _ = (K.card * T) ^ 2 := by ring
    _ ≤ S ^ 2 := Nat.pow_le_pow_left hKT 2
  change S ≤ _
  by_contra! hn
  have hh : 2 * A.card * S < S * S := Nat.mul_lt_mul_of_pos_right hn (by omega)
  nlinarith
theorem weighted_host_sum [DecidableEq α]
    (A : Finset α) (K : Finset ι) (host : ι → Finset α) (mass : ι → ℕ)
    (T U C : ℕ) (hs : ∀ i ∈ K, host i ⊆ A)
    (hpop : ∀ i ∈ K, T < (host i).card → mass i ≤ C)
    (hpair : ∀ i ∈ K, T < (host i).card → ∀ j ∈ K, T < (host j).card →
      i ≠ j → (host i ∩ host j).card ≤ U)
    (hscale : 2 * A.card * U ≤ T ^ 2) :
    ∑ i ∈ K, (host i).card * mass i ≤
      T * (∑ i ∈ K, mass i) + 2 * A.card * C := by
  classical
  let H := K.filter fun i => T < (host i).card
  have hpack : ∑ i ∈ H, (host i).card ≤ 2 * A.card :=
    heavy_host_packing A H host T U
      (fun i hi => hs i (mem_filter.mp hi).1)
      (fun _ hi => (mem_filter.mp hi).2.le)
      (fun i hi j hj => hpair i (mem_filter.mp hi).1 (mem_filter.mp hi).2
        j (mem_filter.mp hj).1 (mem_filter.mp hj).2) hscale
  calc
    _ ≤ ∑ i ∈ K, (T * mass i + if T < (host i).card then (host i).card * C else 0) := by
      apply sum_le_sum; intro i hi
      by_cases h : T < (host i).card
      · simp only [if_pos h]
        exact (Nat.mul_le_mul_left _ (hpop i hi h)).trans (by omega)
      · simpa [h] using Nat.mul_le_mul_right (mass i) (le_of_not_gt h)
    _ = T * (∑ i ∈ K, mass i) + (∑ i ∈ H, (host i).card) * C := by
      simp only [sum_add_distrib, mul_sum, sum_mul, H, sum_filter, ite_mul, zero_mul]
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right C hpack) _
theorem incidence_of_curve_cover [DecidableEq α] [DecidableEq β]
    (A : Finset α) (K : Finset ι) (Q : α → Finset β) (bag : ι → Finset β)
    (host : ι → Finset α) (deg : ι → ℕ) (h T U C : ℕ)
    (hcov : ∀ a ∈ A, Q a ⊆ K.biUnion bag)
    (hs : ∀ i ∈ K, host i ⊆ A)
    (hproper : ∀ a ∈ A, ∀ i ∈ K, a ∉ host i → (Q a ∩ bag i).card ≤ h * deg i)
    (hpop : ∀ i ∈ K, T < (host i).card → (bag i).card ≤ C)
    (hpair : ∀ i ∈ K, T < (host i).card → ∀ j ∈ K, T < (host j).card →
      i ≠ j → (host i ∩ host j).card ≤ U)
    (hscale : 2 * A.card * U ≤ T ^ 2) :
    ∑ a ∈ A, (Q a).card ≤ A.card * h * (∑ i ∈ K, deg i) +
      T * (∑ i ∈ K, (bag i).card) + 2 * A.card * C := by
  classical
  have hq a (ha : a ∈ A) : (Q a).card ≤ ∑ i ∈ K, (Q a ∩ bag i).card := by
    apply le_trans (b := (K.biUnion fun i => Q a ∩ bag i).card) _ card_biUnion_le
    apply card_le_card
    intro x hx
    rcases mem_biUnion.mp (hcov a ha hx) with ⟨i, hi, hix⟩
    exact mem_biUnion.mpr ⟨i, hi, mem_inter.mpr ⟨hx,hix⟩⟩
  have hby i (hi : i ∈ K) :
      ∑ a ∈ A, (Q a ∩ bag i).card ≤ A.card * (h * deg i) + (host i).card * (bag i).card := by
    calc
      _ ≤ ∑ a ∈ A, (h * deg i + hit (host i) a * (bag i).card) := by
        apply sum_le_sum; intro a ha
        by_cases hh : a ∈ host i
        · simpa [hit,hh] using (card_le_card (inter_subset_right (s₁ := Q a) (s₂ := bag i))).trans
            (Nat.le_add_left (bag i).card (h * deg i))
        · simpa [hit,hh] using hproper a ha i hi hh
      _ = _ := by rw [sum_add_distrib, sum_const, ← sum_mul, sum_hit A _ (hs i hi)]; simp
  calc
    _ ≤ ∑ a ∈ A, ∑ i ∈ K, (Q a ∩ bag i).card := sum_le_sum hq
    _ = ∑ i ∈ K, ∑ a ∈ A, (Q a ∩ bag i).card := sum_comm
    _ ≤ ∑ i ∈ K, (A.card * (h * deg i) + (host i).card * (bag i).card) := sum_le_sum hby
    _ = A.card * h * (∑ i ∈ K, deg i) + (∑ i ∈ K, (host i).card * (bag i).card) := by
      simp [sum_add_distrib, mul_sum, mul_assoc]
    _ ≤ _ := by
      rw [add_assoc]
      exact Nat.add_le_add_left (weighted_host_sum A K host (fun i => (bag i).card) T U C
        hs hpop hpair hscale) _
theorem incidence_at_scale [DecidableEq α] [DecidableEq β]
    (A : Finset α) (K : Finset ι) (Q : α → Finset β) (bag : ι → Finset β)
    (host : ι → Finset α) (deg : ι → ℕ) (h T₀ U C₀ E n : ℕ)
    (hcov : ∀ a ∈ A, Q a ⊆ K.biUnion bag)
    (hs : ∀ i ∈ K, host i ⊆ A)
    (hproper : ∀ a ∈ A, ∀ i ∈ K, a ∉ host i → (Q a ∩ bag i).card ≤ h * deg i)
    (hpop : ∀ i ∈ K, h * T₀ < (host i).card → (bag i).card ≤ h * C₀)
    (hpair : ∀ i ∈ K, h * T₀ < (host i).card → ∀ j ∈ K, h * T₀ < (host j).card →
      i ≠ j → (host i ∩ host j).card ≤ U)
    (hscale : 2 * A.card * U ≤ (h * T₀)^2)
    (hE : ∑ i ∈ K, deg i ≤ E) (hn : A.card ≤ n) (hN : ∑ i ∈ K, (bag i).card ≤ n) :
    ∑ a ∈ A, (Q a).card ≤ h * (n * (E + T₀ + 2 * C₀)) := by
  calc
    _ ≤ _ := incidence_of_curve_cover A K Q bag host deg h (h*T₀) U (h*C₀)
      hcov hs hproper hpop hpair hscale
    _ ≤ n * h * E + h * T₀ * n + 2 * n * (h*C₀) := by gcongr
    _ = _ := by ring
theorem typical_pins [Nonempty γ] (A : Finset α) (adm : α → γ → Prop)
    (deg cost : α → γ → ℕ) (W cap V : ℕ)
    (havg : ∀ B ⊆ A, ∀ (j : ℕ) (pick : α → γ),
      (∀ a ∈ B, adm a (pick a) ∧ deg a (pick a) ≤ 2 ^ (j+1)) →
      (∑ a ∈ B, cost a (pick a)) ≤ 2 ^ (j+1) * V) :
    ∃ Bad ⊆ A, Bad.card * cap ≤ 2 * V * (W.log2+1) ∧
      ∀ a ∈ A, a ∉ Bad → ∀ q, adm a q → 0 < deg a q → deg a q ≤ W →
      cost a q ≤ cap * deg a q := by
  classical
  let pred := fun a => ∃ q, adm a q ∧ 0 < deg a q ∧ deg a q ≤ W ∧ cap * deg a q < cost a q
  let Bad := A.filter pred
  let pick : α → γ := fun a => if h : pred a then Classical.choose h else Classical.ofNonempty
  have hw a (ha : a ∈ Bad) : adm a (pick a) ∧ 0 < deg a (pick a) ∧ deg a (pick a) ≤ W ∧
      cap * deg a (pick a) < cost a (pick a) := by
    have hp : pred a := (mem_filter.mp ha).2
    simpa [pick, hp] using Classical.choose_spec hp
  let bucket : α → ℕ := fun a => (deg a (pick a)).log2
  have hj a (ha : a ∈ Bad) : bucket a ∈ range (W.log2+1) := by
    rcases hw a ha with ⟨_,hpos,hle,_⟩
    apply mem_range.mpr; exact Nat.lt_succ_of_le <| (Nat.le_log2 (by omega)).mpr
      ((Nat.log2_self_le (Nat.ne_of_gt hpos)).trans hle)
  have hbin (j : ℕ) :
      ∑ a ∈ Bad.filter (fun a => bucket a = j), cap ≤ 2 * V := by
    let B := Bad.filter fun a => bucket a = j
    have hp a (ha : a ∈ B) : adm a (pick a) ∧ 0 < deg a (pick a) ∧ deg a (pick a) ≤ W ∧
        cap * deg a (pick a) < cost a (pick a) := hw a (mem_filter.mp ha).1
    have hb a (ha : a ∈ B) : (deg a (pick a)).log2 = j := (mem_filter.mp ha).2
    have hu := havg B (Subset.trans (filter_subset ..) (filter_subset ..)) j pick (by
      intro a ha
      refine ⟨(hp a ha).1, le_of_lt ?_⟩
      apply (Nat.log2_lt (Nat.ne_of_gt (hp a ha).2.1)).mp
      simp [hb a ha])
    have hl : 2 ^ j * (∑ a ∈ B, cap) ≤ ∑ a ∈ B, cost a (pick a) := by
      rw [mul_sum]; apply sum_le_sum; intro a ha
      have ha₀ : 2 ^ j ≤ deg a (pick a) := by
        rw [← hb a ha]; exact Nat.log2_self_le (Nat.ne_of_gt (hp a ha).2.1)
      exact (Nat.mul_le_mul_right cap ha₀).trans (by rw [mul_comm]; exact (hp a ha).2.2.2.le)
    apply Nat.le_of_mul_le_mul_left (c := 2 ^ j) _ (Nat.pow_pos (by decide))
    change 2 ^ j * (∑ a ∈ B, cap) ≤ _
    calc _ ≤ _ := hl.trans hu
         _ = _ := by rw [pow_succ]; ring
  refine ⟨Bad, filter_subset .., ?_, ?_⟩
  · calc
      Bad.card * cap = ∑ a ∈ Bad, cap := by simp
      _ = ∑ j ∈ range (W.log2+1), ∑ a ∈ Bad.filter (fun a => bucket a = j), cap :=
        (sum_fiberwise_of_maps_to hj (fun _ => cap)).symm
      _ ≤ ∑ _ ∈ range (W.log2+1), 2 * V := sum_le_sum fun j _ => hbin j
      _ = _ := by simp [mul_comm]
  · intro a ha hn q hq hpos hle
    by_contra! hex
    exact hn (mem_filter.mpr ⟨ha, ⟨q, hq, hpos, hle, hex⟩⟩)
end Erdos1083.Radial
end File_RadialAggregation

section File_RadialForms
/-  Converting affine polynomial queries on a projective chart of directions to -/
namespace Erdos1083.RadialForms
open Finset MvPolynomial
variable {K σ : Type*} [Field K]
private theorem order_le_total {p : MvPolynomial σ K} (hp : p ≠ 0) :
    (p : MvPowerSeries σ K).order ≤ (p.totalDegree : ℕ∞) := by
  obtain ⟨m, hm⟩ := MvPolynomial.exists_coeff_ne_zero hp
  have h : (MvPowerSeries.coeff m) (p : MvPowerSeries σ K) ≠ 0 := by simpa using hm
  apply (MvPowerSeries.order_le h).trans
  have hdeg : m.degree ≤ p.totalDegree := le_totalDegree (mem_support_iff.mpr hm)
  exact_mod_cast hdeg
theorem homogeneous_iff_order {p : MvPolynomial σ K} :
    p.IsHomogeneous p.totalDegree ↔ (p.totalDegree : ℕ∞) ≤ (p : MvPowerSeries σ K).order := by
  constructor
  · intro h
    apply MvPowerSeries.nat_le_order; intro d hd
    simpa using h.coeff_eq_zero (ne_of_lt hd)
  · intro h d hd
    have ho := h.trans (MvPowerSeries.order_le (f := (p : MvPowerSeries σ K)) (d := d)
      (by simpa using hd))
    have hge : p.totalDegree ≤ d.degree := by exact_mod_cast ho
    have hle : d.degree ≤ p.totalDegree := le_totalDegree (mem_support_iff.mpr hd)
    simpa [← Finsupp.degree_eq_weight_one, Pi.one_def] using le_antisymm hle hge
theorem homogeneous_factors {p q : MvPolynomial σ K} (hp : p ≠ 0) (hq : q ≠ 0)
    (hh : (p*q).IsHomogeneous (p*q).totalDegree) :
    p.IsHomogeneous p.totalDegree ∧ q.IsHomogeneous q.totalDegree := by
  have hp' := order_le_total hp
  have hq' := order_le_total hq
  obtain ⟨p₀, hp₀⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (by simp) hp')
  obtain ⟨q₀, hq₀⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (by simp) hq')
  have hsum := homogeneous_iff_order.mp hh
  rw [totalDegree_mul_of_isDomain hp hq, MvPolynomial.coe_mul, MvPowerSeries.order_mul,
    ← hp₀, ← hq₀] at hsum
  rw [←hp₀] at hp'; rw [←hq₀] at hq'
  norm_cast at hp' hq' hsum
  rw [homogeneous_iff_order, homogeneous_iff_order, ←hp₀, ←hq₀]
  exact_mod_cast (show p.totalDegree ≤ p₀ ∧ q.totalDegree ≤ q₀ by omega)
theorem homogeneous_cover (p : MvPolynomial σ K) (hp : p ≠ 0)
    (hhom : p.IsHomogeneous p.totalDegree) :
    ∃ F : Finset (MvPolynomial σ K),
      (∀ f ∈ F, Irreducible f ∧ f.IsHomogeneous f.totalDegree) ∧
      (∑ f ∈ F, f.totalDegree) ≤ p.totalDegree ∧
      ∀ x, eval x p = 0 → ∃ f ∈ F, eval x f = 0 := by
  classical
  induction p using WfDvdMonoid.induction_on_irreducible with
  | zero => exact False.elim (hp rfl)
  | unit p hu =>
    refine ⟨∅, by simp, by simp, fun x hx => False.elim ((hu.map (eval x)).ne_zero hx)⟩
  | mul p f hp₀ hf ih =>
    have ⟨hhf,hhp⟩ := homogeneous_factors hf.ne_zero hp₀ hhom
    rcases ih hp₀ hhp with ⟨F,hF,hd,hZ⟩
    refine ⟨insert f F, ?_, ?_, ?_⟩
    · intro g hg; rcases mem_insert.mp hg with rfl | hg
      · exact ⟨hf, hhf⟩
      · exact hF g hg
    · rw [totalDegree_mul_of_isDomain hf.ne_zero hp₀]
      by_cases hfin : f ∈ F
      · rw [insert_eq_of_mem hfin]; omega
      · rw [sum_insert hfin]; omega
    · intro x hx
      rw [map_mul, mul_eq_zero] at hx
      rcases hx with hx | hx
      · exact ⟨f, mem_insert_self .., hx⟩
      · rcases hZ x hx with ⟨g,hg,hgx⟩
        exact ⟨g, mem_insert_of_mem hg, hgx⟩
noncomputable def lift {d : ℕ} (p : MvPolynomial (Fin d) K) :
    MvPolynomial (Fin (d+1)) K :=
  ∑ i ∈ range (p.totalDegree + 1), X 0 ^ (p.totalDegree-i) *
    rename Fin.succ (homogeneousComponent i p)
theorem lift_homogeneous {d : ℕ} (p : MvPolynomial (Fin d) K) :
    (lift p).IsHomogeneous p.totalDegree := by
  apply IsHomogeneous.sum; intro i hi
  have hi' : i ≤ p.totalDegree := by simpa using hi
  simpa [Nat.sub_add_cancel hi'] using (isHomogeneous_X_pow (R := K) (0 : Fin (d+1)) (p.totalDegree-i)).mul
    ((homogeneousComponent_isHomogeneous i p).rename_isHomogeneous (f := Fin.succ))
theorem dehom_lift {d : ℕ} (p : MvPolynomial (Fin d) K) :
    aeval (Fin.cons (1 : MvPolynomial (Fin d) K) X) (lift p) = p := by
  simp only [lift, map_sum, map_mul, map_pow, aeval_X, Fin.cons_zero, one_pow, one_mul,
    aeval_rename, Function.comp_def, Fin.cons_succ, aeval_X_left, AlgHom.id_apply]
  exact sum_homogeneousComponent p
theorem lift_ne_zero {d : ℕ} {p : MvPolynomial (Fin d) K} (hp : p ≠ 0) : lift p ≠ 0 := by
  intro h; have hu := dehom_lift p; rw [h,map_zero] at hu; exact hp hu.symm
theorem eval_lift_one {d : ℕ} (p : MvPolynomial (Fin d) K) (z : Fin d → K) :
    eval (Fin.cons 1 z) (lift p) = eval z p := by
  simp only [lift, map_sum, map_mul, map_pow, eval_X, Fin.cons_zero, one_pow, one_mul,
    eval_rename, Function.comp_def, Fin.cons_succ]
  rw [← map_sum, sum_homogeneousComponent]
theorem eval_smul {p : MvPolynomial σ K} {m : ℕ} (hh : p.IsHomogeneous m)
    (u : σ → K) (c : K) : eval (c • u) p = c^m * eval u p := by
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  rw [map_sum, map_sum, mul_sum]
  apply sum_congr rfl; intro e he
  have hd : m = ∑ j ∈ e.support, e j := hh.degree_eq_sum_deg_support he
  simp only [eval_monomial, Pi.smul_apply, smul_eq_mul, mul_pow,
    Finsupp.prod, prod_mul_distrib, prod_pow_eq_pow_sum, ←hd]
  ring
noncomputable def affineDir {d : ℕ} (z : Fin (d+1) → K) : Fin d → K :=
  fun i => z i.succ / z 0
theorem eval_lift {d : ℕ} (p : MvPolynomial (Fin d) K)
    {z : Fin (d+1) → K} (hz : z 0 ≠ 0) :
    eval z (lift p) = z 0 ^ p.totalDegree * eval (affineDir z) p := by
  have ht : z 0 • Fin.cons 1 (affineDir z) = z := by
    funext i; refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp only [Pi.smul_apply, smul_eq_mul, Fin.cons_succ, affineDir]; field_simp
  simpa [ht, eval_lift_one] using eval_smul (lift_homogeneous p)
    (Fin.cons 1 (affineDir z)) (z 0)
theorem eval_lift_zero_iff {d : ℕ} (p : MvPolynomial (Fin d) K)
    {z : Fin (d+1) → K} (hz : z 0 ≠ 0) :
    eval z (lift p) = 0 ↔ eval (affineDir z) p = 0 := by rw [eval_lift p hz]; simp [hz]
theorem eval_shift (a x : σ → K) (f : MvPolynomial σ K) :
    eval x (aeval (fun i => X i-C (a i)) f) = eval (x-a) f := by
  change aeval x (bind₁ (fun i => X i-C (a i)) f) = aeval (x-a) f
  rw [aeval_bind₁]; simp [Pi.sub_def]
theorem linear_form [Fintype σ] {f : MvPolynomial σ K} (hf : f ≠ 0)
    (hh : f.IsHomogeneous 1) : ∃ v : σ → K, v ≠ 0 ∧
      ∀ x, eval x f = ∑ i, v i * x i := by
  let v := fun i => coeff 0 (pderiv i f)
  have hc i : pderiv i f = C (v i) :=
    totalDegree_eq_zero_iff_eq_C.mp <| (totalDegree_zero_iff_isHomogeneous σ).mpr hh.pderiv
  have he : (∑ i, X i * C (v i)) = f := by
    simpa only [hc, one_smul] using hh.sum_X_mul_pderiv
  refine ⟨v, ?_, ?_⟩
  · intro hv; rw [hv] at he; simp at he; exact hf he.symm
  · intro x; rw [← he]; simp [mul_comm]
noncomputable def sites [DecidableEq K] {α β : Type*} (P : Finset β)
    (u : α → β → σ → K) (a : α) (f : MvPolynomial σ K) : Finset β :=
  P.filter fun x => eval (u a x) f = 0
theorem sites_le_of_irreducible [DecidableEq K] {α β : Type*} (P : Finset β)
    (u : α → β → σ → K) (a : α) (cap : ℕ)
    (h : ∀ f : MvPolynomial σ K, Irreducible f → f.IsHomogeneous f.totalDegree →
      (sites P u a f).card ≤ cap * f.totalDegree)
    {p : MvPolynomial σ K} (hp : p ≠ 0) (hh : p.IsHomogeneous p.totalDegree) :
    (sites P u a p).card ≤ cap * p.totalDegree := by
  classical
  rcases homogeneous_cover p hp hh with ⟨F,hF,hd,hZ⟩
  calc
    _ ≤ (F.biUnion (sites P u a)).card := by
      apply card_le_card; intro x hx
      obtain ⟨f,hf,hx'⟩ := hZ (u a x) (mem_filter.mp hx).2
      exact mem_biUnion.mpr ⟨f,hf,mem_filter.mpr ⟨(mem_filter.mp hx).1,hx'⟩⟩
    _ ≤ ∑ f ∈ F, (sites P u a f).card := card_biUnion_le
    _ ≤ ∑ f ∈ F, cap * f.totalDegree := sum_le_sum fun f hf => h _ (hF f hf).1 (hF f hf).2
    _ ≤ _ := by rw [←mul_sum]; gcongr
theorem simultaneous_chart_bound [DecidableEq K] {α β : Type*} {d : ℕ}
    (A : Finset α) (P : Finset β) (u : α → β → Fin (d+1) → K) (W cap V : ℕ)
    (hcard : P.card ≤ cap * (W+1))
    (hlinear : ∀ a ∈ A, ∀ v : Fin (d+1) → K, v ≠ 0 →
      (P.filter fun x => (∑ i, v i * u a x i) = 0).card ≤ cap)
    (hcones : ∀ B ⊆ A, ∀ (j : ℕ) (q : α → MvPolynomial (Fin (d+1)) K),
      (∀ a ∈ B, (Irreducible (q a) ∧ (q a).IsHomogeneous (q a).totalDegree ∧
        1 < (q a).totalDegree) ∧ (q a).totalDegree ≤ 2^(j+1)) →
      (∑ a ∈ B, (sites P u a (q a)).card) ≤ 2^(j+1) * V) :
    ∃ Bad ⊆ A, Bad.card * cap ≤ 2*V*(W.log2+1) ∧ ∀ a ∈ A, a ∉ Bad →
      ∀ p : MvPolynomial (Fin d) K, p ≠ 0 →
        (P.filter fun x => u a x 0 ≠ 0 ∧ eval (affineDir (u a x)) p = 0).card ≤
          cap * p.totalDegree := by
  classical
  let adm := fun (_ : α) (f : MvPolynomial (Fin (d+1)) K) =>
    Irreducible f ∧ f.IsHomogeneous f.totalDegree ∧ 1 < f.totalDegree
  obtain ⟨Bad,hBad,hsize,hq⟩ := Radial.typical_pins A adm (fun _ f => f.totalDegree)
    (fun a f => (sites P u a f).card) W cap V hcones
  refine ⟨Bad,hBad,hsize, ?_⟩
  intro a ha hn p hp
  have hirr (f : MvPolynomial (Fin (d+1)) K) (hf : Irreducible f)
      (hh : f.IsHomogeneous f.totalDegree) : (sites P u a f).card ≤ cap * f.totalDegree := by
    by_cases hbig : W < f.totalDegree
    · exact (card_filter_le ..).trans (hcard.trans (Nat.mul_le_mul_left _ hbig))
    by_cases hlow : 1 < f.totalDegree
    · exact hq a ha hn f ⟨hf,hh,hlow⟩ (by omega) (by omega)
    by_cases hzero : f.totalDegree = 0
    · have he := totalDegree_eq_zero_iff_eq_C.mp hzero
      have hc : coeff 0 f ≠ 0 := by intro hc; rw [hc, map_zero] at he; exact hf.ne_zero he
      have hz : sites P u a f = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr; intro x hx
        have hx' := (mem_filter.mp hx).2; change eval _ f = 0 at hx'; rw [he, eval_C] at hx'; exact hc hx'
      simp [hz]
    · have hone : f.totalDegree = 1 := by omega
      obtain ⟨v,hv,he⟩ := linear_form hf.ne_zero (by simpa only [hone] using hh)
      simpa [sites, he, hone] using hlinear a ha v hv
  have hlh := lift_homogeneous p
  have hld := hlh.totalDegree (lift_ne_zero hp)
  calc
    _ ≤ (sites P u a (lift p)).card := by
      apply card_le_card; intro x hx
      exact mem_filter.mpr ⟨(mem_filter.mp hx).1,
        (eval_lift_zero_iff p (mem_filter.mp hx).2.1).mpr (mem_filter.mp hx).2.2⟩
    _ ≤ cap * (lift p).totalDegree :=
      sites_le_of_irreducible P u a cap hirr (lift_ne_zero hp) (hld.symm ▸ hlh)
    _ = _ := by rw [hld]
end Erdos1083.RadialForms
end File_RadialForms

section File_RadialLine
/-  Linear carrier case and finite scale assembly for the radial cone incidence -/
namespace Erdos1083.RadialLine
open Finset MvPolynomial Module
variable {K σ : Type*} [Field K]
theorem zeros_on_span [Infinite K] {f : MvPolynomial σ K} (hf : f.IsHomogeneous f.totalDegree)
    (u v : σ → K) (hline : ∀ t : K, eval (u+t • v) f = 0) :
    ∀ x ∈ Submodule.span K {u,v}, eval x f = 0 := by
  intro x hx
  rcases Submodule.mem_span_pair.mp hx with ⟨s,t,rfl⟩
  have hs' (c : K) (hc : c ≠ 0) : eval (c • u + t • v) f = 0 := by
    have hvec : c • (u+(t/c) • v) = c • u + t • v := by
      rw [smul_add, smul_smul, show c * (t/c) = t by field_simp]
    simpa [hvec, hline] using RadialForms.eval_smul hf (u+(t/c) • v) c
  let phi : σ → Polynomial K := fun i => Polynomial.X*Polynomial.C (u i)+Polynomial.C (t*v i)
  let H := eval₂ Polynomial.C phi f
  have he (s : K) : Polynomial.eval s H = eval (s • u + t • v) f := by
    change ((Polynomial.evalRingHom s)) (eval₂ Polynomial.C phi f) = _
    rw [eval₂_comp_left]
    have hC : (Polynomial.evalRingHom s).comp Polynomial.C = RingHom.id K := by ext z; simp
    have ht : ⇑(Polynomial.evalRingHom s) ∘ phi = s • u + t • v := by
      funext i; simp [phi]; ring
    rw [hC, eval₂_id, ht]
  have hz : H = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.finite_singleton (0 : K)).infinite_compl.mono
    intro c hc
    change Polynomial.eval c H = 0
    rw [he, hs' c (by simpa using hc)]
  rw [←he,hz,Polynomial.eval_zero]
theorem polynomial_hyperplane (W : Submodule K (Fin 3 → K)) (hw : finrank K W = 2) :
    ∃ p : MvPolynomial (Fin 3) K, p.totalDegree = 1 ∧
      ∀ x, eval x p = 0 ↔ x ∈ W := by
  have hQ := W.finrank_quotient_add_finrank
  simp [hw] at hQ
  let e : ((Fin 3 → K) ⧸ W) ≃ₗ[K] K := LinearEquiv.ofFinrankEq _ _ (by simp; omega)
  let L := e.toLinearMap.comp W.mkQ
  have hker : L.ker = W := (LinearMap.ker_comp_of_ker_eq_bot _ e.ker).trans W.ker_mkQ
  let p : MvPolynomial (Fin 3) K := ∑ i, C (L ((Pi.basisFun K (Fin 3)) i)) * X i
  have hev x : eval x p = L x := by
    conv_rhs => rw [←(Pi.basisFun K (Fin 3)).sum_repr x]
    simp [p, mul_comm]
  have hp : p ≠ 0 := by
    intro h
    have hL : L = 0 := LinearMap.ext fun x => by simpa [h] using (hev x).symm
    rw [hL,LinearMap.ker_zero] at hker
    have hh : finrank K (⊤ : Submodule K (Fin 3 → K)) = 2 := hker ▸ hw
    simp at hh
  have hp1 : p.IsHomogeneous 1 := IsHomogeneous.sum _ _ _ (fun i _ => isHomogeneous_C_mul_X _ _)
  refine ⟨p,hp1.totalDegree hp,fun x => ?_⟩
  rw [hev, ← LinearMap.mem_ker, hker]
theorem line_through_vertex [IsAlgClosed K] {f : MvPolynomial (Fin 3) K} (hf : Irreducible f)
    (hdegree : 1 < f.totalDegree) (hhom : f.IsHomogeneous f.totalDegree)
    (u v : Fin 3 → K) (hv : v ≠ 0) (hline : ∀ t : K, eval (u+t • v) f = 0) :
    ∃ c : K, c • v = u := by
  classical
  by_contra! hn
  have hlin : LinearIndependent K ![u,v] := linearIndependent_fin2.mpr ⟨hv,hn⟩
  let W := Submodule.span K {u,v}
  have hw : finrank K W = 2 := by
    have hr : Set.range ![u,v] = {u,v} := Matrix.range_cons_cons_empty u v ![]
    change finrank K (Submodule.span K {u,v}) = 2
    rw [←hr]
    exact finrank_span_eq_card hlin
  obtain ⟨L,hL,he⟩ := polynomial_hyperplane W hw
  have hL0 : L ≠ 0 := by intro h; simp [h] at hL
  have hLirr : Irreducible L := irreducible_of_totalDegree_eq_one hL (by
    intro c hc; apply isUnit_iff_ne_zero.mpr; intro hz
    obtain ⟨m,hm⟩ := exists_coeff_ne_zero hL0
    simpa [hz,hm] using hc m)
  let I : Ideal (MvPolynomial (Fin 3) K) := Ideal.span {L}
  let _ : I.IsPrime := (Ideal.span_singleton_prime hL0).mpr hLirr.prime
  have hmem : f ∈ I := by
    rw [←MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := K) I]
    apply mem_vanishingIdeal_iff.mpr; intro x hx
    have hzero := mem_zeroLocus_iff.mp hx L (Ideal.subset_span (Set.mem_singleton L))
    rw [aeval_eq_eval, he] at hzero
    exact zeros_on_span hhom u v hline x hzero
  have hassoc := hLirr.associated_of_dvd hf (Ideal.mem_span_singleton.mp hmem)
  have hcontra := totalDegree_le_of_dvd_of_isDomain hassoc.symm.dvd hL0
  omega
theorem host_on_linear_carrier [IsAlgClosed K] {α : Type*}
    (host : Finset α) (pin : α → Fin 3 → K) (f : α → MvPolynomial (Fin 3) K)
    (origin dir : Fin 3 → K) (hdir : dir ≠ 0)
    (hf : ∀ a ∈ host, Irreducible (f a) ∧ 1 < (f a).totalDegree ∧
      (f a).IsHomogeneous (f a).totalDegree)
    (hl : ∀ a ∈ host, ∀ t : K, eval ((origin+t • dir)-pin a) (f a) = 0) :
    ∀ a ∈ host, ∃ c : K, origin+c • dir = pin a := by
  intro a ha
  rcases hf a ha with ⟨hfi,hi,hhi⟩
  obtain ⟨c,hc⟩ := line_through_vertex hfi hi hhi (origin-pin a) dir hdir (by
    intro s; rw [show origin - pin a + s • dir = origin + s • dir - pin a by abel]; exact hl a ha s)
  refine ⟨-c, ?_⟩
  rw [neg_smul,hc]; abel
theorem raw_small_scale {α β ι : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (J : Finset ι) (Q : α → Finset β) (bag : ι → Finset β)
    (host : ι → Finset α) (deg : ι → ℕ) (line : ι → Prop) (h n r C₀ : ℕ)
    (hr : 1 ≤ r) (h₀ : 1 ≤ h) (h₁ : h ≤ r) (hC : 1 ≤ C₀)
    (hA : A.card ≤ n) (hn : n ≤ r^3) (hdeg : ∑ i ∈ J, deg i ≤ 54*r^2)
    (hN : ∑ i ∈ J, (bag i).card ≤ n) (hcov : ∀ a ∈ A, Q a ⊆ J.biUnion bag)
    (hhost : ∀ i ∈ J, host i ⊆ A)
    (hproper : ∀ a ∈ A, ∀ i ∈ J, a ∉ host i → (Q a ∩ bag i).card ≤ h*deg i)
    (hmass : ∀ i ∈ J, (bag i).card ≤ (C₀*r^2)*deg i)
    (hl : ∀ i ∈ J, line i → (host i).card ≤ C₀*r^2)
    (hhi : ∀ i ∈ J, ¬line i → 4*h < deg i → (host i).card ≤ C₀*h^2)
    (hco : ∀ i ∈ J, ¬line i → ∀ j ∈ J, ¬line j → i ≠ j →
      (host i ∩ host j).card ≤ C₀*h^2) :
    ∑ a ∈ A, (Q a).card ≤ h * ((54+12*C₀)*n*r^2) := by
  have rr : r ≤ r^2 := by nlinarith [Nat.mul_le_mul_left r hr]
  have hsup : C₀*h^2 ≤ h*(4*C₀*r^2) := calc
    C₀*h^2 = h*(C₀*h) := by ring
    _ ≤ h*(C₀*r^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (h₁.trans rr))
    _ ≤ _ := by gcongr; omega
  have hline_le : C₀*r^2 ≤ h*(4*C₀*r^2) := calc
    _ ≤ 4*C₀*r^2 := by gcongr; omega
    _ ≤ _ := Nat.le_mul_of_pos_left _ h₀
  have heavy i (hi : i ∈ J) (ht : h*(4*C₀*r^2)<(host i).card) : ¬line i :=
    fun hx => (Nat.not_le_of_lt ht) ((hl i hi hx).trans hline_le)
  have hcap i (hi : i ∈ J) (ht : h*(4*C₀*r^2)<(host i).card) : (bag i).card ≤ h*(4*C₀*r^2) := by
    have hdi : deg i ≤ 4*h := by
      by_contra! hh; exact (Nat.not_le_of_lt ht) ((hhi i hi (heavy i hi ht) hh).trans hsup)
    calc _ ≤ _ := hmass i hi
         _ ≤ (C₀*r^2)*(4*h) := by gcongr
         _ = _ := by ring
  have hC2 : C₀ ≤ C₀^2 := by nlinarith [Nat.mul_le_mul_left C₀ hC]
  have hr4 : r^3 ≤ r^4 := Nat.pow_le_pow_right hr (by decide)
  have hsc : 2*A.card*(C₀*h^2) ≤ (h*(4*C₀*r^2))^2 := calc
    _ ≤ 2*r^3*(C₀*h^2) := by gcongr; exact hA.trans hn
    _ = 2*C₀*r^3*h^2 := by ring
    _ ≤ 16*C₀^2*r^4*h^2 := by gcongr; norm_num
    _ = _ := by ring
  calc
    _ ≤ h*(n*(54*r^2 + 4*C₀*r^2 + 2*(4*C₀*r^2))) :=
      Radial.incidence_at_scale A J Q bag host deg h (4*C₀*r^2) (C₀*h^2) (4*C₀*r^2)
        (54*r^2) n hcov hhost hproper hcap (fun i hi ht j hj ht' =>
          hco i hi (heavy i hi ht) j hj (heavy j hj ht')) hsc hdeg hA hN
    _ = _ := by ring
theorem raw_large_scale {α β : Type*} (A : Finset α) (Q : α → Finset β) (h n r C : ℕ)
    (hA : A.card ≤ n) (hQ : ∀ a ∈ A, (Q a).card ≤ n) (hn : n ≤ r^3) (hr : r ≤ h) :
    ∑ a ∈ A, (Q a).card ≤ h * ((54+12*C)*n*r^2) := by
  calc
    _ ≤ A.card*n := by simpa using A.sum_le_card_nsmul (fun a => (Q a).card) n hQ
    _ ≤ r^3*n := by gcongr; exact hA.trans hn
    _ = r*(n*r^2) := by ring
    _ ≤ h*((54+12*C)*n*r^2) := by gcongr; exact Nat.le_mul_of_pos_left _ (by omega)
noncomputable section
abbrev Vec (k : Type*) := Fin 3 → k
abbrev Form (k : Type*) [Field k] := MvPolynomial (Fin 3) k
def Queries (B : Finset (Vec K)) (q : Vec K → Form K) (h : ℕ) : Prop :=
  ∀ a ∈ B, (Irreducible (q a) ∧ (q a).IsHomogeneous (q a).totalDegree ∧
    1 < (q a).totalDegree) ∧ (q a).totalDegree ≤ h
open Classical in
def pins {ι : Type*} (onCone : Vec K → Form K → ι → Prop)
    (B : Finset (Vec K)) (q : Vec K → Form K) (i : ι) : Finset (Vec K) :=
  B.filter fun a => onCone a (q a) i
open Classical in
structure CurveData {ι : Type*} [DecidableEq K] (P : Finset (Vec K)) (r C : ℕ)
    (deg : ι → ℕ) (liesOn : ι → Vec K → Prop) (onCone : Vec K → Form K → ι → Prop)
    (line : ι → Prop) : Prop where
  cuts : ∀ f g : Form K, Irreducible f → g ≠ 0 → ¬f ∣ g →
    ∃ S : Finset ι, (∑ i ∈ S, deg i) ≤ f.totalDegree*g.totalDegree ∧
      ∀ x ∈ P, eval x f = 0 → eval x g = 0 → ∃ i ∈ S, liesOn i x
  mass : ∀ i, (P.filter (liesOn i)).card ≤ (C*r^2)*deg i
  proper : ∀ a ∈ P, ∀ f : Form K, Irreducible f → f.IsHomogeneous f.totalDegree →
    1 < f.totalDegree → ∀ i, ¬onCone a f i →
    (P.filter fun x => liesOn i x ∧ eval (x-a) f=0).card ≤ f.totalDegree*deg i
  linear : ∀ B ⊆ P, ∀ h (q : Vec K → Form K), Queries B q h →
    ∀ i, line i → (pins onCone B q i).card ≤ C*r^2
  high : ∀ B ⊆ P, ∀ h (q : Vec K → Form K), Queries B q h →
    ∀ i, ¬line i → 4*h < deg i → (pins onCone B q i).card ≤ C*h^2
  pair : ∀ B ⊆ P, ∀ h (q : Vec K → Form K), Queries B q h →
    ∀ i j, ¬line i → ¬line j → i ≠ j →
      (pins onCone B q i ∩ pins onCone B q j).card ≤ C*h^2
theorem finite_radial {ι : Type*} [Nonempty ι] [DecidableEq K]
    (P : Finset (Vec K)) (r C cap : ℕ) (hr : 1 ≤ r) (hC : 1 ≤ C)
    (hP : P.card ≤ r^3) (hcap : r^2 ≤ cap)
    (deg : ι → ℕ) (liesOn : ι → Vec K → Prop) (onCone : Vec K → Form K → ι → Prop)
    (line : ι → Prop) (data : CurveData P r C deg liesOn onCone line)
    (hplane : ∀ a ∈ P, ∀ v : Vec K, v ≠ 0 →
      (P.filter fun x => (∑ i, v i * (x-a) i)=0).card ≤ cap) :
    ∃ Bad ⊆ P, Bad.card * cap ≤ 2*((54+12*C)*P.card*r^2)*(r.log2+1) ∧
      ∀ a ∈ P, a ∉ Bad → ∀ f : MvPolynomial (Fin 2) K, f ≠ 0 →
        (P.filter fun x => (x-a) 0 ≠ 0 ∧ eval (RadialForms.affineDir (x-a)) f = 0).card ≤
          cap * f.totalDegree := by
  classical
  let u := fun (a x : Vec K) => x-a
  have hmass : P.card ≤ cap*(r+1) := calc _ ≤ _ := hP
                                         _ = r^2*r := by ring
                                         _ ≤ _ := by gcongr; omega
  apply RadialForms.simultaneous_chart_bound P P u r cap _ hmass hplane
  intro B hB j q hq
  let h := 2^(j+1)
  let Q := fun a : Vec K => RadialForms.sites P u a (q a)
  have hsub a : Q a ⊆ P := filter_subset ..
  by_cases hsmall : h ≤ r
  · obtain ⟨J,bag,hdeg,hN,hcov,hon⟩ :=
      CurveCover3.exists_curve_bags deg liesOn P r hr hP data.cuts
    let A := pins onCone B q
    have hsc : ∀ a ∈ B, Q a ⊆ J.biUnion bag := by intro a _; rw [←hcov]; exact hsub _
    have hbag (i) (hi : i ∈ J) : bag i ⊆ P.filter (liesOn i) := by
      intro x hx
      apply mem_filter.mpr
      refine ⟨?_, hon i hi x hx⟩
      rw [hcov]; exact mem_biUnion.mpr ⟨i,hi,hx⟩
    refine raw_small_scale B J Q bag A deg line h P.card r C hr (Nat.pow_pos (by decide : 0 < (2 : ℕ)))
      hsmall hC (card_le_card hB) hP hdeg hN.le hsc (fun _ _ => filter_subset ..)
      ?_ (fun i hi => (card_le_card (hbag i hi)).trans (data.mass i))
      (fun i _ => data.linear B hB h q hq i) (fun i _ => data.high B hB h q hq i)
      (fun i _ hli j _ hlj => data.pair B hB h q hq i j hli hlj)
    intro a ha i hi hn
    have hnc : ¬onCone a (q a) i := fun hc => hn (mem_filter.mpr ⟨ha,hc⟩)
    refine le_trans (b := (P.filter fun x => liesOn i x ∧ eval (x-a) (q a)=0).card) ?_ ?_
    · apply card_le_card; intro x hx
      rcases mem_inter.mp hx with ⟨h1,h2⟩
      exact mem_filter.mpr ⟨hsub _ h1, hon i hi x h2, (mem_filter.mp h1).2⟩
    · exact (data.proper a (hB ha) (q a) (hq a ha).1.1 (hq a ha).1.2.1 (hq a ha).1.2.2 i hnc).trans
        (Nat.mul_le_mul_right (deg i) (hq a ha).2)
  · exact raw_large_scale B Q h P.card r C (card_le_card hB) (fun a _ => card_le_card (hsub a)) hP
      (le_of_not_ge hsmall)
end
end Erdos1083.RadialLine
end File_RadialLine

section File_RadialNumbers
/-  Numerical scales for radial estimates, valid for all sufficiently large natural `n`. -/
noncomputable section
namespace Erdos1083.RadialScope
open Filter
def loss (ξ : ℝ) : ℝ := min (ξ / 3) (1 / 12)
noncomputable def radius (n : ℕ) : ℕ := ⌈(n : ℝ) ^ (1 / 3 : ℝ)⌉₊
noncomputable def budget (ξ : ℝ) (n : ℕ) : ℕ := ⌈(n : ℝ) ^ (2 / 3 + loss ξ)⌉₊
private theorem loss_pos {ξ : ℝ} (hξ : 0 < ξ) : 0 < loss ξ :=
  lt_min (by positivity) (by norm_num)
private theorem eventually_absorb (K : ℝ) {a b : ℝ} (hab : a < b) :
    ∀ᶠ n : ℕ in atTop, K * (n : ℝ) ^ a ≤ (n : ℝ) ^ b := by
  apply Filter.Eventually.natCast_atTop (p := fun x : ℝ => K * x ^ a ≤ x ^ b)
  filter_upwards [(tendsto_rpow_atTop (sub_pos.mpr hab)).eventually_ge_atTop K,
    eventually_gt_atTop (0 : ℝ)] with x hK hx
  calc
    K * x ^ a ≤ x ^ (b - a) * x ^ a := mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hx.le _)
    _ = x ^ b := by rw [← Real.rpow_add hx, sub_add_cancel]
private theorem ceil_le_two_mul {x : ℝ} (hx : 1 ≤ x) : (⌈x⌉₊ : ℝ) ≤ 2 * x := by
  linarith [Nat.ceil_lt_add_one (zero_le_one.trans hx)]
private theorem radius_bounds {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ radius n ∧ n ≤ (radius n) ^ 3 ∧ radius n ≤ n ∧
      (radius n : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ (2 / 3 : ℝ) := by
  have hn₁ : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hn₀ : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hroot := Real.one_le_rpow hn₁ (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have hr : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (radius n : ℝ) := Nat.le_ceil _
  refine ⟨Nat.one_le_cast.mp (hroot.trans hr), ?_, ?_, ?_⟩
  · have hc := pow_le_pow_left₀ (Real.rpow_nonneg hn₀ _) hr 3
    rw [← Real.rpow_mul_natCast hn₀] at hc
    norm_num at hc
    exact_mod_cast hc
  · apply Nat.ceil_le.mpr
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num : (1 / 3 : ℝ) ≤ 1)
  · calc
      (radius n : ℝ) ^ 2 ≤ (2 * (n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (ceil_le_two_mul hroot) _
      _ = 4 * (n : ℝ) ^ (2 / 3 : ℝ) := by rw [mul_pow, ← Real.rpow_mul_natCast hn₀]; norm_num
private theorem log2_bound {r n : ℕ} (hr : r ≤ n) (hn : 1 ≤ (n : ℝ)) {d : ℝ} (hd : 0 < d) :
    (r.log2 : ℝ) + 1 ≤ (1 / d / Real.log 2 + 1) * (n : ℝ) ^ d := by
  have hl : r.log2 ≤ n.log2 := by
    simpa only [Nat.log2_eq_log_two] using Nat.log_mono_right (b := 2) hr
  have hlog : (r.log2 : ℝ) ≤ Real.log n / Real.log 2 :=
    (Nat.cast_le.mpr hl).trans (Real.log2_le_logb n)
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  calc
    (r.log2 : ℝ) + 1 ≤ Real.log n / Real.log 2 + 1 := add_le_add hlog le_rfl
    _ ≤ ((n : ℝ) ^ d / d) / Real.log 2 + (n : ℝ) ^ d := add_le_add
      (div_le_div_of_nonneg_right (Real.log_le_rpow_div (Nat.cast_nonneg n) hd) htwo.le)
      (Real.one_le_rpow hn hd.le)
    _ = _ := by ring
theorem eventually_numbers {ξ : ℝ} (hξ : 0 < ξ) (A C T : ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop, 0 < n ∧ 1 ≤ radius n ∧ n ≤ (radius n) ^ 3 ∧
      (radius n) ^ 2 ≤ budget ξ n ∧
      200 * (54 + 12 * C) * (radius n) ^ 2 * ((radius n).log2 + 1) ≤ budget ξ n ∧
      100 * A * budget ξ n ≤ n ∧ T * (budget ξ n + 1) + T ≤ ⌊(n : ℝ) ^ (2 / 3 + ξ)⌋₊ := by
  let d := loss ξ / 2
  let K : ℝ := 200 * (54 + 12 * (C : ℝ))
  let L := 1 / d / Real.log 2 + 1
  have hδ := loss_pos hξ
  have hd : 0 < d := half_pos hδ
  have hg : (2 / 3 : ℝ) + d < 2 / 3 + loss ξ := by dsimp [d]; linarith
  have hlin : 2 / 3 + loss ξ < 1 := by linarith [show loss ξ ≤ 1 / 12 from min_le_right _ _]
  have hout : 2 / 3 + loss ξ < 2 / 3 + ξ := by linarith [show loss ξ ≤ ξ / 3 from min_le_left _ _]
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_absorb (K * 4 * L) hg,
    eventually_absorb (200 * (A : ℝ)) hlin, eventually_absorb (4 * (T : ℝ)) hout]
    with n hn hlog hA hT
  have hn₁ : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans_le hn₁
  obtain ⟨hr₁, hc, hrn, hrsq⟩ := radius_bounds hn
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hl : ((radius n).log2 : ℝ) + 1 ≤ L * (n : ℝ) ^ d := log2_bound hrn hn₁ hd
  have hheavy : 200 * (54 + 12 * C) * (radius n) ^ 2 * ((radius n).log2 + 1) ≤ budget ξ n := by
    have h : K * (radius n : ℝ) ^ 2 * (((radius n).log2 : ℝ) + 1) ≤ (budget ξ n : ℝ) := calc
      _ ≤ K * (4 * (n : ℝ) ^ (2 / 3 : ℝ)) * (L * (n : ℝ) ^ d) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hrsq hK) hl (by positivity) (mul_nonneg hK (by positivity))
      _ = (K * 4 * L) * (n : ℝ) ^ ((2 / 3 : ℝ) + d) := by rw [Real.rpow_add hn₀]; ring
      _ ≤ _ := hlog.trans (Nat.le_ceil _)
    dsimp only [K] at h
    exact_mod_cast h
  have hp : 1 ≤ (n : ℝ) ^ (2 / 3 + loss ξ) := Real.one_le_rpow hn₁ (by linarith)
  have hb : (budget ξ n : ℝ) ≤ 2 * (n : ℝ) ^ (2 / 3 + loss ξ) := ceil_le_two_mul hp
  refine ⟨by omega, hr₁, hc, ?_, hheavy, ?_, ?_⟩
  · calc
      (radius n) ^ 2 ≤ 200 * (54 + 12 * C) * (radius n) ^ 2 := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ 200 * (54 + 12 * C) * (radius n) ^ 2 * ((radius n).log2 + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      _ ≤ _ := hheavy
  · have h : 100 * (A : ℝ) * (budget ξ n : ℝ) ≤ (n : ℝ) := calc
      _ ≤ 100 * (A : ℝ) * (2 * (n : ℝ) ^ (2 / 3 + loss ξ)) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
      _ = (200 * (A : ℝ)) * (n : ℝ) ^ (2 / 3 + loss ξ) := by ring
      _ ≤ _ := by simpa only [Real.rpow_one] using hA
    exact_mod_cast h
  · apply Nat.le_floor
    push_cast
    calc
      (T : ℝ) * ((budget ξ n : ℝ) + 1) + (T : ℝ) = (T : ℝ) * ((budget ξ n : ℝ) + 2) := by ring
      _ ≤ (T : ℝ) * (4 * (n : ℝ) ^ (2 / 3 + loss ξ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      _ = (4 * (T : ℝ)) * (n : ℝ) ^ (2 / 3 + loss ξ) := by ring
      _ ≤ _ := hT
theorem eventually_plane {ξ : ℝ} (hξ : 0 < ξ) (C₀ : ℝ) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ s : ℕ, (s : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) →
      C₀ * ((s : ℝ) + 1) ^ (1 + loss ξ) ≤ (budget ξ n : ℝ) := by
  have hδ := loss_pos hξ
  have he : 0 ≤ 1 + loss ξ := by linarith
  have hgap : (2 / 3 : ℝ) * (1 + loss ξ) < 2 / 3 + loss ξ := by linarith
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    eventually_absorb (|C₀| * (2 : ℝ) ^ (1 + loss ξ)) hgap] with n hn hK
  intro s hs
  have hn₁ : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hp := Real.one_le_rpow hn₁ (by norm_num : (0 : ℝ) ≤ 2 / 3)
  have hs' : (s : ℝ) + 1 ≤ 2 * (n : ℝ) ^ (2 / 3 : ℝ) := by linarith
  have hs₀ : 0 ≤ (s : ℝ) + 1 := by positivity
  calc
    C₀ * ((s : ℝ) + 1) ^ (1 + loss ξ) ≤ |C₀| * (2 * (n : ℝ) ^ (2 / 3 : ℝ)) ^ (1 + loss ξ) :=
      mul_le_mul (le_abs_self _) (Real.rpow_le_rpow hs₀ hs' he) (Real.rpow_nonneg hs₀ _) (abs_nonneg _)
    _ = (|C₀| * (2 : ℝ) ^ (1 + loss ξ)) * (n : ℝ) ^ ((2 / 3 : ℝ) * (1 + loss ξ)) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (Real.rpow_nonneg (Nat.cast_nonneg n) _),
        ← Real.rpow_mul (Nat.cast_nonneg n), mul_assoc]
    _ ≤ _ := hK.trans (Nat.le_ceil _)
end Erdos1083.RadialScope
end
end File_RadialNumbers

section File_RadialPhysicalScope
/-  # A uniform set of good three-dimensional pins, on the original point labels -/
namespace Erdos1083.RadialScope
open Finset MvPolynomial Filter RadialLine
variable {X K ι : Type*} [Field K] [DecidableEq K]
noncomputable def exclude (Q : Finset X) (z : X → Vec K) (p : X) : Finset X :=
  Q.filter fun x => (z x - z p) 0 = 0
noncomputable def patch (U : Finset X) (z : X → Vec K) (p : X) : Finset (Fin 2 → K) :=
  (U.filter fun x => (z x - z p) 0 ≠ 0).image (fun x => RadialForms.affineDir (z x - z p))
structure Typical [DecidableEq X] (Q : Finset X) (z : X → Vec K) (G : Finset X) (b : ℕ) : Prop where
  subset : G ⊆ Q
  loss_pins : 100 * (Q \ G).card ≤ Q.card
  dense : Q.card ≤ 2 * G.card
  pivot : ∀ p ∈ Q, 100 * (exclude Q z p).card ≤ Q.card
  zeros : ∀ p ∈ G, ∀ f : MvPolynomial (Fin 2) K, f ≠ 0 →
    (Q.filter fun x => (z x - z p) 0 ≠ 0 ∧ eval (RadialForms.affineDir (z x - z p)) f = 0).card ≤
      b * f.totalDegree
theorem Typical.patch_bound [DecidableEq X] {Q G U : Finset X} {b : ℕ} {z : X → Vec K}
    (h : Typical Q z G b) {p : X} (hp : p ∈ G) (hU : U ⊆ Q) (f : MvPolynomial (Fin 2) K)
    (hf : f ≠ 0) : ((patch U z p).filter fun w => eval w f = 0).card ≤ b * f.totalDegree := by
  classical
  rw [patch, filter_image]
  refine card_image_le.trans ((card_le_card ?_).trans (h.zeros p hp f hf))
  intro x hx
  rcases mem_filter.mp hx with ⟨h0, hx⟩
  exact mem_filter.mpr ⟨hU (mem_filter.mp h0).1, (mem_filter.mp h0).2, hx⟩
omit [Field K] [DecidableEq K] in
private theorem filter_image_card {Y : Type*} [DecidableEq Y] (Q : Finset X) (z : X → Y)
    (hz : Set.InjOn z Q) (p : Y → Prop) [DecidablePred p] :
    ((Q.image z).filter p).card = (Q.filter fun x => p (z x)).card := by
  rw [filter_image, card_image_of_injOn (hz.mono (filter_subset _ _))]
theorem typical_of_curveData [DecidableEq X] [Nonempty ι]
    (Q : Finset X) (z : X → Vec K) (hz : Set.InjOn z Q)
    (r C b : ℕ) (hr : 1 ≤ r) (hC : 1 ≤ C) (hcard : Q.card ≤ r^3) (hb : r^2 ≤ b)
    (hmark : 200*(54+12*C)*r^2*(r.log2+1) ≤ b) (htiny : 100*b ≤ Q.card)
    {deg : ι → ℕ} {liesOn : ι → Vec K → Prop} {onCone : Vec K → Form K → ι → Prop} {line : ι → Prop}
    (data : CurveData (Q.image z) r C deg liesOn onCone line)
    (hplane : ∀ p ∈ Q, ∀ v : Vec K, v ≠ 0 →
      (Q.filter fun x => (∑ i, v i * (z x - z p) i) = 0).card ≤ b) :
    ∃ G, Typical Q z G b := by
  classical
  have hN := card_image_of_injOn hz
  obtain ⟨Bad, _, hBad, htest⟩ := finite_radial (Q.image z) r C b hr hC (hN ▸ hcard) hb
    deg liesOn onCone line data (by
      intro a ha v hv
      obtain ⟨p, hp, rfl⟩ := mem_image.mp ha
      exact (filter_image_card Q z hz _).trans_le (hplane p hp v hv))
  let c := 2*(54+12*C)*r^2*(r.log2+1)
  have hc : 0 < c := by dsimp [c]; positivity
  have hcb : 100*c ≤ b := by convert hmark using 1; dsimp only [c]; ring
  have hBad' : 100 * Bad.card ≤ Q.card := by
    apply Nat.le_of_mul_le_mul_right (c := c) _ hc
    calc
      100 * Bad.card * c = Bad.card * (100*c) := by ring
      _ ≤ Bad.card*b := Nat.mul_le_mul_left _ hcb
      _ ≤ _ := hBad
      _ = _ := by rw [hN]; dsimp only [c]; ring
  let B := Q.filter fun x => z x ∈ Bad
  have hBQ : B ⊆ Q := filter_subset _ _
  have hB : 100*B.card ≤ Q.card := by
    apply le_trans _ hBad'
    apply Nat.mul_le_mul_left
    exact (filter_image_card Q z hz (· ∈ Bad)).symm.le.trans (card_le_card (by
      intro x hx; exact (mem_filter.mp hx).2))
  refine ⟨Q \ B, sdiff_subset, ?_, ?_, ?_, ?_⟩
  · have he : Q \ (Q \ B) = B := Finset.sdiff_sdiff_eq_self hBQ
    simpa only [he] using hB
  · rw [card_sdiff_of_subset hBQ]; omega
  · intro p hp
    let v : Vec K := Pi.single 0 1
    have hv : v ≠ 0 := by intro h; simpa [v] using congrFun h 0
    have h0 := hplane p hp v hv
    have he : ∀ x : X, ∑ i, v i * (z x - z p) i = (z x - z p) 0 := by
      intro x; simp [v, Pi.single_apply]
    rw [show exclude Q z p = _ from Finset.filter_congr (fun x _ ↦ (congrArg (· = 0) (he x)).symm.to_iff)]
    exact (Nat.mul_le_mul_left 100 h0).trans htiny
  · intro p hp f hf
    have hpQ := (mem_sdiff.mp hp).1
    have hpB : z p ∉ Bad := fun hm => (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨hpQ, hm⟩)
    exact (filter_image_card Q z hz _).symm.le.trans (htest _ (mem_image_of_mem z hpQ) hpB f hf)
theorem eventually_typical [DecidableEq X] [Nonempty ι] {ξ : ℝ} (hξ : 0 < ξ) (A C T : ℕ)
    (hA : 1 ≤ A) (hC : 1 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ (Q : Finset X) (z : X → Vec K), Set.InjOn z Q → Q.card ≤ n →
      n ≤ A*Q.card → ∀ {deg : ι → ℕ} {liesOn : ι → Vec K → Prop}
      {onCone : Vec K → Form K → ι → Prop} {line : ι → Prop},
      CurveData (Q.image z) (radius n) C deg liesOn onCone line →
      (∀ p ∈ Q, ∀ v : Vec K, v ≠ 0 →
        (Q.filter fun x => (∑ i, v i * (z x - z p) i) = 0).card ≤ budget ξ n) →
      (∃ G, Typical Q z G (budget ξ n)) ∧
      T*(budget ξ n+1)+T ≤ ⌊(n:ℝ)^(2/3+ξ)⌋₊ := by
  filter_upwards [eventually_numbers hξ A C T] with n hn
  obtain ⟨_, hr, hcube, hb, hcap, hsmall, hdegree⟩ := hn
  intro Q z hz hQ hN deg liesOn onCone line H hp
  have hrow : 100*budget ξ n ≤ Q.card := by
    apply Nat.le_of_mul_le_mul_left (c := A) _ hA
    calc A*(100*budget ξ n) = 100*A*budget ξ n := by ring
         _ ≤ _ := hsmall.trans hN
  exact ⟨typical_of_curveData Q z hz (radius n) C (budget ξ n) hr hC (hQ.trans hcube)
    hb hcap hrow H hp, hdegree⟩
theorem Typical.restrict_field {L : Type*} [Field L] [DecidableEq L] [DecidableEq X]
    (μ : K →+* L) {Q G : Finset X} {z : X → Vec K} {b : ℕ}
    (h : Typical Q (fun x => μ ∘ z x) G b) : Typical Q z G b := by
  classical
  have he (p : X) : exclude Q (fun x => μ ∘ z x) p = exclude Q z p := by
    apply filter_congr; intro x _
    change μ (z x 0) - μ (z p 0) = 0 ↔ z x 0 - z p 0 = 0
    rw [← map_sub, map_eq_zero_iff μ μ.injective]
  refine ⟨h.subset, h.loss_pins, h.dense, fun p hp => he p ▸ h.pivot p hp, ?_⟩
  intro p hp f hf
  have hf' : map μ f ≠ 0 := (map_eq_zero_iff _ (map_injective μ μ.injective)).not.mpr hf
  have hdeg : (map μ f).totalDegree = f.totalDegree := by
    simp only [totalDegree, support_map_of_injective _ μ.injective]
  rw [← hdeg]
  refine (card_le_card ?_).trans (h.zeros p hp _ hf')
  intro x hx
  rcases mem_filter.mp hx with ⟨hxQ, h0, hx⟩
  refine mem_filter.mpr ⟨hxQ, ?_, ?_⟩
  · change μ (z x 0) - μ (z p 0) ≠ 0
    rw [← map_sub, ne_eq, map_eq_zero_iff μ μ.injective]; exact h0
  · have hdir : RadialForms.affineDir (μ ∘ z x - μ ∘ z p) = μ ∘ RadialForms.affineDir (z x-z p) := by
      funext i; simp [RadialForms.affineDir, Pi.sub_apply, Function.comp_apply]
    rw [hdir, ← map_eval, hx, map_zero]
end Erdos1083.RadialScope
end File_RadialPhysicalScope

section File_EuclideanThreeScopeSignature
/-  # The native Euclidean three-space radial supplier at the retained-cloud scale -/
namespace Erdos1083.EuclideanThreeRows
open Filter Finset
open scoped EuclideanGeometry
def Scope (η : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ Q : Finset (ℝ^3), Q.card ≤ n → n ≤ 2*Q.card →
    (distinctDistances Q : ℝ) ≤ (n : ℝ)^(2/3 : ℝ) →
    (∃ G, RadialScope.Typical Q (fun p ↦ p.ofLp) G (RadialScope.budget η n)) ∧
      16*(RadialScope.budget η n+1)+16 ≤ ⌊(n:ℝ)^(2/3+η)⌋₊
end Erdos1083.EuclideanThreeRows
end File_EuclideanThreeScopeSignature

section File_HopfPartitionPinned
/-  # Planar incidence and pinned-sphere inputs for Hopf fiber pruning -/
namespace Erdos1083.HopfFiberMass
open Matrix
theorem partition : PartitionBound :=
  PlanarST.partitionParameterBound PlanarST.partition2D
private theorem pinnedDot_eq (v : PinnedDot3.Vec) : PinnedDot3.dot v = dotProduct v := by
  funext x
  simp [PinnedDot3.dot, dotProduct, Fin.sum_univ_three, add_assoc]
theorem pinned : PinnedSphereBound := by
  intro W hW hunit
  simpa only [pinnedDot_eq] using
    PinnedDot3.pinned_of_dyadicLineBound partition hW
      (fun x hx ↦ by simpa only [pinnedDot_eq] using hunit x hx)
end Erdos1083.HopfFiberMass
end File_HopfPartitionPinned

section File_Spherical3HeavyLines
/-  # A square-root cap on great-circle occupancy in the unit three-sphere -/
namespace Erdos1083.Spherical3HeavyLines
open Matrix Hopf4 HopfFiberMass Module
private lemma enlarge (U : Submodule ℝ (E 4)) (k : ℕ) (hk : k ≤ 4) (hlo : finrank ℝ U ≤ k) :
    ∃ V : Submodule ℝ (E 4), U ≤ V ∧ finrank ℝ V = k := by
  induction k with
  | zero => exact ⟨U,le_rfl,by omega⟩
  | succ k ih =>
    by_cases hd : finrank ℝ U = k+1
    · exact ⟨U,le_rfl,hd⟩
    obtain ⟨V,hUV,hkV⟩ := ih (by omega) (by omega)
    obtain ⟨v,hv⟩ := V.exists_of_finrank_lt (by simpa [hkV] using (show k < 4 by omega))
    have e : v ∉ V := by simpa only [one_smul] using hv 1 one_ne_zero
    exact ⟨V ⊔ Submodule.span ℝ {v},hUV.trans le_sup_left,(Submodule.finrank_sup_span_singleton e).trans (by simp [hkV])⟩
private noncomputable def palette (P : Finset (E 4)) : Finset ℝ :=
  insert 1 ((distanceSet P).image fun r ↦ 1-r^2/2)
private lemma palette_size (P : Finset (E 4)) : (palette P).card ≤ distinctDistances P + 1 :=
  (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)
private lemma inner_mem_palette (P : Finset (E 4)) (hu : ∀ x ∈ P, ‖x‖ = 1)
    {x y : E 4} (hx : x ∈ P) (hy : y ∈ P) : inner ℝ x y ∈ palette P := by
  classical
  by_cases he : x = y
  · subst y; simp [palette,hu x hx]
  · apply Finset.mem_insert_of_mem
    apply Finset.mem_image.mpr ⟨dist x y,Finset.mem_image.mpr ⟨(x,y),Finset.mem_offDiag.mpr
      ⟨hx,hy,he⟩,rfl⟩,?_⟩
    rw [dist_eq_norm,norm_sub_sq_real,hu x hx,hu y hy]; ring
abbrev cutoff : ℕ := max 1048576000 (96*massConstant)
open Classical in
theorem prune (P : Finset (E 4)) (hu : ∀ x ∈ P, ‖x‖ = 1)
    (hgap : cutoff * (distinctDistances P + 2)^3 < P.card^2) :
    ∃ Q ⊆ P, P.card ≤ 2*Q.card ∧
      P.card * (P.card-Q.card) ≤ 48 * massConstant * (distinctDistances P + 1)^3 ∧
      ∀ U : Submodule ℝ (E 4), finrank ℝ U ≤ 2 →
        (Q.filter fun q ↦ q ∈ U).card ≤ P.card.sqrt := by
  classical
  let A := P.image (WithLp.ofLp : E 4 → V 4)
  have hA : A.card = P.card := Finset.card_image_of_injective _ (WithLp.ofLp_injective 2)
  let m := P.card.sqrt+1
  have hmn : P.card < m^2 := Nat.lt_succ_sqrt' _
  have hg : 1048576000 * ((palette P).card+1)^3 < m^4 := calc
    _ ≤ cutoff * (distinctDistances P+2)^3 := by
      exact Nat.mul_le_mul (le_max_left _ _) (Nat.pow_le_pow_left (by have := palette_size P; omega) 3)
    _ < P.card^2 := hgap
    _ ≤ (m^2)^2 := Nat.pow_le_pow_left hmn.le _
    _ = m^4 := by ring
  obtain ⟨T,hT,hLoss,hBags⟩ := HopfFiberMass.prune_of_palette partition pinned A (by
    intro z hz; obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    rw [← inner_eq_dot p p,real_inner_self_eq_norm_sq,hu p hp]; norm_num) (palette P) (by
    intro z hz z' hz'
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz; obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hz'
    rw [← inner_eq_dot p q]; exact inner_mem_palette P hu hp hq) hg
  let Q := T.image (WithLp.toLp 2)
  have hQ : Q.card = T.card := Finset.card_image_of_injective _ (WithLp.toLp_injective 2)
  have hQP : Q ⊆ P := by
    intro q hq
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp (hT hz)
    exact hp
  rw [hA, ← hQ] at hLoss
  have hloss' : P.card*(P.card-Q.card) ≤ 48 * massConstant * (distinctDistances P + 1)^3 := calc
    _ ≤ m^2*(P.card-Q.card) := Nat.mul_le_mul_right _ hmn.le
    _ ≤ 48 * (massConstant * (palette P).card^3) := hLoss
    _ ≤ 48 * (massConstant * (distinctDistances P + 1)^3) := by gcongr; exact palette_size P
    _ = _ := by ring
  have hhalf : P.card ≤ 2 * Q.card := by
    have hQle := Finset.card_mono hQP
    have hd : 96 * massConstant * (distinctDistances P+1)^3 ≤
        cutoff * (distinctDistances P+2)^3 := by
      exact Nat.mul_le_mul (le_max_right _ _) (Nat.pow_le_pow_left (by omega) _)
    have hx : P.card * (2*(P.card-Q.card)) < P.card * P.card := by
      have e := hd.trans_lt hgap
      nlinarith
    have hp : 0 < P.card := by by_contra! e; simp_all
    have := (Nat.mul_lt_mul_left hp).mp hx
    omega
  refine ⟨Q,hQP,hhalf,hloss',?_⟩
  intro U hU
  obtain ⟨V,hUV,hV⟩ := enlarge U 2 (by decide) hU
  let F := Frame.ofPlane V hV
  have hi : (Q.filter fun x ↦ x ∈ U).card ≤ (bag T F).card := by
    apply Finset.card_le_card_of_injOn WithLp.ofLp _ (WithLp.ofLp_injective 2).injOn
    intro x hx
    obtain ⟨hxQ,hxU⟩ := Finset.mem_filter.mp hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hxQ
    obtain ⟨t,eq,_⟩ := exists_point_ofPlane V hV _ (hUV hxU)
    exact Finset.mem_filter.mpr ⟨hy,t,eq⟩
  exact Nat.lt_succ_iff.mp (hi.trans_lt (hBags F))
end Erdos1083.Spherical3HeavyLines
end File_Spherical3HeavyLines

section File_Spherical3LineEventual
/-  # Power-gap version of spherical projective-line pruning -/
namespace Erdos1083.Spherical3HeavyLines
open Filter Hopf4
theorem eventual_gap (C : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, (s:ℝ) < (n:ℝ)^((2:ℝ)/3-δ) → C*(s+2)^3 < n^2 := by
  have hh := ((tendsto_rpow_atTop (show 0<3*δ by linarith)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_gt_atTop (27*(C:ℝ))
  filter_upwards [hh,eventually_ge_atTop (8*C+1)] with n hn hn' s hs
  have h1 : 0 < n := by omega
  have hR : (0:ℝ)<n := by exact_mod_cast h1
  change 27*(C:ℝ) < (n:ℝ)^(3*δ) at hn
  by_cases hz : s = 0
  · subst s; norm_num; nlinarith
  have hS : (s:ℝ)+2 ≤ 3*(n:ℝ)^((2:ℝ)/3-δ) := by
    have h0 : (1:ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
    linarith
  have e := calc (C:ℝ)*((s:ℝ)+2)^3 ≤ (C:ℝ)*(3*(n:ℝ)^((2:ℝ)/3-δ))^3 := by gcongr
                 _ = (27*(C:ℝ))*(n:ℝ)^(((2:ℝ)/3-δ)*3) := by
                     rw [Real.rpow_mul hR.le,Real.rpow_ofNat]; ring
                 _ < (n:ℝ)^(3*δ)*(n:ℝ)^(((2:ℝ)/3-δ)*3) := by gcongr
                 _ = (n:ℝ)^2 := by
                     rw [←Real.rpow_add hR,show 3*δ+((2:ℝ)/3-δ)*3=2 by ring,Real.rpow_two]
  exact_mod_cast e
end Erdos1083.Spherical3HeavyLines
end File_Spherical3LineEventual

