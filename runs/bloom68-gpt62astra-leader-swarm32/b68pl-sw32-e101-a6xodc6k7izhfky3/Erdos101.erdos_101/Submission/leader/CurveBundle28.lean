import Submission.Patch28

/-! # Thom sign codes for ordering sites of a real algebraic curve

The vertical derivative signs at a real root, together with the derivative
signs at a line-test value, determine their relative order.  Only univariate
polynomial differentiation, monotonicity, and root bounds are needed. -/

namespace Erdos101.Thom28
open Polynomial Finset Set
open scoped Polynomial
noncomputable section

def phase (x : ℝ) : Fin 3 := if x < 0 then 0 else if x = 0 then 1 else 2

@[simp] theorem phase_zero : phase 0 = 1 := by simp [phase]

theorem phase_mono : Monotone phase := by
  intro a b h
  unfold phase
  split_ifs <;> first | decide | omega | grind

theorem phase_nonneg {x : ℝ} : (1 : Fin 3) ≤ phase x ↔ 0 ≤ x := by
  unfold phase; split_ifs <;> grind

theorem phase_nonpos {x : ℝ} : phase x ≤ (1 : Fin 3) ↔ x ≤ 0 := by
  unfold phase; split_ifs <;> grind

/-- A common degree bound suffices even for polynomials with varying coefficients. -/
def Match (d : ℕ) (p : ℝ[X]) (x : ℝ) (q : ℝ[X]) (y : ℝ) : Prop :=
  ∀ j ≤ d, phase ((Polynomial.derivative^[j] p).eval x) = phase ((Polynomial.derivative^[j] q).eval y)

theorem Match.val {d p x q y} (h : Match d p x q y) : phase (p.eval x) = phase (q.eval y) := h 0 (Nat.zero_le _)

theorem Match.tail {d p x q y} (h : Match (d+1) p x q y) : Match d p.derivative x q.derivative y := by
  intro j hj
  simpa only [Function.iterate_succ_apply] using h (j+1) (by omega)

theorem Match.cons {d p x q y} (h : phase (p.eval x) = phase (q.eval y))
    (t : Match d p.derivative x q.derivative y) : Match (d+1) p x q y := by
  rintro (_ | j) hj
  · exact h
  · simpa only [Function.iterate_succ_apply] using t j (by omega)

theorem Match.symm {d p x q y} (h : Match d p x q y) : Match d q y p x := fun j hj => (h j hj).symm

theorem Match.trans {d p x q y r z} (h : Match d p x q y) (g : Match d q y r z) : Match d p x r z :=
  fun j hj => (h j hj).trans (g j hj)

private theorem const_eval {p : ℝ[X]} (hp : p.natDegree ≤ 0) (x y : ℝ) : p.eval x = p.eval y := by
  rw [eq_C_of_natDegree_eq_zero (by omega : p.natDegree = 0)]; simp

private theorem pmono {p : ℝ[X]} {x y : ℝ} (h : ∀ z ∈ Icc x y, 0 ≤ p.derivative.eval z) :
    MonotoneOn (fun z => p.eval z) (Icc x y) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) p.continuous.continuousOn (fun z _ => p.hasDerivWithinAt z _)
  exact fun z hz => h z (interior_subset hz)

private theorem panti {p : ℝ[X]} {x y : ℝ} (h : ∀ z ∈ Icc x y, p.derivative.eval z ≤ 0) :
    AntitoneOn (fun z => p.eval z) (Icc x y) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) p.continuous.continuousOn (fun z _ => p.hasDerivWithinAt z _)
  exact fun z hz => h z (interior_subset hz)

/-- Each full derivative-sign class is convex on the real line. -/
theorem match_between (d : ℕ) {p : ℝ[X]} (hp : p.natDegree ≤ d) {x z y : ℝ}
    (hxz : x ≤ z) (hzy : z ≤ y) (h : Match d p x p y) : Match d p x p z := by
  induction d generalizing p x z y with
  | zero =>
    intro j hj
    obtain rfl : j = 0 := by omega
    simp only [Function.iterate_zero_apply, const_eval hp x z]
  | succ d ih =>
    have hd := natDegree_derivative_le p
    have hj : p.derivative.natDegree ≤ d := by omega
    have seg (w) (hw : w ∈ Icc x y) := ih hj hw.1 hw.2 h.tail
    refine Match.cons ?_ (seg z ⟨hxz,hzy⟩)
    have lexy := hxz.trans hzy
    by_cases pos : 0 ≤ p.derivative.eval x
    · have mono := pmono (p := p) (fun w hw => phase_nonneg.mp (by rw [← (seg w hw).val]; exact phase_nonneg.mpr pos))
      exact le_antisymm (phase_mono (mono ⟨le_rfl,lexy⟩ ⟨hxz,hzy⟩ hxz))
        (h.val ▸ phase_mono (mono ⟨hxz,hzy⟩ ⟨lexy,le_rfl⟩ hzy))
    · have anti := panti (p := p) (fun w hw => phase_nonpos.mp (by rw [← (seg w hw).val]; exact phase_nonpos.mpr (not_le.mp pos).le))
      exact le_antisymm (h.val ▸ phase_mono (anti ⟨hxz,hzy⟩ ⟨lexy,le_rfl⟩ hzy))
        (phase_mono (anti ⟨le_rfl,lexy⟩ ⟨hxz,hzy⟩ hxz))

/-- Reversed order with pairwise matching sign codes forces the two codes to coincide. -/
theorem match_flip (d : ℕ) {p q : ℝ[X]} (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d)
    {x y u v : ℝ} (hxy : x ≤ y) (hvu : v ≤ u) (hx : Match d p x q u) (hy : Match d p y q v) :
    Match d p x p y := by
  induction d generalizing p q with
  | zero =>
    intro j hj
    obtain rfl : j = 0 := by omega
    simp only [Function.iterate_zero_apply, const_eval hp x y]
  | succ d ih =>
    have hd := natDegree_derivative_le p
    have hdp : p.derivative.natDegree ≤ d := by omega
    have hd' := natDegree_derivative_le q
    have hdq : q.derivative.natDegree ≤ d := by omega
    have pp := ih hdp hdq hx.tail hy.tail
    have qq := (hy.tail.symm.trans pp.symm).trans hx.tail
    have pc (w) (hw : w ∈ Icc x y) := (match_between d hdp hw.1 hw.2 pp).val
    have qc (w) (hw : w ∈ Icc v u) := (match_between d hdq hw.1 hw.2 qq).val
    have vp := pp.val.trans hy.tail.val
    refine Match.cons ?_ pp
    by_cases pos : 0 ≤ p.derivative.eval x
    · have pm := pmono (p := p) (fun w hw => phase_nonneg.mp (by rw [← pc w hw]; exact phase_nonneg.mpr pos))
      have qm := pmono (p := q) (fun w hw => phase_nonneg.mp (by rw [← qc w hw, ← vp]; exact phase_nonneg.mpr pos))
      apply le_antisymm (phase_mono (pm ⟨le_rfl,hxy⟩ ⟨hxy,le_rfl⟩ hxy))
      rw [hx.val,hy.val]
      exact phase_mono (qm ⟨le_rfl,hvu⟩ ⟨hvu,le_rfl⟩ hvu)
    · have neg := phase_nonpos.mpr (not_le.mp pos).le
      have pm := panti (p := p) (fun w hw => phase_nonpos.mp (by rw [← pc w hw]; exact neg))
      have qm := panti (p := q) (fun w hw => phase_nonpos.mp (by rw [← qc w hw, ← vp]; exact neg))
      apply le_antisymm _ (phase_mono (pm ⟨le_rfl,hxy⟩ ⟨hxy,le_rfl⟩ hxy))
      rw [hx.val,hy.val]
      exact phase_mono (qm ⟨le_rfl,hvu⟩ ⟨hvu,le_rfl⟩ hvu)

/-- A sign code identifies a real root even among nonroot comparison values. -/
theorem eq_of_match_root {d : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ d) (pn : p ≠ 0)
    {x y : ℝ} (root : p.eval x = 0) (m : Match d p x p y) : x = y := by
  have forward {x y : ℝ} (hxy : x < y) (rn : p.eval x = 0) (h : Match d p x p y) : False := by
    apply pn
    apply eq_zero_of_infinite_isRoot
    apply (Set.Icc_infinite hxy).mono
    intro z hz
    have hv := (match_between d hp hz.1 hz.2 h).val
    have hs : phase (p.eval z) = 1 := by rw [← hv,rn,phase_zero]
    exact le_antisymm (phase_nonpos.mp hs.le) (phase_nonneg.mp hs.ge)
  rcases lt_trichotomy x y with h|h|h
  · exact (forward h root m).elim
  · exact h
  · have hs : phase (p.eval y) = 1 := by rw [← m.val,root,phase_zero]
    exact (forward h (le_antisymm (phase_nonpos.mp hs.le) (phase_nonneg.mp hs.ge)) m.symm).elim

/-- The relative order of a root and test value is determined by their two codes,
even as the polynomial varies. -/
theorem root_test_compare {d : ℕ} {p q : ℝ[X]} (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d)
    (pn : p ≠ 0) (qn : q ≠ 0) {x y u v : ℝ} (rn : p.eval x = 0) (sn : q.eval u = 0)
    (hr : Match d p x q u) (ht : Match d p y q v) : (x ≤ y ↔ u ≤ v) ∧ (y ≤ x ↔ v ≤ u) := by
  have imp {x y u v : ℝ} {p q : ℝ[X]} (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) (qn : q ≠ 0)
      (sn : q.eval u = 0) (hr : Match d p x q u) (ht : Match d p y q v) (xy : x ≤ y) : u ≤ v := by
    by_contra! vu
    have h := match_flip d hp hq xy vu.le hr ht
    exact vu.ne (eq_of_match_root hq qn sn ((hr.symm.trans h).trans ht)).symm
  constructor
  · exact ⟨imp hp hq qn sn hr ht, imp hq hp pn rn hr.symm ht.symm⟩
  · constructor
    · intro yx
      by_contra! uv
      have h := match_flip d hp hq yx uv.le ht hr
      exact uv.ne (eq_of_match_root hq qn sn ((hr.symm.trans h.symm).trans ht))
    · intro vu
      by_contra! xy
      have h := match_flip d hq hp vu xy.le ht.symm hr.symm
      exact xy.ne (eq_of_match_root hp pn rn ((hr.trans h.symm).trans ht.symm))


/-- The specialized vertical polynomial of a bivariate input. -/
abbrev fibre (F : Polynomial (Polynomial ℝ)) (x : ℝ) := F.map (evalRingHom x)

private theorem test_eval (F : Polynomial (Polynomial ℝ)) (r : ℝ[X]) (k : ℕ) (x : ℝ) :
    ((Polynomial.derivative^[k] (fibre F x)).eval (r.eval x)) = (((Polynomial.derivative^[k] F).eval r).eval x) := by
  rw [fibre,iterate_derivative_map,eval_map]
  exact eval₂_hom (evalRingHom x) r

private theorem test_degree {F : Polynomial (Polynomial ℝ)} {e d : ℕ}
    (he : ∀ i, (F.coeff i).natDegree ≤ e) (hd : F.natDegree ≤ d) (r : ℝ[X]) (j : ℕ) :
    ((Polynomial.derivative^[j] F).eval r).natDegree ≤ e + r.natDegree*d := by
  let G := Polynomial.derivative^[j] F
  have hdeg : G.natDegree ≤ d := (natDegree_iterate_derivative F j).trans (Nat.sub_le ..) |>.trans hd
  have hc (i : ℕ) : (G.coeff i).natDegree ≤ e := by
    dsimp [G]; rw [coeff_iterate_derivative]; exact (natDegree_smul_le _ _).trans (he _)
  change (G.eval₂ (RingHom.id _) r).natDegree ≤ _
  rw [eval₂_eq_sum_range]; apply natDegree_sum_le_of_forall_le; intro i hi
  dsimp only [RingHom.id_apply]
  apply natDegree_mul_le.trans (Nat.add_le_add (hc _) _)
  exact natDegree_pow_le.trans (by simpa only [Nat.mul_comm] using Nat.mul_le_mul_left r.natDegree (le_trans (by simpa using hi : i ≤ G.natDegree) hdeg))

/-- A break catalog for comparing the heights of a curve site and a test
polynomial `r` (a line when `r.natDegree ≤ 1`). -/
def breakpoints (F : Polynomial (Polynomial ℝ)) (r : ℝ[X]) (d : ℕ) : Finset ℝ := by
  classical exact (range (d+1)).biUnion fun j => ((Polynomial.derivative^[j] F).eval r).roots.toFinset

theorem breakpoints_le {F : Polynomial (Polynomial ℝ)} {e d : ℕ}
    (he : ∀ i, (F.coeff i).natDegree ≤ e) (hd : F.natDegree ≤ d) (r : ℝ[X]) :
    (breakpoints F r d).card ≤ (d+1) * (e+r.natDegree*d) := by
  classical
  refine Finset.card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _ ∈ range (d+1), (e+r.natDegree*d) := by
      refine sum_le_sum (fun j _ => ?_)
      exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (test_degree he hd r j))
    _ = _ := by simp

private theorem phase_congr_of_avoids (p : ℝ[X]) {lo hi a b : ℝ} (ha : a ∈ Icc lo hi) (hb : b ∈ Icc lo hi)
    (avoid : ∀ x ∈ Icc lo hi, x ∉ p.roots) : phase (p.eval a) = phase (p.eval b) := by
  by_cases hn : p = 0
  · simp [hn]
  have nf (x) (hx : x ∈ Icc lo hi) : p.eval x ≠ 0 := fun hz => avoid x hx ((mem_roots hn).mpr hz)
  have iv {a b : ℝ} (ha : a ∈ Icc lo hi) (hb : b ∈ Icc lo hi) (hab : a ≤ b)
      (hz : 0 ∈ Icc (p.eval a) (p.eval b) ∨ 0 ∈ Icc (p.eval b) (p.eval a)) : False := by
    obtain ⟨z,hz,hzero⟩ : ∃ z ∈ Icc a b, p.eval z = 0 := hz.elim
      (fun h0 => intermediate_value_Icc hab p.continuous.continuousOn h0) (fun h0 => intermediate_value_Icc' hab p.continuous.continuousOn h0)
    exact nf z ⟨ha.1.trans hz.1, hz.2.trans hb.2⟩ hzero
  have nfa := nf _ ha; have nfb := nf _ hb
  by_contra h
  have hor : (0 ∈ Icc (p.eval a) (p.eval b)) ∨ (0 ∈ Icc (p.eval b) (p.eval a)) := by
    simp only [Set.mem_Icc]; unfold phase at h; split_ifs at h <;> grind
  rcases le_total a b with z|z
  · exact iv ha hb z hor
  · exact iv hb ha z hor.symm

/-- Root-vs-test order is constant in every uncut block of a Thom class. -/
theorem block_compare {F : Polynomial (Polynomial ℝ)} {d : ℕ} (hd : F.natDegree ≤ d)
    (r : ℝ[X]) {lo hi x y x' y' : ℝ} (hx : x ∈ Icc lo hi) (hx' : x' ∈ Icc lo hi)
    (hcut : ∀ z ∈ Icc lo hi, z ∉ breakpoints F r d) (nz : fibre F x ≠ 0) (nz' : fibre F x' ≠ 0)
    (h : (fibre F x).eval y = 0) (h' : (fibre F x').eval y' = 0)
    (same : Match d (fibre F x) y (fibre F x') y') :
    (y ≤ r.eval x ↔ y' ≤ r.eval x') ∧ (r.eval x ≤ y ↔ r.eval x' ≤ y') := by
  classical
  apply root_test_compare (natDegree_map_le.trans hd) (natDegree_map_le.trans hd) nz nz' h h' same
  intro j hj
  rw [test_eval,test_eval]
  apply phase_congr_of_avoids _ hx hx'
  intro z hz hc
  exact hcut z hz (Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (by omega),Multiset.mem_toFinset.mpr hc⟩)

/-- Slope at which the row `P` is seen from the center `A`. -/
def bearing (A P : ℝ × ℝ) : ℝ := (P.2-A.2)/(P.1-A.1)

private def joinPoly (P Q : ℝ × ℝ) : ℝ[X] :=
  C (bearing P Q) * (X - C P.1) + C P.2

private theorem join_degree (P Q : ℝ × ℝ) : (joinPoly P Q).natDegree ≤ 1 := by
  dsimp only [joinPoly]
  refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
  refine natDegree_mul_le.trans ?_
  simp only [natDegree_C,zero_add]
  exact (natDegree_sub_le _ _).trans (by simp)

private theorem join_eval (P Q : ℝ × ℝ) (x : ℝ) :
    (joinPoly P Q).eval x = bearing P Q * (x-P.1) + P.2 := by simp [joinPoly]

private theorem bearing_sub {A P Q : ℝ × ℝ} (hpq : P.1 ≠ Q.1) (hpa : P.1 ≠ A.1) (hqa : Q.1 ≠ A.1) :
    bearing A P - bearing A Q = ((Q.1-P.1)*((joinPoly P Q).eval A.1-A.2))/((P.1-A.1)*(Q.1-A.1)) := by
  rw [join_eval]; unfold bearing
  field_simp [sub_ne_zero.mpr hpq.symm, sub_ne_zero.mpr hpa, sub_ne_zero.mpr hqa]
  ring

private def SignEq (x y : ℝ) : Prop := (0 ≤ x ↔ 0 ≤ y) ∧ (x ≤ 0 ↔ y ≤ 0)

private theorem SignEq.refl (x : ℝ) : SignEq x x := ⟨Iff.rfl,Iff.rfl⟩
private theorem SignEq.mul {x x' y y' : ℝ} (hx : SignEq x x') (hy : SignEq y y') : SignEq (x*y) (x'*y') := by
  simp only [SignEq,mul_nonneg_iff,mul_nonpos_iff,hx.1,hx.2,hy.1,hy.2,and_self]
private theorem SignEq.div {x x' y y' : ℝ} (hx : SignEq x x') (hy : SignEq y y') : SignEq (x/y) (x'/y') := by
  simp only [SignEq,div_nonneg_iff,div_nonpos_iff,hx.1,hx.2,hy.1,hy.2,and_self]

private theorem side_constant {lo hi a b w : ℝ} (ha : a ∈ Icc lo hi) (hb : b ∈ Icc lo hi) (hw : w ∉ Icc lo hi) :
    SignEq (w-a) (w-b) := by
  simp only [Set.mem_Icc] at *
  unfold SignEq
  grind

/-- In increasing center abscissa, all bearing comparisons of one pair are
constant on the complementary intervals of these boundedly many abscissae.
The set `D` lists exact ties (otherwise all bearings in one interval could tie). -/
def pairCuts (F : Polynomial (Polynomial ℝ)) (d : ℕ) (P Q : ℝ × ℝ) (D : Finset ℝ) : Finset ℝ :=
  insert P.1 (insert Q.1 (breakpoints F (joinPoly P Q) d ∪ D))

theorem pairCuts_le {F : Polynomial (Polynomial ℝ)} {d e : ℕ}
    (he : ∀ i, (F.coeff i).natDegree ≤ e) (hd : F.natDegree ≤ d) (P Q : ℝ × ℝ) (D : Finset ℝ) :
    (pairCuts F d P Q D).card ≤ (d+1)*(e+d) + D.card + 2 := by
  have h := breakpoints_le he hd (joinPoly P Q)
  have h' : (joinPoly P Q).natDegree*d ≤ d := by simpa using Nat.mul_le_mul_right d (join_degree P Q)
  have h'' := Nat.mul_le_mul_left (d+1) (Nat.add_le_add_left h' e)
  dsimp only [pairCuts]
  have a := card_union_le (breakpoints F (joinPoly P Q) d) D
  have b := card_insert_le Q.1 (breakpoints F (joinPoly P Q) d ∪ D)
  have c := card_insert_le P.1 (insert Q.1 (breakpoints F (joinPoly P Q) d ∪ D))
  omega

/-- Within any uncut closed window a red pair is in the very same STRICT
order at all the sampled centers of a single Thom class. No decomposition of
the whole real curve into continuous arcs is required. -/
theorem strict_bearing_order {F : Polynomial (Polynomial ℝ)} {d : ℕ} (hd : F.natDegree ≤ d)
    {P Q A B : ℝ × ℝ} (pq : P.1 ≠ Q.1) {lo hi : ℝ} (ha : A.1 ∈ Icc lo hi) (hb : B.1 ∈ Icc lo hi)
    {D : Finset ℝ} (ties : bearing A P = bearing A Q → A.1 ∈ D)
    (hc : ∀ z ∈ Icc lo hi, z ∉ pairCuts F d P Q D)
    (nza : fibre F A.1 ≠ 0) (nzb : fibre F B.1 ≠ 0)
    (ra : (fibre F A.1).eval A.2 = 0) (rb : (fibre F B.1).eval B.2 = 0)
    (same : Match d (fibre F A.1) A.2 (fibre F B.1) B.2) :
    (bearing A P < bearing A Q ∧ bearing B P < bearing B Q) ∨
      (bearing A Q < bearing A P ∧ bearing B Q < bearing B P) := by
  classical
  have pa : P.1 ∉ Icc lo hi := fun z => hc _ z (by simp [pairCuts])
  have qa : Q.1 ∉ Icc lo hi := fun z => hc _ z (by simp [pairCuts])
  have aeq : bearing A P ≠ bearing A Q := fun heq => hc A.1 ha (by simp [pairCuts,ties heq])
  have cut (z) (hz : z ∈ Icc lo hi) (hs : z ∈ breakpoints F (joinPoly P Q) d) : False := hc z hz (by simp [pairCuts,hs])
  have cmp := block_compare hd _ ha hb cut nza nzb ra rb same
  have num : SignEq ((joinPoly P Q).eval A.1-A.2) ((joinPoly P Q).eval B.1-B.2) := by
    simpa only [SignEq, sub_nonneg,sub_nonpos] using cmp
  have out : SignEq (bearing A P - bearing A Q) (bearing B P - bearing B Q) := by
    rw [bearing_sub (A := A) pq (fun e => pa (e.symm ▸ ha)) (fun e => qa (e.symm ▸ ha)),
      bearing_sub (A := B) pq (fun e => pa (e.symm ▸ hb)) (fun e => qa (e.symm ▸ hb))]
    exact ((SignEq.refl _).mul num).div ((side_constant ha hb pa).mul (side_constant ha hb qa))
  simp only [SignEq,sub_nonneg,sub_nonpos] at out
  rcases lt_or_gt_of_ne aeq with H | H
  · exact Or.inl ⟨H, lt_of_not_ge (out.1.not.mp H.not_ge)⟩
  · exact Or.inr ⟨H, lt_of_not_ge (out.2.not.mp H.not_ge)⟩

/-- Discrete strip/pair conflicts, witnessed by catalogs of bad abscissae. -/
def CutConf {L q : ℕ} (I : Fin L → Set ℝ) (cuts : Fin q → Fin q → Finset ℝ) (h : Fin L) (v : Fin q) : Finset (Fin q) := by
  classical exact Finset.univ.filter fun u => u ≠ v ∧ ∃ z ∈ cuts v u, z ∈ I h

private theorem cut_budget {L q B : ℕ} (I : Fin L → Set ℝ) (cuts : Fin q → Fin q → Finset ℝ)
    (hc : ∀ u v, u ≠ v → (cuts v u).card ≤ B) (disj : ∀ h h', h ≠ h' → Disjoint (I h) (I h')) :
    ∑ h, ∑ v, (CutConf I cuts h v).card ≤ q*q*B := by
  classical
  let D h v u := (cuts v u).filter fun z => z ∈ I h
  have cd h v : (CutConf I cuts h v).card ≤ ∑ u, (if u ≠ v then (D h v u).card else 0) := by
    rw [card_eq_sum_ones]
    apply le_trans (sum_le_sum (g := fun u => if u ≠ v then (D h v u).card else 0) ?_)
    · exact sum_le_sum_of_subset (subset_univ _)
    intro u hu
    obtain ⟨_,hn,z,hz,hzi⟩ := mem_filter.mp hu
    rw [if_pos hn]
    exact card_pos.mpr ⟨z,mem_filter.mpr ⟨hz,hzi⟩⟩
  have col (u v : Fin q) : ∑ h, (if u ≠ v then (D h v u).card else 0) ≤ B := by
    by_cases ne : u ≠ v
    · simp only [if_pos ne]
      have pd : (↑(univ : Finset (Fin L)) : Set (Fin L)).PairwiseDisjoint (fun h => D h v u) := by
        intro h _ k _ hh
        apply Finset.disjoint_left.mpr; intro z hz hz'
        exact Set.disjoint_left.mp (disj h k hh) (mem_filter.mp hz).2 (mem_filter.mp hz').2
      rw [← card_biUnion pd]
      apply le_trans (card_le_card (t := cuts v u) ?_) (hc _ _ ne)
      intro z hz; obtain ⟨h,_,he⟩ := mem_biUnion.mp hz; exact (mem_filter.mp he).1
    · simp [ne]
  calc
    _ ≤ ∑ h, ∑ v, ∑ u, (if u ≠ v then (D h v u).card else 0) := sum_le_sum fun h _ => sum_le_sum fun v _ => cd h v
    _ = ∑ v, ∑ u, ∑ h, (if u ≠ v then (D h v u).card else 0) := by rw [sum_comm]; apply sum_congr rfl; intro v _; rw [sum_comm]
    _ ≤ ∑ _ : Fin q, ∑ _ : Fin q, B := sum_le_sum fun v _ => sum_le_sum fun u _ => col u v
    _ = _ := by simp [Nat.mul_assoc]

private theorem hot_many {L k n s B : ℕ} (hn : L*k ≤ n) (hnpos : 0<n) (hB : 0<B)
    (mass sw : Fin L → ℕ) (hden : n*n ≤ s * ∑ h, mass h)
    (hcap : ∀ h, mass h ≤ 3*n*k) (htot : ∑ h, sw h ≤ 9*n*n*B) :
    ∃ h, n*k ≤ 2*(s*B) * mass h ∧ sw h ≤ 100*(s*B)*n*k := by
  by_contra! hyp
  have hp (h : Fin L) : 30*s*B*mass h ≤ 15*n*k*B + sw h := by
    by_cases hh : n*k ≤ 2*s*mass h
    · have hhs := hh.trans (by have := Nat.mul_le_mul_left (2*s*mass h) hB; nlinarith only [this] : 2*s*mass h ≤ 2*(s*B)*mass h)
      have hh' := hyp h hhs
      have hm := Nat.mul_le_mul_left (30*s*B) (hcap h)
      nlinarith only [hh',hm,Nat.zero_le (s*B*n*k),Nat.zero_le (n*k*B)]
    · have hh' := Nat.mul_le_mul_left (15*B) (Nat.le_of_not_ge hh)
      nlinarith only [hh',Nat.zero_le (sw h)]
  have hs := sum_le_sum (s := (univ : Finset (Fin L))) fun h _ => hp h
  rw [← Finset.mul_sum] at hs
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hs
  have heq : L*(15*n*k*B) ≤ 15*n*n*B := calc
    _ = (15*n*B)*(L*k) := by ring
    _ ≤ (15*n*B)*n := Nat.mul_le_mul_left _ hn
    _ = _ := by ring
  have hm := Nat.mul_le_mul_left (30*B) hden
  nlinarith only [hm,hs,heq,htot,Nat.mul_pos (Nat.mul_pos hnpos hnpos) hB]

private theorem drank {q k : ℕ} (f : Fin k → Fin q → ℝ) (i0 t : Fin k) (bad : Fin q → Finset (Fin q))
    (noc : ∀ u v, u ≠ v → u ∉ bad v →
      (f i0 v < f i0 u ∧ f t v < f t u) ∨ (f i0 u < f i0 v ∧ f t u < f t v))
    (ord : Equiv.Perm (Fin q)) (hs : Monotone (fun r => f i0 (ord r))) {a b : Fin q} (hab : f t a = f t b) :
    (ord.symm b).val ≤ (ord.symm a).val + (bad a).card + (bad b).card + 1 := by
  classical
  let J := Finset.Ioo (ord.symm a) (ord.symm b)
  have sub : J.map ord.toEmbedding ⊆ bad a ∪ bad b := by
    intro u hu
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hu
    have ⟨h1,h2⟩ := mem_Ioo.mp hv
    have n1 : ord v ≠ a := fun h => h1.ne' (ord.eq_symm_apply.mpr h)
    have n2 : ord v ≠ b := fun h => h2.ne (ord.eq_symm_apply.mpr h)
    have s1 : f i0 a ≤ f i0 (ord v) := by simpa using hs h1.le
    have s2 : f i0 (ord v) ≤ f i0 b := by simpa using hs h2.le
    by_contra notin
    rw [Finset.mem_union,not_or] at notin
    rcases noc (ord v) a n1 notin.1 with h|h <;> rcases noc (ord v) b n2 notin.2 with h'|h' <;> grind
  have hc := (Finset.card_le_card sub).trans (card_union_le _ _)
  simp only [card_map,J,Fin.card_Ioo] at hc
  omega

open Erdos101.Patch28 in
/-- Repeated patterns for a finite sweep whose pair-order changes admit
bounded catalogs. The sweep need not consist of continuous real functions. -/
theorem discrete_bundle_le {L k n q s B m : ℕ} (hn : L*k ≤ n) (hk : 0<k) (hkn : k≤n)
    (hs : 0<s) (hB : 0<B) (hq : q≤3*n) (hbig : patch_threshold (s*B) k m ≤ n*k)
    (E : Fin L → Finset (Fin k × (Fin 3 → Fin q))) (dens : n*n ≤ s*∑ h, (E h).card)
    (hpair : ∀ h j, Set.InjOn (fun e : Fin k × (Fin 3 → Fin q) => (e.1,e.2 j)) (E h))
    (I : Fin L → Set ℝ) (Isep : ∀ h h', h ≠ h' → Disjoint (I h) (I h'))
    (cuts : Fin q → Fin q → Finset ℝ) (cd : ∀ u v, u ≠ v → (cuts v u).card ≤ B)
    (f : Fin L → Fin k → Fin q → ℝ)
    (noc : ∀ h t t₀ u v, u ≠ v → (∀ z ∈ cuts v u, z ∉ I h) →
      (f h t₀ v < f h t₀ u ∧ f h t v < f h t u) ∨ (f h t₀ u < f h t₀ v ∧ f h t u < f h t v))
    (hevent : ∀ h, ∀ e ∈ E h, ∀ j, f h e.1 (e.2 j) = f h e.1 (e.2 0)) :
    ∃ (_h : Fin L) (P : Finset (Fin k × (Fin 3 → Fin (3*wsize (s*B) k)))), k*k ≤ 64*(s*B)*P.card ∧
      ∃ g : Fin m → Fin (3*wsize (s*B) k) → Fin q,
        (∀ t p, p ∈ P → (p.1,fun j => g t (p.2 j)) ∈ E _h) ∧
        (∀ t t' u u', used P u → used P u' → g t u = g t' u' → t = t' ∧ u = u') := by
  classical
  have hcap (h : Fin L) : (E h).card ≤ 3*n*k := by
    have hh := card_le_card_of_injOn (f := fun e : Fin k × (Fin 3 → Fin q) => (e.1,e.2 0))
      (t := (univ : Finset (Fin k × Fin q))) (fun _ _ => mem_univ _) (hpair h 0)
    simp only [card_univ,Fintype.card_prod,Fintype.card_fin] at hh
    nlinarith only [hh,Nat.mul_le_mul_left k hq]
  have cost := cut_budget I cuts cd Isep
  have htot : ∑ h, ∑ v, (CutConf I cuts h v).card ≤ 9*n*n*B := cost.trans (by
    have hh := Nat.mul_le_mul_right B (Nat.mul_le_mul hq hq); nlinarith only [hh])
  obtain ⟨h,hden,hcost⟩ := hot_many hn (hk.trans_le hkn) hB _ _ dens hcap htot
  let deg (v : Fin q) := (CutConf I cuts h v).card
  let S := s*B
  have hS : 0<S := Nat.mul_pos hs hB
  obtain ⟨G,hGE,hm,hslo⟩ := keep_slow hS (E h) deg (hpair h) hden hcost
  let t₀ : Fin k := ⟨0,hk⟩
  let ord := Tuple.sort (fun v => f h t₀ v)
  have hsort : Monotone (fun r => f h t₀ (ord r)) := Tuple.monotone_sort (fun v => f h t₀ v)
  have stable (t : Fin k) (u v : Fin q) (hne : u ≠ v) (hm : u ∉ CutConf I cuts h v) :=
    noc h t t₀ u v hne fun z hz ht => hm (mem_filter.mpr ⟨mem_univ _,hne,z,hz,ht⟩)
  let reidx (e : Fin k × (Fin 3 → Fin q)) := (e.1,fun j => ord.symm (e.2 j))
  have hinj : Function.Injective reidx := by
    intro p v h'
    apply Prod.ext
    · have hh := congrArg (fun p : Fin k × (Fin 3 → Fin q) => p.1) h'
      exact hh
    · funext j
      exact ord.symm.injective (congrFun (congrArg Prod.snd h') j)
  let E' := G.image reidx
  have hct : E'.card = G.card := card_image_of_injective _ hinj
  have hkw : k ≤ wsize S k := by
    dsimp [wsize]
    have h1 : k ≤ S*k := by simpa using Nat.mul_le_mul_right k hS
    have h2 := Nat.mul_le_mul_left S h1
    nlinarith only [h1,h2,Nat.zero_le (S*(S*k))]
  have spread (p : Fin k × (Fin 3 → Fin q)) (hp : p ∈ E') (j : Fin 3) :
      (p.2 0).val ≤ (p.2 j).val + wsize S k ∧ (p.2 j).val ≤ (p.2 0).val + wsize S k := by
    obtain ⟨e,he,rfl⟩ := mem_image.mp hp
    have hit := hevent h e (hGE he) j
    have h1 := drank (f h) t₀ e.1 (CutConf I cuts h) (stable e.1) ord hsort hit
    have h2 := drank (f h) t₀ e.1 (CutConf I cuts h) (stable e.1) ord hsort hit.symm
    have g1 := hslo e he j
    have g2 := hslo e he 0
    dsimp only [reidx,wsize,deg] at *
    constructor <;> nlinarith only [h1,h2,g1,g2]
  obtain ⟨P,hP,g,hg,hgi⟩ := local_bundle (m := m) hk hkn hkw hq E' (by rwa [hct]) spread hbig
  refine ⟨h,P,hP,fun t u => ord (g t u),?_,?_⟩
  · intro t p hp
    obtain ⟨e,he,hcode⟩ := mem_image.mp (hg t p hp)
    convert hGE he using 1
    apply Prod.ext
    · exact (congrArg Prod.fst hcode).symm
    · funext j
      exact (ord.eq_symm_apply).mp (congrFun (congrArg Prod.snd hcode) j).symm
  · intro t t' u u' hu hu' eq
    exact hgi t t' u u' hu hu' (ord.injective eq)

open Erdos101.Patch28 in
/-- A polynomial carrier in one slot suffices for repeated-patch extraction.
It is enough to fix the vertical Thom class *within each window*. The `ties`
catalog bounds exact centers situated on the join of a red pair. -/
theorem curve_bundle_le {L k n q s e d T m : ℕ} (hn : L*k ≤ n) (hk : 0<k) (hkn : k≤n)
    (hs : 0<s) (hq : q≤3*n) (hbig : patch_threshold (s*((d+1)*(e+d)+T+2)) k m ≤ n*k)
    (E : Fin L → Finset (Fin k × (Fin 3 → Fin q))) (dens : n*n ≤ s*∑ h, (E h).card)
    (hpair : ∀ h j, Set.InjOn (fun w : Fin k × (Fin 3 → Fin q) => (w.1,w.2 j)) (E h))
    (lo hi : Fin L → ℝ) (Isep : ∀ h h', h ≠ h' → Disjoint (Set.Icc (lo h) (hi h)) (Set.Icc (lo h') (hi h')))
    (A : Fin L → Fin k → ℝ × ℝ) (arc : ∀ h t, (A h t).1 ∈ Set.Icc (lo h) (hi h))
    (F : Polynomial (Polynomial ℝ)) (he : ∀ i, (F.coeff i).natDegree ≤ e) (hd : F.natDegree ≤ d)
    (nz : ∀ h t, fibre F (A h t).1 ≠ 0) (root : ∀ h t, (fibre F (A h t).1).eval (A h t).2 = 0)
    (same : ∀ h t t', Match d (fibre F (A h t).1) (A h t).2 (fibre F (A h t').1) (A h t').2)
    (red : Fin q → ℝ × ℝ) (uniq : Function.Injective (fun v => (red v).1))
    (D : Fin q → Fin q → Finset ℝ) (small : ∀ u v, u ≠ v → (D v u).card ≤ T)
    (ties : ∀ h t u v, u ≠ v → bearing (A h t) (red u) = bearing (A h t) (red v) → (A h t).1 ∈ D v u)
    (hit : ∀ h, ∀ w ∈ E h, ∀ j, bearing (A h w.1) (red (w.2 j)) = bearing (A h w.1) (red (w.2 0))) :
    let B := (d+1)*(e+d)+T+2
    ∃ (_h : Fin L) (P : Finset (Fin k × (Fin 3 → Fin (3*wsize (s*B) k)))), k*k ≤ 64*(s*B)*P.card ∧
      ∃ g : Fin m → Fin (3*wsize (s*B) k) → Fin q,
        (∀ t w, w ∈ P → (w.1,fun j => g t (w.2 j)) ∈ E _h) ∧
        (∀ t t' u u', used P u → used P u' → g t u = g t' u' → t = t' ∧ u = u') := by
  dsimp only
  refine discrete_bundle_le hn hk hkn hs (by omega) hq hbig E dens hpair _ Isep
    (fun v u => pairCuts F d (red v) (red u) (D v u)) ?_ (fun h t v => bearing (A h t) (red v)) ?_ hit
  · intro u v hn
    have h := pairCuts_le he hd (red v) (red u) (D v u)
    have ht := small u v hn; omega
  · intro h t t₀ u v hne safe
    exact strict_bearing_order hd (fun h => hne.symm (uniq h)) (arc h t₀) (arc h t)
      (fun z => ties h t₀ u v hne z.symm) (fun z hz hc => safe z hc hz)
      (nz h t₀) (nz h t) (root h t₀) (root h t) (same h t₀ t)

/-- Pigeonhole a derivative sign code for an entire event diagram. -/
private theorem split_tags {I K Z : Type*} [Fintype I] [Fintype K] [Fintype Z] [Nonempty Z] [DecidableEq Z]
    (E : I → Finset K) (tag : I → K → Z) :
    ∃ z : Z, ∑ i, (E i).card ≤ Fintype.card Z * ∑ i, ((E i).filter fun w => tag i w = z).card := by
  classical
  have hf (i) : ∑ z, ((E i).filter fun w => tag i w = z).card = (E i).card :=
    (Finset.card_eq_sum_card_fiberwise (f := tag i) (s := E i) (t := (univ : Finset Z)) (by simp)).symm
  let size (z : Z) := ∑ i, ((E i).filter fun w => tag i w = z).card
  obtain ⟨z,_,hz⟩ := Finset.exists_max_image (univ : Finset Z) size univ_nonempty
  refine ⟨z,?_⟩
  calc
    ∑ i, (E i).card = ∑ z, size z := by simp_rw [← hf]; rw [sum_comm]
    _ ≤ ∑ _ : Z, size z := sum_le_sum fun t ht => hz t ht
    _ = _ := by simp [size]

open Erdos101.Patch28 in
/-- Full one-carrier sweep, with no single-branch hypothesis: the centers are
sites of any one nonzero bounded-bidegree polynomial with nonzero vertical
fibres at their abscissae. The windows are any disjoint sets of `k` consecutive
center abscissae; all red abscissae are distinct. The bound `T` is at most four
for generic coordinates in a genuine no-five realization, since the ties are
centers on the line through the tested red pair. -/
theorem arbitrary_curve_bundle_le {L k n q s e d T m : ℕ} (hn : L*k ≤ n) (hk : 0<k) (hkn : k≤n)
    (hs : 0<s) (hq : q≤3*n)
    (hbig : patch_threshold ((s*3^(d+1))*((d+1)*(e+d)+T+2)) k m ≤ n*k)
    (E : Fin L → Finset (Fin k × (Fin 3 → Fin q))) (dens : n*n ≤ s*∑ h, (E h).card)
    (hpair : ∀ h j, Set.InjOn (fun w : Fin k × (Fin 3 → Fin q) => (w.1,w.2 j)) (E h))
    (lo hi : Fin L → ℝ) (Isep : ∀ h h', h ≠ h' → Disjoint (Set.Icc (lo h) (hi h)) (Set.Icc (lo h') (hi h')))
    (A : Fin L → Fin k → ℝ × ℝ) (arc : ∀ h t, (A h t).1 ∈ Set.Icc (lo h) (hi h))
    (F : Polynomial (Polynomial ℝ)) (he : ∀ i, (F.coeff i).natDegree ≤ e) (hd : F.natDegree ≤ d)
    (nz : ∀ h t, fibre F (A h t).1 ≠ 0) (root : ∀ h t, (fibre F (A h t).1).eval (A h t).2 = 0)
    (red : Fin q → ℝ × ℝ) (uniq : Function.Injective (fun v => (red v).1))
    (D : Fin q → Fin q → Finset ℝ) (small : ∀ u v, u ≠ v → (D v u).card ≤ T)
    (ties : ∀ h t u v, u ≠ v → bearing (A h t) (red u) = bearing (A h t) (red v) → (A h t).1 ∈ D v u)
    (hit : ∀ h, ∀ w ∈ E h, ∀ j, bearing (A h w.1) (red (w.2 j)) = bearing (A h w.1) (red (w.2 0))) :
    let S := (s*3^(d+1))*((d+1)*(e+d)+T+2)
    ∃ (_h : Fin L) (P : Finset (Fin k × (Fin 3 → Fin (3*wsize S k)))), k*k ≤ 64*S*P.card ∧
      ∃ g : Fin m → Fin (3*wsize S k) → Fin q,
        (∀ t w, w ∈ P → (w.1,fun j => g t (w.2 j)) ∈ E _h) ∧
        (∀ t t' u u', used P u → used P u' → g t u = g t' u' → t = t' ∧ u = u') := by
  classical
  let Z := Fin (d+1) → Fin 3
  let code (h : Fin L) (t : Fin k) : Z := fun j => phase ((Polynomial.derivative^[j.val] (fibre F (A h t).1)).eval (A h t).2)
  obtain ⟨z,hz⟩ := split_tags E (fun h w => code h w.1)
  let E' h := (E h).filter fun w => code h w.1 = z
  have hden : n*n ≤ (s*3^(d+1)) * ∑ h, (E' h).card := by
    dsimp only [Z] at hz
    simp only [Fintype.card_fun,Fintype.card_fin] at hz
    exact (mul_assoc s (3^(d+1)) _).symm ▸ dens.trans (Nat.mul_le_mul_left s hz)
  let head (h : Fin L) : Fin k := if p : ∃ t, code h t = z then Classical.choose p else ⟨0,hk⟩
  let fixup (h : Fin L) (t : Fin k) : Fin k := if code h t = z then t else head h
  have all (h : Fin L) (t t' : Fin k) : code h (fixup h t) = code h (fixup h t') := by
    by_cases h0 : ∃ i, code h i = z
    · have hh : code h (head h) = z := by simpa [head,h0] using Classical.choose_spec h0
      dsimp only [fixup]; split_ifs <;> grind
    · have no (i : Fin k) : code h i ≠ z := fun hi => h0 ⟨i,hi⟩
      simp [fixup,no]
  let A' h t := A h (fixup h t)
  have sam (h) (t t' : Fin k) : Match d (fibre F (A' h t).1) (A' h t).2 (fibre F (A' h t').1) (A' h t').2 :=
    fun j hj => congrFun (all h t t') (⟨j,by omega⟩ : Fin (d+1))
  have ht' h (w : Fin k × (Fin 3 → Fin q)) (hw : w ∈ E' h) j :
      bearing (A' h w.1) (red (w.2 j)) = bearing (A' h w.1) (red (w.2 0)) := by
    have ⟨hw',hh⟩ := mem_filter.mp hw
    simpa [A',fixup,hh] using hit h w hw' j
  obtain ⟨h,P,hP,g,hg,hgi⟩ := curve_bundle_le hn hk hkn (Nat.mul_pos hs (by positivity : (0:ℕ)<3^(d+1))) hq hbig E' hden
    (fun h j => (hpair h j).mono (by exact_mod_cast filter_subset _ _)) lo hi Isep A'
    (fun h t => arc h _) F he hd (fun h t => nz h _) (fun h t => root h _) sam red uniq D small (fun h t => ties h _) ht'
  exact ⟨h,P,hP,g,fun t w hw => (mem_filter.mp (hg t w hw)).1,hgi⟩


open Erdos101.Patch28 in
/-- Full-window specialization. -/
theorem discrete_bundle {L k n q s B m : ℕ} (hn : n=L*k) (hk : 0<k) (hkn : k≤n)
    (hs : 0<s) (hB : 0<B) (hq : q≤3*n) (hbig : patch_threshold (s*B) k m ≤ n*k)
    (E : Fin L → Finset (Fin k × (Fin 3 → Fin q))) (dens : n*n ≤ s*∑ h, (E h).card)
    (hpair : ∀ h j, Set.InjOn (fun e : Fin k × (Fin 3 → Fin q) => (e.1,e.2 j)) (E h))
    (I : Fin L → Set ℝ) (Isep : ∀ h h', h ≠ h' → Disjoint (I h) (I h'))
    (cuts : Fin q → Fin q → Finset ℝ) (cd : ∀ u v, u ≠ v → (cuts v u).card ≤ B)
    (f : Fin L → Fin k → Fin q → ℝ)
    (noc : ∀ h t t₀ u v, u ≠ v → (∀ z ∈ cuts v u, z ∉ I h) →
      (f h t₀ v < f h t₀ u ∧ f h t v < f h t u) ∨ (f h t₀ u < f h t₀ v ∧ f h t u < f h t v))
    (hevent : ∀ h, ∀ e ∈ E h, ∀ j, f h e.1 (e.2 j) = f h e.1 (e.2 0)) :
    ∃ (_h : Fin L) (P : Finset (Fin k × (Fin 3 → Fin (3*wsize (s*B) k)))), k*k ≤ 64*(s*B)*P.card ∧
      ∃ g : Fin m → Fin (3*wsize (s*B) k) → Fin q,
        (∀ t p, p ∈ P → (p.1,fun j => g t (p.2 j)) ∈ E _h) ∧
        (∀ t t' u u', used P u → used P u' → g t u = g t' u' → t = t' ∧ u = u') :=
  discrete_bundle_le (le_of_eq hn.symm) hk hkn hs hB hq hbig E dens hpair I Isep cuts cd f noc hevent

open Erdos101.Patch28 in
/-- Full-window specialization. -/
theorem curve_bundle {L k n q s e d T m : ℕ} (hn : n=L*k) (hk : 0<k) (hkn : k≤n)
    (hs : 0<s) (hq : q≤3*n) (hbig : patch_threshold (s*((d+1)*(e+d)+T+2)) k m ≤ n*k)
    (E : Fin L → Finset (Fin k × (Fin 3 → Fin q))) (dens : n*n ≤ s*∑ h, (E h).card)
    (hpair : ∀ h j, Set.InjOn (fun w : Fin k × (Fin 3 → Fin q) => (w.1,w.2 j)) (E h))
    (lo hi : Fin L → ℝ) (Isep : ∀ h h', h ≠ h' → Disjoint (Set.Icc (lo h) (hi h)) (Set.Icc (lo h') (hi h')))
    (A : Fin L → Fin k → ℝ × ℝ) (arc : ∀ h t, (A h t).1 ∈ Set.Icc (lo h) (hi h))
    (F : Polynomial (Polynomial ℝ)) (he : ∀ i, (F.coeff i).natDegree ≤ e) (hd : F.natDegree ≤ d)
    (nz : ∀ h t, fibre F (A h t).1 ≠ 0) (root : ∀ h t, (fibre F (A h t).1).eval (A h t).2 = 0)
    (same : ∀ h t t', Match d (fibre F (A h t).1) (A h t).2 (fibre F (A h t').1) (A h t').2)
    (red : Fin q → ℝ × ℝ) (uniq : Function.Injective (fun v => (red v).1))
    (D : Fin q → Fin q → Finset ℝ) (small : ∀ u v, u ≠ v → (D v u).card ≤ T)
    (ties : ∀ h t u v, u ≠ v → bearing (A h t) (red u) = bearing (A h t) (red v) → (A h t).1 ∈ D v u)
    (hit : ∀ h, ∀ w ∈ E h, ∀ j, bearing (A h w.1) (red (w.2 j)) = bearing (A h w.1) (red (w.2 0))) :
    let B := (d+1)*(e+d)+T+2
    ∃ (_h : Fin L) (P : Finset (Fin k × (Fin 3 → Fin (3*wsize (s*B) k)))), k*k ≤ 64*(s*B)*P.card ∧
      ∃ g : Fin m → Fin (3*wsize (s*B) k) → Fin q,
        (∀ t w, w ∈ P → (w.1,fun j => g t (w.2 j)) ∈ E _h) ∧
        (∀ t t' u u', used P u → used P u' → g t u = g t' u' → t = t' ∧ u = u') :=
  curve_bundle_le (le_of_eq hn.symm) hk hkn hs hq hbig E dens hpair lo hi Isep A arc F he hd nz root same red uniq D small ties hit

open Erdos101.Patch28 in
/-- Full-window specialization. -/
theorem arbitrary_curve_bundle {L k n q s e d T m : ℕ} (hn : n=L*k) (hk : 0<k) (hkn : k≤n)
    (hs : 0<s) (hq : q≤3*n)
    (hbig : patch_threshold ((s*3^(d+1))*((d+1)*(e+d)+T+2)) k m ≤ n*k)
    (E : Fin L → Finset (Fin k × (Fin 3 → Fin q))) (dens : n*n ≤ s*∑ h, (E h).card)
    (hpair : ∀ h j, Set.InjOn (fun w : Fin k × (Fin 3 → Fin q) => (w.1,w.2 j)) (E h))
    (lo hi : Fin L → ℝ) (Isep : ∀ h h', h ≠ h' → Disjoint (Set.Icc (lo h) (hi h)) (Set.Icc (lo h') (hi h')))
    (A : Fin L → Fin k → ℝ × ℝ) (arc : ∀ h t, (A h t).1 ∈ Set.Icc (lo h) (hi h))
    (F : Polynomial (Polynomial ℝ)) (he : ∀ i, (F.coeff i).natDegree ≤ e) (hd : F.natDegree ≤ d)
    (nz : ∀ h t, fibre F (A h t).1 ≠ 0) (root : ∀ h t, (fibre F (A h t).1).eval (A h t).2 = 0)
    (red : Fin q → ℝ × ℝ) (uniq : Function.Injective (fun v => (red v).1))
    (D : Fin q → Fin q → Finset ℝ) (small : ∀ u v, u ≠ v → (D v u).card ≤ T)
    (ties : ∀ h t u v, u ≠ v → bearing (A h t) (red u) = bearing (A h t) (red v) → (A h t).1 ∈ D v u)
    (hit : ∀ h, ∀ w ∈ E h, ∀ j, bearing (A h w.1) (red (w.2 j)) = bearing (A h w.1) (red (w.2 0))) :
    let S := (s*3^(d+1))*((d+1)*(e+d)+T+2)
    ∃ (_h : Fin L) (P : Finset (Fin k × (Fin 3 → Fin (3*wsize S k)))), k*k ≤ 64*S*P.card ∧
      ∃ g : Fin m → Fin (3*wsize S k) → Fin q,
        (∀ t w, w ∈ P → (w.1,fun j => g t (w.2 j)) ∈ E _h) ∧
        (∀ t t' u u', used P u → used P u' → g t u = g t' u' → t = t' ∧ u = u') :=
  arbitrary_curve_bundle_le (le_of_eq hn.symm) hk hkn hs hq hbig E dens hpair lo hi Isep A arc F he hd nz root red uniq D small ties hit

#print axioms arbitrary_curve_bundle_le
#print axioms arbitrary_curve_bundle
end
end Erdos101.Thom28
