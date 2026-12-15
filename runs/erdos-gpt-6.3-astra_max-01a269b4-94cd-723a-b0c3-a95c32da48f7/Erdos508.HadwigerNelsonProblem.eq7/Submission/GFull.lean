import Submission.GArc
import Submission.GLink
/-! # Excluding five labels at hard points -/

namespace Erdos508.Geom.Cover
open Real Set Topology Filter
noncomputable section

private def many (x : BitVec 5) := x &&& (x+31) ≠ 0
private def cyc (a b c d e f : BitVec 5) :=
  many a ∧ many b ∧ many c ∧ many d ∧ many e ∧ many f ∧
  a &&& b = 0 ∧ b &&& c = 0 ∧ c &&& d = 0 ∧ d &&& e = 0 ∧ e &&& f = 0 ∧ f &&& a = 0 ∧
  a &&& d ≠ 0 ∧ b &&& e ≠ 0 ∧ c &&& f ≠ 0

-- The odd-degree labels form the two-element side of the cut.
private def oddM (a b c d e f : BitVec 5) := a ^^^ b ^^^ c ^^^ d ^^^ e ^^^ f

set_option maxHeartbeats 3000000 in
private lemma cutM {a b c d e f : BitVec 5} (h : cyc a b c d e f) :
    oddM a b c d e f ≠ 0 ∧ oddM a b c d e f ≠ 31 := by
  unfold cyc many at h
  unfold oddM
  bv_decide

set_option maxHeartbeats 5000000 in
private lemma hitM {a b c d e f x y : BitVec 5} (h : cyc a b c d e f)
    (hx : ¬ many x) (hy : ¬ many y) (ny : y ≠ 0)
    (ix : x &&& oddM a b c d e f ≠ 0) (iy : y &&& oddM a b c d e f = 0) :
    x ||| y = a ∨ x ||| y = b ∨ x ||| y = c ∨ x ||| y = d ∨ x ||| y = e ∨ x ||| y = f := by
  unfold cyc many at h
  unfold many at hx hy
  unfold oddM at ix iy
  bv_decide

private lemma smallM {x : BitVec 5} (h : ¬ many x) :
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 4 ∨ x = 8 ∨ x = 16 := by
  unfold many at h
  bv_decide

private lemma compM {x y : BitVec 5} (hx : many x) (hy : many y) (h : x &&& y = 0) :
    ¬ many (~~~(x ||| y)) := by
  unfold many at *
  bv_decide
private lemma GFsq (z : ℂ) : ‖z‖ ^ 2 = z.re*z.re + z.im*z.im := by
  rw [Complex.sq_norm, Complex.normSq_apply]

private lemma GFplus (s t : ℝ) : ‖u s + u t‖^2 = 2 + 2 * cos ((s-t)*(π/3)) := by
  rw [GFsq, sub_mul, Real.cos_sub]
  have f (r : ℝ) := (GFsq (u r)).symm.trans (by rw [un, one_pow] : ‖u r‖^2 = 1)
  have a := f s
  have b := f t
  simp only [Complex.add_re, Complex.add_im, u] at a b ⊢
  linarith

private lemma GFsep {s t : ℝ} (a : 0 < s-t) (b : s-t < 3) :
    u s ≠ u t ∧ u s + u t ≠ 0 := by
  have p : 0 < (s-t)*(π/3) := by positivity
  have q : (s-t)*(π/3) < π := by nlinarith [Real.pi_pos]
  have l := Real.strictAntiOn_cos (show 0 ∈ Icc (0:ℝ) π from ⟨le_rfl,Real.pi_pos.le⟩)
    ⟨p.le,q.le⟩ p
  have r := Real.strictAntiOn_cos ⟨p.le,q.le⟩ (show π ∈ Icc (0:ℝ) π from ⟨Real.pi_pos.le,le_rfl⟩) q
  rw [Real.cos_zero] at l
  rw [Real.cos_pi] at r
  have e := GFplus s t
  constructor
  · intro h
    rw [h, ← two_mul, norm_mul, Complex.norm_two, un] at e
    linarith
  · intro h
    rw [h, norm_zero] at e
    linarith

private lemma negU (t : ℝ) : u (t+3) = -u t := by
  have e : (t+3)*(π/3) = t*(π/3) + π := by ring
  apply Complex.ext <;> simp [u,e]

variable (C : Cover)

private def Both (p : ℂ) (t : ℝ) (i : Hue) :=
  ∀ j, j ≠ i → C.Live p t j ∨ C.Live p (t+3) j

private lemma GFall {p : ℂ} {t : ℝ} {i : Hue} (s : C.Both p t i) :
    ∀ᶠ r in 𝓝 t, C.Both p r i := by
  unfold Both
  apply eventually_all.mpr
  intro j
  by_cases hj : j = i
  · exact Eventually.of_forall fun _ e => False.elim (e hj)
  rcases s j hj with h|h
  · exact h.eventually_nhds.mono fun _ a _ => Or.inl a
  · have c : Continuous (fun r : ℝ => r+3) := by fun_prop
    exact ((c.tendsto t).eventually h.eventually_nhds).mono fun _ a _ => Or.inr a

private lemma GFback {p : ℂ} {t : ℝ} {i : Hue} (hp : i ∈ C.L p)
    (s : C.Both p t i) {y : ℂ} (d : dist p y = 1) (m : i ∈ C.L y) :
    y = p - u t ∨ y = p + u t := by
  let f (r : ℝ) := p - u t + u r
  have ft : Tendsto f (𝓝 t) (𝓝 p) := by
    have c : Continuous f := continuous_const.add uc
    simpa only [f, sub_add_cancel] using c.tendsto t
  have fe : ∀ᶠ r in 𝓝 t, dist (f r) p ≠ 2 := by
    have a := ft.dist (tendsto_const_nhds (x := p))
    exact a.eventually (eventually_ne_nhds (by simp))
  have h : C.Live (p-u t) t i := by
    filter_upwards [(eventually_all.mpr (fun k : Hue => show ∀ᶠ r in 𝓝 t, C.Live p t k → C.Live p r k from by
      by_cases a : C.Live p t k
      · exact a.eventually_nhds.mono fun _ m _ => m
      · exact Eventually.of_forall fun _ m => False.elim (a m))),fe] with r ar er
    change i ∈ C.L (f r)
    obtain ⟨j,hj⟩ := C.cover (f r)
    by_cases b : j = i
    · exact b ▸ hj
    -- On the opposite arc the fixed point p - u t already sweeps f r.
    obtain ⟨w, live, e⟩ : ∃ w, C.Live p w j ∧ dist (f r) (p + u w) = 1 := by
      rcases s j b with a|a
      · exact ⟨r,ar j a,by simp [f,dist_eq_norm_sub,un]⟩
      · exact ⟨t+3,a,by rw [negU, ← sub_eq_add_neg]; simp [f,dist_eq_norm_sub,un]⟩
    rcases C.sweep live e hj with he|he
    · rwa [he]
    · exact False.elim (er (by rw [he]; simp [dist_eq_norm_sub, un]))
  rcases C.sweep h (show dist y (p-u t + u t) = 1 by simpa [dist_comm] using d) m with he|he
  · exact Or.inl he
  · exact Or.inr (by rw [he]; ring)

private lemma GFwide {p : ℂ} {t : ℝ} {i : Hue} (hp : i ∈ C.L p)
    (s : C.Both p t i) : ∀ y : ℂ, dist p y = 1 → i ∉ C.L y := by
  intro y d m
  have a : ∀ᶠ r in 𝓝[>] t, t < r := self_mem_nhdsWithin
  have b := (C.GFall s).and (eventually_lt_nhds (show t < t+3 by linarith))
  obtain ⟨r,tr,hr,rt⟩ := (a.and (b.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨ne,na⟩ := GFsep (sub_pos.mpr tr) (show r-t < 3 by linarith)
  rcases C.GFback hp s d m with ht|ht <;> rcases C.GFback hp hr d m with he|he
  · exact ne (by linear_combination he - ht)
  · exact na (by linear_combination ht - he)
  · exact na (by linear_combination he - ht)
  · exact ne (by linear_combination ht - he)

private abbrev M := BitVec 5
private def vals (x : M) : Set Hue := {i | x[i.val] = true}
private def atM (i : Hue) : M := 1 <<< i.val

private lemma vals_at (i : Hue) : vals (atM i) = {i} := by
  ext j
  change (atM i)[j.val] = true ↔ j = i
  revert i j
  decide

private lemma atProps (i : Hue) : ¬ many (atM i) ∧ atM i ≠ 0 := by
  unfold many
  revert i
  decide

private lemma vals_small {m : M} (h : ¬ many m) : ∃ i, vals m ⊆ {i} := by
  rcases smallM h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨0, fun j hj => by simp [vals] at hj⟩
  · exact ⟨0, (vals_at 0).subset⟩
  · exact ⟨1, (vals_at 1).subset⟩
  · exact ⟨2, (vals_at 2).subset⟩
  · exact ⟨3, (vals_at 3).subset⟩
  · exact ⟨4, (vals_at 4).subset⟩

private lemma reprM (S : Set Hue) : ∃ x, vals x = S := by
  classical
  let b (i : Hue) := decide (i ∈ S)
  refine ⟨BitVec.ofBoolListBE [b 4,b 3,b 2,b 1,b 0], ?_⟩
  ext i
  change (BitVec.ofBoolListBE [b 4,b 3,b 2,b 1,b 0])[i.val] = true ↔ i ∈ S
  rw [BitVec.getElem_ofBoolListBE]
  fin_cases i <;> simp [b]

private lemma disM {x y : M} : x &&& y = 0 ↔ ∀ i ∈ vals x, i ∉ vals y := by
  constructor
  · intro h i hi hj
    have e := congrArg (fun m : M => m[i.val]) h
    simp [vals] at hi hj
    simp [hi,hj] at e
  · intro h
    apply BitVec.eq_of_getElem_eq
    intro i hi
    have a := h ⟨i,hi⟩
    simp [vals] at a
    simpa using a

private lemma valOr (x y : M) : vals (x ||| y) = vals x ∪ vals y := by
  ext i
  simp [vals]

private lemma properM {x : M} (h : x ≠ 0 ∧ x ≠ 31) : ∃ i j, i ∈ vals x ∧ j ∉ vals x := by
  have a : ∃ i, i ∈ vals x := by
    by_contra! n
    apply h.1
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simpa [vals] using n ⟨i,hi⟩
  obtain ⟨i,hi⟩ := a
  refine ⟨i,?_⟩
  by_contra! n
  apply h.2
  change x = BitVec.allOnes 5
  apply BitVec.eq_of_getElem_eq
  intro j hj
  rw [BitVec.getElem_allOnes]
  exact n ⟨j,hj⟩ hi

private lemma goodSeq (p : ℂ) : ∃ t : ℝ, ∀ n : ℕ, C.Good p (t+n) := by
  have o : IsOpen {t | C.Good p t} := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    change C.Good p t at ht
    filter_upwards [ht,ht.eventually_nhds] with s e hs
    exact hs.mono fun _ eq => eq.trans e.symm
  have d : Dense (⋂ n : ℕ, (Homeomorph.addRight (n : ℝ)) ⁻¹' {t | C.Good p t}) :=
    dense_iInter_of_isOpen (fun n => o.preimage (Homeomorph.addRight (n : ℝ)).continuous)
      (fun n => (Homeomorph.addRight (n : ℝ)).isOpenQuotientMap.dense_preimage_iff.mpr
        (C.good_dense p))
  obtain ⟨t,ht⟩ := d.nonempty
  exact ⟨t,mem_iInter.mp ht⟩

private lemma GFcycle {p : ℂ} (all : ∀ i, i ∈ C.L p) (h : C.Hard p)
    (t : ℝ) (g : ∀ n : ℕ, C.Good p (t+n)) (v : ℕ → M)
    (hv : ∀ n : ℕ, vals (v n) = C.P p (t+n)) :
    cyc (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) := by
  have live (n : ℕ) (i : Hue) (hi : i ∈ vals (v n)) : C.Live p (t+n) i := by
    rw [hv] at hi
    filter_upwards [g n] with s e using e.symm ▸ hi
  have m (n : ℕ) : many (v n) := by
    by_contra e
    obtain ⟨i,hi⟩ := vals_small e
    rw [hv] at hi
    exact C.singleton i (all i) _ (by simp [dist_comm p,dist_eq_norm_sub,un]) hi
  have adj (n : ℕ) : v n &&& v (n+1) = 0 := by
    apply disM.mpr
    intro i hi
    rw [hv, Nat.cast_add, Nat.cast_one, ← add_assoc]
    exact C.step (live n i hi)
  have last : v 5 &&& v 0 = 0 := by
    apply disM.mpr
    have e : u (t+(6:ℕ)) = u (t+(0:ℕ)) := by
      rw [show t+(6:ℕ) = (t+(0:ℕ)+3)+3 by push_cast; ring, negU, negU, neg_neg]
    have a := disM.mp (adj 5)
    change ∀ i ∈ vals (v 5), i ∉ vals (v 6) at a
    simp only [hv,P,e] at a ⊢
    exact a
  have opp (n : ℕ) : v n &&& v (n+3) ≠ 0 := by
    intro e
    obtain ⟨i,hi⟩ := vals_small (compM (m n) (m (n+3)) e)
    obtain ⟨y,hy,d⟩ := h i (all i)
    apply C.GFwide (t := t+n) (all i) _ y d hy
    intro j ji
    have mem : j ∈ vals (v n ||| v (n+3)) := by
      by_contra no
      apply ji
      apply hi
      simp [vals] at no ⊢
      exact no
    rw [valOr] at mem
    rcases mem with a|a
    · exact Or.inl (live n j a)
    · right
      simpa only [Nat.cast_add,Nat.cast_ofNat,add_assoc] using live (n+3) j a
  exact ⟨m 0,m 1,m 2,m 3,m 4,m 5,adj 0,adj 1,adj 2,adj 3,adj 4,last,opp 0,opp 1,opp 2⟩

theorem four (p : ℂ) (h : C.Hard p) : (C.L p).ncard ≤ 4 := by
  by_cases hu : C.L p = univ
  swap
  · have k := ncard_lt_ncard (ssubset_univ_iff.mpr hu)
    apply Nat.le_of_lt_succ
    simpa [Hue,Nat.card_eq_fintype_card] using k
  exfalso
  have all (i : Hue) : i ∈ C.L p := hu.symm ▸ mem_univ i
  obtain ⟨t,g⟩ := C.goodSeq p
  choose v hv using fun n : ℕ => reprM (C.P p (t+n))
  have cycle := C.GFcycle all h t g v hv
  let X := oddM (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)
  obtain ⟨i,j,hi,hj⟩ := properM (cutM cycle)
  obtain ⟨a,_,b,_,ha,hb,hs⟩ := C.linked p (vals X) i j (all i) (all j) hi hj
  have ia : atM a &&& X ≠ 0 := fun e => disM.mp e a (by simp [vals_at]) ha
  have ib : atM b &&& X = 0 := disM.mpr (by simpa [vals_at] using hb)
  have no (n : ℕ) (e : atM a ||| atM b = v n) : False := by
    have bad : C.P p (t+n) = {a,b} := by
      rw [← hv, ← e, valOr, vals_at, vals_at]
      ext k
      simp [or_comm]
    exact hs _ (by simp [dist_comm p,dist_eq_norm_sub,un]) bad.subset
  rcases hitM cycle (atProps a).1 (atProps b).1 (atProps b).2 ia ib with e|e|e|e|e|e
  · exact no 0 e
  · exact no 1 e
  · exact no 2 e
  · exact no 3 e
  · exact no 4 e
  · exact no 5 e

end
end Erdos508.Geom.Cover
