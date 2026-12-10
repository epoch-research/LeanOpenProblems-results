import FormalConjecturesUtil
import Submission.ComplexAnnulus25

/-! Finite projection menus and transitive annular orders for concurrent complex lines. -/

namespace Erdos101.ComplexOrder25
open Set Finset Complex

/-- Projection of a complex difference onto an oriented real axis. -/
def score (a v : ℂ) : ℝ := (a*v).re
@[simp] theorem score_add (a v w : ℂ) : score a (v+w) = score a v+score a w := by
  simp [score,mul_add]
@[simp] theorem score_neg (a v : ℂ) : score a (-v) = -score a v := by simp [score]
@[simp] theorem score_rmul (a v : ℂ) (x : ℝ) : score a (v*x) = score a v*x := by
  simp [score,←mul_assoc]

theorem abs_score (a v : ℂ) : |score a v| ≤ ‖a‖*‖v‖ := by
  simpa [score,norm_mul] using Complex.abs_re_le_norm (a*v)

private noncomputable def dir (z : ℂ) : Circle := by
  classical
  exact if hz : z=0 then 1 else ⟨z / (‖z‖ : ℂ), by
    change z / (‖z‖ : ℂ) ∈ Metric.sphere 0 1
    rw [mem_sphere_zero_iff_norm]
    simpa [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg z)]
      using div_self (norm_ne_zero_iff.mpr hz)⟩

private lemma dir_scale (z : ℂ) : (dir z : ℂ)*(‖z‖ : ℂ) = z := by
  by_cases hz : z=0
  · simp [hz]
  · simp [dir,hz,Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)]

private abbrev State (ι : Type*) := Circle × (ι → Circle)
private abbrev Key := (ℂ × ℂ) × ℝ
private def OK {ι : Type*} (x : State ι) (a b : ℂ) (s : ℝ) :=
    ∀ i : ι, 1 < s*|score a (x.2 i)| ∧ 1 < s*|score b ((x.1:ℂ)*(x.2 i:ℂ))| ∧
      0 < score a (x.2 i) * score b ((x.1 : ℂ)*(x.2 i : ℂ))

private theorem open_ok {ι : Type*} [Fintype ι] (j : Key) :
    IsOpen {x : State ι | OK x j.1.1 j.1.2 j.2} := by
  simp only [OK,Set.ofPred_forall,Set.ofPred_and]
  apply isOpen_iInter_of_finite
  intro i
  unfold score
  apply IsOpen.inter (isOpen_lt continuous_const (by fun_prop))
  exact IsOpen.inter (isOpen_lt continuous_const (by fun_prop)) (isOpen_lt continuous_const (by fun_prop))

private theorem cover_ok {ι : Type*} [Fintype ι] (x : State ι) : ∃ j : Key, OK x j.1.1 j.1.2 j.2 := by
  classical
  obtain ⟨a,ha⟩ := (Finset.univ.image fun i : ι => (x.2 i : ℂ).re/(x.2 i : ℂ).im).exists_notMem
  let u : ℂ := 1 + (a:ℂ)*I
  have hu (i : ι) : score u (x.2 i) ≠ 0 := by
    simp only [score,u,add_mul,one_mul,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
      Complex.I_re,mul_zero,Complex.ofReal_im,mul_zero,sub_zero,zero_mul,
      Complex.mul_im,Complex.I_im,mul_one,zero_sub]
    by_contra he
    by_cases hzi : (x.2 i : ℂ).im=0
    · have hzr : (x.2 i : ℂ).re=0 := by simpa [hzi] using he
      exact (Circle.coe_ne_zero _) (Complex.ext hzr hzi)
    · apply ha
      apply mem_image.mpr
      exact ⟨i,mem_univ _,(div_eq_iff hzi).mpr (by linarith)⟩
  let v := u/(x.1 : ℂ)
  have hv (i : ι) : score v ((x.1 : ℂ)*(x.2 i : ℂ)) = score u (x.2 i) := by
    simp [v,score,←mul_assoc,Circle.coe_ne_zero]
  let s := ∑ i : ι, (|score u (x.2 i)|)⁻¹
  refine ⟨((u,v),s+1),?_⟩
  intro i
  dsimp only
  rw [hv]
  have hi : 0 < |score u (x.2 i)| := abs_pos.mpr (hu i)
  have hb : (|score u (x.2 i)|)⁻¹ ≤ s := Finset.single_le_sum (f:=fun i : ι => |score u (x.2 i)|⁻¹) (fun _ _ => by positivity) (Finset.mem_univ i)
  have he : 1 < (s+1)*|score u (x.2 i)| := by
    have := mul_le_mul_of_nonneg_right hb hi.le
    rw [inv_mul_cancel₀ hi.ne'] at this
    linarith
  exact ⟨he,he,mul_self_pos.mpr (hu i)⟩

/-- A finite menu covers any list of complex differences and its common rotation.
Capture means both projections are uniformly away from zero with the same sign. -/
theorem projection_menu (ι : Type*) [Fintype ι] : ∃ J : ℝ, 1 ≤ J ∧ ∃ M : Finset (ℂ × ℂ),
    (∀ p ∈ M, ‖p.1‖ ≤ J ∧ ‖p.2‖ ≤ J) ∧
      ∀ s : ℂ, s ≠ 0 → ∀ a : ι → ℂ, ∃ p ∈ M, ∀ i, a i ≠ 0 →
          ‖a i‖ ≤ J*|score p.1 (a i)| ∧ ‖s*a i‖ ≤ J*|score p.2 (s*a i)| ∧
            0 < score p.1 (a i)*score p.2 (s*a i) := by
  classical
  obtain ⟨keys,hkeys⟩ := (isCompact_univ (X:=State ι)).elim_finite_subcover
      (fun k : Key => {x | OK x k.1.1 k.1.2 k.2}) open_ok (by
        intro x hx
        exact mem_iUnion.mpr (cover_ok x))
  let w (k : Key) := |k.2|+‖k.1.1‖+‖k.1.2‖
  let J := 1 + ∑ j ∈ keys, w j
  have hw (j : Key) : 0 ≤ w j := by dsimp [w]; positivity
  have hJ : 1 ≤ J := by dsimp only [J]; linarith [Finset.sum_nonneg (fun j (_hj:j∈keys) => hw j)]
  have wt (j) (hj : j ∈ keys) : w j ≤ J := by
    have := single_le_sum (fun j (_ : j∈keys) => hw j) hj
    dsimp only [J]
    linarith
  refine ⟨J,hJ,keys.image Prod.fst,?_,?_⟩
  · intro p hp
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
    have hv := wt j hj
    dsimp [w] at hv
    exact ⟨by linarith [abs_nonneg j.2,norm_nonneg j.1.2],by linarith [abs_nonneg j.2,norm_nonneg j.1.1]⟩
  · intro s hs a
    let x : State ι := (dir s, fun i => dir (a i))
    obtain ⟨j,hj,hj'⟩ := Set.mem_iUnion₂.mp (hkeys (Set.mem_univ x))
    refine ⟨j.1,mem_image_of_mem Prod.fst hj,?_⟩
    intro i hi
    obtain ⟨hv,hw',hprod⟩ := hj' i
    have bound : j.2 ≤ J := by
      have h := wt j hj
      dsimp only [w] at h
      linarith [le_abs_self j.2,norm_nonneg j.1.1,norm_nonneg j.1.2]
    let a' : ℂ := dir (a i)
    let b' : ℂ := (dir s : ℂ) * a'
    change 1 < j.2 * |score j.1.1 a'| at hv
    change 1 < j.2 * |score j.1.2 b'| at hw'
    change 0 < score j.1.1 a' * score j.1.2 b' at hprod
    have hA : a'*(‖a i‖ : ℂ) = a i := dir_scale _
    have hB : b'*(‖s*(a i)‖ : ℂ)=s*(a i) := by
      rw [norm_mul,Complex.ofReal_mul]
      dsimp only [b',a']
      calc (dir s : ℂ)*dir (a i)*((‖s‖ : ℂ)*(‖a i‖ : ℂ)) =
              ((dir s : ℂ)*(‖s‖ : ℂ))*((dir (a i) : ℂ)*(‖a i‖ : ℂ)) := by ring
           _ = _ := by rw [dir_scale,dir_scale]
    have hsa : score j.1.1 (a i) = score j.1.1 a' * ‖a i‖ := by rw [←score_rmul,hA]
    have hsb : score j.1.2 (s*a i) = score j.1.2 b' * ‖s*a i‖ := by rw [←score_rmul,hB]
    rw [hsa,hsb,abs_mul,abs_mul,abs_norm,abs_norm]
    refine ⟨?_,?_,?_⟩
    · have h := hv.le.trans (mul_le_mul_of_nonneg_right bound (abs_nonneg _))
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right h (norm_nonneg (a i))
    · have h := hw'.le.trans (mul_le_mul_of_nonneg_right bound (abs_nonneg _))
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right h (norm_nonneg (s*a i))
    · have h1 := norm_pos_iff.mpr hi
      have h2 := norm_pos_iff.mpr (mul_ne_zero hs hi)
      simpa only [mul_mul_mul_comm (score j.1.1 a')] using mul_pos hprod (mul_pos h1 h2)

/-- A cone of complex slope/intercept deviations, closed under addition. -/
structure Cone (J : ℝ) (p : ℂ × ℂ) (r R : ℝ) (d u : ℂ) : Prop where
  pos : 0 < score p.1 d
  fst_le : ‖d‖ ≤ J * score p.1 d
  snd_le : ‖u‖ ≤ J * score p.2 u
  lower : r * score p.1 d ≤ J^2 * score p.2 u
  upper : score p.2 u ≤ J^2 * R * score p.1 d

theorem Cone.add {J : ℝ} {p r R d u e v} (h : Cone J p r R d u) (h' : Cone J p r R e v) :
    Cone J p r R (d+e) (u+v) := by
  constructor <;> simp only [score_add,mul_add]
  · exact add_pos h.pos h'.pos
  · exact (norm_add_le _ _).trans (add_le_add h.fst_le h'.fst_le)
  · exact (norm_add_le _ _).trans (add_le_add h.snd_le h'.snd_le)
  · exact add_le_add h.lower h'.lower
  · exact add_le_add h.upper h'.upper

private theorem cone_of_test {p : ℂ × ℂ} {d s : ℂ} {J r R : ℝ} (hJ : 1 ≤ J)
    (hu : ‖p.1‖ ≤ J) (hv : ‖p.2‖ ≤ J) (_hr : 0 ≤ r) (hl : r ≤ ‖s‖) (hh : ‖s‖ ≤ R)
    (hp : 0 < score p.1 d) (h1 : ‖d‖ ≤ J*|score p.1 d|) (h2 : ‖s*d‖ ≤ J*|score p.2 (s*d)|)
    (h12 : 0 < score p.1 d * score p.2 (s*d)) : Cone J p r R d (s*d) := by
  have hJ' : 0 ≤ J := by linarith
  have hq : 0 < score p.2 (s*d) := pos_of_mul_pos_right h12 hp.le
  rw [abs_of_pos hp] at h1
  rw [abs_of_pos hq] at h2
  have h3 := (le_abs_self _).trans ((abs_score p.1 d).trans (mul_le_mul_of_nonneg_right hu (norm_nonneg d)))
  have h4 := (le_abs_self _).trans ((abs_score p.2 (s*d)).trans (mul_le_mul_of_nonneg_right hv (norm_nonneg _)))
  refine ⟨hp,h1,h2,?_,?_⟩
  · calc r*score p.1 d ≤ ‖s‖*(J*‖d‖) := mul_le_mul hl h3 hp.le (norm_nonneg _)
         _ = J*‖s*d‖ := by rw [norm_mul]; ring
         _ ≤ J*(J*score p.2 (s*d)) := mul_le_mul_of_nonneg_left h2 hJ'
         _ = _ := by ring
  · calc score p.2 (s*d) ≤ J*‖s*d‖ := h4
         _ ≤ J*(R*(J*score p.1 d)) := by
           rw [norm_mul]
           exact mul_le_mul_of_nonneg_left (mul_le_mul hh h1 (norm_nonneg _) ((norm_nonneg s).trans hh)) hJ'
         _ = _ := by ring

structure Line where
  slope : ℂ
  base : ℂ


def Line.eval (f : Line) (t : ℂ) : ℂ := f.slope*t + f.base
noncomputable def Line.cross (f g : Line) : ℂ := (f.base-g.base)/(g.slope-f.slope)

def rel (J : ℝ) (p : ℂ × ℂ) (z : ℂ) (r R : ℝ) (f g : Line) : Prop :=
  Cone J p r R (g.slope-f.slope) (g.eval z-f.eval z)

theorem rel_trans {J p z r R f g a} (h : rel J p z r R f g) (h' : rel J p z r R g a) : rel J p z r R f a := by
  unfold rel
  have ht := h.add h'
  have h1 : g.slope-f.slope+(a.slope-g.slope)=a.slope-f.slope := by abel
  have h2 : g.eval z-f.eval z+(a.eval z-g.eval z)=a.eval z-f.eval z := by abel
  simpa only [h1,h2] using ht

@[simp] theorem not_rel_self (J p z r R f) : ¬ rel J p z r R f f := by
  intro h
  simpa [score] using h.pos

/-- Every comparability costs the unique intersection of that pair of complex
lines in the `J^4`-expanded closed annulus. -/
theorem cross_in_region {J : ℝ} {p : ℂ × ℂ} {z : ℂ} {r R : ℝ} {f g : Line}
    (hJ : 1 ≤ J) (hp : ‖p.1‖ ≤ J ∧ ‖p.2‖ ≤ J) (hr : 0 ≤ r) (hR : 0 ≤ R)
    (h : rel J p z r R f g) :
    r ≤ J^4 * dist (f.cross g) z ∧ dist (f.cross g) z ≤ J^4*R := by
  let d := g.slope-f.slope
  let u := g.eval z-f.eval z
  change Cone J p r R d u at h
  have hd : d ≠ 0 := by
    intro hv
    have := h.pos
    rw [hv] at this
    simp [score] at this
  have hJ' : 0 ≤ J := by linarith
  have he : u = (z-f.cross g)*d := by
    dsimp [u,Line.eval,Line.cross,d]
    field_simp [show g.slope-f.slope≠0 from hd]
    ring
  have hu : ‖u‖ = dist (f.cross g) z * ‖d‖ := by
    rw [he,norm_mul,dist_comm,dist_eq_norm]
  have h1 := (le_abs_self _).trans ((abs_score p.1 d).trans (mul_le_mul_of_nonneg_right hp.1 (norm_nonneg d)))
  have h2 := (le_abs_self _).trans ((abs_score p.2 u).trans (mul_le_mul_of_nonneg_right hp.2 (norm_nonneg u)))
  constructor
  · apply le_of_mul_le_mul_right (a:=‖d‖) _ (norm_pos_iff.mpr hd)
    calc r*‖d‖ ≤ r*(J*score p.1 d) := mul_le_mul_of_nonneg_left h.fst_le hr
         _ = J*(r*score p.1 d) := by ring
         _ ≤ J*(J^2*score p.2 u) := mul_le_mul_of_nonneg_left h.lower hJ'
         _ ≤ J*(J^2*(J*‖u‖)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)) hJ'
         _ = _ := by rw [hu]; ring
  · apply le_of_mul_le_mul_right (a:=‖d‖) _ (norm_pos_iff.mpr hd)
    calc dist (f.cross g) z * ‖d‖ = ‖u‖ := hu.symm
         _ ≤ J*score p.2 u := h.snd_le
         _ ≤ J*(J^2*R*score p.1 d) := mul_le_mul_of_nonneg_left h.upper hJ'
         _ ≤ J*(J^2*R*(J*‖d‖)) := mul_le_mul_of_nonneg_left
           (mul_le_mul_of_nonneg_left h1 (mul_nonneg (sq_nonneg _) hR)) hJ'
         _ = _ := by ring

/-- Finite list of orders, independent of the center and radii of the annulus.
Every finite tuple of distinct lines meeting above one of its labels is a chain
for one of these orders. The label may coincide with the center of a disc. -/
theorem chains (ι : Type*) [Fintype ι] : ∃ J : ℝ, 1 ≤ J ∧ ∃ M : Finset (ℂ × ℂ),
    (∀ p ∈ M, ‖p.1‖ ≤ J ∧ ‖p.2‖ ≤ J) ∧ ∀ (z t : ℂ) (r R : ℝ) (f : ι → Line),
      Function.Injective f → (∀ i j, (f i).eval t = (f j).eval t) →
      0 ≤ r → r ≤ dist t z → dist t z ≤ R →
      ∃ p ∈ M, ∀ i j, i ≠ j → rel J p z r R (f i) (f j) ∨ rel J p z r R (f j) (f i) := by
  obtain ⟨J,hJ,M,hM,proj⟩ := projection_menu (ι × ι)
  refine ⟨J,hJ,M,hM,?_⟩
  intro z t r R f hf hev hr hlo hhi
  rw [dist_comm,dist_eq_norm] at hlo hhi
  let s := z-t
  let s' := if s=0 then (1:ℂ) else s
  have hs' : s'≠0 := by simp only [s']; split_ifs <;> simp_all
  let ds (q : ι × ι) := (f q.2).slope-(f q.1).slope
  obtain ⟨p,hp,hp'⟩ := proj s' hs' ds
  refine ⟨p,hp,?_⟩
  have diff (i j) : (f j).eval z-(f i).eval z = s*ds (i,j) := by
    have hv := hev i j
    dsimp [s,ds,Line.eval] at hv ⊢
    linear_combination -hv
  have sep (i j) (hij : i≠j) : ds (i,j) ≠ 0 := by
    intro hd
    have hd' : (f j).slope = (f i).slope := sub_eq_zero.mp hd
    apply hij
    apply hf
    have hh := hev i j
    cases hf1 : f i
    cases hf2 : f j
    rw [hf1,hf2] at hh hd'
    dsimp [Line.eval] at hh hd'
    congr 1
    · exact hd'.symm
    · rw [hd'] at hh
      exact add_left_cancel hh
  have yes (i j) (hij : i≠j) (hpos : 0 < score p.1 (ds (i,j))) : rel J p z r R (f i) (f j) := by
    unfold rel
    rw [diff]
    change Cone J p r R (ds (i,j)) (s*ds (i,j))
    obtain ⟨h1,h2,h12⟩ := hp' (i,j) (sep i j hij)
    by_cases h0 : s=0
    · have hz : ‖z-t‖=0 := by rw [show z-t=0 from h0,norm_zero]
      have hz' : r=0 := by linarith
      have hR : 0 ≤ R := by linarith
      rw [h0,zero_mul,hz']
      rw [abs_of_pos hpos] at h1
      exact ⟨hpos,h1,by simp [score],by simp [score],by dsimp [score]; simp only [mul_zero,Complex.zero_re]; positivity⟩
    · simp only [s',if_neg h0] at h2 h12
      exact cone_of_test hJ (hM p hp).1 (hM p hp).2 hr hlo hhi hpos h1 h2 h12
  intro i j hij
  have hprod := (hp' (i,j) (sep _ _ hij)).2.2
  by_cases hv : 0 < score p.1 (ds (i,j))
  · exact Or.inl (yes _ _ hij hv)
  · have hn : score p.1 (ds (i,j)) ≠ 0 := left_ne_zero_of_mul (ne_of_gt hprod)
    apply Or.inr (yes _ _ hij.symm ?_)
    have he : ds (j,i) = -ds (i,j) := by dsimp [ds]; abel
    rw [he,score_neg]
    exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hv) hn)

/-- A three-vertex tournament always has a spanning directed path. -/
private theorem triple_sort {α : Type*} (R : α → α → Prop) (f : Fin 3 → α)
    (h : ∀ i j, i ≠ j → R (f i) (f j) ∨ R (f j) (f i)) :
    ∃ u v w : Fin 3, u≠v ∧ v≠w ∧ u≠w ∧ R (f u) (f v) ∧ R (f v) (f w) := by
  rcases h 0 1 (by decide) with h01|h10 <;> rcases h 1 2 (by decide) with h12|h21
  · exact ⟨0,1,2,by decide,by decide,by decide,h01,h12⟩
  · rcases h 0 2 (by decide) with h02|h20
    · exact ⟨0,2,1,by decide,by decide,by decide,h02,h21⟩
    · exact ⟨2,0,1,by decide,by decide,by decide,h20,h01⟩
  · rcases h 0 2 (by decide) with h02|h20
    · exact ⟨1,0,2,by decide,by decide,by decide,h10,h02⟩
    · exact ⟨1,2,0,by decide,by decide,by decide,h12,h20⟩
  · exact ⟨2,1,0,by decide,by decide,by decide,h21,h10⟩

private theorem max_fiber {α β : Type*} (T : Finset α) (V : Finset β) (P : α → β → Prop)
    (hT : T.Nonempty) (hh : ∀ i ∈ T, ∃ b ∈ V, P i b) :
    ∃ b ∈ V, ∃ S : Finset α, S ⊆ T ∧ T.card ≤ V.card*S.card ∧ ∀ x∈S, P x b := by
  classical
  obtain ⟨i,hi⟩ := hT
  obtain ⟨b,hb,_⟩ := hh i hi
  let F (b) := T.filter fun i => P i b
  obtain ⟨bb,hbb,hmax⟩ := exists_max_image V (fun b => (F b).card) ⟨b,hb⟩
  refine ⟨bb,hbb,F bb,filter_subset _ _,?_,fun x hx => (mem_filter.mp hx).2⟩
  have incl : T ⊆ V.biUnion F := by
    intro x hx
    obtain ⟨b,hb,hp⟩ := hh x hx
    exact mem_biUnion.mpr ⟨b,hb,mem_filter.mpr ⟨hx,hp⟩⟩
  calc T.card ≤ _ := card_le_card incl
       _ ≤ _ := card_biUnion_le
       _ ≤ ∑ _b ∈ V, (F bb).card := sum_le_sum (fun b hb => hmax b hb)
       _ = _ := by simp

noncomputable def relCount (V : Finset Line) (R : Line → Line → Prop) : ℕ := by
  classical exact ((V ×ˢ V).filter (fun q => R q.1 q.2)).card

/-- Sparse-order window for a parallel class of complex lines. `P` is a set of
distinct complex abscissas. If each has at least `m` marked concurrent triples
and `2k≤|P|`, there are exactly `k` abscissas supporting `Ω(k*m)` triples,
all chains of one common slot order. Only `O(k*|V|²/|P|)` ordered pairs of red
lines are related anywhere in the catalogue, where `V` is the entire host.
No separation/bounded-spacing, randomness, or bound on concurrence is needed. -/
theorem complex_window : ∃ C D : ℕ, ∀ {η : Type*} (P : Finset ℂ) (V : Finset Line)
    (E : Finset η) (t : η → ℂ) (f : η → Fin 3 → Line) {k m : ℕ},
    2 ≤ k → 2*k ≤ P.card → 1 ≤ m →
    (∀ z ∈ P, m ≤ (E.filter fun e => t e = z).card) →
    (∀ e∈E, Function.Injective (f e)) → (∀ e∈E, ∀ i j, (f e i).eval (t e)=(f e j).eval (t e)) →
    ∃ (P' : Finset ℂ) (S : Finset η) (R : Line → Line → Prop) (u v w : Fin 3),
      P' ⊆ P ∧ P'.card=k ∧ S ⊆ E ∧ k*m ≤ C*S.card ∧ P.card * relCount V R ≤ D*k*V.card^2 ∧
      u≠v ∧ v≠w ∧ u≠w ∧ (∀ e∈S, t e∈P' ∧ R (f e u) (f e v) ∧ R (f e v) (f e w)) ∧
      (∀ a b c, R a b → R b c → R a c) ∧ ∀ a, ¬ R a a := by
  classical
  obtain ⟨J,hJ,M,hM,control⟩ := chains (Fin 3)
  obtain ⟨D,hD⟩ := AnnPack25.complex_good_annulus (one_le_pow₀ hJ (n:=4))
  let K := Fin 3 × Fin 3 × Fin 3
  let tags : Finset ((ℂ × ℂ) × K) := M ×ˢ Finset.univ
  refine ⟨tags.card,D,?_⟩
  intro η P V E t f k m hk hN hm hdeg hinj heval
  let g (q : Line × Line) := q.1.cross q.2
  obtain ⟨a,hai,hbig,hcost⟩ := hD (V ×ˢ V) g P hk hN
  obtain ⟨P',hP',hPk⟩ := exists_subset_card_eq hbig
  have hsub : P' ⊆ P := hP'.trans (Finset.filter_subset _ _)
  have ann (x) (hx : x∈P') : a.inner ≤ dist x a.center ∧ dist x a.center ≤ a.outer := by
    simpa only [AnnPack25.Ring.region,Set.mem_ofPred_eq,one_mul] using (mem_filter.mp (hP' hx)).2
  have P_ne : P'.Nonempty := card_pos.mp (by omega)
  obtain ⟨x₀,h₀⟩ := P_ne
  have haR := (dist_nonneg (x:=x₀) (y:=a.center)).trans (ann x₀ h₀).2
  let T := E.filter fun e => t e ∈ P'
  have hmass : k*m ≤ T.card := by
    calc k*m = ∑ _x ∈ P',m := by simp [hPk]
         _ ≤ ∑ x ∈ P', (E.filter (fun e => t e=x)).card := sum_le_sum fun x hx => hdeg x (hsub hx)
         _ = _ := sum_card_fiberwise_eq_card_filter _ _ _
  have hT : T.Nonempty := card_pos.mp (by nlinarith)
  let R (p) := rel J p a.center a.inner a.outer
  let elig (e : η) (j : (ℂ × ℂ) × K) := j.2.1 ≠ j.2.2.1 ∧ j.2.2.1 ≠ j.2.2.2 ∧ j.2.1 ≠ j.2.2.2 ∧
    R j.1 (f e j.2.1) (f e j.2.2.1) ∧ R j.1 (f e j.2.2.1) (f e j.2.2.2)
  have tags_e (e) (he : e∈T) : ∃ j∈tags, elig e j := by
    obtain ⟨hE,ht'⟩ := mem_filter.mp he
    obtain ⟨hl,hh⟩ := ann (t e) ht'
    obtain ⟨p,hp,hpp⟩ := control a.center (t e) a.inner a.outer (f e) (hinj e hE) (heval e hE) hai hl hh
    obtain ⟨a',b,c,hhh⟩ := triple_sort _ _ hpp
    exact ⟨(p,a',b,c),mem_product.mpr ⟨hp,Finset.mem_univ _⟩,hhh⟩
  obtain ⟨j,hj,S,hST,hSc,hprop⟩ := max_fiber T tags elig hT tags_e
  have hp := hM j.1 (mem_product.mp hj).1
  have hc : relCount V (R j.1) ≤ AnnPack25.load (V ×ˢ V) g a (J^4) := by
    apply Finset.card_le_card
    intro i hi
    obtain ⟨hV,hcomp⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hV,cross_in_region hJ hp hai haR hcomp⟩
  have hmulti : 0 < tags.card*S.card := (card_pos.mpr hT).trans_le hSc
  have hSpos : 0 < S.card := by
    by_contra! h
    have he : S.card=0 := Nat.eq_zero_of_le_zero h
    simp [he] at hmulti
  obtain ⟨s,hs⟩ := card_pos.mp hSpos
  have he := hprop s hs
  refine ⟨P',S,R j.1,j.2.1,j.2.2.1,j.2.2.2,hsub,hPk,hST.trans (filter_subset _ _),hmass.trans hSc,
    (Nat.mul_le_mul_left _ hc).trans ?_,he.1,he.2.1,he.2.2.1,?_,fun _ _ _ => rel_trans,fun a => not_rel_self _ _ _ _ _ a⟩
  · simpa [card_product,pow_two] using hcost
  · exact fun e he => ⟨(mem_filter.mp (hST he)).2,(hprop e he).2.2.2⟩

end Erdos101.ComplexOrder25

#print axioms Erdos101.ComplexOrder25.chains
#print axioms Erdos101.ComplexOrder25.complex_window
