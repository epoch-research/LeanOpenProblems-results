import Submission.CurveBundle28

/-! From arbitrary finite cap-faithful planar incidences to disjoint copies through fixed
labels when a positive fraction of the sites lies on a bounded-degree polynomial. -/
namespace Erdos101.CurveWeb28
noncomputable section
open Finset Polynomial
open scoped Polynomial.Bivariate
open Erdos101.Patch28 Erdos101.Thom28

/-- Abscissa-keyed disjoint windows of `k` labels each in a catalog. Nothing is required
of labels outside the catalog; a final incomplete window is omitted. -/
lemma windows {n k : ℕ} (H : Finset (Fin n)) (key : Fin n → ℝ)
    (hinj : Function.Injective key) (hk : 0<k) (hs : k≤H.card) :
    ∃ L : ℕ, H.card ≤ 2*(L*k) ∧ L*k ≤ n ∧
      ∃ (a : Fin L → Fin k → Fin n) (lo hi : Fin L → ℝ),
      (∀ h t, a h t ∈ H) ∧ (∀ h, Function.Injective (a h)) ∧
      (∀ h t, key (a h t) ∈ Set.Icc (lo h) (hi h)) ∧
      ∀ h h', h ≠ h' → Disjoint (Set.Icc (lo h) (hi h)) (Set.Icc (lo h') (hi h')) := by
  classical
  let M := H.card
  let L := M/k
  have hMk : L*k ≤ M := Nat.div_mul_le_self ..
  have hn : M ≤ n := by simpa [M] using H.card_le_univ
  have hhk : k ≤ L*k := by simpa only [one_mul] using Nat.mul_le_mul_right k (Nat.one_le_div_iff hk|>.mpr hs)
  have hbig : M ≤ 2*(L*k) := by
    have hz : M%k + L*k = M := by simpa [L,Nat.mul_comm k] using Nat.mod_add_div M k
    have := Nat.mod_lt M hk; omega
  let i : Fin M ≃ {v // v ∈ H} := (Fintype.equivFinOfCardEq (Fintype.card_coe H)).symm
  let key' : Fin M → ℝ := fun j => key (i j).val
  let o := Tuple.sort key'
  have mono : StrictMono (key' ∘ o) :=
    (Tuple.monotone_sort key').strictMono_of_injective (((hinj.comp Subtype.val_injective).comp i.injective).comp o.injective)
  let u (h : Fin L) (t : Fin k) : Fin M := ⟨h.val*k + t.val, by
    calc
      _ < (h.val+1)*k := by rw [Nat.add_mul, one_mul]; omega
      _ ≤ L*k := Nat.mul_le_mul_right k h.isLt
      _ ≤ M := hMk⟩
  let a (h : Fin L) (t : Fin k) : Fin n := i (o (u h t))
  let fst : Fin k := ⟨0,hk⟩
  let lst : Fin k := ⟨k-1, by omega⟩
  have up (h : Fin L) : StrictMono (u h) := fun _ _ ht => Nat.add_lt_add_left ht _
  have across {h h' : Fin L} (hh : h < h') : u h lst < u h' fst := by
    have he := Nat.mul_le_mul_right k (show h.val+1≤h'.val from hh)
    rw [Nat.add_mul,one_mul] at he
    change h.val*k+(k-1)<h'.val*k+0; omega
  refine ⟨L,hbig,hMk.trans hn,a,fun h => key (a h fst),fun h => key (a h lst),
    fun h t => (i (o (u h t))).property,fun h => Subtype.val_injective.comp
      (i.injective.comp (o.injective.comp (up h).injective)),?_,?_⟩
  · intro h t
    exact ⟨mono.monotone ((up h).monotone (Nat.zero_le t.val)),
      mono.monotone ((up h).monotone (show t.val ≤ k-1 by omega))⟩
  · intro h h' hn
    apply Set.disjoint_left.mpr; intro z hz hz'
    rcases hn.lt_or_gt with hl|hl
    · exact (mono (across hl)).not_ge (hz'.1.trans hz.2)
    · exact (mono (across hl)).not_ge (hz.1.trans hz'.2)

/-- Charge identically zero vertical fibers to roots of one nonzero coefficient. -/
lemma bad_fibers {n e : ℕ} (F : ℝ[X][Y]) (hnz : F ≠ 0)
    (deg : ∀ i, (F.coeff i).natDegree ≤ e) (key : Fin n → ℝ) (hi : Function.Injective key) :
    ((univ : Finset (Fin n)).filter fun v => fibre F (key v) = 0).card ≤ e := by
  classical
  have h : ∃ i, F.coeff i ≠ 0 := by contrapose! hnz; ext i; simp [hnz]
  obtain ⟨i,h⟩ := h
  apply (Finset.card_le_card_of_injOn (f := key) (t := (F.coeff i).roots.toFinset)
    (fun v hv => ?_) hi.injOn).trans
  · exact ((F.coeff i).roots.toFinset_card_le.trans ((card_roots' (F.coeff i)).trans (deg i)))
  · apply Multiset.mem_toFinset.mpr; apply (mem_roots h).mpr
    have hc := congrArg (fun p : ℝ[X] => p.coeff i) (mem_filter.mp hv).2
    simpa [fibre,Polynomial.IsRoot.def] using hc

/-- Fix one slot in which many active sites each still have many sections. -/
lemma heavy_slot {V : Type*} [Fintype V] [DecidableEq V] (H : Finset V) (n t : ℕ)
    (w : Fin 4 → V → ℕ) (heavy : ∀ v ∈ H, n ≤ t * ∑ j, w j v) :
    ∃ j : Fin 4, ∃ G ⊆ H, H.card ≤ 4*G.card ∧ ∀ v ∈ G, n ≤ (4*t) * w j v := by
  classical
  obtain ⟨f,hf⟩ : ∃ f : V → Fin 4, ∀ v i, w i v ≤ w (f v) v := by
    choose f _ hf using fun v => exists_max_image (univ : Finset (Fin 4)) (fun i => w i v) univ_nonempty
    exact ⟨f, fun v i => hf v i (mem_univ _)⟩
  let G (i : Fin 4) := H.filter fun v => f v = i
  obtain ⟨j,_,hj⟩ := exists_max_image (univ : Finset (Fin 4)) (fun i => (G i).card) univ_nonempty
  have cardH := card_eq_sum_card_fiberwise (s := H) (t := univ) (f := f) (by simp)
  have hcard := sum_le_sum (s := univ) (f := fun i => (G i).card) (g := fun _ => (G j).card) hj
  change H.card = ∑ i, (G i).card at cardH
  refine ⟨j, G j, filter_subset _ _,?_,?_⟩
  · simpa [←cardH] using hcard
  · intro v hv
    have he := (mem_filter.mp hv).2
    have ht := heavy v ((mem_filter.mp hv).1)
    have hs := sum_le_sum (s := univ) (f := fun i => w i v) (g := fun _ => w j v)
      (fun i _ => he ▸ hf v i)
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hs
    exact ht.trans ((Nat.mul_le_mul_left t hs).trans (by rw [Nat.mul_left_comm t 4,Nat.mul_assoc]))

/-- Determinant of the displacement vectors from the first site. -/
def side (p q r : ℝ × ℝ) : ℝ := (q.1-p.1)*(r.2-p.2)-(r.1-p.1)*(q.2-p.2)

lemma bearing_iff {p q r : ℝ × ℝ} (hq : q.1 ≠ p.1) (hr : r.1 ≠ p.1) :
    bearing p q = bearing p r ↔ side p q r = 0 := by
  rw [bearing,bearing,div_eq_div_iff (sub_ne_zero.mpr hq) (sub_ne_zero.mpr hr)]
  dsimp only [side]; constructor <;> intro h <;> linarith only [h]

lemma side_swap (p q r : ℝ × ℝ) : side p q r = side q r p := by unfold side; ring

/-- The abscissae at which the two red bearings tie are all charged to true joins. -/
lemma tie_on_join {n : ℕ} (S : Fin n → ℝ × ℝ) (hi : Function.Injective (fun i => (S i).1))
    {a b c : Fin n} (h : bearing (S a) (S b) = bearing (S a) (S c)) : side (S b) (S c) (S a) = 0 := by
  rw [← side_swap (S a)]
  by_cases hb : b = a
  · simp [hb, side]
  by_cases hc : c = a
  · simp [hc, side]
  exact (bearing_iff (hi.ne hb) (hi.ne hc)).mp h

/-- Each static label together with its ordered three remaining labels on a marked event. -/
def atSite {V W : Type*} [Fintype W] (row : W → Fin 4 → V) (j : Fin 4) (v : V) : Finset W := by
  classical exact univ.filter fun w => row w j=v

@[simp] lemma mem_atSite {V W : Type*} [Fintype W] {row : W → Fin 4 → V} {j : Fin 4} {v : V} {w : W} :
    w ∈ atSite row j v ↔ row w j=v := by classical simp [atSite]

section Stars
variable {n k : ℕ} {W : Type*} [Fintype W] (row : W → Fin 4 → Fin n) (j : Fin 4)

def strip (a : Fin k → Fin n) : Finset (Fin k × (Fin 3→Fin n)) := by
  classical exact univ.biUnion fun t => (atSite row j (a t)).image fun w => (t,fun u=>row w (j.succAbove u))

lemma mem_strip (a : Fin k → Fin n) {p : Fin k × (Fin 3→Fin n)} : p ∈ strip row j a ↔
    ∃ w : W, row w j = a p.1 ∧ ∀ i, row w (j.succAbove i) = p.2 i := by
  classical
  constructor
  · intro hp
    obtain ⟨t,_,ht⟩ := mem_biUnion.mp hp
    obtain ⟨w,hw,he⟩ := mem_image.mp ht
    subst p; exact ⟨w,mem_atSite.mp hw,fun _=>rfl⟩
  · rintro ⟨w,hw,he⟩
    exact mem_biUnion.mpr ⟨p.1,mem_univ _,mem_image.mpr ⟨w,mem_atSite.mpr hw,
      Prod.ext rfl (funext he)⟩⟩

variable (hpair : ∀ i i' : Fin 4, i ≠ i' → Function.Injective (fun w=> (row w i,row w i')))
include hpair
lemma strip_card (a : Fin k → Fin n) : (strip row j a).card = ∑ t, (atSite row j (a t)).card := by
  classical
  let g (t : Fin k) (w : W) : Fin k × (Fin 3→Fin n) := (t,fun i=>row w (j.succAbove i))
  let z (t : Fin k) := (atSite row j (a t)).image (g t)
  have dis : (↑(univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint z := by
    intro t _ t' _ hn; apply disjoint_left.mpr; intro p hp hp'
    obtain ⟨w,hw,he⟩ := mem_image.mp hp; obtain ⟨w',hw',he'⟩ := mem_image.mp hp'
    exact hn (congrArg Prod.fst (he.trans he'.symm))
  change (univ.biUnion z).card = _
  rw [card_biUnion dis]
  refine sum_congr rfl fun t _ => card_image_of_injOn ?_
  intro w hw w' hw' he
  exact hpair j (j.succAbove 0) (j.ne_succAbove 0) (Prod.ext
    ((mem_atSite.mp hw).trans (mem_atSite.mp hw').symm)
    (congrFun (congrArg Prod.snd he) 0))

lemma strip_pair (a : Fin k→Fin n) (i : Fin 3) :
    Set.InjOn (fun p : Fin k × (Fin 3→Fin n) => (p.1,p.2 i)) (strip row j a) := by
  intro p hp q hq he
  obtain ⟨w,hw,hw'⟩ := (mem_strip row j a).mp hp
  obtain ⟨z,hz,hz'⟩ := (mem_strip row j a).mp hq
  have hc : p.1 = q.1 := congrArg (fun x : Fin k × Fin n => x.1) he
  have h := hpair j (j.succAbove i) (j.ne_succAbove i) (show (row w j,row w (j.succAbove i)) =
    (row z j, row z (j.succAbove i)) from Prod.ext (hw.trans ((congrArg a hc).trans hz.symm))
      ((hw' i).trans ((congrArg Prod.snd he).trans (hz' i).symm)))
  subst z; exact Prod.ext hc (funext fun u=> (hw' u).symm.trans (hz' u))
end Stars

/-- Remove entire copies meeting any of the `k` static labels, at cost at most `k` copies,
using only disjointness on the red labels actually used in the pattern. -/
lemma avoid_centers {n k u m : ℕ} (P : Finset (Fin k × (Fin 3→Fin u))) (a : Fin k→Fin n)
    (g : Fin (m+k)→Fin u→Fin n) (disj : ∀ t t' v v', used P v → used P v' →
      g t v = g t' v' → t=t' ∧ v=v') :
    ∃ f : Fin m ↪ Fin (m+k), ∀ t i v, used P v → g (f t) v ≠ a i := by
  classical
  let bad := (univ : Finset (Fin (m+k))).filter fun t => ∃ i v, used P v ∧ g t v = a i
  have few : bad.card ≤ k := by
    choose i v hv he using fun b : {t // t ∈ bad} => (mem_filter.mp b.2).2
    have ei : Function.Injective i := by
      intro b c eq; apply Subtype.ext
      exact (disj _ _ _ _ (hv b) (hv c) ((he b).trans ((congrArg a eq).trans (he c).symm))).1
    simpa using Fintype.card_le_of_injective _ ei
  let good := univ \ bad
  have many : m ≤ Fintype.card {t // t ∈ good} := by
    have h := card_sdiff_add_card univ bad
    rw [union_eq_left.mpr (subset_univ bad),card_univ,Fintype.card_fin] at h
    simp only [Fintype.card_coe,good]; omega
  have hh : Fintype.card (Fin m) ≤ Fintype.card {t // t ∈ good} := by simpa using many
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hh
  refine ⟨f.trans (Function.Embedding.subtype _),?_⟩
  intro t i v hv he
  exact (mem_sdiff.mp (f t).2).2 (mem_filter.mpr ⟨mem_univ _,i,v,hv,he⟩)

/-- Reciprocal template density (up to the absolute factor 64). -/
def strength (s t e d : ℕ) : ℕ := (64*s*t*3^(d+1))*((d+1)*(e+d)+4+2)

/-- A multicap template in the ORIGINAL finite marked web, with static labels carried by `Z`.
Even different slots of the same template use honest red labels; memberships certify the
actual event in every copy, not just a new collinearity in the realization. -/
def MultiCopy {k m : ℕ} {W V : Type*} (row : W → Fin 4 → V) (S : ℕ) (Z : V → Prop) : Prop :=
  ∃ (j : Fin 4) (a : Fin k ↪ V) (P : Finset (Fin k × (Fin 3→Fin (3*wsize S k))))
    (g : Fin m → Fin (3*wsize S k) → V),
    (∀ i, Z (a i)) ∧ k*k ≤ 64*S*P.card ∧
    (∀ t p, p ∈ P → ∃ w : W, row w j = a p.1 ∧ ∀ z, row w (j.succAbove z) = g t (p.2 z)) ∧
    (∀ t t' v v', used P v → used P v' → g t v = g t' v' → t=t' ∧ v=v') ∧
    ∀ t i v, used P v → g t v ≠ a i

/-- Finite degree-bounded curve-concentration obstruction, assuming (for now) distinct
abscissae. There are `n` original site labels, not necessarily partitioned into four colors.
Input is only pair injectivity, actual cap four, and sufficient incidence for each hot
site of the given nonzero polynomial. `n` need not be a multiple of `k`. -/
theorem many_hits {n k m s t d e : ℕ} {W : Type*} [Fintype W] (row : W → Fin 4 → Fin n)
    (pair : ∀ i j : Fin 4, i≠j → Function.Injective (fun w=>(row w i,row w j)))
    (distinct : ∀ w, Function.Injective (row w))
    (site : Fin n → ℝ × ℝ) (hinj : Function.Injective (fun v=>(site v).1))
    (hit : ∀ w i j l, side (site (row w i)) (site (row w j)) (site (row w l))=0)
    (cap : ∀ v u : Fin n, v≠u → ((univ : Finset (Fin n)).filter fun i =>
      side (site v) (site u) (site i)=0).card ≤ 4)
    (F : ℝ[X][Y]) (hf : F ≠ 0) (he : ∀ i, (F.coeff i).natDegree ≤ e) (hd : F.natDegree ≤ d)
    (Z : Finset (Fin n)) (root : ∀ i ∈ Z, (fibre F (site i).1).eval (site i).2 = 0)
    (mass : n ≤ s * Z.card) (heavy : ∀ v ∈ Z, n ≤ t * ∑ j, (atSite row j v).card)
    (hk : 0<k) (hs : 0<s) (ht : 0<t) (hkn : 8*s*k+2*s*e ≤ n)
    (hbig : patch_threshold (strength s t e d) k (m+k) ≤ n*k) :
    MultiCopy (k:=k) (m:=m) row (strength s t e d) (· ∈ Z) := by
  classical
  let key (v : Fin n) := (site v).1
  let bad := (univ : Finset (Fin n)).filter fun v => fibre F (key v) = 0
  have badSmall : bad.card ≤ e := bad_fibers F hf he key hinj
  let H := Z \ bad
  have hz : Z.card ≤ H.card+bad.card := (Finset.card_le_card (subset_union_left (s₂ := bad))).trans
    (card_sdiff_add_card Z bad).symm.le
  have hmass : n ≤ 2*s*H.card := by
    nlinarith only [Nat.mul_le_mul_left s hz,
      Nat.mul_le_mul_left (2*s) badSmall, mass, hkn, Nat.zero_le (8*s*k)]
  obtain ⟨j,G,hG,hc,hot⟩ := heavy_slot H n t (fun i v => (atSite row i v).card)
    (fun v hv=> heavy _ (mem_sdiff.mp hv).1)
  have hsize : n ≤ 8*s*G.card := by nlinarith only [hmass,Nat.mul_le_mul_left (2*s) hc]
  have hkg : k ≤ G.card := Nat.le_of_mul_le_mul_left (c:=8*s) (by omega) (by positivity)
  obtain ⟨L,hhalf,hn,a,lo,hi,inside,inj,arc,sep⟩ := windows G key hinj hk hkg
  let E := fun h => strip row j (a h)
  let S := strength s t e d
  have den : n*n ≤ (64*s*t)*∑ h, (E h).card := by
    have hm : n ≤ 16*s*(L*k) := by nlinarith only [hsize,Nat.mul_le_mul_left (8*s) hhalf]
    have hw (h : Fin L) : k*n ≤ (4*t)*(E h).card := by
      have hh := sum_le_sum (s:=univ) (f:=fun _ : Fin k => n) fun i _ => hot (a h i) (inside h i)
      simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,←Finset.mul_sum,E,
        strip_card _ _ pair] using hh
    have hh := sum_le_sum (s:=univ) (f:=fun _ : Fin L=>k*n) (g:=fun h=>(4*t)*(E h).card) (fun h _=>hw h)
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,←Finset.mul_sum] at hh
    nlinarith only [Nat.mul_le_mul_right n hm, Nat.mul_le_mul_left (16*s) hh]
  let ties (v u : Fin n) := (((univ : Finset (Fin n)).filter fun i => side (site v) (site u) (site i) = 0).image key)
  have hiG (h : Fin L) (i : Fin k) := mem_sdiff.mp (hG (inside h i))
  have kn : k ≤ n := hkg.trans (by simpa using G.card_le_univ)
  obtain ⟨h,P,hcard,g,hg,hgi⟩ := arbitrary_curve_bundle_le (m:=m+k) (T:=4) hn hk kn
    (show 0<64*s*t by positivity) (show n ≤ 3*n by omega) hbig E den
    (fun h i=>strip_pair row j pair (a h) i) lo hi sep (fun h t=>site (a h t)) arc F he hd
    (fun h i hz => (hiG h i).2 (mem_filter.mpr ⟨mem_univ _,hz⟩))
    (fun h i=>root _ (hiG h i).1) site hinj ties (fun u v hn=>card_image_le.trans (cap v u hn.symm))
    (fun h i u v _ eq => mem_image.mpr ⟨a h i,mem_filter.mpr ⟨mem_univ _,tie_on_join site hinj eq.symm⟩,rfl⟩) (by
      intro h p hp i
      obtain ⟨w,hw,hp'⟩ := (mem_strip row j (a h)).mp hp
      rw [←hp' i, ←hp' 0, ←hw]
      exact (bearing_iff (hinj.ne ((distinct w).ne (j.succAbove_ne _)))
        (hinj.ne ((distinct w).ne (j.succAbove_ne _)))).mpr (hit w _ _ _))
  obtain ⟨f,hf⟩ := avoid_centers P (a h) g hgi
  refine ⟨j,⟨a h,inj h⟩,P,fun t=>g (f t),fun i=>(hiG h i).1,hcard,
    fun t p hp=>(mem_strip row j (a h)).mp (hg (f t) p hp),?_,hf⟩
  intro t t' v v' hv hv' hq
  obtain ⟨hh,he⟩ := hgi _ _ _ _ hv hv' hq
  exact ⟨f.injective hh,he⟩

#print axioms many_hits

/- Affine shear adapter for the total-degree input of the function-field sieve. These
bounds do not use irreducible components or require a monic chart. -/
private def Box (d : ℕ) (P : ℝ[X][Y]) : Prop := P.natDegree ≤ d ∧ ∀ i, (P.coeff i).natDegree ≤ d
private lemma box_sum {I} (s : Finset I) {d} {p : I → ℝ[X][Y]} (hp : ∀ i ∈ s, Box d (p i)) :
    Box d (∑ i ∈ s, p i) := by
  refine ⟨natDegree_sum_le_of_forall_le _ _ (fun i h=>(hp i h).1), fun j=>?_⟩
  rw [finsetSum_coeff]; exact natDegree_sum_le_of_forall_le _ _ fun i h=>(hp i h).2 j
private lemma box_mul {a b P Q} (hp : Box a P) (hq : Box b Q) : Box (a+b) (P*Q) := by
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add hp.1 hq.1), fun j=>?_⟩
  rw [coeff_mul]; exact natDegree_sum_le_of_forall_le _ _ fun u _=>
    natDegree_mul_le.trans (Nat.add_le_add (hp.2 u.1) (hq.2 u.2))
private lemma box_const (a : ℝ) : Box 0 (CC a) := by
  refine ⟨(natDegree_C _).le,fun j=>?_⟩
  cases j <;> simp
private lemma box_one : Box 0 (1 : ℝ[X][Y]) := by exact_mod_cast box_const 1
private lemma box_pow {p d} (h : Box d p) (j : ℕ) : Box (j*d) (p^j) := by
  induction j with
  | zero=>simpa only [pow_zero,Nat.zero_mul] using box_one
  | succ j ih => simpa only [pow_succ,Nat.succ_mul] using box_mul ih h

/-- Pull back `F` along `(x,y) ↦ (x+c*y,y)`, written as a bivariate polynomial. -/
def rechart (c : ℝ) : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] ℝ[X][Y] :=
  MvPolynomial.aeval ![C X + CC c * Y,Y]

lemma rechart_box (c : ℝ) (F : MvPolynomial (Fin 2) ℝ) {d : ℕ} (hd : F.totalDegree ≤ d) :
    (rechart c F).natDegree ≤ d ∧ ∀ i, ((rechart c F).coeff i).natDegree ≤ d := by
  have hC : Box 1 (C X + CC c * Y) := by
    refine ⟨(natDegree_add_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans (by simp))),?_⟩
    intro i
    rw [coeff_add]; apply (natDegree_add_le _ _).trans; apply max_le
    · cases i <;> simp
    · simp only [coeff_C_mul]; cases i with
      | zero => simp
      | succ i => cases i <;> simp [coeff_X]
  have hY : Box 1 (Y : ℝ[X][Y]) := by refine ⟨natDegree_X_le,?_⟩; intro i; simp [coeff_X]; split <;> simp
  change Box d _
  rw [F.as_sum,map_sum]; apply box_sum
  intro z hz
  have hl := (MvPolynomial.le_totalDegree hz).trans hd
  rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_two] at hl
  rw [rechart,MvPolynomial.aeval_monomial]
  let v : Fin 2 → ℝ[X][Y] := ![C X + CC c * Y,Y]
  have hprod := Finsupp.prod_fintype z (fun i (n : ℕ) => v i^n) (by simp)
  rw [Fin.prod_univ_two] at hprod
  change Box d ((CC _) * z.prod (fun i n => v i ^ n))
  rw [hprod]

  have he := box_mul (box_const (MvPolynomial.coeff z F)) (box_mul (box_pow hC (z 0)) (box_pow hY (z 1)))
  simp only [Nat.mul_one,zero_add] at he
  exact ⟨he.1.trans hl,fun _=>(he.2 _).trans hl⟩

lemma rechart_eval (c x y : ℝ) (F : MvPolynomial (Fin 2) ℝ) :
    (fibre (rechart c F) x).eval y = MvPolynomial.eval ![x+c*y,y] F := by
  rw [fibre,map_evalRingHom_eval,←coe_evalEvalRingHom]
  have h : (evalEvalRingHom x y).comp (rechart c).toRingHom = MvPolynomial.eval ![x+c*y,y] := by
    apply MvPolynomial.ringHom_ext'
    · ext a : 1; simp [rechart]
    · intro i; fin_cases i <;> simp [rechart]
  exact DFunLike.congr_fun h F

lemma rechart_nz (c : ℝ) {F : MvPolynomial (Fin 2) ℝ} (hf : F≠0) : rechart c F ≠ 0 := by
  intro h; apply hf; apply MvPolynomial.funext; intro z
  have ht := rechart_eval c (z 0 - c*z 1) (z 1) F
  have hz : ![z 0-c*z 1+c*z 1,z 1] = z := by ext i; fin_cases i <;> simp
  rw [hz,h] at ht; simpa [fibre] using ht.symm

/-- Avoid the finitely many forbidden shear parameters determined by unordered pairs. -/
lemma separating_shear {n : ℕ} (site : Fin n→ℝ×ℝ) (hi : Function.Injective site) :
    ∃ c : ℝ, Function.Injective (fun i=>(site i).1 - c*(site i).2) := by
  classical
  let bad := (univ : Finset (Fin n×Fin n)).image fun p =>
    ((site p.1).1-(site p.2).1)/((site p.1).2-(site p.2).2)
  obtain ⟨c,hc⟩ := bad.exists_notMem
  refine ⟨c,?_⟩; intro i j eq
  by_cases hy : (site i).2=(site j).2
  · exact hi (Prod.ext (by simpa [hy] using eq) hy)
  exfalso; apply hc; apply mem_image.mpr; refine ⟨(i,j),mem_univ _,?_⟩
  apply (div_eq_iff (sub_ne_zero.mpr hy)).mpr; dsimp at *; linarith

/-- Arbitrary affine coordinates and an ordinary total-degree-bounded polynomial. The
output uses the exact original row labels. -/
theorem finite_curve_multicopy {n k m s t D : ℕ} {W : Type*} [Fintype W] (row : W → Fin 4 → Fin n)
    (pair : ∀ i j : Fin 4, i ≠ j → Function.Injective (fun w=>(row w i,row w j)))
    (distinct : ∀ w, Function.Injective (row w))
    (site : Fin n→ℝ×ℝ) (sites : Function.Injective site)
    (hit : ∀ w i j l, side (site (row w i)) (site (row w j)) (site (row w l))=0)
    (cap : ∀ v u : Fin n, v≠u → ((univ : Finset (Fin n)).filter fun i =>
      side (site v) (site u) (site i)=0).card ≤ 4)
    (F : MvPolynomial (Fin 2) ℝ) (hf : F ≠ 0) (hd : F.totalDegree ≤ D)
    (Z : Finset (Fin n)) (root : ∀ v ∈ Z, MvPolynomial.eval ![(site v).1,(site v).2] F = 0)
    (mass : n ≤ s*Z.card) (heavy : ∀ v ∈ Z, n ≤ t * ∑ j, (atSite row j v).card)
    (hk : 0<k) (hs : 0<s) (ht : 0<t) (hkn : 8*s*k+2*s*D ≤ n)
    (hbig : patch_threshold (strength s t D D) k (m+k) ≤ n*k) :
    MultiCopy (k:=k) (m:=m) row (strength s t D D) (· ∈ Z) := by
  obtain ⟨c,hc⟩ := separating_shear site sites
  let a (v : Fin n) := ((site v).1-c*(site v).2,(site v).2)
  have he (i j l : Fin n) : side (a i) (a j) (a l) = side (site i) (site j) (site l) := by
    simp only [side,a]; ring
  obtain ⟨h1,h2⟩ := rechart_box c F hd
  exact many_hits row pair distinct a hc (fun w i j l=>(he ..).trans (hit w i j l))
    (fun v u hn=> by simpa only [he] using cap v u hn) (rechart c F) (rechart_nz c hf) h2 h1 Z
    (fun v hv => by simpa [a,rechart_eval] using root v hv) mass heavy hk hs ht hkn hbig

#print axioms finite_curve_multicopy

/-- The multicopy event certificate transports along an embedding of catalog labels. -/
lemma MultiCopy.map {V A W : Type*} {k m C} (e : V ↪ A) (row : W → Fin 4 → V)
    (Z : A → Prop) : MultiCopy (k:=k) (m:=m) row C (Z ∘ e) →
    MultiCopy (k:=k) (m:=m) (fun w=>e∘row w) C Z := by
  rintro ⟨j,a,P,g,carry,large,occ,dis,avoid⟩
  refine ⟨j,a.trans e,P,fun t=>e ∘ g t,carry,large,?_,?_,?_⟩
  · intro t p hp; obtain ⟨w,hw,ww⟩ := occ t p hp
    exact ⟨w,congrArg e hw,fun i=>congrArg e (ww i)⟩
  · intro t z u v hu hv h; exact dis t z u v hu hv (e.injective h)
  · intro t i v hv; exact e.injective.ne (avoid t i v hv)

lemma MultiCopy.mono {V W : Type*} {k m C} {row : W → Fin 4 → V} {Z Z' : V→Prop}
    (imp : ∀ v, Z v → Z' v) : MultiCopy (k:=k) (m:=m) row C Z → MultiCopy (k:=k) (m:=m) row C Z' := by
  rintro ⟨j,a,P,g,h,rest⟩; exact ⟨j,a,P,g,fun i=>imp _ (h i),rest⟩

lemma card_relabel {A B : Type*} [Fintype A] [Fintype B] (e : A≃B) (P : A→Prop)
    [DecidablePred P] [DecidablePred (fun b=>P (e.symm b))] :
    ((univ : Finset B).filter fun b=>P (e.symm b)).card = (univ.filter P).card := by
  classical
  exact (Fintype.card_subtype _).symm.trans ((Fintype.card_congr
    (e.symm.subtypeEquiv (q:=P) (fun _=>Iff.rfl))).trans (Fintype.card_subtype _))

/-- Uniform finite curve spread, on arbitrary vertex types, as needed by the private sieve.
Once one fixed size of repeated template is forbidden, the threshold on the total number
of sites is uniform over the graph, coordinates and EVERY curve of the given degree. -/
theorem curve_sparse (s t D k m : ℕ) (hs : 0<s) (ht : 0<t) (hk : 0<k) :
    ∃ N : ℕ, ∀ {V W : Type*} [Fintype V] [Fintype W]
    (row : W → Fin 4 → V) (site : V → ℝ × ℝ),
    N ≤ Fintype.card V → Function.Injective site →
    (∀ w, Function.Injective (row w)) →
    (∀ i j : Fin 4, i ≠ j → Function.Injective (fun w=>(row w i,row w j))) →
    (∀ w i j l, side (site (row w i)) (site (row w j)) (site (row w l))=0) →
    (∀ v u : V, v≠u → ((univ : Finset V).filter fun i => side (site v) (site u) (site i)=0).card ≤ 4) →
    (∀ v, Fintype.card V ≤ t * ∑ j, (atSite row j v).card) →
    ¬ MultiCopy (k:=k) (m:=m) row (strength s t D D) (fun _=>True) →
    ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ D →
      s * ((univ : Finset V).filter fun v => MvPolynomial.eval ![(site v).1,(site v).2] F = 0).card < Fintype.card V := by
  refine ⟨8*s*k+2*s*D+patch_threshold (strength s t D D) k (m+k),?_⟩
  intro V W _ _ row site hN sites distinct pair hit cap heavy no F hf hD
  classical
  by_contra! h
  let n := Fintype.card V
  let e := Fintype.equivFin V
  let r (w : W) := e ∘ row w
  let p := site ∘ e.symm
  let Z := univ.filter fun v : Fin n=> MvPolynomial.eval ![(p v).1,(p v).2] F = 0
  have hmass : n ≤ s*Z.card := by
    have hh := card_relabel e (fun v=>MvPolynomial.eval ![(site v).1,(site v).2] F = 0)
    change Z.card = _ at hh; exact h.trans (Nat.mul_le_mul_left s hh.symm.le)
  have hc (u v : Fin n) (ne : u≠v) : ((univ : Finset (Fin n)).filter fun i=>side (p u) (p v) (p i)=0).card ≤ 4 :=
    (card_relabel e fun i=>side (p u) (p v) (site i)=0).le.trans (cap _ _ (e.symm.injective.ne ne))
  have hp (i j : Fin 4) (ne : i≠j) : Function.Injective (fun w=>(r w i,r w j)) := by
    intro w z he; apply pair i j ne; exact Prod.ext (e.injective (congrArg Prod.fst he)) (e.injective (congrArg Prod.snd he))
  have hh (v : Fin n) : n ≤ t*∑ j, (atSite r j v).card := by
    have hi (j : Fin 4) : atSite r j v = atSite row j (e.symm v) := by
      ext w; simp only [atSite,mem_filter,mem_univ,true_and,r,Function.comp_apply]; exact e.eq_symm_apply.symm
    simp only [hi]; exact heavy _
  have hkn : 8*s*k+2*s*D ≤ n := (Nat.le_add_right ..).trans hN
  have hbig : patch_threshold (strength s t D D) k (m+k) ≤ n*k := (Nat.le_add_left ..).trans (hN.trans (by simpa using Nat.mul_le_mul_left n hk))
  have out := finite_curve_multicopy r hp (fun w=>e.injective.comp (distinct w)) p
    (sites.comp e.symm.injective) (fun w i j l=>by simpa [r,p] using hit w i j l) hc F hf hD Z
    (fun _ hv=>(mem_filter.mp hv).2) hmass (fun v _ => hh v) hk hs ht hkn hbig
  have out' : MultiCopy (k:=k) (m:=m) r (strength s t D D) ((fun _ : V=>True) ∘ e.symm.toEmbedding) :=
    out.mono (fun _ _=>True.intro)
  apply no
  simpa [r,Function.comp_def] using MultiCopy.map e.symm.toEmbedding r (fun _ : V=>True) out'

#print axioms curve_sparse
end
end Erdos101.CurveWeb28
