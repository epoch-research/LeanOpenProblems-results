import Submission.SyncedCarry
import Submission.E66Layer

/-! # A full period with one weighted/restricted digit-pair

The extra weight at the marked slot depends jointly on both operands (early digit and
field digit). In particular the compatible incoming carry can be read from the sum of
the two field digits at this slot, without tracking all smaller positions in the weight.
-/
namespace Erdos66.SyncedCarry.Marked
open Finset Matrix Cell
noncomputable section
abbrev Charge := DPoint → DPoint → ℕ

def wKernel (r s n m : ℕ) (A B : Finset DPoint) (w : Charge) : Arr := fun i e ↦
  ∑ a∈A, ∑ b∈B, w a b * (dig r n a.1 b.1 i.1 e.1 * dig s m a.2 b.2 i.2 e.2)

@[simp] lemma wKernel_one (r s n m : ℕ) (A B : Finset DPoint) :
    wKernel r s n m A B (fun _ _ ↦ 1) = kernel r s n m A B := by ext; simp [wKernel,kernel]

def residue (r s : ℕ) (x : DPoint) : DPoint := (x.1 % r, x.2 % s)
def quotient (r s : ℕ) (x : DPoint) : DPoint := (x.1 / r, x.2 / s)

def splitWeight (r s : ℕ) (w v : Charge) (x y : DPoint) : ℕ :=
  w (residue r s x) (residue r s y) * v (quotient r s x) (quotient r s y)

lemma splitWeight_join {r s : ℕ} {a b : DPoint} (ha : a.1<r ∧ a.2<s) (hb : b.1<r ∧ b.2<s)
    (c d : DPoint) (w v : Charge) :
    splitWeight r s w v (a.1+r*c.1,a.2+s*c.2) (b.1+r*d.1,b.2+s*d.2) = w a b * v c d := by
  simp only [splitWeight, residue, quotient, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt ha.1,Nat.mod_eq_of_lt ha.2,Nat.mod_eq_of_lt hb.1,Nat.mod_eq_of_lt hb.2,
    Nat.add_mul_div_left _ _ (show 0<r by omega), Nat.add_mul_div_left _ _ (show 0<s by omega),
    Nat.div_eq_of_lt ha.1,Nat.div_eq_of_lt ha.2,Nat.div_eq_of_lt hb.1,Nat.div_eq_of_lt hb.2,
    Nat.zero_add,Prod.mk.eta]

lemma wKernel_join {r s n m : ℕ} (r' s' n' m' : ℕ) (A B C D : Finset DPoint)
    (hA : Bounded r s A) (hB : Bounded r s B) (hn : n<r) (hm : m<s) (w v : Charge) :
    wKernel (r*r') (s*s') (n+r*n') (m+s*m') (join r s A C) (join r s B D) (splitWeight r s w v) =
      wKernel r s n m A B w * wKernel r' s' n' m' C D v := by
  classical
  ext i e
  rw [Matrix.mul_apply]
  simp only [wKernel]
  rw [sum_join _ (by omega) (by omega) _ _ hA]
  simp only [sum_join _ (show 0<r by omega) (show 0<s by omega) B D hB]
  simp only [sum_mul,mul_sum]
  simp_rw [sum_comm (s:=(univ : Finset State)) (t:=C),
    sum_comm (s:=(univ : Finset State)) (t:=D),
    sum_comm (s:=(univ : Finset State)) (t:=A),
    sum_comm (s:=(univ : Finset State)) (t:=B)]
  rw [sum_comm (s:=A) (t:=C)]
  apply sum_congr rfl; intro c hc
  simp_rw [sum_comm (s:=B) (t:=D)]
  rw [sum_comm (s:=A) (t:=D)]
  apply sum_congr rfl; intro d hd
  apply sum_congr rfl; intro a ha
  apply sum_congr rfl; intro b hb
  rw [splitWeight_join (hA a ha) (hB b hb), dig_split (hA a ha).1 (hB b hb).1 hn,
      dig_split (hA a ha).2 (hB b hb).2 hm, Fintype.sum_prod_type, sum_mul]
  simp only [mul_sum]
  apply sum_congr rfl; intro j _
  apply sum_congr rfl; intro k _
  ring

/-- A list carrying arbitrary natural weights on its pairs of local digits. -/
structure Slot where
  d : Cell
  w : Charge

def plain (d : Cell) : Slot := ⟨d,fun _ _ ↦ 1⟩

def weight (L : List Slot) : Charge := L.foldr (fun d v ↦ splitWeight d.d.r d.d.s d.w v) (fun _ _ ↦ 1)

def Slot.T (b : Slot) : Arr := wKernel b.d.r b.d.s b.d.n b.d.m b.d.A b.d.B b.w
@[simp] lemma plain_T (d : Cell) : (plain d).T = d.transfer := wKernel_one ..

def wCircle (L : List Cell) (w : Charge) :=
  ∑ a∈leftSet L, ∑ b∈rightSet L, w a b * bit (((a.1+lowSize L*a.2)+(b.1+lowSize L*b.2)) %
    (lowSize L*highSize L) = lowValue L + lowSize L*highValue L)

lemma wKernel_product (L : List Slot) :
    wKernel (lowSize (L.map Slot.d)) (highSize (L.map Slot.d)) (lowValue (L.map Slot.d)) (highValue (L.map Slot.d))
      (leftSet (L.map Slot.d)) (rightSet (L.map Slot.d)) (weight L) = (L.map Slot.T).prod := by
  induction L with
  | nil =>
    have h := kernel_product ([] : List Cell)
    simpa only [List.map_nil,List.prod_nil,weight,List.foldr_nil,wKernel_one] using h
  | cons d l ih =>
    simp only [weight,lowSize,highSize,lowValue,highValue,leftSet,rightSet,List.map_cons,List.prod_cons,List.foldr_cons]
    rw [wKernel_join _ _ _ _ _ _ _ _ d.d.hA d.d.hB d.d.hn d.d.hm]
    exact congrArg (d.T * ·) ih

lemma wCircle_eq (L : List Slot) :
    wCircle (L.map Slot.d) (weight L) = ∑ c : Fin 2, ∑ e : Fin 2, (L.map Slot.T).prod (0,c) (c,e) := by
  let L' := L.map Slot.d
  have ⟨hA,hB,hn,hm⟩ := bounds L'
  rw [←wKernel_product,wCircle]
  change (∑ a∈leftSet L', ∑ b∈rightSet L', _) = ∑ c, ∑ e, ∑ a∈leftSet L', ∑ b∈rightSet L', _
  simp_rw [sum_comm (s:=(univ : Finset (Fin 2))) (t:=leftSet L'),
    sum_comm (s:=(univ : Finset (Fin 2))) (t:=rightSet L')]
  apply sum_congr rfl; intro a ha
  apply sum_congr rfl; intro b hb
  rw [two_carries (hA _ ha).1 (hA _ ha).2 (hB _ hb).1 (hB _ hb).2 hn hm]
  simp only [mul_sum]
  rfl

/-- Extract the distinguished slot's two digits of an operand. -/
def extract (L : List Cell) (d : Cell) (x : DPoint) := residue d.r d.s (quotient (lowSize L) (highSize L) x)

/-- Count with an extra joint test at a single distinguished slot. -/
def oneCircle (L : List Cell) (d : Cell) (R : List Cell) (w : Charge) :=
  wCircle (L ++ d::R) (fun x y ↦ w (extract L d x) (extract L d y))

@[simp] lemma weight_plain (L : List Cell) : weight (L.map plain) = fun _ _ ↦ 1 := by
  induction L with
  | nil => rfl
  | cons b l h => funext x y; change _ * weight (l.map plain) _ _ = 1; simp [h,plain]

private lemma weight_bump (L : List Cell) (d : Cell) (R : List Cell) (w : Charge) (x y : DPoint) :
    weight (L.map plain ++ ⟨d,w⟩::R.map plain) x y = w (extract L d x) (extract L d y) := by
  induction L generalizing x y with
  | nil => change _ * weight (R.map plain) _ _ = _; simp [weight_plain,extract,lowSize,highSize,quotient]
  | cons b l ih =>
    change 1 * weight (l.map plain ++ _ :: R.map plain) (quotient b.r b.s x) (quotient b.r b.s y) = _
    simp only [one_mul,ih,extract,lowSize,highSize,List.map_cons,List.prod_cons,quotient,Nat.div_div_eq_div_mul]

/-- Materialized weighted period as a feedback trace with just one local kernel modified. -/
theorem oneCircle_eq (L : List Cell) (d : Cell) (R : List Cell) (w : Charge) :
    oneCircle L d R w = ∑ c : Fin 2, ∑ e : Fin 2,
      ((L.map transfer).prod * (wKernel d.r d.s d.n d.m d.A d.B w * (R.map transfer).prod)) (0,c) (c,e) := by
  have h := wCircle_eq (L.map plain ++ ⟨d,w⟩ :: R.map plain)
  change wCircle _ _ = _
  simpa only [List.map_append,List.map_cons,List.map_map,show Slot.d ∘ plain = id from rfl,
    show Slot.T ∘ plain = transfer from funext plain_T,List.map_id_fun,id_eq,List.prod_append,List.prod_cons,Slot.T,
    show weight (L.map plain ++ ⟨d,w⟩ :: R.map plain) = _ from funext (fun x ↦ funext (weight_bump L d R w x))] using h

/-- Is this particular pair of raw graphical digits at the common slot in a
multiple trimmed row? The carry equation determines the input carry uniquely. -/
def admHeavy (D : Layer.Family) (m : ℕ) (a b : DPoint) : Prop :=
  ∃ i o : Fin 2, a.2+b.2+(i:ℕ) = m+D.p^2*(o:ℕ) ∧
    1 < D.trimRow (D.tag a.1) (D.tag b.1) (D.mark (D.tag a.1) a.2) (D.mark (D.tag b.1) b.2) m i

lemma unique_input {s m a b : ℕ} (hs : 2 ≤ s) {i j o e : Fin 2}
    (h : a+b+(i:ℕ)=m+s*(o:ℕ)) (h' : a+b+(j:ℕ)=m+s*(e:ℕ)) : i = j := by
  fin_cases o <;> fin_cases e <;> simp at h h' <;> apply Fin.ext <;> have := i.isLt <;> have := j.isLt <;> omega

lemma admHeavy_iff (D : Layer.Family) (m : ℕ) (a b : DPoint) (i o : Fin 2)
    (h : a.2+b.2+(i:ℕ)=m+D.p^2*(o:ℕ)) : admHeavy D m a b ↔
    1 < D.trimRow (D.tag a.1) (D.tag b.1) (D.mark (D.tag a.1) a.2) (D.mark (D.tag b.1) b.2) m i := by
  constructor
  · rintro ⟨j,e,he,hk⟩
    have hs := D.hp
    rwa [unique_input (s:=D.p^2) (by nlinarith) he h] at hk
  · intro hk; exact ⟨i,o,h,hk⟩

open scoped Classical in
def heavy (D : Layer.Family) (m : ℕ) : Charge := fun a b ↦ bit (admHeavy D m a b)

lemma wKernel_tagged {r s n m : ℕ} (hn : n<r) (A B : ℕ → Finset ℕ) (w : Charge) (c e i j : Fin 2) :
    wKernel r s n m (tagged r A) (tagged r B) w (c,i) (e,j) =
      ∑ u∈lowClip r n c e, ∑ a∈A u, ∑ b∈B (partner r n c e u), w (u,a) (partner r n c e u,b) * dig s m a b i j := by
  unfold wKernel
  rw [sum_tagged]
  simp only [sum_tagged]
  simp_rw [sum_comm (s:=A _) (t:=range r)]
  have hh : lowClip r n c e ⊆ range r := by
    intro u hu; fin_cases e <;> simp [lowClip] at hu ⊢ <;> omega
  symm
  calc
    _ = ∑ u∈range r, if u∈lowClip r n c e then
        ∑ a∈A u, ∑ b∈B (partner r n c e u), w (u,a) (partner r n c e u,b) * dig s m a b i j else 0 := by
      rw [← sum_filter]
      congr 1; ext u; simp only [mem_filter]; exact ⟨fun hu ↦ ⟨hh hu,hu⟩, And.right⟩
    _ = _ := by
      refine sum_congr rfl (fun u hu ↦ ?_)
      rw [mem_range] at hu
      let F v := ∑ a∈A u, ∑ b∈B v, w (u,a) (v,b) * dig s m a b i j
      have hv (v : ℕ) (hv' : v∈range r) : dig r n u v c e = bit (u∈lowClip r n c e ∧ v=partner r n c e u) := by
        rw [dig, bit, bit]; simp [← clip_pair hn,hu,mem_range.mp hv']
      have eq₀ : (∑ v∈range r, ∑ a∈A u, ∑ b∈B v, w (u,a) (v,b) * (dig r n u v c e * dig s m a b i j)) =
          ∑ v∈range r, if u∈lowClip r n c e ∧ v=partner r n c e u then F v else 0 := by
        refine sum_congr rfl (fun v hv' ↦ ?_)
        rw [hv v hv']; simp only [bit, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, sum_ite_irrel,sum_const_zero]
        rfl
      rw [eq₀]
      split_ifs with h
      · have hb := (clip_pair hn c e (u:=u) (v:=partner r n c e u)).mpr ⟨h,rfl⟩
        simp [F,h, hb.2.1]
      · simp [h]
/-- Every heavy occurrence is the sum of its individually marked pairs after grouping
by observed color. Written for the exact `Layer.Family` API used by the global model. -/
lemma marked_eq_pair_sum (D : Layer.Family) (r s : Fin D.t) (n : ℕ) (c e : Fin 2) :
    D.marked r s n c e = ∑ a ∈ D.raw r, ∑ b ∈ D.raw s,
      if 1 < D.trimRow r s (D.mark r a) (D.mark s b) n c ∧ a+b+(c:ℕ)=n+D.p^2*(e:ℕ) then 1 else 0 := by
  classical
  let v (k l : Fin D.K) (a b : ℕ) : ℕ := if 1 < D.trimRow r s k l n c ∧ a+b+(c:ℕ)=n+D.p^2*(e:ℕ) then 1 else 0
  have hpack (k l : Fin D.K) : (if 1 < D.trimRow r s k l n c then D.trimCount r s k l n c e else 0) =
      ∑ a ∈ D.cell r k, ∑ b ∈ D.cell s l, v k l a b := by
    by_cases h : 1 < D.trimRow r s k l n c <;> simp [v, h, Layer.Family.trimCount, Layer.count]
  unfold Layer.Family.marked
  simp_rw [hpack]
  calc
    _ = ∑ k, ∑ a ∈ D.cell r k, ∑ l, ∑ b ∈ D.cell s l, v (D.mark r a) (D.mark s b) a b := by
      apply sum_congr rfl; intro k _
      rw [sum_comm]
      apply sum_congr rfl; intro a ha
      apply sum_congr rfl; intro l _
      apply sum_congr rfl; intro b hb
      rw [(Layer.Family.mem_cell.mp ha).2,(Layer.Family.mem_cell.mp hb).2]
    _ = _ := by
      simp_rw [Layer.Family.cell, sum_fiberwise]
      rfl


lemma heavy_kernel (D : Layer.Family) {r n : ℕ} (hn : n<r) (m : ℕ) (c e i j : Fin 2) :
    wKernel r (D.p^2) n m (tagged r (fun u ↦ D.raw (D.tag u))) (tagged r (fun v ↦ D.raw (D.tag v)))
      (heavy D m) (c,i) (e,j) = ∑ u∈lowClip r n c e, D.marked (D.tag u) (D.tag (partner r n c e u)) m i j := by
  classical
  rw [wKernel_tagged hn]; apply sum_congr rfl; intro u _
  rw [marked_eq_pair_sum]; apply sum_congr rfl; intro a _; apply sum_congr rfl; intro b _
  by_cases h : a+b+(i:ℕ)=m+D.p^2*(j:ℕ)
  · simp [heavy,dig,bit,admHeavy_iff D m (u,a) (partner r n c e u,b) i j h,h]
  · simp [heavy,dig,bit,h]

/-- Uniformity over a whole number of tag periods. -/
lemma sum_tag_blocks (D : Layer.Family) (B : ℕ) (f : Fin D.t → ℕ) :
    ∑ u∈range (B*D.t), f (D.tag u) = B*∑ a, f a := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [Nat.succ_mul, sum_range_add,ih,Nat.succ_mul]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range (fun a ↦ f (D.tag (B*D.t+(a:ℕ))))]
    apply sum_congr rfl; intro a _; congr 1; apply Fin.ext
    simp only [Layer.Family.tag, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt a.isLt]

lemma tag_partner (D : Layer.Family) {r n : ℕ} (hn : n<r) (c e : Fin 2) {u : ℕ}
    (hu : u∈lowClip r n c e) :
    D.tag (partner r n c e u) = D.tag (n+r*e.val-c.val) - D.tag u := by
  apply eq_sub_iff_add_eq.mpr
  have h := ((clip_pair hn c e).mpr (And.intro hu (rfl : partner r n c e u = _))).2.2
  ext
  change (_ % D.t + _ % D.t)%D.t = _ % D.t
  rw [← Nat.add_mod]; congr 1; omega

/-- Normalized row of the rare replacement. All partial tag cycles can be enlarged
monotonically to whole cycles, so even the leftover is paid for at the rate `rare`. -/
theorem marked_clip_bound (D : Layer.Family) {err rare : ℝ} (hg : D.Good err rare) {r n m : ℕ}
    (hn : n<r) (hm : m<D.p^2) (c e i : Fin 2) :
    (↑(∑ u∈lowClip r n c e, ∑ j, D.marked (D.tag u) (D.tag (partner r n c e u)) m i j) : ℝ)
      ≤ rare*((r:ℝ)+D.t) := by
  let h := D.tag (n+r*e.val-c.val)
  let f (a : Fin D.t) := ∑ j, D.marked a (h-a) m i j
  have bdd : lowClip r n c e ⊆ range ((r/D.t+1)*D.t) := by
    have ht := D.ht
    have hlt := Nat.mod_lt r ht
    have hdiv := Nat.mod_add_div r D.t
    rw [Nat.mul_comm D.t] at hdiv
    rw [add_mul,one_mul]
    intro u hu; fin_cases e <;> simp [lowClip] at hu ⊢ <;> omega
  have s₀ : ∑ u∈lowClip r n c e, (∑ j, D.marked (D.tag u) (D.tag (partner r n c e u)) m i j) = ∑ u∈lowClip r n c e, f (D.tag u) := by
    apply sum_congr rfl; intro u hu; rw [tag_partner D hn c e hu]
  have s₁ : ∑ u∈lowClip r n c e, f (D.tag u) ≤ (r/D.t+1)*∑ a, f a :=
    (sum_le_sum_of_subset bdd).trans_eq (sum_tag_blocks D _ f)
  have h₀ := hg.few_double h m i hm
  change (↑(∑ a, f a):ℝ) ≤ rare*D.t at h₀
  have ht' : (0:ℝ) < D.t := by exact_mod_cast D.ht
  have hrare : 0 ≤ rare := nonneg_of_mul_nonneg_left (le_trans (Nat.cast_nonneg _) h₀) ht'
  have hdiv : (↑(r/D.t):ℝ)*D.t ≤ r := by exact_mod_cast Nat.div_mul_le_self r D.t
  rw [s₀]
  calc
    _ ≤ (↑(r/D.t)+1:ℝ)*(∑ a, f a:ℕ) := by exact_mod_cast s₁
    _ ≤ (↑(r/D.t)+1:ℝ)*(rare*D.t) := mul_le_mul_of_nonneg_left h₀ (by positivity)
    _ = rare*((↑(r/D.t):ℝ)*D.t+D.t) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_left hdiv _) hrare

/-- The raw-side stochastic matrix can be chosen arbitrarily (here the identity),
since we bound the single marked digit from above by an absolute error on each branch. -/
def rareMatrix (D : Layer.Family) (r n m : ℕ) : RA := (1/(r:ℝ)) •
  (wKernel r (D.p^2) n m (tagged r (fun u ↦ D.raw (D.tag u))) (tagged r (fun v ↦ D.raw (D.tag v)))
      (heavy D m)).map (Nat.castRingHom ℝ)

lemma part_rareMatrix (D : Layer.Family) {err rare : ℝ} (hg : D.Good err rare) {r n m : ℕ}
    (hn : n<r) (hm : m<D.p^2) (c e i : Fin 2) :
    part (rareMatrix D r n m) c e i ≤ rare*(1+D.t/(r:ℝ)) := by
  have hr : 0 < (r:ℝ) := by exact_mod_cast (show 0<r by omega)
  calc
    _ = (1/(r:ℝ)) * ↑(∑ u∈lowClip r n c e, ∑ j, D.marked (D.tag u) (D.tag (partner r n c e u)) m i j) := by
      let wt (j : Fin 2) : ℕ := wKernel r (D.p^2) n m (tagged r (fun u ↦ D.raw (D.tag u)))
        (tagged r (fun v ↦ D.raw (D.tag v))) (heavy D m) (c,i) (e,j)
      have hw : (∑ j, wt j) = ∑ u∈lowClip r n c e, ∑ j, D.marked (D.tag u) (D.tag (partner r n c e u)) m i j := by
        rw [sum_comm (s:=lowClip r n c e)]; exact sum_congr rfl (fun j _ ↦ heavy_kernel D hn m c e i j)
      change (∑ j, (1/(r:ℝ))*(wt j:ℝ)) = _
      rw [←mul_sum, ←Nat.cast_sum,hw]
    _ ≤ (1/(r:ℝ))*(rare*((r:ℝ)+D.t)) := mul_le_mul_of_nonneg_left (marked_clip_bound D hg hn hm c e i) (by positivity)
    _ = _ := by field_simp

def rareComparison (D : Layer.Family) {err rare : ℝ} (hg : D.Good err rare) {r n m : ℕ}
    (hn : n<r) (hm : m<D.p^2) : Comparison where
  A := rareMatrix D r n m
  P := 1
  a := 0
  b := 0
  err := rare*(1+D.t/(r:ℝ))
  hA := by intro c e; change 0 ≤ 1/(r:ℝ)* ↑(_ : ℕ); positivity
  hP := by intro c e; simp only [Matrix.one_apply]; split <;> norm_num
  rows := by intro c; simp [Matrix.one_apply]
  ha := by rfl
  hb := by rfl
  herr := by
    have ht : 0 < (D.t : ℝ) := by exact_mod_cast D.ht
    have hrare := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans (hg.few_double 0 m 0 hm)) ht
    positivity
  below := by
    intro c e i
    have ht : 0 < (D.t : ℝ) := by exact_mod_cast D.ht
    have hrare := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans (hg.few_double 0 m 0 hm)) ht
    refine le_trans (b:=0) ?_ (sum_nonneg fun j _ ↦ ?_)
    · simp only [zero_mul,zero_sub]; exact neg_nonpos_of_nonneg (by positivity)
    · change 0 ≤ 1/(r:ℝ) * ↑(_ : ℕ); positivity
  above := by intro c e i; simpa using part_rareMatrix D hg hn hm c e i

end
end Erdos66.SyncedCarry.Marked
