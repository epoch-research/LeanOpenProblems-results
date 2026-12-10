import Submission.Proof.CloudBook18

/-! Actual CRT pivot digits, changing child lengths, and a fixed finite diagnostic key. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Brun18.DelMeso.Keys
open Finset
noncomputable section

/-- Here `b` is the common signed CRT anchor relative to the beginning of the row. -/
def rep (b : ℤ) (m : ℕ) : ℤ := b % m

def base (b : ℤ) (m : ℕ) : ℕ := (rep b m).toNat

theorem rep_compatible (b : ℤ) : Compatible (rep b) := by
  intro d m h; apply Int.modEq_iff_dvd.mp
  exact (Int.mod_modEq ..).trans ((Int.ModEq.of_dvd (by exact_mod_cast h) (Int.mod_modEq ..)).symm)

lemma cast_base (b : ℤ) {m : ℕ} (hm : 0 < m) : ((base b m):ℤ)=rep b m :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hm.ne'))

lemma base_lt (b : ℤ) {m : ℕ} (hm : 0 < m) : base b m < m := by
  exact Int.ofNat_lt.mp ((cast_base b hm).trans_lt (Int.emod_lt_of_pos _ (by exact_mod_cast hm)))

/-- Count of `{t | c+m*t<Y}` for a standard least residue `c < m`. -/
def count (Y c m : ℕ) : ℕ := Y/m + (if c<Y%m then 1 else 0)

lemma lt_count {Y c m t : ℕ} (hm : 0 < m) (hc : c < m) : t<count Y c m ↔ c+m*t<Y := by
  have hdiv := Nat.mod_add_div Y m
  have hrem := Nat.mod_lt Y hm
  by_cases h : t < Y/m
  · have h1 := Nat.mul_le_mul_left m (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at h1; unfold count; constructor <;> intro _ <;> omega
  · rcases eq_or_lt_of_le (le_of_not_gt h) with hh | hh
    · subst t; unfold count; split_ifs <;> omega
    · have h1 : m*(Y/m+1) ≤ m*t := Nat.mul_le_mul_left m hh
      rw [Nat.mul_succ] at h1; unfold count; split_ifs <;> omega

def length (b : ℤ) (Y m : ℕ) := count Y (base b m) m

/-- Exact offset of the true combined representative inside the parent progression.
No lift at a small prime, or inverse choice at q, is being assumed. -/
def digit (b : ℤ) (m q : ℕ) := base b (m*q)/m

lemma base_restrict (b : ℤ) {m q : ℕ} (hm : 0 < m) (hq : 0<q) :
    base b (m*q)%m=base b m := by
  apply Int.ofNat_inj.mp; rw [Int.natCast_mod,cast_base b (Nat.mul_pos hm hq),cast_base b hm]
  simp only [rep,Nat.cast_mul,Int.mod_mul_right_mod]

lemma digit_lt (b : ℤ) {m q : ℕ} (hm : 0 < m) (hq : 0<q) : digit b m q<q := by
  apply (Nat.div_lt_iff_lt_mul hm).mpr
  simpa only [mul_comm q m] using base_lt b (Nat.mul_pos hm hq)

lemma pivot_eq (b : ℤ) {m q : ℕ} (hm : 0 < m) (hq : 0<q) :
    base b (m*q)=base b m+m*digit b m q := by
  have h := Nat.mod_add_div (base b (m*q)) m
  rw [base_restrict b hm hq] at h; exact h.symm

lemma pivot_slot (b : ℤ) {m q : ℕ} (hm : 0 < m) (hq : 0<q) (t : ℕ) :
    base b (m*q)+(m*q)*t = base b m+m*(digit b m q+q*t) := by
  rw [pivot_eq b hm hq]; ring

lemma pivot_line (b : ℤ) {m q : ℕ} (hm : 0 < m) (hq : 0<q) :
    (q:ℤ)∣rep b q-(digit b m q:ℤ)*m-rep b m := by
  have h := rep_compatible b q (m*q) (dvd_mul_left ..)
  rw [← cast_base b (Nat.mul_pos hm hq),pivot_eq b hm hq,Nat.cast_add,Nat.cast_mul,cast_base b hm] at h
  rw [show rep b q-(digit b m q:ℤ)*m-rep b m= -(rep b m + (m:ℤ)*digit b m q - rep b q) by ring]
  exact dvd_neg.mpr h

lemma pivot_length (b : ℤ) (Y : ℕ) {m q : ℕ} (hm : 0 < m) (hq : 0<q) :
    length b Y (m*q)=count (length b Y m) (digit b m q) q := by
  have h (t:ℕ) : t<length b Y (m*q) ↔ t<count (length b Y m) (digit b m q) q := by
    unfold length; rw [lt_count hq (digit_lt b hm hq),lt_count hm (base_lt b hm),lt_count (Nat.mul_pos hm hq) (base_lt b (Nat.mul_pos hm hq)),pivot_slot b hm hq]
  have h1 := h (length b Y (m*q)); have h2 := h (count (length b Y m) (digit b m q) q); omega

structure Key where
  v : ℕ -- residue of first slot modulo test period
  u : ℕ -- residue of parent stride modulo test period
  n : ℕ -- actual number of slots at parent
  deriving DecidableEq

def key (b : ℤ) (Y M m : ℕ) : Key := ⟨base b m%M,m%M,length b Y m⟩

def menu (M N : ℕ) := ((range M ×ˢ range M) ×ˢ range (N+1)).image (fun x ↦ Key.mk x.1.1 x.1.2 x.2)

lemma key_mem_menu (b : ℤ) (Y M m N : ℕ) (hM:0<M) (hn:length b Y m≤N) :
    key b Y M m∈menu M N := by
  apply mem_image.mpr; refine ⟨((base b m%M,m%M),length b Y m),?_,rfl⟩
  simp [Nat.mod_lt _ hM,hn]

lemma menu_card (M N : ℕ) : (menu M N).card ≤ M^2*(N+1) :=
  card_image_le.trans_eq (by simp [sq])

/-- Residue table seen by any tests supported at primes dividing M in a putative
q-child with offset j. A fixed parent key suffices at all candidate q. -/
def row (M q : ℕ) (v : Key) (j t : ℕ) : ℕ := (v.v+v.u*(j+q*t))%M

def trueRow (b : ℤ) (M m t : ℕ) : ℕ := (base b m+m*t)%M

lemma pivot_row (b : ℤ) (Y M : ℕ) {m q : ℕ} (hm : 0 < m) (hq : 0<q) :
    row M q (key b Y M m) (digit b m q)=trueRow b M (m*q) := by
  funext t; rw [row,trueRow,pivot_slot b hm hq]; simp only [key]
  exact (Nat.mod_modEq ..).add ((Nat.mod_modEq ..).mul_right _)

lemma label_iff {p M m t : ℕ} (b r : ℤ) (hp : p∣M) :
    (trueRow b M m t:ℤ) ≡ r [ZMOD p] ↔ ((base b m:ℤ)+(m:ℤ)*t) ≡ r [ZMOD p] := by
  have h := Int.natCast_modEq_iff.mpr <| Nat.ModEq.of_dvd hp <| Nat.mod_modEq (base b m+m*t) M
  rw [Nat.cast_add,Nat.cast_mul] at h
  exact ⟨h.symm.trans,h.trans⟩


/-- A prime-coordinate coefficient, totalized at nonunits to extend templates
off the actual small-prime bank. -/
def unitOrOne (u : ZMod p) : (ZMod p)ˣ := by
  classical exact if h:IsUnit u then h.unit else 1

lemma val_unitOrOne (u : ZMod p) (h : IsUnit u) : (unitOrOne u : ZMod p)=u := by
  classical simp [unitOrOne,h]

lemma affine (v : Key) {M p : ℕ} (hp : p∣M) (q j t : ℕ) :
    (row M q v j t : ZMod p) = (v.v:ZMod p) + (v.u:ZMod p)*j + ((v.u:ZMod p)*q)*t := by
  have h := (ZMod.natCast_eq_natCast_iff ..).mpr <| Nat.ModEq.of_dvd hp <| Nat.mod_modEq (v.v+v.u*(j+q*t)) M
  unfold row; rw [h]; push_cast; ring

lemma residues_unit (b : ℤ) {Y M m p : ℕ} (hp : p∣M) (hm : m.Coprime p) :
    IsUnit (((key b Y M m).u:ℕ):ZMod p) := by
  have h := (ZMod.natCast_eq_natCast_iff ..).mpr <| Nat.ModEq.of_dvd hp <| Nat.mod_modEq m M
  simpa only [key,h] using (ZMod.isUnit_iff_coprime m p).mpr hm

/-- Exact unit-slope Arc hit on a tested panel (start j and slot t). -/
lemma arc_hit_iff (v : Key) {M p q : ℕ} (hp : p∣M) (hu : IsUnit (v.u:ZMod p)) (hq : q.Coprime p)
    (r : ℤ) (j t : ℕ) : ((row M q v j t : ZMod p) = r) ↔
    (unitOrOne (v.u:ZMod p):ZMod p)*j + (unitOrOne ((v.u:ZMod p)*(q:ZMod p)):ZMod p)*t = r-v.v := by
  rw [affine v hp,val_unitOrOne _ hu,val_unitOrOne _ (hu.mul ((ZMod.isUnit_iff_coprime q p).mpr hq))]
  constructor <;> intro h <;> linear_combination h

def core (P : Finset ℕ) (r : ℕ→ℤ) (n : ℕ) (row : ℕ→ℕ) : Finset ℕ :=
  (range n).filter fun t ↦ ∀p∈P,(row t:ZMod p) ≠ (r p:ZMod p)

/-- The tiny slot mask depends on the q-start only modulo the tiny period `c`. -/
lemma core_periodic (P : Finset ℕ) (r : ℕ→ℤ) (M c q j n : ℕ) (v : Key)
    (hp : ∀p∈P,p∣M ∧ p∣c) : core P r n (row M q v j)=core P r n (row M q v (j%c)) := by
  ext t; simp only [core,mem_filter]; congr! 1
  congr! 2 with p h
  rw [affine v (hp p h).1,affine v (hp p h).1,
    (ZMod.natCast_eq_natCast_iff ..).mpr (Nat.ModEq.of_dvd (hp p h).2 (Nat.mod_modEq j c))]

abbrev Test := ℕ → (ℕ → ℕ) → Prop

noncomputable def catalog (T : Test) (M q : ℕ) (v : Key) : Finset ℕ := by
  classical exact (range q).filter fun j ↦ T (count v.n j q) (row M q v j)

noncomputable def fixed (T : Test) (M q n : ℕ) (v : Key) : Finset ℕ := by
  classical exact (range q).filter fun j ↦ T n (row M q v j)

lemma catalog_card (T : Test) (M q : ℕ) (v : Key) :
    (catalog T M q v).card ≤ (fixed T M q (v.n/q) v).card + (fixed T M q (v.n/q+1) v).card := by
  classical
  apply le_trans (card_le_card (t:=(fixed T M q (v.n/q) v) ∪ fixed T M q (v.n/q+1) v) ?_) (card_union_le ..)
  intro j hj; obtain ⟨hr,h⟩ := mem_filter.mp hj; change T (count v.n j q) (row M q v j) at h
  by_cases h0:j<v.n%q
  · exact mem_union_right _ (mem_filter.mpr ⟨hr,by simpa [count,h0] using h⟩)
  · exact mem_union_left _ (mem_filter.mpr ⟨hr,by simpa [count,h0] using h⟩)

lemma catalog_iff (T : Test) (b : ℤ) (Y M : ℕ) {m q : ℕ} (hm : 0 < m) (hq : 0<q) :
    digit b m q∈catalog T M q (key b Y M m) ↔ T (length b Y (m*q)) (trueRow b M (m*q)) := by
  classical
  simp only [catalog,mem_filter,mem_range,digit_lt b hm hq,true_and,pivot_row b Y M hm hq]
  rw [pivot_length b Y hm hq]; rfl

/-- The raw tests include any per-shell and per-q choice of diagnostics. The finite
family of sampled tests must be common across the box, not the signatures or digits. -/
structure Scheme (ι κ : Type*) where
  bands : Finset ι
  level : ι→ℕ
  probes : ι→Finset ℕ
  tests : Finset κ
  period : ι→κ→ℕ
  test : ι→κ→ℕ→Test

namespace Scheme
variable (d : Scheme ι κ)

/-- The q-set is always restricted to real bad child edges. In particular a rich
parent has a real child witness, so its length is bounded by the box's cofactor scale. -/
def raw (b : ℤ) (Y g : ℕ) (B : Finset (ℕ×ℕ)) : Book ι κ ℕ where
  bands := d.bands
  level := d.level
  probes := d.probes
  tests := d.tests
  found s k y := (children (d.probes s) B y).filter fun q ↦ digit b (CloudBook.stride g y) q ∈
    catalog (d.test s k q) (d.period s k) q (key b Y (d.period s k) (CloudBook.stride g y))
  exc _ _ := ∅

lemma child_stride (g : ℕ) (y : ℕ×ℕ) (q : ℕ) :
    CloudBook.stride g (y.1*q,y.2) = CloudBook.stride g y*q := by
  unfold CloudBook.stride; ring

lemma detects (b : ℤ) (Y g : ℕ) (B : Finset (ℕ×ℕ)) (hp : ∀s∈d.bands,∀q∈d.probes s,0<q)
    (hpos : ∀x∈B,0<CloudBook.stride g x)
    (hD : ∀x∈B,∀s∈d.bands,∀q∈d.probes s,q∣x.1 → ∃k∈d.tests,
      d.test s k q (length b Y (CloudBook.stride g x)) (trueRow b (d.period s k) (CloudBook.stride g x))) :
    (d.raw b Y g B).Detects B := by
  intro x hx s hs q hq hqx
  obtain ⟨k,hk,hd⟩ := hD x hx s hs q hq hqx
  let y := (x.1/q,x.2)
  have hxy : (y.1*q,y.2) = x := by simp only [y,Nat.div_mul_cancel hqx,Prod.mk.eta]
  have hstride := child_stride g y q
  rw [hxy] at hstride
  have hm := Nat.pos_of_mul_pos_right (hstride ▸ hpos x hx)
  have hchi : q∈children (d.probes s) B y := mem_filter.mpr ⟨hq,by rwa [hxy]⟩
  refine ⟨k,hk,mem_filter.mpr ⟨hchi,?_⟩⟩
  exact (catalog_iff _ b Y (d.period s k) hm (hp s hs q hq)).mpr (by rwa [←hstride])

lemma rich_menu (b : ℤ) (Y A g : ℕ) (S E : Finset ℕ) (B : Finset (ℕ×ℕ)) (θ : ℝ) (hθ:0≤θ)
    (Q N : ℕ) (s : ι) (k : κ) (hP:0<d.period s k) (hq:∀q∈d.probes s,0<q ∧ q≤Q)
    (hlen:∀x∈B,0<CloudBook.stride g x ∧ length b Y (CloudBook.stride g x)≤N)
    {y : ℕ×ℕ} (hy:y∈CloudBook.heavy (d.raw b Y g B) A S E θ s k) :
    0<CloudBook.stride g y ∧ key b Y (d.period s k) (CloudBook.stride g y)∈menu (d.period s k) (Q*(N+1)) := by
  obtain ⟨x,hx,q,hqQ,hfound,_,_⟩ := CloudBook.exists_deletion hy hθ (fun q h ↦ (hq q h).1)
    (show (d.raw b Y g B).found s k y ⊆ children (d.probes s) B y from filter_subset ..)
  obtain ⟨hchild,_⟩ := mem_filter.mp hfound
  have hz := hlen _ (mem_filter.mp hchild).2
  rw [child_stride] at hz
  have hm := Nat.pos_of_mul_pos_right hz.1
  refine ⟨hm,key_mem_menu b Y _ _ _ hP ?_⟩
  have hq0 := (hq q hqQ).1
  have hcnt : length b Y (CloudBook.stride g y)/q≤N := by
    have hh := hz.2; rw [pivot_length b Y hm hq0] at hh; unfold count at hh; omega
  exact (((Nat.div_lt_iff_lt_mul hq0).mp (Nat.lt_succ_of_le hcnt)).le).trans
    (by simpa only [mul_comm] using Nat.mul_le_mul_left (N+1) (hq q hqQ).2)

end Scheme

abbrev Pt := ℤ×ℤ

/-- Data of one local anomalous rectangle. The common anchor b is relative to 0. -/
structure Run where
  b : ℤ
  Y : ℕ
  A : ℕ
  g : ℕ
  S : Finset ℕ
  E : Finset ℕ
  B : Finset (ℕ×ℕ)
  θ : ℝ

namespace Run

def point (x : Run) (y : ℕ×ℕ) : Pt := ((CloudBook.stride x.g y:ℤ),rep x.b (CloudBook.stride x.g y))

def book (x : Run) (d : Scheme ι κ) := d.raw x.b x.Y x.g x.B

def active (x : Run) (d : Scheme ι κ) (s : ι) (k : κ) :=
  CloudBook.heavy (x.book d) x.A x.S x.E x.θ s k

def sig (x : Run) (d : Scheme ι κ) (s : ι) (k : κ) (y : ℕ×ℕ) :=
  key x.b x.Y (d.period s k) (CloudBook.stride x.g y)

def graph (x : Run) (d : Scheme ι κ) (s : ι) (k : κ) (i : Key) : Finset Pt :=
  ((x.active d s k).filter fun y ↦ x.sig d s k y=i).image x.point

def tag (x : Run) (q : ℕ) (t : Pt) := digit x.b t.1.toNat q

/-- Bounds on true children only; dummy short or zero parent strides in `parents`
are allowed. `H` here is a height for plotting abscissae (the local root length works). -/
def Admissible (x : Run) (H N : ℕ) := 0≤x.θ ∧ ∀y∈x.B,
  0<CloudBook.stride x.g y ∧ CloudBook.stride x.g y≤H ∧ length x.b x.Y (CloudBook.stride x.g y)≤N

lemma active_bounds (x : Run) (d : Scheme ι κ) {H N : ℕ} (ha : x.Admissible H N)
    (s : ι) (k : κ) (hq : ∀q∈d.probes s,0<q) {y} (hy:y∈x.active d s k) :
    0<CloudBook.stride x.g y ∧ CloudBook.stride x.g y≤H := by
  obtain ⟨u,_,q,hqQ,hf,_,_⟩ := CloudBook.exists_deletion hy ha.1 hq
    (show (x.book d).found s k y ⊆ children (d.probes s) x.B y from filter_subset ..)
  have h := ha.2 _ (mem_filter.mp (mem_filter.mp hf).1).2
  rw [Scheme.child_stride] at h
  exact ⟨Nat.pos_of_mul_pos_right h.1,(Nat.le_mul_of_pos_right _ (hq q hqQ)).trans h.2.1⟩

lemma graph_iff (x : Run) (d : Scheme ι κ) (s : ι) (k : κ) (i : Key) (t : Pt) :
    t∈x.graph d s k i ↔ ∃y∈x.active d s k, x.sig d s k y=i ∧ x.point y=t := by
  simp only [graph,mem_image,mem_filter]; aesop

/-- All three arithmetic hypotheses in the funded modular-curve call on this exact
key. Rarity of the fixed lists is separate. No arbitrary modular tags are assumed. -/
theorem funded_args (x : Run) (d : Scheme ι κ) {H N : ℕ} (ha : x.Admissible H N)
    (s : ι) (k : κ) (i : Key) (h : ℕ) (hh : 1≤(h:ℝ)*x.θ)
    (hq : ∀q∈d.probes s,0<q) :
    let D := x.graph d s k i
    let C := fun q ↦ catalog (d.test s k q) (d.period s k) q i
    Set.InjOn (Prod.fst : Pt→ℤ) D ∧ (∀t∈D,t.1.natAbs≤H ∧ t.2.natAbs≤H) ∧
    (∀q∈d.probes s,∀t∈D,x.tag q t∈C q → (t.2:ZMod q)=(x.b:ZMod q)-(x.tag q t:ZMod q)*t.1) ∧
    (∀t∈D,(d.probes s).card≤h*((d.probes s).filter (fun q ↦ x.tag q t∈C q)).card) := by
  classical
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · intro t ht t' ht' he
    obtain ⟨y,_,_,rfl⟩ := (x.graph_iff ..).1 ht
    obtain ⟨y',_,_,rfl⟩ := (x.graph_iff ..).1 ht'
    change (CloudBook.stride x.g y:ℤ) = (CloudBook.stride x.g y':ℤ) at he
    exact Prod.ext he (congrArg (rep x.b) (Int.ofNat_inj.mp he))
  · intro t ht; obtain ⟨y,hy,_,rfl⟩ := (x.graph_iff ..).1 ht
    have hm := x.active_bounds d ha s k hq hy
    simp only [point,Int.natAbs_natCast,hm.2,true_and,←cast_base x.b hm.1]
    exact (base_lt x.b hm.1).le.trans hm.2
  · intro q hqQ t ht _; obtain ⟨y,hy,_,rfl⟩ := (x.graph_iff ..).1 ht
    let m := CloudBook.stride x.g y
    have hm := (x.active_bounds d ha s k hq hy).1
    have hd := pivot_line x.b hm (hq q hqQ)
    have hh' := (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mpr hd
    simpa only [point,tag,Int.toNat_natCast,Int.cast_sub,Int.cast_mul,Int.cast_natCast,rep,ZMod.intCast_mod] using hh'
  · intro t ht; obtain ⟨y,hy,hi,rfl⟩ := (x.graph_iff ..).1 ht
    let Q := d.probes s
    have hsub : (x.book d).found s k y ⊆ Q.filter fun q ↦ x.tag q (x.point y)∈catalog (d.test s k q) (d.period s k) q i := by
      intro q hq'; obtain ⟨hc,hf⟩ := mem_filter.mp hq'
      refine mem_filter.mpr ⟨(mem_filter.mp hc).1,?_⟩
      change digit x.b (CloudBook.stride x.g y) q∈catalog (d.test s k q) (d.period s k) q (x.sig d s k y) at hf
      simpa only [tag,point,Int.toNat_natCast,hi] using hf
    have h1 := (CloudBook.mem_heavy.mp hy).2
    change x.θ*(Q.card:ℝ)<((x.book d).found s k y).card at h1
    have h2 : (Q.card:ℝ)≤(h:ℝ)*((x.book d).found s k y).card := by
      linarith only [mul_le_mul_of_nonneg_left h1.le (Nat.cast_nonneg (α:=ℝ) h),
        mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) Q.card)]
    exact (show Q.card≤h*((x.book d).found s k y).card by exact_mod_cast h2).trans (Nat.mul_le_mul_left h (card_le_card hsub))

/-- Output of a paid finite geometry call, with projected positive abscissae as its
exception set. The period-key consumer needs no heights of nonlinear equations. -/
structure Receipt (D : Finset Pt) (H G expense : ℕ) where
  F : Finset Form
  X : Finset ℕ
  count : F.card ≤ G^3
  bounded : ∀f∈F, 0<f.1 ∧ f.1≤4*G^8 ∧ f.2.natAbs≤8*H*G^8
  x_range : X⊆Icc 1 H
  price : expense^2*X.card≤H
  geom : ∀t∈D, t.1.toNat∈X ∨ ∃f∈F,∃v:ℤ,(f.1:ℤ)*t.2=f.2+v*t.1

/-- Convert straight-line coverage of graph sites (possibly empty or repeated choices)
to positive scalar abscissa exceptions. This is the projection of `Present17.Fits`. -/
def receipt_of_forms (D : Finset Pt) {H G expense : ℕ} {δ : Type*} (W : Finset δ)
    (u : δ→ℕ) (a v : δ→ℤ) (hW : W.card≤G^3)
    (hb : ∀i∈W,0<u i ∧ u i≤4*G^8 ∧ (a i).natAbs≤8*H*G^8)
    (hbox : ∀t∈D,0<t.1 ∧ t.1.natAbs≤H)
    (X : Finset Pt) (hX : X⊆D) (hp : expense^2*X.card≤H)
    (hc : ∀t∈D,t∉X → ∃i∈W,(u i:ℤ)*t.2=a i+v i*t.1) : Receipt D H G expense where
  F := W.image (fun i ↦ (u i,a i))
  X := X.image (fun t ↦ t.1.toNat)
  count := card_image_le.trans hW
  bounded := by intro f hf; obtain ⟨i,hi,rfl⟩ := mem_image.mp hf; exact hb i hi
  x_range := by
    intro m hm; obtain ⟨t,ht,rfl⟩ := mem_image.mp hm; have hh := hbox t (hX ht)
    apply mem_Icc.mpr; have h := Int.toNat_of_nonneg hh.1.le; constructor <;> omega
  price := (Nat.mul_le_mul_left _ card_image_le).trans hp
  geom := by
    intro t ht; by_cases hn:t∈X
    · exact Or.inl (mem_image_of_mem _ hn)
    · obtain ⟨i,hi,heq⟩ := hc t ht hn
      exact Or.inr ⟨(u i,a i),mem_image_of_mem _ hi,v i,heq⟩


/-- Build the actual fixed-signature catalog used by the all-deletion Book. An
individual key controls the CRT tables for every rich point put into its graph.
Changing `X`/`F` between keys costs only the displayed menus and projected receipts. -/
theorem dictionary (x : Run) (d : Scheme ι κ) {H N G expense : ℕ} (Q : ι→ℕ)
    (hx : x.Admissible H N) (hg : 0<x.g)
    (hp : ∀s∈d.bands,∀k∈d.tests,0<d.period s k)
    (hq : ∀s∈d.bands,∀q∈d.probes s,0<q ∧ q≤Q s)
    (hgeo : ∀s∈d.bands,∀k∈d.tests,∀i∈menu (d.period s k) (Q s*(N+1)),
      Nonempty (Receipt (x.graph d s k i) H G expense)) :
    ∃D : CloudBook.Catalog ι κ Key,
      (∀s k,D.keys s k=menu (d.period s k) (Q s*(N+1))) ∧
      (∀s k i y,D.group s k i y ↔ x.sig d s k y=i) ∧
      D.Covers (x.book d) x.A x.g x.S x.E (rep x.b) x.θ ∧
      ∀s∈d.bands,∀k∈d.tests,∀i∈D.keys s k,
        (D.F s k i).card≤G^3 ∧ (∀f∈D.F s k i,0<f.1 ∧ f.1≤4*G^8 ∧ f.2.natAbs≤8*H*G^8) ∧
        D.X s k i⊆Icc 1 H ∧ expense^2*(D.X s k i).card≤H := by
  classical
  let ok s k i := s∈d.bands ∧ k∈d.tests ∧ i∈menu (d.period s k) (Q s*(N+1))
  let get s k i (hi:ok s k i) := Classical.choice (hgeo s hi.1 k hi.2.1 i hi.2.2)
  let D : CloudBook.Catalog ι κ Key := {
    keys := fun s k ↦ menu (d.period s k) (Q s*(N+1))
    group := fun s k i y ↦ x.sig d s k y=i
    F := fun s k i ↦ if h:ok s k i then (get s k i h).F else ∅
    X := fun s k i ↦ if h:ok s k i then (get s k i h).X else ∅ }
  have hF s k i (h:ok s k i) : D.F s k i=(get s k i h).F := dif_pos h
  have hX s k i (h:ok s k i) : D.X s k i=(get s k i h).X := dif_pos h
  refine ⟨D,fun _ _ ↦ rfl,fun _ _ _ _ ↦ Iff.rfl,?_,?_⟩
  · apply D.covers_of_groups _ hg
    · intro s hs k _ y hy
      have hm := (x.active_bounds d hx s k (fun q h ↦ (hq s hs q h).1) hy).1
      exact ⟨Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right hm),Nat.pos_of_mul_pos_left hm⟩
    · intro s hs k hk y hy
      exact ⟨x.sig d s k y,(d.rich_menu x.b x.Y x.A x.g x.S x.E x.B x.θ hx.1 (Q s) N s k (hp s hs k hk) (hq s hs)
        (fun y h ↦ ⟨(hx.2 y h).1,(hx.2 y h).2.2⟩) hy).2,rfl⟩
    · intro s hs k hk i hi y hy hgrp
      have h : ok s k i := ⟨hs,hk,hi⟩
      rw [hF s k i h,hX s k i h]
      have hr := (get s k i h).geom (x.point y) ((x.graph_iff ..).mpr ⟨y,hy,hgrp,rfl⟩)
      simpa only [point,Int.toNat_natCast,CloudBook.OnLine] using hr
  · intro s hs k hk i hi
    have h : ok s k i := ⟨hs,hk,hi⟩
    rw [hF s k i h,hX s k i h]
    exact ⟨(get s k i h).count,(get s k i h).bounded,(get s k i h).x_range,(get s k i h).price⟩

end Run

/-- Physical signed interval chart; independent of which chosen presentation of
forbidden classes produced the anchor r. This also checks the endpoint convention. -/
def sites (a r : ℤ) (Y m : ℕ) := (Ico a (a+Y)).filter fun z ↦ z ≡ r [ZMOD m]

def chart (a r : ℤ) (m i : ℕ) : ℤ := a + (base (r-a) m+m*i:ℕ)

lemma chart_residue (a r : ℤ) {m : ℕ} (hm : 0 < m) (i : ℕ) : chart a r m i ≡ r [ZMOD m] := by
  have hh := (Int.mod_modEq (r-a) m).add_left a
  simp only [add_sub_cancel] at hh
  have hh' := (Int.modEq_iff_dvd.mp hh)
  apply Int.modEq_iff_dvd.mpr
  unfold chart; push_cast; rw [cast_base _ hm]
  unfold rep; rw [show r-(a+((r-a)%(m:ℤ)+(m:ℤ)*i)) = (r-(a+(r-a)%(m:ℤ)))-(m:ℤ)*i by ring]
  exact dvd_sub hh' (dvd_mul_right (m:ℤ) (i:ℤ))

lemma chart_mem (a r : ℤ) (Y : ℕ) {m : ℕ} (hm : 0 < m) (i : ℕ) :
    chart a r m i∈sites a r Y m ↔ i<length (r-a) Y m := by
  unfold sites length; rw [mem_filter,lt_count hm (base_lt _ hm)]
  rw [and_iff_left (chart_residue a r hm i),mem_Ico]; unfold chart; omega

lemma exists_chart (a r : ℤ) (Y : ℕ) {m : ℕ} (hm : 0 < m) {z : ℤ} (hz : z∈sites a r Y m) :
    ∃ i<length (r-a) Y m, chart a r m i=z := by
  obtain ⟨hzI,hzR⟩ := mem_filter.mp hz; obtain ⟨h1,h2⟩ := mem_Ico.mp hzI
  let d := (z-a).toNat
  have hdz : (d:ℤ)=z-a := Int.toNat_of_nonneg (by omega)
  have hdm : d%m = base (r-a) m := by
    apply Int.ofNat_inj.mp; rw [Int.natCast_mod,hdz,cast_base _ hm]; exact hzR.sub_right a
  have hid : chart a r m (d/m)=z := by rw [chart,←hdm,Nat.mod_add_div,hdz]; abel
  exact ⟨d/m,(chart_mem a r Y hm _).1 (hid ▸ hz),hid⟩

lemma chart_inj (a r : ℤ) {m : ℕ} (hm : 0 < m) : Function.Injective (chart a r m) := by
  intro i j hh; have h := Int.ofNat_inj.mp (add_left_cancel hh)
  exact Nat.mul_left_cancel hm (Nat.add_left_cancel h)

/-- Exact genuine signed row for an arbitrary integrand: no tiny-core mask or
statistic is altered by moving the origin to its CRT residue. -/
theorem actual_sum (a r : ℤ) (Y : ℕ) {m : ℕ} (hm : 0 < m) {R : Type*} [AddCommMonoid R] (f : ℤ→R) :
    ∑i∈range (length (r-a) Y m), f (chart a r m i) = ∑z∈sites a r Y m,f z := by
  apply sum_bij (fun i _ ↦ chart a r m i)
  · intro i hi; exact (chart_mem a r Y hm i).2 (mem_range.mp hi)
  · intro i _ j _ hh; exact chart_inj a r hm hh
  · intro z hz; obtain ⟨i,hi,hiz⟩ := exists_chart a r Y hm hz; exact ⟨i,mem_range.mpr hi,hiz⟩
  · intro _ _; rfl

lemma actual_length (a r : ℤ) (Y : ℕ) {m : ℕ} (hm : 0 < m) :
    length (r-a) Y m=(sites a r Y m).card := by simpa using actual_sum a r Y hm (fun _ ↦ (1:ℕ))

end
end Brun18.DelMeso.Keys
#print axioms Brun18.DelMeso.Keys.Run.dictionary
#print axioms Brun18.DelMeso.Keys.Run.funded_args
#print axioms Brun18.DelMeso.Keys.actual_sum
