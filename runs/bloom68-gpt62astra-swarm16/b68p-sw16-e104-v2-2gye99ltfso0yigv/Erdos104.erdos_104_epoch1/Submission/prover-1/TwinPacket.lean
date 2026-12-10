import Submission.TwinRows
import Submission.TwinTester
/-! Paired circumcircles. -/
namespace Erdos104.TwinPacket
open Finset TwinRows MvPolynomial
attribute [local instance low] Classical.propDecidable
variable {E K F : Type*} [Field K] [Field F]
structure Diagram (E K : Type*) where
  a : E → Pt K
  b : E → Pt K
  c : E → Pt K
  mate : Pt K → Pt K
  q : E → Pt K
  r : E → Pt K
namespace Diagram
variable (D : Diagram E K)
structure Actual (s : Finset E) : Prop where
  star : ∀ e∈s, Star (D.a e) (D.b e) (D.c e) (D.mate (D.c e)) (D.q e) (D.r e)
  ac : ∀ e∈s, D.a e ≠ D.c e
  ac' : ∀ e∈s, D.a e ≠ D.mate (D.c e)
  bc : ∀ e∈s, D.b e ≠ D.c e
  bc' : ∀ e∈s, D.b e ≠ D.mate (D.c e)
  ab : ∀ e∈s, D.a e ≠ D.b e
  qinj : Set.InjOn D.q (s : Set E)
  rinj : Set.InjOn D.r (s : Set E)
variable {D}
theorem Actual.mono {s t : Finset E} (h : D.Actual s) (hts : t ⊆ s) : D.Actual t :=
  ⟨fun _ he => h.star _ (hts he),fun _ he => h.ac _ (hts he),fun _ he => h.ac' _ (hts he),
   fun _ he => h.bc _ (hts he),fun _ he => h.bc' _ (hts he),fun _ he => h.ab _ (hts he),
   h.qinj.mono hts,h.rinj.mono hts⟩
private theorem pair_le_two (s : Finset E) (x y q : E → Pt K) (hq : Set.InjOn q s)
    (hxy : ∀ e∈s, x e ≠ y e) (hx : ∀ e∈s, d (q e) (x e)=1) (hy : ∀ e∈s, d (q e) (y e)=1) (u v : Pt K) :
    (s.filter fun e => x e=u ∧ y e=v).card ≤ 2 := by
  classical
  let t := s.filter fun e => x e=u ∧ y e=v
  change t.card ≤ _
  obtain ht|⟨e,he⟩ := t.eq_empty_or_nonempty
  · simp [ht]
  have htu (i : E) (hi : i∈t) : d (q i) u=1 := by simpa only [(mem_filter.mp hi).2.1] using hx i (mem_filter.mp hi).1
  have htv (i : E) (hi : i∈t) : d (q i) v=1 := by simpa only [(mem_filter.mp hi).2.2] using hy i (mem_filter.mp hi).1
  have huv : u≠v := by simpa only [(mem_filter.mp he).2.1,(mem_filter.mp he).2.2] using hxy e (mem_filter.mp he).1
  calc
    _ ≤ ({q e,u+v-q e} : Finset _).card := card_le_card_of_injOn q (fun i hi => by
      simpa only [mem_coe,mem_insert,mem_singleton] using alternatives huv (htu e he) (htv e he) (htu i hi) (htv i hi)) (hq.mono (filter_subset ..))
    _ ≤ 2 := by simpa using card_insert_le (q e) {u+v-q e}
theorem Actual.ac_two {s : Finset E} (h : D.Actual s) (u v : Pt K) :
    (s.filter fun e => D.a e=u ∧ D.c e=v).card ≤ 2 :=
  pair_le_two s _ _ _ h.qinj h.ac (fun e he => (h.star e he).qa) (fun e he => (h.star e he).qc) _ _
theorem Actual.bc_two {s : Finset E} (h : D.Actual s) (u v : Pt K) :
    (s.filter fun e => D.b e=u ∧ D.c e=v).card ≤ 2 :=
  pair_le_two s _ _ _ h.qinj h.bc (fun e he => (h.star e he).qb) (fun e he => (h.star e he).qc) _ _
variable (D)
def test (i j : E) := Clean (D.a i) (D.a j) (D.c i) (D.mate (D.c i)) (D.c j) (D.mate (D.c j))
noncomputable def walks (s : Finset E) := (s ×ˢ s).filter fun ij => D.b ij.1 = D.b ij.2
noncomputable def good (s : Finset E) := (D.walks s).filter fun ij => D.test ij.1 ij.2
noncomputable def pinned (s : Finset E) (uv : Pt K × Pt K) := (D.good s).filter fun ij => (D.c ij.1,D.c ij.2)=uv
noncomputable def rows (s : Finset E) (uv : Pt K × Pt K) := (D.pinned s uv).image fun ij => (D.a ij.1,D.a ij.2)
omit [Field K] in
@[simp] theorem mem_walks {s : Finset E} {i j : E} : (i,j)∈D.walks s ↔ i∈s ∧ j∈s ∧ D.b i=D.b j := by simp [walks,and_assoc]
@[simp] theorem mem_good {s : Finset E} {i j : E} : (i,j)∈D.good s ↔ i∈s ∧ j∈s ∧ D.b i=D.b j ∧ D.test i j := by simp [good,and_assoc]
@[simp] theorem mem_pinned {s : Finset E} {u v : Pt K} {i j : E} : (i,j)∈D.pinned s (u,v) ↔
    i∈s ∧ j∈s ∧ D.b i=D.b j ∧ D.test i j ∧ D.c i=u ∧ D.c j=v := by simp [pinned,and_assoc]
theorem mem_rows {s : Finset E} {u v a a' : Pt K} : (a,a')∈D.rows s (u,v) ↔ ∃ i∈s,∃ j∈s,
    D.b i=D.b j ∧ D.test i j ∧ D.c i=u ∧ D.c j=v ∧ D.a i=a ∧ D.a j=a' := by
  simp [rows]; grind
omit [Field K] in
theorem moment (s : Finset E) : s.card ^ 2 ≤ (s.image D.b).card * (D.walks s).card := by
  classical
  let B := s.image D.b
  let f v := s.filter fun i => D.b i=v
  have m : s.card=∑ v∈B,(f v).card := card_eq_sum_card_image ..
  have m₂ : (D.walks s).card = ∑ v∈B,(f v).card ^ 2 := by
    rw [card_eq_sum_card_fiberwise (f := fun ij => D.b ij.1) (t:=B) (by
      rintro ⟨i,j⟩ hij; exact mem_image_of_mem _ ((D.mem_walks.mp hij).1))]
    apply sum_congr rfl
    intro v hv
    have eq : ((D.walks s).filter fun ij => D.b ij.1=v) = f v ×ˢ f v := by ext ⟨i,j⟩; simp [f]; grind
    rw [eq,card_product,sq]
  rw [m,m₂]
  exact sq_sum_le_card_mul_sum_sq
variable {D}
theorem Actual.cleanup {s : Finset E} (h : D.Actual s) : (D.walks s).card ≤ (D.good s).card + 12*s.card := by
  classical
  let T := (D.walks s).filter fun ij => ¬D.test ij.1 ij.2
  have hm {i j : E} (hij : (i,j)∈T) : i∈s ∧ j∈s ∧ D.b i=D.b j ∧ ¬D.test i j := by simpa [T,and_assoc] using hij
  have ub : T.card ≤ 12*s.card := by
    apply card_le_mul_card_image_of_maps_to (f := Prod.fst) (t:=s) (fun ⟨_,_⟩ h => (hm h).1)
    intro i hi
    let t := s.filter fun j => D.b j = D.b i
    have ts : t⊆s := filter_subset ..
    have H (e : E) (he : e∈t) : Star (D.a e) (D.b i) (D.c e) (D.mate (D.c e)) (D.q e) (D.r e) :=
      (mem_filter.mp he).2 ▸ h.star _ (ts he)
    calc
      _ ≤ (t.filter fun j => ¬D.test i j).card := card_le_card_of_injOn Prod.snd (by
        rintro ⟨p,j⟩ hpj
        obtain ⟨hpj,hpi⟩ := mem_filter.mp hpj
        change p=i at hpi; subst p
        obtain ⟨_,hj,hb,hh⟩ := hm hpj
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨hj,hb.symm⟩,hh⟩) (by
        rintro ⟨p,j⟩ hpj ⟨p',j'⟩ hpj' hJJ
        exact Prod.ext ((mem_filter.mp hpj).2.trans (mem_filter.mp hpj').2.symm) hJJ)
      _ ≤ _ := dirty_count _ _ _ _ _ _ _ H (fun _ he => h.ac _ (ts he)) (fun _ he => h.ac' _ (ts he)) (h.qinj.mono ts) (h.rinj.mono ts) i (mem_filter.mpr ⟨hi,rfl⟩)
  exact (card_filter_add_card_filter_not (s:=D.walks s) (fun ij => D.test ij.1 ij.2)) ▸ Nat.add_le_add_left ub _
theorem Actual.pin_mult {s : Finset E} (h : D.Actual s) (u v a : Pt K) :
    ((D.pinned s (u,v)).filter fun ij => D.a ij.1=a).card ≤ 4 := by
  classical
  let T := (D.pinned s (u,v)).filter fun ij => D.a ij.1=a
  have hm {i j : E} (hi : (i,j)∈T) : i∈s ∧ j∈s ∧ D.b i=D.b j ∧ D.c i=u ∧ D.c j=v ∧ D.a i=a := by
    have := (D.mem_pinned.mp (mem_filter.mp hi).1); exact ⟨this.1,this.2.1,this.2.2.1,this.2.2.2.2.1,this.2.2.2.2.2,(mem_filter.mp hi).2⟩
  let t := s.filter fun i => D.a i=a ∧ D.c i=u
  have ub : T.card ≤ 2*t.card := by
    apply card_le_mul_card_image_of_maps_to (f := Prod.fst) (fun ⟨i,j⟩ hi => by rcases hm hi with ⟨hi,_,_,hc,_,ha⟩; exact mem_filter.mpr ⟨hi,ha,hc⟩)
    intro i _
    calc
      _ ≤ (s.filter fun j => D.b j=D.b i ∧ D.c j=v).card := card_le_card_of_injOn Prod.snd (by
        rintro ⟨p,j⟩ hpj
        obtain ⟨hpj,hpi⟩ := mem_filter.mp hpj
        change p=i at hpi; subst p
        obtain ⟨_,hj,hb,_,hc,_⟩ := hm hpj
        exact mem_filter.mpr ⟨hj,hb.symm,hc⟩) (by
          rintro ⟨p,j⟩ hpj ⟨p',j'⟩ hpj' hJJ
          exact Prod.ext ((mem_filter.mp hpj).2.trans (mem_filter.mp hpj').2.symm) hJJ)
      _ ≤ _ := h.bc_two _ _
  exact ub.trans (Nat.mul_le_mul_left 2 (h.ac_two _ _))
theorem Actual.many_firsts {s : Finset E} (h : D.Actual s) (t : ℕ)
    (hm : (s.image D.b).card * (4*t*(s.image D.c).card ^ 2 + 12*s.card) < s.card^2) :
    ∃ u v : Pt K, t < ((D.rows s (u,v)).image Prod.fst).card := by
  classical
  by_contra! hc
  have hub : (D.good s).card ≤ 4*t*(s.image D.c).card^2 := by
    rw [sq,← card_product]
    apply card_le_mul_card_image_of_maps_to (f := fun ij => (D.c ij.1,D.c ij.2)) (fun ⟨i,j⟩ h => mem_product.mpr ⟨mem_image_of_mem _ (D.mem_good.mp h).1,mem_image_of_mem _ (D.mem_good.mp h).2.1⟩)
    rintro ⟨u,v⟩ _
    have hpin : (D.pinned s (u,v)).card ≤ 4*((D.rows s (u,v)).image Prod.fst).card := by
      apply card_le_mul_card_image_of_maps_to (f := fun ij => D.a ij.1) (fun ij hi => mem_image_of_mem Prod.fst (mem_image_of_mem (fun ij => (D.a ij.1,D.a ij.2)) hi))
      exact fun a _ => h.pin_mult u v a
    exact hpin.trans (Nat.mul_le_mul_left 4 (hc u v))
  exact (D.moment s).not_gt (hm.trans_le' (Nat.mul_le_mul_left _ (h.cleanup.trans (Nat.add_le_add_right hub _))))
variable (D)
noncomputable def heavy (s : Finset E) (τ : ℕ) := s.filter fun i => τ ≤ (s.filter fun j => D.a j=D.a i).card
omit [Field K] in
theorem heavy_size (s : Finset E) (τ : ℕ) : s.card - τ*(s.image D.a).card ≤ (D.heavy s τ).card := by
  classical
  let T := s.filter fun i => ¬τ ≤ (s.filter fun j => D.a j=D.a i).card
  have ub : T.card ≤ τ*(s.image D.a).card := by
    apply card_le_mul_card_image_of_maps_to (f:=D.a) (fun i hi => mem_image_of_mem _ (mem_filter.mp hi).1)
    intro a _
    obtain hz|⟨e,he⟩ := (T.filter fun i => D.a i=a).eq_empty_or_nonempty
    · change (T.filter fun i => D.a i = a).card ≤ τ; rw [hz]; exact Nat.zero_le _
    have hlt := Nat.le_of_lt (lt_of_not_ge (mem_filter.mp (mem_filter.mp he).1).2)
    rw [(mem_filter.mp he).2] at hlt
    exact (card_le_card (filter_subset_filter _ (filter_subset ..))).trans hlt
  have heq : (D.heavy s τ).card+T.card=s.card := card_filter_add_card_filter_not ..
  omega
omit [Field K] in
theorem heavy_sparse (s : Finset E) {τ t : ℕ} (hτ : 0<τ) (Z : Pt K → Prop)
    (bound : (s.filter fun i => Z (D.a i)).card ≤ τ*t) : (((D.heavy s τ).image D.a).filter Z).card ≤ t := by
  classical
  let U := ((D.heavy s τ).image D.a).filter Z
  let T := s.filter fun e => D.a e∈U
  have hb : τ * U.card ≤ T.card := by
    apply mul_card_image_le_card_of_maps_to (f := D.a) (fun _ he => (mem_filter.mp he).2)
    intro a ha
    obtain ⟨e,he,heq⟩ := mem_image.mp (mem_filter.mp ha).1
    have hn := (mem_filter.mp he).2
    change τ ≤ (s.filter fun j => D.a j=D.a e).card at hn
    rw [heq] at hn
    apply hn.trans (card_le_card ?_)
    intro j hj
    obtain ⟨hj,he'⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hj,he' ▸ ha⟩,he'⟩
  have hT : T⊆s.filter fun e => Z (D.a e) := by
    intro i hi; exact mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp (mem_filter.mp hi).2).2⟩
  exact Nat.le_of_mul_le_mul_left (hb.trans ((card_le_card hT).trans bound)) hτ
structure Tester (s : Finset E) (x : Pt K → Fin 2 → F) (H : ℕ) where
  pin₀ : Pt K
  pin₁ : Pt K
  mask : Finset (Pt K × Pt K)
  matched : mask ⊆ D.rows s (pin₀,pin₁)
  small : mask.card ≤ (H+1)^2
  separates : ∀ p : MvPolynomial (Fin 2) F, p≠0 → p.totalDegree≤H → ∃ r∈mask, eval (x r.1) p≠0
variable {D s x H} in
theorem Tester.nonempty {s : Finset E} {x : Pt K → Fin 2 → F} {H : ℕ} (T : D.Tester s x H) : T.mask.Nonempty := by
  obtain ⟨r,hr,_⟩ := T.separates 1 one_ne_zero (by simp)
  exact ⟨r,hr⟩
variable {D} in
theorem Tester.charge {s : Finset E} {x : Pt K → Fin 2 → F} {H : ℕ} (T : D.Tester s x H) :
    ∃ i∈s, D.a i ∈ T.mask.image Prod.fst ∧ D.c i = T.pin₀ := by
  obtain ⟨⟨a,a'⟩,hr⟩ := T.nonempty
  obtain ⟨i,hi,j,_,_,_,hc,_,ha,_⟩ := D.mem_rows.mp (T.matched hr)
  exact ⟨i,hi,ha ▸ mem_image_of_mem Prod.fst hr,hc⟩
variable {D} in
theorem Tester.support {s : Finset E} {x : Pt K → Fin 2 → F} {H : ℕ} (T : D.Tester s x H) :
    T.mask ⊆ s.image D.a ×ˢ s.image D.a := by
  rintro ⟨a,a'⟩ hr
  obtain ⟨i,hi,j,hj,_,_,_,_,rfl,rfl⟩ := D.mem_rows.mp (T.matched hr)
  exact mem_product.mpr ⟨mem_image_of_mem _ hi,mem_image_of_mem _ hj⟩
variable {D}
theorem Actual.exists_tester {s : Finset E} (h : D.Actual s) (x : Pt K → Fin 2 → F) (H : ℕ)
    (τ t : ℕ) (hτ : 0<τ) (hsparse : ∀ p : MvPolynomial (Fin 2) F, p≠0 → p.totalDegree ≤ H →
      (s.filter fun e => eval (x (D.a e)) p = 0).card ≤ τ*t)
    (hm : (s.image D.b).card * (4*t*(s.image D.c).card^2 + 12*s.card) < (s.card - τ*(s.image D.a).card)^2) :
    Nonempty (D.Tester s x H) := by
  classical
  let u := D.heavy s τ
  have us : u⊆s := filter_subset ..
  have ub : (u.image D.b).card*(4*t*(u.image D.c).card^2+12*u.card) ≤ (s.image D.b).card*(4*t*(s.image D.c).card^2+12*s.card) := by
    gcongr
  obtain ⟨c,c',hmany⟩ := (h.mono us).many_firsts t (ub.trans_lt (hm.trans_le (Nat.pow_le_pow_left (D.heavy_size s τ) _)))
  let R := D.rows u (c,c')
  obtain ⟨T,hTR,hsm,hvan⟩ := Erdos104.TwinPacket.exists_tester R (fun r => x r.1) H
  refine ⟨⟨c,c',T,?_,hsm,?_⟩⟩
  · rintro ⟨a,a'⟩ ha
    obtain ⟨i,hi,j,hj,hb,ht,hc,hc',ha,ha'⟩ := D.mem_rows.mp (hTR ha)
    exact D.mem_rows.mpr ⟨i,us hi,j,us hj,hb,ht,hc,hc',ha,ha'⟩
  · intro p hp hd
    by_contra! hn
    have hv := hvan p hd hn
    have hsub : R.image Prod.fst ⊆ (u.image D.a).filter fun a => eval (x a) p=0 := by
      intro a ha
      obtain ⟨⟨b,b'⟩,hr,rfl⟩ := mem_image.mp ha
      obtain ⟨i,hi,_,_,_,_,_,_,hi',_⟩ := D.mem_rows.mp hr
      exact mem_filter.mpr ⟨mem_image.mpr ⟨i,hi,hi'⟩,hv _ hr⟩
    exact hmany.not_ge ((card_le_card hsub).trans (D.heavy_sparse s hτ (fun a => eval (x a) p=0) (hsparse p hp hd)))
theorem Actual.size_le {s : Finset E} (h : D.Actual s) : s.card ≤ 2*((s.image D.a).card*(s.image D.c).card) := by
  rw [← card_product]
  apply card_le_mul_card_image_of_maps_to (s:=s) (t:=s.image D.a ×ˢ s.image D.c) (f:=fun e => (D.a e,D.c e)) (fun e he => mem_product.mpr ⟨mem_image_of_mem D.a he,mem_image_of_mem D.c he⟩)
  rintro ⟨u,v⟩ _
  simpa only [Prod.mk.injEq] using h.ac_two u v
private theorem floor_twice (n m : ℕ) (hn : m ≤ n) (hm : 0 < m) : n ≤ 2*m*(n/m) := by
  have h := Nat.mod_add_div n m
  have h' := Nat.mod_lt n hm
  have h₁ : 1 ≤ n/m := (Nat.le_div_iff_mul_le hm).2 (by simpa using hn)
  have h₂ := Nat.mul_le_mul_left m h₁
  nlinarith
private theorem budget (n L m : ℕ) (hL : 0<L) (hn : 192*L^2<n)
    (hl : n^2≤L*m) (hu : m≤2*n^2) :
    let τ := n/(2*L); let t := n/(32*L^2)
    0<τ ∧ n^2 ≤ 256*L^3*(τ*t) ∧ n*(4*t*n^2+12*m) < (m - τ*n)^2 := by
  dsimp only
  let τ := n/(2*L); let t := n/(32*L^2)
  have he : L≤L^2 := Nat.le_self_pow (by decide) L
  have nτ : 2*L≤n := by omega
  have nt : 32*L^2≤n := by omega
  have a : τ*(2*L)≤n := Nat.div_mul_le_self ..
  have b : t*(32*L^2)≤n := Nat.div_mul_le_self ..
  have A := floor_twice n (2*L) nτ (by omega)
  have B := floor_twice n (32*L^2) nt (by positivity)
  change n ≤ 2*(2*L)*τ at A
  change n ≤ 2*(32*L^2)*t at B
  refine ⟨Nat.div_pos nτ (by omega),?_,?_⟩
  · change n^2 ≤ 256*L^3*(τ*t)
    rw [sq]
    exact (Nat.mul_le_mul A B).trans_eq (by ring)
  · have aa : 2*L*(τ*n) ≤ n^2 := by nlinarith only [Nat.mul_le_mul_right n a]
    have ge : τ*n ≤ m := by
      apply Nat.le_of_mul_le_mul_left (c:=2*L) (a:=τ*n) (b:=m) _ (by omega)
      nlinarith
    have ee := Nat.sub_add_cancel ge
    have low : n^2 ≤ 2*L*(m-τ*n) := by nlinarith [congrArg (fun x => 2*L*x) ee]
    have low₂ := Nat.pow_le_pow_left low 2
    have lt : 16*L^2*t+96*L^2 < n := by nlinarith
    have nn : 0<n := by omega
    have raw : 4*L^2*(n*(4*t*n^2+12*m)) < (n^2)^2 := calc
      _ ≤ 4*L^2*(n*(4*t*n^2+12*(2*n^2))) := by gcongr
      _ = (16*L^2*t+96*L^2)*n^3 := by ring
      _ < n*n^3 := Nat.mul_lt_mul_of_pos_right lt (by positivity)
      _ = _ := by ring
    apply Nat.lt_of_mul_lt_mul_left (a:=4*L^2)
    calc
      _ < (n^2)^2 := raw
      _ ≤ (2*L*(m-τ*n))^2 := low₂
      _ = _ := by ring
theorem Actual.exists_dense_tester {s : Finset E} (h : D.Actual s) (x : Pt K → Fin 2 → F) (H : ℕ)
    {n L : ℕ} (hL : 0<L) (hn : 192*L^2<n) (ha : (s.image D.a).card≤n) (hb : (s.image D.b).card≤n)
    (hc : (s.image D.c).card≤n) (hd : n^2 ≤ L*s.card) (hs : ∀ p : MvPolynomial (Fin 2) F,
      p≠0 → p.totalDegree ≤ H → 256*L^3*(s.filter fun e => eval (x (D.a e)) p=0).card ≤ n^2) :
    Nonempty (D.Tester s x H) := by
  have hu : s.card≤2*n^2 := h.size_le.trans (by rw [sq]; gcongr)
  obtain ⟨hτ,hh,hm⟩ := budget n L s.card hL hn hd hu
  apply h.exists_tester x H (n/(2*L)) (n/(32*L^2)) hτ (fun p hp hp' => Nat.le_of_mul_le_mul_left ((hs p hp hp').trans hh) (by positivity))
  calc
    _ ≤ n*(4*(n/(32*L^2))*n^2 +12*s.card) := by gcongr
    _ < (s.card - n/(2*L)*n)^2 := hm
    _ ≤ _ := by gcongr
end Diagram
end Erdos104.TwinPacket
