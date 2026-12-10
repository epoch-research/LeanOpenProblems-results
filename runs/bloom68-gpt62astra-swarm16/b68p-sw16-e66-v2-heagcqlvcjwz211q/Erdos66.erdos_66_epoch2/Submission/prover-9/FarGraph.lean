import Submission.DigitOccupancy

/-! # Counting the large-scale raw context pairs of unbalanced sum representations

Two digit windows have a lower unmatched section, an upper unmatched section and a shared
section (or a gap).  The degree of a raw context is bounded using only the two unmatched
sections, with square-root interval occupancy on the upper one. -/

namespace Erdos66.Far
open Finset Erdos66.Digit

/-- Break points for two windows. The two middle windows are `[l,smallU)` and
`[bigL,bigU)` in radix-prefix coordinates.  `p` is the product in the lower unmatched
section, `q` in the upper. `c` is the common product, `g` the gap product if disjoint. -/
structure Grid where
  l : ℕ
  p : ℕ
  c : ℕ
  g : ℕ
  q : ℕ
  hl : 0 < l
  hp : 0 < p
  hc : 0 < c
  hg : 0 < g
  hq : 0 < q
  shape : g = 1 ∨ c = 1

variable (s : Grid)

abbrev Grid.smallU := s.l * s.p * s.c
abbrev Grid.bigL := s.l * s.p * s.g
abbrev Grid.highUnit := s.smallU * s.g
abbrev Grid.bigU := s.highUnit * s.q

def akey (a : ℕ) := (a % s.l, a / s.smallU)
def bkey (b : ℕ) := (b % s.bigL, b / s.bigU)

/-- Raw edges that might contribute from the left operand `<X`, if its lower unmatched
digit must belong to `Lo` and the right operand's upper unmatched one to `Hi`. -/
def graph (Lo Hi : Finset ℕ) (n X : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((range X).filter (fun a ↦ a ≤ n ∧ a / s.l % s.p ∈ Lo ∧
    (n-a) / s.highUnit % s.q ∈ Hi)).image (fun a ↦ (akey s a, bkey s (n-a)))

private lemma divCarry (x y k : ℕ) (hk : 0 < k) :
    ∃ c : Fin 2, (x+y)/k = x/k+y/k+c.val := by
  rw [Nat.add_div hk]; split
  · exact ⟨1,rfl⟩
  · exact ⟨0,rfl⟩

private lemma modCarry (x y k : ℕ) (hk : 0 < k) (b : Fin 2) :
    ∃ c : Fin 2, x%k + y%k + b.val = (x+y+b.val)%k + k*c.val := by
  let z := x%k+y%k+b.val
  have hz : z < 2*k := by have := Nat.mod_lt x hk; have := Nat.mod_lt y hk; have := b.isLt; dsimp [z]; omega
  have hh : (x+y+b.val)%k = z%k := by simp [z,Nat.add_mod]
  rw [hh]; change ∃ c : Fin 2, z = z%k+k*c.val
  by_cases h : z < k
  · exact ⟨0,by simp [Nat.mod_eq_of_lt h]⟩
  · exact ⟨1,by rw [Nat.mod_eq_sub_mod (by omega : z≥k), Nat.mod_eq_of_lt (by omega)]; simp; omega⟩

/-- Given a target, the low residue of the complementary summand. -/
def complement (n k a : ℕ) := (n%k + k - a) % k

lemma complement_add (x y k : ℕ) (hk : 0 < k) : complement (x+y) k (x%k) = y%k := by
  obtain ⟨c,hc⟩ := modCarry x y k hk 0
  simp only [Fin.val_zero,Nat.add_zero] at hc
  have hy := Nat.mod_lt y hk
  fin_cases c
  · simp only [mul_zero, Nat.add_zero] at hc
    rw [complement,←hc,show x%k + y%k + k - x%k = y%k+k by omega]
    simp
  · simp only [mul_one] at hc
    rw [complement,←hc]; simp

private lemma small_key_expand (a : ℕ) : a % s.bigL = a%s.l + s.l*(a/s.l%s.p) +
    (s.l*s.p)*(a/s.smallU%s.g) := by
  rcases s.shape with hg|hc
  · simp [Grid.bigL,hg,Nat.mod_mul, Nat.mod_one]
  · simp only [Grid.bigL, Nat.mod_mul, Grid.smallU,hc,mul_one]

private lemma small_key_ag (a : ℕ) : (a % s.bigL) / (s.l*s.p) = a/s.smallU%s.g := by
  rw [Grid.bigL,Nat.mod_mul_right_div_self]
  rcases s.shape with hg|hc
  · simp [hg, Nat.mod_one]
  · simp [Grid.smallU,hc]

private lemma small_key_hi (a : ℕ) :
    a / s.smallU = a/s.smallU%s.g + s.g*(a/s.highUnit%s.q + s.q*(a/s.bigU)) := by
  have h₁ := Nat.mod_add_div (a/s.smallU) s.g
  have h₂ := Nat.mod_add_div (a/s.highUnit) s.q
  rw [Nat.div_div_eq_div_mul] at h₁ h₂
  rw [show s.smallU*s.g = s.highUnit by rfl] at h₁
  rw [show s.highUnit*s.q = s.bigU by rfl] at h₂
  rw [←h₂] at h₁
  exact h₁.symm

/-- Upper unmatched coordinates consistent with a right-hand digit from `Hi`, allowing all
carries. The `J` bound prunes short left bands, independent of which actual curves occur. -/
def hiCand (Hi : Finset ℕ) (n X : ℕ) : Finset ℕ :=
  let J := min s.q (X/s.highUnit+1)
  (univ : Finset (Fin 2 × Fin 2)).biUnion fun e ↦
    let k := n/s.highUnit%s.q + s.q*e.2.val - e.1.val
    (slice Hi (k + 1 - J) J).image (fun y ↦ k-y)

theorem hiCand_mem {Hi : Finset ℕ} {a b n X : ℕ} (hn : a+b=n) (ha : a<X)
    (hb : b/s.highUnit%s.q∈Hi) : a/s.highUnit%s.q ∈ hiCand s Hi n X := by
  obtain ⟨u,hu⟩ := divCarry a b s.highUnit (by have := s.hl; have := s.hp; have := s.hc; have := s.hg; dsimp [Grid.highUnit,Grid.smallU]; positivity)
  rw [hn] at hu
  obtain ⟨v,hv⟩ := modCarry (a/s.highUnit) (b/s.highUnit) s.q s.hq u
  rw [←hu] at hv
  let x := a/s.highUnit%s.q
  let y := b/s.highUnit%s.q
  let k := n/s.highUnit%s.q + s.q*v.val - u.val
  let J := min s.q (X/s.highUnit+1)
  have hxy : x+y=k := by dsimp [x,y,k]; omega
  have hlt : x<J := by
    apply lt_min (Nat.mod_lt _ s.hq)
    exact lt_of_le_of_lt ((Nat.mod_le ..).trans (Nat.div_le_div_right ha.le)) (Nat.lt_succ_self _)
  refine mem_biUnion.mpr ⟨(u,v),mem_univ _,mem_image.mpr ⟨y,mem_slice.mpr ⟨hb,?_,?_⟩,?_⟩⟩
  · change k+1-J ≤ y; omega
  · change y < k+1-J+J; omega
  · change k-y=x; omega

theorem card_hiCand {Hi : Finset ℕ} (n X : ℕ) {c : ℝ} (h : RootBound Hi c) :
    (#(hiCand s Hi n X) : ℝ) ≤ 4*c*Real.sqrt (min s.q (X/s.highUnit+1) : ℕ) := by
  let J := min s.q (X/s.highUnit+1)
  let k (e : Fin 2 × Fin 2) := n/s.highUnit%s.q+s.q*e.2.val-e.1.val
  calc
    _ ≤ ∑ e : Fin 2 × Fin 2, (#((slice Hi (k e+1-J) J).image (fun y ↦ k e-y)) : ℝ) := by
      exact_mod_cast (card_biUnion_le : #(hiCand s Hi n X) ≤ _)
    _ ≤ ∑ _ : Fin 2 × Fin 2, c*Real.sqrt J := sum_le_sum (fun e _ ↦
      le_trans (by exact_mod_cast card_image_le) (h (k e+1-J) J))
    _ = _ := by simp [J]; ring

/-- Possible left raw vertices. -/
def acands (Hi : Finset ℕ) (n X : ℕ) : Finset (ℕ × ℕ) :=
  ((range s.l) ×ˢ ((range s.g) ×ˢ (hiCand s Hi n X ×ˢ range (X/s.bigU+1)))).image
    (fun e ↦ (e.1,e.2.1 + s.g*(e.2.2.1+s.q*e.2.2.2)))

private lemma ak_mem {Hi : Finset ℕ} {a b n X : ℕ} (hn : a+b=n) (ha : a<X)
    (hb : b/s.highUnit%s.q∈Hi) : akey s a ∈ acands s Hi n X := by
  refine mem_image.mpr ⟨(a%s.l, a/s.smallU%s.g, a/s.highUnit%s.q,a/s.bigU), by
    simp [Nat.mod_lt _ s.hl, Nat.mod_lt _ s.hg, hiCand_mem s hn ha hb, Nat.div_le_div_right ha.le], ?_⟩
  exact Prod.ext rfl (small_key_hi s a).symm

def bcands (Lo : Finset ℕ) (n : ℕ) (u : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  (Lo ×ˢ (univ : Finset (Fin 2))).image fun e ↦
    (complement n s.bigL (u.1 + s.l*e.1 + s.l*s.p*(u.2%s.g)), n/s.bigU-(u.2/s.g/s.q+e.2.val))

private lemma bg_mem {Lo : Finset ℕ} {a b n : ℕ} (hn : a+b=n) (ha : a/s.l%s.p∈Lo) :
    bkey s b ∈ bcands s Lo n (akey s a) := by
  have hp : 0 < s.bigU := by have := s.hl; have := s.hp; have := s.hc; have := s.hg; have := s.hq; dsimp [Grid.bigU,Grid.highUnit,Grid.smallU]; positivity
  obtain ⟨c,hc⟩ := divCarry a b _ hp
  rw [hn] at hc
  refine mem_image.mpr ⟨(a/s.l%s.p,c), mem_product.mpr ⟨ha,mem_univ _⟩, ?_⟩
  apply Prod.ext
  · change complement n s.bigL (_+_+_) = _
    dsimp only [akey,bkey]
    rw [←small_key_expand,←hn,complement_add]
    have := s.hl; have := s.hp; have := s.hg; dsimp [Grid.bigL]; positivity
  · change n/s.bigU - (a/s.smallU/s.g/s.q+c.val) = b/s.bigU
    simp only [Nat.div_div_eq_div_mul]
    change n/s.bigU - (a/s.bigU+c.val) = b/s.bigU
    rw [hc, Nat.add_right_comm (a/s.bigU) (b/s.bigU), Nat.add_sub_cancel_left]

/-- Possible left neighbors of one given right vertex. -/
def acandsOfB (Hi : Finset ℕ) (n X : ℕ) (v : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  let r := complement n s.bigL v.1
  (hiCand s Hi n X ×ˢ (univ : Finset (Fin 2))).image fun e ↦
    (r%s.l, r/(s.l*s.p) + s.g*(e.1+s.q*(n/s.bigU-(v.2+e.2.val))))

private lemma ag_mem {Hi : Finset ℕ} {a b n X : ℕ} (hn : a+b=n) (ha : a<X)
    (hb : b/s.highUnit%s.q∈Hi) : akey s a ∈ acandsOfB s Hi n X (bkey s b) := by
  have hl : 0 < s.bigL := by have := s.hl; have := s.hp; have := s.hg; dsimp [Grid.bigL]; positivity
  have hp : 0 < s.bigU := by have := s.hl; have := s.hp; have := s.hc; have := s.hg; have := s.hq; dsimp [Grid.bigU,Grid.highUnit,Grid.smallU]; positivity
  obtain ⟨c,hc⟩ := divCarry a b _ hp
  rw [hn] at hc
  have he : n/s.bigU-(b/s.bigU+c.val)=a/s.bigU := by rw [hc, Nat.add_assoc, Nat.add_sub_cancel]
  have hr : complement n s.bigL (b%s.bigL) = a%s.bigL := by simpa [←hn,add_comm a b] using complement_add b a s.bigL hl
  refine mem_image.mpr ⟨(a/s.highUnit%s.q,c),mem_product.mpr ⟨hiCand_mem s hn ha hb,mem_univ _⟩, ?_⟩
  apply Prod.ext
  · change complement n s.bigL (b%s.bigL)%s.l=a%s.l
    rw [hr, Nat.mod_mod_of_dvd]; exact dvd_trans (dvd_mul_right ..) (dvd_mul_right ..)
  · change complement n s.bigL (b%s.bigL)/(s.l*s.p)+s.g*(_+s.q*(n/s.bigU-(b/s.bigU+c.val)))=a/s.smallU
    rw [hr, small_key_ag,he,←small_key_hi]

private lemma graph_support {Lo Hi : Finset ℕ} {n X : ℕ} {e : (ℕ×ℕ)×(ℕ×ℕ)}
    (he : e∈graph s Lo Hi n X) : e.1 ∈ acands s Hi n X ∧ e.2∈bcands s Lo n e.1 ∧ e.1∈acandsOfB s Hi n X e.2 := by
  obtain ⟨a,hh,rfl⟩ := mem_image.mp he
  obtain ⟨ha,han,hal,hab⟩ := mem_filter.mp hh
  rw [mem_range] at ha
  have hn : a+(n-a)=n := by omega
  exact ⟨ak_mem s hn ha hab, bg_mem s hn hal, ag_mem s hn ha hab⟩

lemma card_graph (Lo Hi : Finset ℕ) (n X : ℕ) :
    #(graph s Lo Hi n X) ≤ s.l*(s.g*(#(hiCand s Hi n X)*(X/s.bigU+1))) * (#Lo*2) := by
  let C := acands s Hi n X
  let T (u : ℕ × ℕ) := (bcands s Lo n u).image (u,·)
  have hc : #C ≤ s.l*(s.g*(#(hiCand s Hi n X)*(X/s.bigU+1))) := by
    simpa [C,acands] using (card_image_le : #(acands s Hi n X) ≤ _)
  have ht u : #(T u) ≤ #Lo*2 := by
    exact card_image_le.trans (by simpa [bcands] using (card_image_le : #(bcands s Lo n u) ≤ _))
  calc
    _ ≤ #(C.biUnion T) := by
      apply card_le_card; intro x hx
      have h := graph_support s hx
      exact mem_biUnion.mpr ⟨_,h.1,mem_image.mpr ⟨_,h.2.1,rfl⟩⟩
    _ ≤ ∑ u ∈ C, #(T u) := card_biUnion_le
    _ ≤ ∑ _ ∈ C, #Lo*2 := sum_le_sum fun u _ ↦ ht u
    _ ≤ _ := by simp [hc,Nat.mul_le_mul_right]

lemma card_row (Lo Hi : Finset ℕ) (n X : ℕ) (u : ℕ × ℕ) :
    #((graph s Lo Hi n X).filter (fun e ↦ e.1=u)) ≤ #Lo*2 := by
  let T := (bcands s Lo n u).image (u,·)
  calc
    _ ≤ #T := by
      apply card_le_card; intro e he
      obtain ⟨hh,h'⟩ := mem_filter.mp he
      obtain ⟨v,w⟩ := e
      dsimp at h'; subst v
      exact mem_image.mpr ⟨w,(graph_support s hh).2.1,rfl⟩
    _ ≤ #(bcands s Lo n u) := card_image_le
    _ ≤ _ := by simpa [bcands] using (card_image_le : #(bcands s Lo n u) ≤ _)

lemma card_col (Lo Hi : Finset ℕ) (n X : ℕ) (v : ℕ × ℕ) :
    #((graph s Lo Hi n X).filter (fun e ↦ e.2=v)) ≤ #(hiCand s Hi n X)*2 := by
  let T := (acandsOfB s Hi n X v).image (·,v)
  calc
    _ ≤ #T := by
      apply card_le_card; intro e he
      obtain ⟨hh,h'⟩ := mem_filter.mp he
      obtain ⟨u,w⟩ := e
      dsimp at h'; subst w
      exact mem_image.mpr ⟨u,(graph_support s hh).2.2,rfl⟩
    _ ≤ #(acandsOfB s Hi n X v) := card_image_le
    _ ≤ _ := by simpa [acandsOfB] using (card_image_le : #(acandsOfB s Hi n X v) ≤ _)


lemma card_graph_small (Lo Hi : Finset ℕ) (n X : ℕ) (hs : s.c = 1) :
    #(graph s Lo Hi n X) ≤ s.l * (#Lo * (X/s.smallU+1)) := by
  let T := (range s.l) ×ˢ (Lo ×ˢ range (X/s.smallU+1))
  let g (e : ℕ × ℕ × ℕ) := e.1+s.l*e.2.1+s.smallU*e.2.2
  let f (a : ℕ) := (akey s a,bkey s (n-a))
  calc
    _ ≤ #(T.image (fun e ↦ f (g e))) := by
      apply card_le_card; intro e he
      obtain ⟨a,h,rfl⟩ := mem_image.mp he
      obtain ⟨ha,_,hlo,_⟩ := mem_filter.mp h
      rw [mem_range] at ha
      have hh : g (a%s.l,a/s.l%s.p,a/s.smallU) = a := by
        dsimp only [g,Grid.smallU]; rw [hs,mul_one,←Nat.mod_mul,Nat.mod_add_div]
      exact mem_image.mpr ⟨(a%s.l,a/s.l%s.p,a/s.smallU),
        by simp [T,hlo,Nat.mod_lt _ s.hl,Nat.div_le_div_right ha.le],
        by rw [hh]⟩
    _ ≤ #T := card_image_le
    _ = _ := by simp [T]

private lemma pos_grid (s : Grid) : 0 < s.smallU ∧ 0 < s.bigU ∧ 0 < s.highUnit := by
  have := s.hl; have := s.hp; have := s.hc; have := s.hg; have := s.hq
  dsimp only [Grid.smallU,Grid.bigU,Grid.highUnit]; constructor <;> first | positivity | (constructor <;> positivity)

/-- The square of the number of raw pairs times the area dilution of each side is bounded
by the length of the smaller band times `max X bigU`. Thus independent activation rates on
the two sides proportional to `sqrt(area/band)` see a power-saving for a far summand. -/
lemma cost_graph (Lo Hi : Finset ℕ) (n X : ℕ) (hx : s.smallU ≤ X)
    {A B : ℝ} (_hA : 0 ≤ A) (hB : 1 ≤ B) (hlo : (#Lo : ℝ) ≤ A * Real.sqrt s.p)
    (hhi : RootBound Hi B) :
    (#(graph s Lo Hi n X) : ℝ)^2 * (s.p*s.c) * (s.c*s.q) ≤
      512*A^2*B^2 * X * max (X : ℝ) s.bigU := by
  have hu : (0:ℝ) < s.bigU := by exact_mod_cast (pos_grid s).2.1
  have hh : (0:ℝ) < s.highUnit := by exact_mod_cast (pos_grid s).2.2
  have hs : (0:ℝ) < s.smallU := by exact_mod_cast (pos_grid s).1
  have hx' : (s.smallU:ℝ) ≤ X := by exact_mod_cast hx
  have hBp : 0 ≤ B := by linarith
  let Z := (X/s.bigU + 1 : ℕ)
  let J := min s.q (X/s.highUnit+1)
  have hzmul : (Z:ℝ)*s.bigU ≤ X+s.bigU := by
    have h := mul_le_mul_of_nonneg_right (Nat.cast_div_le (α:=ℝ) (m:=X) (n:=s.bigU)) hu.le
    rw [div_mul_cancel₀ _ hu.ne'] at h
    change ((X/s.bigU+1:ℕ):ℝ)*s.bigU ≤ _
    simp only [Nat.cast_add,Nat.cast_one,add_mul,one_mul]; linarith
  have hjq : (J:ℝ) ≤ s.q := by exact_mod_cast min_le_left ..
  have hjmul : (J:ℝ)*s.highUnit ≤ X+s.highUnit := by
    have h₁ : (J:ℝ) ≤ ((X/s.highUnit+1:ℕ):ℝ) := by exact_mod_cast min_le_right ..
    have h := mul_le_mul_of_nonneg_right (Nat.cast_div_le (α:=ℝ) (m:=X) (n:=s.highUnit)) hh.le
    rw [div_mul_cancel₀ _ hh.ne'] at h; push_cast at h₁; nlinarith [mul_le_mul_of_nonneg_right h₁ hh.le]
  have hbase : (#(graph s Lo Hi n X) : ℝ)^2 * (s.p*s.c) * (s.c*s.q) ≤
      64*A^2*B^2 * ((s.highUnit:ℝ)^2*s.q*J*(Z:ℝ)^2) := by
    have hE : (#(graph s Lo Hi n X) : ℝ) ≤
        s.l * (s.g * (#(hiCand s Hi n X) * (Z:ℝ))) * ((#Lo:ℝ)*2) := by
      exact_mod_cast card_graph s Lo Hi n X
    have hh' := card_hiCand s n X hhi
    have hres : (#(graph s Lo Hi n X) : ℝ) ≤
        s.l * (s.g * ((4*B*Real.sqrt J) * (Z:ℝ))) * ((A*Real.sqrt s.p)*2) := by
      apply hE.trans; gcongr
    calc
      _ ≤ (s.l * (s.g * ((4*B*Real.sqrt J) * (Z:ℝ))) * ((A*Real.sqrt s.p)*2))^2 *
            (s.p*s.c) * (s.c*s.q) := by gcongr
      _ = _ := by
        dsimp only [Grid.highUnit,Grid.smallU]; push_cast
        ring_nf
        rw [Real.sq_sqrt (show (0:ℝ) ≤ J by positivity),Real.sq_sqrt (show (0:ℝ) ≤ s.p by positivity)]
        ring
  have hUeq : (s.bigU:ℝ) = s.highUnit*s.q := by push_cast [Grid.bigU]; rfl
  by_cases hXu : s.bigU ≤ X
  · have hXu' : (s.bigU:ℝ)≤X := by exact_mod_cast hXu
    have hh₁ : (s.highUnit:ℝ)^2*s.q*J*(Z:ℝ)^2 ≤ (2*X)^2 := by
      calc
        _ ≤ (s.highUnit:ℝ)^2*s.q*s.q*(Z:ℝ)^2 := by gcongr
        _ = ((Z:ℝ)*s.bigU)^2 := by rw [hUeq]; ring
        _ ≤ (2*X)^2 := pow_le_pow_left₀ (by positivity) (by linarith) _
    apply hbase.trans
    rw [max_eq_left hXu']
    calc
      _ ≤ 64*A^2*B^2 * (2*(X:ℝ))^2 := by gcongr
      _ ≤ _ := by ring_nf; gcongr; norm_num
  · have hXu' : (X:ℝ) ≤ s.bigU := by exact_mod_cast Nat.le_of_not_ge hXu
    by_cases hXh : s.highUnit ≤ X
    · have hXh' : (s.highUnit:ℝ)≤X := by exact_mod_cast hXh
      have hz : (Z:ℝ)≤2 := (mul_le_mul_iff_left₀ hu).mp (by linarith)
      have hj : (J:ℝ)*s.highUnit ≤ 2*X := by linarith
      have hf : (s.highUnit:ℝ)^2*s.q*J*(Z:ℝ)^2 ≤ (2*X)*s.bigU*2^2 := by
        calc
          _ = ((J:ℝ)*s.highUnit)*s.bigU*(Z:ℝ)^2 := by rw [hUeq]; ring
          _ ≤ _ := by gcongr
      apply hbase.trans
      rw [max_eq_right hXu']
      calc
        _ ≤ 64*A^2*B^2 * ((2*X)*s.bigU*(2:ℝ)^2) := by gcongr
        _ = _ := by ring
    · have hc1 : s.c=1 := s.shape.resolve_left (by intro hg; simp [Grid.highUnit,hg,hx] at hXh)
      have hXh' : (X:ℝ) ≤ s.highUnit := by exact_mod_cast Nat.le_of_not_ge hXh
      have hc : ((X/s.smallU+1:ℕ):ℝ) * s.smallU ≤ 2*X := by
        have h := mul_le_mul_of_nonneg_right (Nat.cast_div_le (α:=ℝ) (m:=X) (n:=s.smallU)) hs.le
        rw [div_mul_cancel₀ _ hs.ne'] at h; simp only [Nat.cast_add,Nat.cast_one,add_mul,one_mul]; linarith
      have heg : (#(graph s Lo Hi n X):ℝ) ≤ s.l * (#Lo * ((X/s.smallU+1:ℕ):ℝ)) := by exact_mod_cast card_graph_small s Lo Hi n X hc1
      calc
        _ ≤ (s.l * (A*Real.sqrt s.p*((X/s.smallU+1:ℕ):ℝ)))^2 * (s.p*s.c) * (s.c*s.q) := by
          have h := heg.trans (show (_:ℝ) ≤ s.l*(A*Real.sqrt s.p*((X/s.smallU+1:ℕ):ℝ)) by gcongr)
          gcongr
        _ = A^2 * ((((X/s.smallU+1:ℕ):ℝ)*s.smallU)^2*s.q) := by
          rw [hc1]; unfold Grid.smallU; push_cast; rw [hc1]; push_cast; ring_nf
          rw [Real.sq_sqrt (show (0:ℝ) ≤ s.p by positivity)]; ring
        _ ≤ A^2 * ((2*X)^2*s.q) := by gcongr
        _ = 4*A^2*X*(X*s.q) := by ring
        _ ≤ 4*A^2*X*s.bigU := by gcongr; rw [hUeq]; gcongr
        _ ≤ _ := by
          rw [max_eq_right hXu']
          have ht : (4:ℝ)≤512*B^2 := by nlinarith
          calc
            _ ≤ (512*B^2)*A^2*X*s.bigU := by gcongr
            _ = _ := by ring

/-- The corresponding row-degree bound after density normalization. -/
lemma cost_row (Lo Hi : Finset ℕ) (n X : ℕ) (u : ℕ×ℕ) {A : ℝ} (_hA : 0≤A)
    (hlo : (#Lo:ℝ)≤A*Real.sqrt s.p) :
    ((#((graph s Lo Hi n X).filter (fun e ↦ e.1=u)) : ℝ)^2) * (s.c*s.q) * s.l ≤ 4*A^2*s.bigU := by
  have h : (#((graph s Lo Hi n X).filter (fun e ↦ e.1=u)):ℝ) ≤ (#Lo:ℝ)*2 := by exact_mod_cast card_row s Lo Hi n X u
  calc
    _ ≤ ((A*Real.sqrt s.p)*2)^2 * (s.c*s.q)*s.l := by gcongr; exact h.trans (by gcongr)
    _ = 4*A^2*((s.l:ℝ)*s.p*s.c*s.q) := by ring_nf; rw [Real.sq_sqrt (show (0:ℝ) ≤ s.p by positivity)]; ring
    _ ≤ _ := by
      have hg : (1:ℝ) ≤ s.g := by exact_mod_cast s.hg
      dsimp only [Grid.bigU,Grid.highUnit,Grid.smallU]; push_cast
      have ht : (s.l:ℝ)*s.p*s.c ≤ s.l*s.p*s.c*s.g :=
        le_mul_of_one_le_right (by positivity) hg
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht (by positivity)) (by positivity)

lemma cost_col (Lo Hi : Finset ℕ) (n X : ℕ) (v : ℕ×ℕ) (hx : s.smallU ≤ X)
    {B : ℝ} (_hB : 0≤B) (hhi : RootBound Hi B) :
    ((#((graph s Lo Hi n X).filter (fun e ↦ e.2=v)) : ℝ)^2) * (s.p*s.c) * s.l ≤ 128*B^2*X := by
  let J := min s.q (X/s.highUnit+1)
  have hh : (0:ℝ) < s.highUnit := by exact_mod_cast (pos_grid s).2.2
  have hhs : (s.smallU:ℝ) ≤ s.highUnit := by
    have := s.hg
    exact_mod_cast Nat.le_mul_of_pos_right s.smallU s.hg
  have hXS : (s.smallU:ℝ)≤X := by exact_mod_cast hx
  have hjs : (J:ℝ)*s.smallU ≤ 2*X := by
    have h := mul_le_mul_of_nonneg_right (Nat.cast_div_le (α:=ℝ) (m:=X) (n:=s.highUnit)) hh.le
    rw [div_mul_cancel₀ _ hh.ne'] at h
    have h₀ : (J:ℝ)≤(X/s.highUnit:ℕ)+1 := by exact_mod_cast min_le_right ..
    calc
      _ ≤ ((X/s.highUnit:ℕ)+1 : ℝ)*s.smallU := by gcongr
      _ ≤ ((X/s.highUnit:ℕ):ℝ)*s.highUnit + s.smallU := by rw [add_mul, one_mul]; gcongr
      _ ≤ _ := by linarith
  have hc : (#((graph s Lo Hi n X).filter (fun e ↦ e.2=v)):ℝ) ≤ #(hiCand s Hi n X)*2 := by exact_mod_cast card_col s Lo Hi n X v
  have ht := card_hiCand s n X hhi
  calc
    _ ≤ ((4*B*Real.sqrt J)*2)^2*(s.p*s.c)*s.l := by
      gcongr; exact hc.trans (by gcongr)
    _ = 64*B^2*((J:ℝ)*s.smallU) := by dsimp [Grid.smallU]; push_cast; ring_nf; rw [Real.sq_sqrt (show (0:ℝ)≤J by positivity)]; ring
    _ ≤ 64*B^2*(2*X) := by gcongr
    _ = _ := by ring

end Erdos66.Far
