import FormalConjecturesUtil

/-! # A discrete kinetic cutting for ordered strips

A family of functions is observed at finitely many ordered positions, with `rank t i` the
rank of function `i` at observation `t`. Aggregate variation of rank tent weights yields a
partition into cells hit by only O(k) functions, with O(B n/k + (#pair flips)/k²) cells.
-/

open Finset
open scoped BigOperators

namespace Erdos1083.Kinetic

/-- A weight of height `k` on the `b`-th consecutive block of `k` ranks, fading linearly
by one block to each side. -/
def bump (k b x : ℕ) : ℕ := min k (min (x+k-b*k) ((b+2)*k-x))

lemma bump_eq_height {k : ℕ} (hk : 0 < k) (x : ℕ) : bump k (x/k) x = k := by
  have h1 := Nat.div_mul_le_self x k
  have h2 := (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self (x/k))
  unfold bump
  rw [min_eq_left]
  rw [le_min_iff]
  constructor
  · omega
  · simp only [Nat.add_mul, Nat.one_mul, Nat.succ_eq_add_one] at h2 ⊢
    omega

lemma bump_dist (k b x y : ℕ) : Nat.dist (bump k b x) (bump k b y) ≤ Nat.dist x y := by
  unfold bump Nat.dist
  omega

private lemma block_of_bump_ne {k b x : ℕ} (hk : k>0) (h : bump k b x ≠ 0) :
    b ∈ ({x/k-1,x/k,x/k+1} : Finset ℕ) := by
  have h₁ := Nat.div_mul_le_self x k
  have h₂ := (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self (x/k))
  have h₃ : b < x/k+2 := by
    by_contra! he
    have hz := Nat.mul_le_mul_right k he
    simp only [Nat.succ_eq_add_one,Nat.add_mul,Nat.one_mul,Nat.two_mul] at h₂ hz
    unfold bump at h
    omega
  have h₄ : x/k < b+2 := by
    by_contra! he
    have hz := Nat.mul_le_mul_right k he
    unfold bump at h
    omega
  simp only [mem_insert,mem_singleton]
  omega

lemma sum_bump_dist_le (bands : Finset ℕ) {k : ℕ} (hk : k>0) (x y : ℕ) :
    ∑ b ∈ bands, Nat.dist (bump k b x) (bump k b y) ≤ 6 * Nat.dist x y := by
  classical
  let near (x : ℕ) : Finset ℕ := {x/k-1,x/k,x/k+1}
  let A := bands ∩ (near x ∪ near y)
  have hcard (v : ℕ) : (near v).card ≤ 3 := by
    apply le_trans (card_insert_le _ _) ; grw [card_insert_le] ; simp
  have ha : A.card ≤ 6 := calc
    _ ≤ (near x ∪ near y).card := card_le_card inter_subset_right
    _ ≤ (near x).card + (near y).card := card_union_le _ _
    _ ≤ 6 := by have := hcard x; have := hcard y; omega
  have hz : ∑ b ∈ bands, Nat.dist (bump k b x) (bump k b y) =
      ∑ b ∈ A, Nat.dist (bump k b x) (bump k b y) := by
    symm
    apply sum_subset inter_subset_left
    intro b hb h
    have hxy : b ∉ near x ∪ near y := fun he => h (mem_inter.mpr ⟨hb,he⟩)
    have hx : bump k b x = 0 := by
      by_contra ne; exact hxy (mem_union_left _ (block_of_bump_ne hk ne))
    have hy : bump k b y = 0 := by
      by_contra ne; exact hxy (mem_union_right _ (block_of_bump_ne hk ne))
    rw [hx,hy,Nat.dist_self]
  rw [hz]
  calc
    _ ≤ A.card * Nat.dist x y := sum_le_card_nsmul _ _ _ (fun b _ => bump_dist _ _ _ _)
    _ ≤ _ := Nat.mul_le_mul_right _ ha

/-- Cumulative variation of values on a finite collection of functions. -/
def cum {I : Type*} (F : Finset I) (w : ℕ → I → ℕ) (a : ℕ) : ℕ :=
  ∑ t ∈ range a, ∑ i ∈ F, Nat.dist (w t i) (w (t+1) i)

lemma cum_slice {I : Type*} (F : Finset I) (w : ℕ → I → ℕ) {a b : ℕ} (hab : a ≤ b) :
    cum F w a + ∑ t ∈ Ico a b, ∑ i ∈ F, Nat.dist (w t i) (w (t+1) i) = cum F w b :=
  sum_range_add_sum_Ico _ hab

lemma cum_mono {I : Type*} (F : Finset I) (w : ℕ → I → ℕ) : Monotone (cum F w) := by
  intro a b hab; have := cum_slice F w hab; omega

lemma jump_le {a b : ℕ} (w : ℕ → ℕ) (hab : a ≤ b) :
    Nat.dist (w a) (w b) ≤ ∑ t ∈ Ico a b, Nat.dist (w t) (w (t+1)) := by
  induction b,hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [sum_Ico_succ_top hab]
    exact (Nat.dist.triangle_inequality _ (w b) _).trans (Nat.add_le_add_right ih _)

lemma support_bump {I : Type*} (F : Finset I) (rank : I → ℕ) (hρ : Set.InjOn rank F)
    (k b : ℕ) : (F.filter fun i => bump k b (rank i) ≠ 0).card ≤ 3*k := by
  classical
  let a := b*k-k
  let v := (b+2)*k
  calc
    _ ≤ (Ico a v).card := by
      apply card_le_card_of_injOn rank
      · intro i hi
        have he := (mem_filter.mp hi).2
        unfold bump at he
        simp only [a,v,mem_coe,mem_Ico,Nat.add_mul]
        simp only [Nat.add_mul,Nat.two_mul] at he
        omega
      · exact hρ.mono (by exact_mod_cast filter_subset _ _)
    _ ≤ _ := by simp [a,v,Nat.succ_mul]; omega

/-- The functions whose ranks enter block `b` at at least one time in the finite set `T`. -/
noncomputable def visitors {I : Type*} (F : Finset I) (T : Finset ℕ) (rank : ℕ → I → ℕ)
    (k b : ℕ) : Finset I := by classical exact F.filter fun i => ∃ t ∈ T, rank t i / k = b

lemma card_visitors {I : Type*} (F : Finset I) (T : Finset ℕ) (rank : ℕ → I → ℕ)
    (hinj : ∀ t ∈ T, Set.InjOn (rank t) F) {k : ℕ} (hk : 0<k) (b j : ℕ)
    (hj : ∀ t ∈ T, cum F (fun t i => bump k b (rank t i)) t / (k*k) = j) :
    (visitors F T rank k b).card ≤ 4*k := by
  classical
  by_cases hT : T.Nonempty
  · let a := T.min' hT
    let z := T.max' hT
    have ha : a ∈ T := min'_mem _ _
    have hz : z ∈ T := max'_mem _ _
    have haz : a ≤ z := min'_le _ _ hz
    let w := fun t i => bump k b (rank t i)
    let A := F.filter fun i => w a i ≠ 0
    let V := visitors F T rank k b
    have hv : V ⊆ F := filter_subset _ _
    have hA : A.card ≤ 3*k := support_bump F _ (hinj a ha) _ _
    have htagA : cum F w a / (k*k) = j := hj _ ha
    have htagZ : cum F w z / (k*k) = j := hj _ hz
    have hd := Nat.div_mul_le_self (cum F w a) (k*k)
    have he := (Nat.div_lt_iff_lt_mul (Nat.mul_pos hk hk)).mp
      (Nat.lt_succ_self (cum F w z / (k*k)))
    rw [htagA] at hd; rw [htagZ] at he
    simp only [Nat.succ_mul] at he
    have H := cum_slice F w haz
    have hi (i : I) (h : i ∈ V \ A) :
      k ≤ ∑ u ∈ Ico a z, Nat.dist (w u i) (w (u+1) i) := by
      obtain ⟨hv',hna⟩ := mem_sdiff.mp h
      obtain ⟨hF,t,ht,hb⟩ := mem_filter.mp hv'
      have hw : w a i = 0 := by by_contra ne; exact hna (mem_filter.mpr ⟨hF,ne⟩)
      have hwt : w t i = k := by dsimp [w]; rw [←hb,bump_eq_height hk]
      have hx := jump_le (fun s => w s i) (T.min'_le _ ht)
      change Nat.dist (w a i) (w t i) ≤ _ at hx
      rw [hw,hwt,Nat.dist_zero_left] at hx
      exact hx.trans (sum_le_sum_of_subset (Ico_subset_Ico_right (T.le_max' _ ht)))
    have hextra : (V \ A).card ≤ k := by
      have hks : (V \ A).card * k ≤ ∑ u ∈ Ico a z, ∑ i ∈ F, Nat.dist (w u i) (w (u+1) i) := calc
        _ = ∑ i ∈ V \ A, k := by simp
        _ ≤ ∑ i ∈ V \ A, ∑ u ∈ Ico a z, Nat.dist (w u i) (w (u+1) i) := sum_le_sum hi
        _ = ∑ u ∈ Ico a z, ∑ i ∈ V \ A, Nat.dist (w u i) (w (u+1) i) := sum_comm
        _ ≤ _ := sum_le_sum fun _ _ => sum_le_sum_of_subset ((sdiff_subset).trans hv)
      have : (V \ A).card * k ≤ k*k := by omega
      exact Nat.le_of_mul_le_mul_right this hk
    change V.card ≤ _
    have := card_le_card (s:=V) (t:= (V\A)∪A) (by intro i hi; by_cases e : i∈A <;> simp [e,hi])
    have := card_union_le (V\A) A
    omega
  · simp [visitors,Finset.not_nonempty_iff_eq_empty.mp hT]

/-- The time tags on one band. We keep the same functions on all strips but tag time
independently for each strip. The parameter `len` is its number of observations. -/
def tag {I : Type*} (F : Finset I) (rank : ℕ → I → ℕ) (k b t : ℕ) : ℕ :=
  cum F (fun t i => bump k b (rank t i)) t / (k*k)

def tags {I : Type*} (F : Finset I) (rank : ℕ → I → ℕ) (k b len : ℕ) : Finset ℕ :=
  (range len).image (tag F rank k b)

/-- `footrule` is the total absolute change of all function ranks between **consecutive**
observations. There is no spurious last jump. -/
def footrule {I : Type*} (F : Finset I) (rank : ℕ → I → ℕ) (len : ℕ) : ℕ :=
  cum F rank (len-1)

theorem tag_budget {I : Type*} (F : Finset I) (rank : ℕ → I → ℕ) (bands : Finset ℕ)
    {k : ℕ} (hk : 0<k) (len : ℕ) :
    (∑ b ∈ bands, (tags F rank k b len).card)*(k*k) ≤
      bands.card * (k*k) + 6 * footrule F rank len := by
  classical
  let v := fun b => cum F (fun t i => bump k b (rank t i)) (len-1)
  have ht (b : ℕ) : (tags F rank k b len).card*(k*k) ≤ k*k+v b := by
    have hc : (tags F rank k b len).card ≤ v b / (k*k)+1 := calc
      _ ≤ (range (v b / (k*k) + 1)).card := by
        apply card_le_card
        intro j hj
        obtain ⟨t,ht,rfl⟩ := mem_image.mp hj
        have htl : t ≤ len-1 := by have := mem_range.mp ht; omega
        exact mem_range_succ_iff.mpr (Nat.div_le_div_right (cum_mono _ _ htl))
      _ = _ := card_range _
    have := Nat.mul_le_mul_right (k*k) hc
    have := Nat.div_mul_le_self (v b) (k*k)
    rw [Nat.succ_mul] at *; omega
  have hvar : ∑ b ∈ bands, v b ≤ 6 * footrule F rank len := calc
    _ = ∑ t ∈ range (len-1), ∑ i ∈ F, ∑ b ∈ bands,
        Nat.dist (bump k b (rank t i)) (bump k b (rank (t+1) i)) := by
      dsimp only [v,cum]; rw [sum_comm]; apply sum_congr rfl; intro _ _; rw [sum_comm]
    _ ≤ ∑ t ∈ range (len-1), ∑ i ∈ F, 6 * Nat.dist (rank t i) (rank (t+1) i) :=
      sum_le_sum fun t _ => sum_le_sum fun i _ => sum_bump_dist_le _ hk _ _
    _ = _ := by simp [footrule,cum,Finset.mul_sum]
  rw [sum_mul]
  calc
    _ ≤ ∑ b ∈ bands, (k*k+v b) := sum_le_sum fun b _ => ht b
    _ ≤ _ := by simpa [sum_add_distrib,Nat.mul_assoc] using
        Nat.add_le_add_left hvar (bands.card*(k*k))

/-- A cellwise Kövári–Sós–Turán bound for triple query points. Each function `i` is
incident to the subset `nbr i ⊆ Q`. This form does not require real exponents. -/
theorem cell_triples {I J : Type*} [DecidableEq J] (F : Finset I) (Q : Finset J) (nbr : I → Finset J)
    (hn : ∀ i ∈ F, nbr i ⊆ Q) {h : ℕ} (hh : 0<h) (hF : F.card ≤ 4*h^3)
    (h3 : ∀ S ∈ Q.powersetCard 3, (F.filter fun i => S ⊆ nbr i).card ≤ 2) :
    ∑ i ∈ F, (nbr i).card ≤ 6*Q.card*h^2+8*h^3 := by
  classical
  let m := Q.card
  have sum3 : ∑ i ∈ F, ((nbr i).card.choose 3) ≤ 2*m.choose 3 := calc
    _ = ∑ i ∈ F, ∑ S ∈ Q.powersetCard 3, if S ⊆ nbr i then (1:ℕ) else 0 := by
      apply sum_congr rfl
      intro i hi
      rw [sum_boole,←card_powersetCard]
      congr 1
      ext S
      simp only [mem_filter,mem_powersetCard]
      exact ⟨fun hs => ⟨⟨hs.1.trans (hn i hi), hs.2⟩,hs.1⟩, fun hs => ⟨hs.2,hs.1.2⟩⟩
    _ = ∑ S ∈ Q.powersetCard 3, (F.filter fun i => S ⊆ nbr i).card := by rw [sum_comm]; simp
    _ ≤ (Q.powersetCard 3).card * 2 := sum_le_card_nsmul _ _ _ h3
    _ = _ := by simp [m, Nat.mul_comm]
  have hdesc (q : ℕ) : 6*q.choose 3 = q*(q-1)*(q-2) := by
    have hq := Nat.descFactorial_eq_factorial_mul_choose q 3
    simpa [Nat.descFactorial, Nat.factorial, Nat.mul_comm, Nat.mul_assoc,Nat.mul_left_comm] using hq.symm
  let lo := F.filter fun i => (nbr i).card ≤ m/h+2
  let hi := F \ lo
  have hlow : ∑ i ∈ lo, (nbr i).card ≤ 4*m*h^2+8*h^3 := calc
    _ ≤ lo.card*(m/h+2) := sum_le_card_nsmul _ _ _ (fun _ h => (mem_filter.mp h).2)
    _ ≤ 4*h^3*(m/h+2) := Nat.mul_le_mul_right _ ((card_le_card (filter_subset _ _)).trans hF)
    _ = 4*((m/h)*h)*h^2+8*h^3 := by ring
    _ ≤ _ := by grw [Nat.div_mul_le_self]
  have hhi (i : I) (H : i ∈ hi) : (nbr i).card * m^2 ≤ (6*(nbr i).card.choose 3)*h^2 := by
    have hx := mem_sdiff.mp H
    have hl : ¬(nbr i).card ≤ m/h+2 := fun he => hx.2 (mem_filter.mpr ⟨hx.1,he⟩)
    have hlt : m/h < (nbr i).card-2 := by omega
    have he := (Nat.div_lt_iff_lt_mul hh).mp hlt
    have he₁ : m ≤ ((nbr i).card-1)*h := he.le.trans (Nat.mul_le_mul_right _ (by omega))
    have he₂ := Nat.mul_le_mul he₁ he.le
    rw [hdesc]
    grw [pow_two m,he₂]; ring_nf; rfl
  have hhig : ∑ i ∈ hi, (nbr i).card ≤ 2*m*h^2 := by
    by_cases hm : m=0
    · have hQ : Q = ∅ := card_eq_zero.mp hm

      suffices ∀ i ∈ hi, (nbr i).card = 0 by rw [sum_eq_zero this]; exact Nat.zero_le _
      intro i h; exact Nat.le_zero.mp (hm ▸ card_le_card (hn i (mem_sdiff.mp h).1))
    · apply Nat.le_of_mul_le_mul_right (c := m^2) ?_ (by positivity)
      rw [sum_mul]
      calc
        _ ≤ ∑ i ∈ hi, 6*((nbr i).card.choose 3)*h^2 := sum_le_sum hhi
        _ ≤ ∑ i ∈ F, 6*((nbr i).card.choose 3)*h^2 := sum_le_sum_of_subset sdiff_subset
        _ = 6*(∑ i ∈ F, (nbr i).card.choose 3)*h^2 := by rw [mul_sum,sum_mul]
        _ ≤ 6*(2*m.choose 3)*h^2 := by grw [sum3]
        _ = 2*(m*(m-1)*(m-2))*h^2 := by rw [←hdesc]; ring
        _ ≤ _ := by grw [(show m - 1 ≤ m by omega), (show m - 2 ≤ m by omega)]; ring_nf; rfl
  have hj := sum_sdiff (s₁:=lo) (s₂:=F) (f:=fun i => (nbr i).card) (filter_subset _ _)
  change (∑ i ∈ hi, _) + _ = _ at hj
  change _ ≤ 6*m*h^2+_
  linarith

private lemma ranks_blocks_card {I : Type*} {k : ℕ} (hk : 0<k) (B : Finset ℕ)
    (A : Finset I) (r : I → ℕ) (L : ℕ) (hL : ∀ i ∈ A, L ≤ r i ∧ r i < L + A.card) :
    (B.filter fun b => ∃ i ∈ A, r i / k = b).card*k ≤ A.card+2*k := by
  classical
  let a := L/k
  let z := (L + A.card)/k
  have haz : a ≤ z := Nat.div_le_div_right (Nat.le_add_right _ _)
  have hc : (B.filter fun b => ∃ i ∈ A, r i / k = b).card ≤ z+1-a := calc
    _ ≤ (Ico a (z+1)).card := by
      apply card_le_card
      intro b hb
      obtain ⟨_,i,hi,rfl⟩ := mem_filter.mp hb
      apply mem_Ico.mpr
      exact ⟨Nat.div_le_div_right (hL i hi).1,Nat.lt_succ_of_le (Nat.div_le_div_right (hL i hi).2.le)⟩
    _ = _ := Nat.card_Ico _ _
  have hz : z*k ≤ L+A.card := Nat.div_mul_le_self _ _
  have ha : L < (a+1)*k := (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self _)
  have hc' := Nat.mul_le_mul_right k hc
  rw [Nat.sub_mul,Nat.succ_mul] at hc'; rw [Nat.succ_mul] at ha; omega

private lemma swap_nbr_sum {I J : Type*} [DecidableEq I] [DecidableEq J]
    (F : Finset I) (Q : Finset J) (E : J → Finset I) (he : ∀ q ∈ Q, E q ⊆ F) :
    ∑ q ∈ Q, (E q).card = ∑ i ∈ F, (Q.filter fun q => i ∈ E q).card := by
  classical
  calc
    _ = ∑ q ∈ Q, ∑ i ∈ F, if i ∈ E q then 1 else 0 := by
      apply sum_congr rfl; intro q hq
      simp only [sum_boole,Nat.cast_id]
      congr 1; ext i; simp only [mem_filter]; exact ⟨fun h => ⟨he q hq h,h⟩,And.right⟩
    _ = _ := by rw [sum_comm]; simp

/-- Deterministic incidence bound on one strip. The rank function is injective at each
observation. Each query `q` is hit by the consecutive-rank set `E q` at time `t q`.
At most two functions pass through any triple of queries. The error `footrule` is charged
only to order changes, not to the number of observations. -/
theorem ordered_strip_bound {I J : Type*} [DecidableEq I] [DecidableEq J]
    (F : Finset I) (Q : Finset J) (E : J → Finset I) (t : J → ℕ) (rank : ℕ → I → ℕ)
    {len h : ℕ} (hh : 12 ≤ h) (hE : ∀ q ∈ Q, E q ⊆ F) (ht : ∀ q ∈ Q,t q < len)
    (hi : ∀ z < len, Set.InjOn (rank z) F) (hr : ∀ z < len, ∀ i ∈ F, rank z i < F.card)
    (hL : ∀ q ∈ Q, ∃ L, ∀ i ∈ E q, L ≤ rank (t q) i ∧ rank (t q) i < L+(E q).card)
    (h3 : ∀ S ∈ Q.powersetCard 3, (F.filter fun i => ∀ q ∈ S, i ∈ E q).card ≤ 2) :
    (∑ q ∈ Q, (E q).card)*h^3 ≤
      24*Q.card*(h^3)*h^2 + 16*(F.card+h^3)*h^3 + 96*footrule F rank len := by
  classical
  let k := h^3
  have hk : 0<k := pow_pos (by omega : 0<h) _
  let B := range (F.card/k+1)
  let Jb := fun b => tags F rank k b len
  let eb := fun b q => (E q).filter fun i => rank (t q) i / k=b
  let Qb := fun b => Q.filter fun q => (eb b q).Nonempty
  let Qc := fun b j => (Qb b).filter fun q => tag F rank k b (t q)=j
  let Ic := fun b j => ∑ q ∈ Qc b j, (eb b q).card
  -- Each cell has a small visiting function set.
  have hc (b j : ℕ) : Ic b j ≤ 6*(Qc b j).card*h^2 + 8*k := by
    let T := (range len).filter fun u => tag F rank k b u = j
    let V := visitors F T rank k b
    let nbr := fun i => (Qc b j).filter fun q => i ∈ eb b q
    have hv : V.card ≤ 4*k := by
      apply card_visitors F T rank _ hk _ j
      · intro u hu; exact (mem_filter.mp hu).2
      · intro u hu; exact hi u (mem_range.mp (mem_filter.mp hu).1)
    have hsub (q) (hq : q ∈ Qc b j) : eb b q ⊆ V := by
      intro i he'
      have hq' : q ∈ Q := (mem_filter.mp (mem_filter.mp hq).1).1
      obtain ⟨he,hb⟩ := mem_filter.mp he'
      apply mem_filter.mpr
      exact ⟨hE q hq' he,t q,mem_filter.mpr ⟨mem_range.mpr (ht q hq'),(mem_filter.mp hq).2⟩,hb⟩
    change ∑ q ∈ Qc b j, (eb b q).card ≤ _
    rw [swap_nbr_sum V (Qc b j) (eb b) hsub]
    apply cell_triples V (Qc b j) nbr (fun _ _ => filter_subset _ _) (by omega) hv
    intro S hS
    obtain ⟨hsubQ,hcard⟩ := mem_powersetCard.mp hS
    have hsubq : Qc b j ⊆ Q := (filter_subset _ _).trans (filter_subset _ _)
    apply le_trans _ (h3 S (mem_powersetCard.mpr ⟨hsubQ.trans hsubq,hcard⟩))
    apply card_le_card
    intro i H
    obtain ⟨hv,hs⟩ := mem_filter.mp H
    refine mem_filter.mpr ⟨(mem_filter.mp hv).1,fun q hq => ?_⟩
    exact (mem_filter.mp (mem_filter.mp (hs hq)).2).1
  have htag (b) (q) (hq : q ∈ Qb b) : tag F rank k b (t q) ∈ Jb b :=
    mem_image.mpr ⟨t q,mem_range.mpr (ht q (mem_filter.mp hq).1),rfl⟩
  have hsumTag (b) : ∑ j ∈ Jb b, Ic b j = ∑ q ∈ Q, (eb b q).card := by
    change (∑ j ∈ Jb b, ∑ q ∈ (Qb b).filter (fun q => tag F rank k b (t q)=j), (eb b q).card) = _
    simp only [sum_filter]
    rw [sum_comm]
    apply Eq.trans _ (sum_subset (f:=fun q => (eb b q).card) (s₁:=Qb b) (s₂:=Q) (filter_subset _ _) ?_)
    · apply sum_congr rfl; intro q hq; simp [htag b q hq]
    · intro q hq hn
      apply card_eq_zero.mpr
      by_contra ne; exact hn (mem_filter.mpr ⟨hq,nonempty_iff_ne_empty.mpr ne⟩)
  let Icnt := ∑ q ∈ Q, (E q).card
  have htotal : ∑ b ∈ B, ∑ j ∈ Jb b, Ic b j = Icnt := by
    simp_rw [hsumTag]; rw [sum_comm]
    apply sum_congr rfl
    intro q hq
    symm; apply card_eq_sum_card_fiberwise
    intro i he
    apply mem_range_succ_iff.mpr (Nat.div_le_div_right ?_)
    exact (hr _ (ht _ hq) i (hE q hq he)).le
  have hcopies : (∑ b ∈ B, ∑ j ∈ Jb b, (Qc b j).card) * k ≤ Icnt + 2*Q.card*k := by
    have hs b : ∑ j ∈ Jb b,(Qc b j).card = (Qb b).card := by
      symm; exact card_eq_sum_card_fiberwise (htag b)
    simp_rw [hs]
    have sw : ∑ b ∈ B, (Qb b).card = ∑ q ∈ Q, (B.filter fun b => (eb b q).Nonempty).card := by
      change ∑ b ∈ B, (Q.filter fun q => (eb b q).Nonempty).card = _
      calc
        _ = ∑ b ∈ B, ∑ q ∈ Q, if (eb b q).Nonempty then 1 else 0 := by simp
        _ = _ := by rw [sum_comm]; simp
    rw [sw,sum_mul]
    calc
      _ ≤ ∑ q ∈ Q, ((E q).card+2*k) := by
        apply sum_le_sum; intro q hq
        obtain ⟨L,hLq⟩ := hL q hq
        simpa [eb,filter_nonempty_iff] using ranks_blocks_card hk B (E q) (rank (t q)) L hLq
      _ = _ := by simp [Icnt,sum_add_distrib]; ring
  let cells := ∑ b ∈ B, (Jb b).card
  have hcells : cells*(k*k) ≤ (F.card+k)*k +6*footrule F rank len := by
    have hb : B.card*k ≤ F.card+k := by dsimp [B]; rw [card_range,Nat.add_mul]; simp; exact Nat.div_mul_le_self _ _
    calc
      _ ≤ B.card*(k*k)+_ := tag_budget F rank B hk len
      _ ≤ _ := by grw [← Nat.mul_assoc, hb]
  let copies := ∑ b ∈ B, ∑ j ∈ Jb b, (Qc b j).card
  have H : Icnt ≤ 6*copies*h^2 + 8*cells*k := calc
    _ = _ := htotal.symm
    _ ≤ ∑ b ∈ B, ∑ j ∈ Jb b, (6*(Qc b j).card*h^2+8*k) := sum_le_sum fun b _ => sum_le_sum fun j _ => hc b j
    _ = _ := by simp [cells,copies,sum_add_distrib,mul_sum,sum_mul]; ring_nf; simp [Nat.mul_comm]
  have hstep : Icnt * k ≤ 6*(Icnt+2*Q.card*k)*h^2 + 8*((F.card+k)*k+6*footrule F rank len) := calc
    _ ≤ (6*copies*h^2+8*cells*k)*k := Nat.mul_le_mul_right _ H
    _ = 6*(copies*k)*h^2+8*(cells*(k*k)) := by ring
    _ ≤ _ := by grw [show copies*k ≤ Icnt+2*Q.card*k from hcopies, hcells]
  have hhalf : 12*Icnt*h^2 ≤ Icnt*k := calc
    _ ≤ h*Icnt*h^2 := by grw [hh]
    _ = _ := by dsimp [k]; ring
  change Icnt*k ≤ 24*Q.card*k*h^2+16*(F.card+k)*k+96*footrule F rank len
  linarith only [hstep,hhalf]

section Ordering
variable {I Y : Type*} [LinearOrder I] [LinearOrder Y]

/-- The lexicographic order of observations by their value, ties broken by index. -/
def before (v : I → Y) (i j : I) : Prop := v i < v j ∨ (v i = v j ∧ i < j)

instance (v : I → Y) (i j : I) : Decidable (before v i j) := by unfold before; infer_instance

def obsRank (F : Finset I) (v : I → Y) (i : I) : ℕ := (F.filter fun j => before v j i).card

lemma before_irrefl (v : I → Y) (i : I) : ¬ before v i i := by simp [before]

lemma before_trans {v : I → Y} {i j k : I} (h₁ : before v i j) (h₂ : before v j k) : before v i k := by
  unfold before at *; grind

lemma before_of_diff (v : I → Y) {i j : I} (hij : i ≠ j) : before v i j ∨ before v j i := by
  unfold before; grind

lemma obsRank_lt {F : Finset I} {v : I → Y} {i j : I} (hi : i ∈ F) (h : before v i j) :
    obsRank F v i < obsRank F v j := by
  apply card_lt_card
  apply (ssubset_iff_of_subset (monotone_filter_right F fun _ _ he => before_trans he h)).mpr
  exact ⟨i, mem_filter.mpr ⟨hi,h⟩,fun e => before_irrefl v i (mem_filter.mp e).2⟩

lemma obsRank_inj (F : Finset I) (v : I → Y) : Set.InjOn (obsRank F v) F := by
  intro i hi j hj he
  by_contra hn
  rcases before_of_diff v hn with h | h
  · exact (obsRank_lt hi h).ne he
  · exact (obsRank_lt hj h).ne he.symm

lemma obsRank_lt_n {F : Finset I} (v : I → Y) {i : I} (hi : i∈F) : obsRank F v i < F.card := by
  apply card_lt_card
  exact (ssubset_iff_of_subset (filter_subset _ _)).mpr ⟨i,hi,fun h => before_irrefl v i (mem_filter.mp h).2⟩

lemma ranks_fiber (F : Finset I) (v : I → Y) (y : Y) :
    ∃ L, ∀ i ∈ F.filter (fun i => v i=y), L ≤ obsRank F v i ∧
      obsRank F v i < L+(F.filter fun j => v j=y).card := by
  refine ⟨(F.filter fun j => v j < y).card,?_⟩
  intro i hi
  obtain ⟨hi,hy⟩ := mem_filter.mp hi
  unfold obsRank
  constructor
  · apply card_le_card (monotone_filter_right F ?_)
    intro j _ h; exact Or.inl (hy ▸ h)
  · calc
      _ < (F.filter fun j => v j < y ∨ v j = y).card := by
        apply card_lt_card
        apply (ssubset_iff_of_subset (monotone_filter_right F ?_)).mpr
        · exact ⟨i,mem_filter.mpr ⟨hi,Or.inr hy⟩,fun h => before_irrefl _ _ (mem_filter.mp h).2⟩
        · intro j _ h
          rcases h with h|h
          · exact Or.inl (hy ▸ h)
          · exact Or.inr (h.1.trans hy)
      _ ≤ _ := by rw [filter_or]; exact card_union_le _ _

/-- A change in rank is bounded by the number of other indices it exchanges order with. -/
lemma obsRank_flip (F : Finset I) (u v : I → Y) (i : I) :
    Nat.dist (obsRank F u i) (obsRank F v i) ≤
      (F.filter fun j => ¬(before u j i ↔ before v j i)).card := by
  classical
  let A := F.filter fun j => before u j i
  let B := F.filter fun j => before v j i
  change Nat.dist A.card B.card ≤ _
  rcases le_total A.card B.card with h|h
  · rw [Nat.dist_eq_sub_of_le h]
    calc
      _ ≤ (B\A).card := by have := card_le_card_sdiff_add_card (s:=B) (t:=A); omega
      _ ≤ _ := by apply card_le_card; intro j hj; simp_all [A,B]
  · rw [Nat.dist_eq_sub_of_le_right h]
    calc
      _ ≤ (A\B).card := by have := card_le_card_sdiff_add_card (s:=A) (t:=B); omega
      _ ≤ _ := by apply card_le_card; intro j hj; simp_all [A,B]

/-- Number of consecutive-observation reversals, including tie-break-induced reversals. -/
def flips (val : ℕ → I → Y) (len : ℕ) (j i : I) : ℕ :=
  ((range (len-1)).filter fun t => ¬(before (val t) j i ↔ before (val (t+1)) j i)).card

theorem footrule_le_flips (F : Finset I) (val : ℕ → I → Y) (len : ℕ) :
    footrule F (fun t => obsRank F (val t)) len ≤ ∑ i ∈ F, ∑ j ∈ F, flips val len j i := by
  calc
    _ ≤ ∑ t ∈ range (len-1), ∑ i ∈ F, (F.filter fun j => ¬(before (val t) j i ↔ before (val (t+1)) j i)).card :=
      sum_le_sum fun _ _ => sum_le_sum fun _ _ => obsRank_flip _ _ _ _
    _ = _ := by
      rw [sum_comm]; apply sum_congr rfl; intro i hi
      calc
        _ = ∑ t ∈ range (len-1), ∑ j ∈ F, if ¬(before (val t) j i ↔ before (val (t+1)) j i)
            then 1 else 0 := by simp only [sum_boole,Nat.cast_id]
        _ = _ := by rw [sum_comm]; simp only [sum_boole,Nat.cast_id,flips]

/-- Ordered graph-incidence estimate on one strip. The range on every time column lies
in a finite palette. Any three distinct query **pairs** `(time, value)` on the strip
admit at most two common graph sheets. -/
theorem palette_strip_bound (F : Finset I) (S : Finset Y) (val : ℕ → I → Y) {len h : ℕ}
    (hh : 12 ≤ h) (hv : ∀ t < len, ∀ i ∈ F, val t i ∈ S)
    (h3 : ∀ U ∈ ((range len) ×ˢ S).powersetCard 3,
      (F.filter fun i => ∀ q ∈ U, val q.1 i = q.2).card ≤ 2) :
    len * F.card * h^3 ≤
      24*(len*S.card)*(h^3)*h^2 + 16*(F.card+h^3)*h^3 + 96*(∑ i ∈ F, ∑ j ∈ F, flips val len j i) := by
  classical
  let Q := range len ×ˢ S
  let E := fun q : ℕ × Y => F.filter fun i => val q.1 i = q.2
  have HF := ordered_strip_bound F Q E Prod.fst (fun t => obsRank F (val t)) hh
    (fun _ _ => filter_subset _ _) (fun _ h => mem_range.mp (mem_product.mp h).1)
    (fun _ _ => obsRank_inj _ _) (fun _ _ _ => obsRank_lt_n _) (fun _ _ => ranks_fiber _ _ _) ?H
  case H =>
    intro U hU
    apply le_trans _ (h3 U hU)
    exact card_le_card (monotone_filter_right F fun i _ hi q hq => (mem_filter.mp (hi q hq)).2)
  have hI : ∑ q ∈ Q, (E q).card = len * F.card := by
    simp only [Q,E,sum_product]
    rw [show (∑ x ∈ range len, ∑ y ∈ S, (F.filter fun i => val x i = y).card) = ∑ _x ∈ range len,F.card by
      apply sum_congr rfl; intro a ha
      exact (card_eq_sum_card_fiberwise (hv a (mem_range.mp ha))).symm]
    simp
  have hQ : Q.card = len*S.card := by simp [Q]
  rw [hI,hQ] at HF
  exact HF.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 96 (footrule_le_flips F val len)) _)

/-- Multi-strip bound with an explicit combinatorial crossing budget. If the candidate
pins come in twin classes of size at most two, use one representative of each class for `F`.
Taking `h ≍ n^{1/6}` under `|S|=O(n^{2/3})` yields the square-root curve occupancy bound. -/
theorem palette_arc_count {A : Type*} (arcs : Finset A) (len : A → ℕ) (F : Finset I)
    (S : Finset Y) (val : A → ℕ → I → Y) {h e K : ℕ} (hh : 12 ≤ h)
    (hscale : F.card ≤ K*h^6) (hp : 48*S.card*h^2 ≤ F.card) (hk : h^3 ≤ F.card)
    (hv : ∀ a ∈ arcs, ∀ t < len a, ∀ i ∈ F, val a t i ∈ S)
    (h3 : ∀ a ∈ arcs, ∀ U ∈ ((range (len a)) ×ˢ S).powersetCard 3,
      (F.filter fun i => ∀ q ∈ U, val a q.1 i = q.2).card ≤ 2)
    (he : ∀ i ∈ F, ∀ j ∈ F, ∑ a ∈ arcs, flips (val a) (len a) j i ≤ e) :
    ∑ a ∈ arcs, len a ≤ 64*arcs.card + 192*K*e*h^3 := by
  classical
  let n := F.card
  let L := ∑ a ∈ arcs, len a
  have hflip : (∑ a ∈ arcs, ∑ i ∈ F, ∑ j ∈ F, flips (val a) (len a) j i) ≤ n*n*e := by
    rw [sum_comm]
    calc
      _ ≤ ∑ i ∈ F, ∑ j ∈ F, e := by
        apply sum_le_sum; intro i hi; rw [sum_comm]; exact sum_le_sum (he i hi)
      _ = _ := by simp [n,Nat.mul_assoc]
  have hor : L*n*h^3 ≤ 24*L*S.card*h^5 + 16*arcs.card*(n+h^3)*h^3 + 96*n*n*e := calc
    _ = ∑ a ∈ arcs, len a *F.card * h^3 := by simp [L,n,sum_mul]
    _ ≤ ∑ a ∈ arcs, (24*(len a*S.card)*h^3*h^2+16*(F.card+h^3)*h^3+
          96*(∑ i ∈ F, ∑ j ∈ F, flips (val a) (len a) j i)) :=
      sum_le_sum fun a ha => palette_strip_bound F S (val a) hh (hv a ha) (h3 a ha)
    _ = 24*L*S.card*h^5+16*arcs.card*(n+h^3)*h^3+96*(∑ a ∈ arcs, ∑ i ∈ F, ∑ j ∈ F, flips (val a) (len a) j i) := by
      dsimp only [L,n]; simp only [sum_add_distrib,sum_const,nsmul_eq_mul]; ring_nf; simp [sum_mul,mul_sum,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
    _ ≤ _ := by grw [hflip]; ring_nf; rfl
  have hsmall : 48*L*S.card*h^5 ≤ L*n*h^3 := calc
    _ = L*(48*S.card*h^2)*h^3 := by ring
    _ ≤ _ := by exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hp)
  have hbnd : 16*arcs.card*(n+h^3)*h^3 ≤ 32*arcs.card*n*h^3 := by
    dsimp [n]; grw [show F.card+h^3 ≤ 2*F.card by omega]; ring_nf; rfl
  have hbnd₂ : 96*n*n*e ≤ 96*n*(K*h^6)*e := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hscale)
  have hkpos : 0 < n*h^3 := Nat.mul_pos (lt_of_lt_of_le (pow_pos (by omega : 0<h) 3) hk) (pow_pos (by omega : 0<h) _)
  change L ≤ _
  apply Nat.le_of_mul_le_mul_right (c:=n*h^3) _ hkpos
  nlinarith only [hor,hsmall,hbnd,hbnd₂]

end Ordering
end Erdos1083.Kinetic
