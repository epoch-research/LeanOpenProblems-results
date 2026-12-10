import Submission.DistanceEstimateImports
import Submission.KummerFrameCut

/-! # Fiber Ambient31 and its supporting estimates -/

section File_KineticBand
/-  # A discrete kinetic cutting for ordered strips -/
open Finset
open scoped BigOperators
namespace Erdos1083.Kinetic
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
def tag {I : Type*} (F : Finset I) (rank : ℕ → I → ℕ) (k b t : ℕ) : ℕ :=
  cum F (fun t i => bump k b (rank t i)) t / (k*k)
def tags {I : Type*} (F : Finset I) (rank : ℕ → I → ℕ) (k b len : ℕ) : Finset ℕ :=
  (range len).image (tag F rank k b)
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
end File_KineticBand

section File_CurvePalette
/-  # Ordered physical arcs with a finite equality-locus bound -/
open Finset
open scoped BigOperators
namespace Erdos1083.CurvePalette
variable {A X I : Type*}
structure Arcs (A X : Type*) where
  strips : Finset A
  domain : A → Set ℝ
  site : A → Finset ℝ
  point : A → ℝ → X
  ord : ∀ a ∈ strips, (domain a).OrdConnected
  inside : ∀ a ∈ strips, ↑(site a) ⊆ domain a
  joint : ∀ a ∈ strips, ∀ b ∈ strips, ∀ u ∈ domain a, ∀ v ∈ domain b,
    point a u = point b v → a=b ∧ u=v
namespace Arcs
variable (D : Arcs A X)
def carrier : Set X := { x | ∃ a ∈ D.strips, ∃ t ∈ D.domain a, D.point a t = x }
noncomputable def time (a : A) (i : ℕ) : ℝ := if h : i < (D.site a).card then
  (D.site a).orderEmbOfFin rfl ⟨i,h⟩ else 0
lemma time_mem {a : A} {i : ℕ} (h : i < (D.site a).card) : D.time a i ∈ D.site a := by
  simp [time,dif_pos h]
lemma time_strict {a : A} {i j : ℕ} (hij : i<j) (hj : j < (D.site a).card) : D.time a i < D.time a j := by
  simpa [time,hij.trans hj,hj] using (D.site a).orderEmbOfFin rfl |>.strictMono
    (show (⟨i,hij.trans hj⟩ : Fin (D.site a).card) < ⟨j,hj⟩ from hij)
lemma meet_of_flip [LinearOrder I] (a : A) (ha : a ∈ D.strips) (w : X → I → ℝ)
    (i j : I) (hc₁ : ContinuousOn (fun u => w (D.point a u) i) (D.domain a))
    (hc₂ : ContinuousOn (fun u => w (D.point a u) j) (D.domain a))
    {t : ℕ} (ht : t+1 < (D.site a).card)
    (he : ¬(Kinetic.before (w (D.point a (D.time a t))) j i ↔
             Kinetic.before (w (D.point a (D.time a (t+1)))) j i)) :
    ∃u∈Set.Icc (D.time a t) (D.time a (t+1)), w (D.point a u) i = w (D.point a u) j := by
  let f := fun u => w (D.point a u) i - w (D.point a u) j
  have huv := (D.time_strict (Nat.lt_succ_self t) ht).le
  have hC := (hc₁.sub hc₂).mono ((D.ord a ha).out (D.inside a ha (D.time_mem (by omega : t < _)))
    (D.inside a ha (D.time_mem ht)))
  have hzero : 0 ∈ f '' Set.Icc (D.time a t) (D.time a (t+1)) := by
    change ContinuousOn f _ at hC
    by_contra hn
    have hleft : ¬(0 ∈ Set.Icc (f (D.time a t)) (f (D.time a (t+1)))) := fun h => hn (intermediate_value_Icc huv hC h)
    have hright : ¬(0 ∈ Set.Icc (f (D.time a (t+1))) (f (D.time a t))) := fun h => hn (intermediate_value_Icc' huv hC h)
    simp only [Set.mem_Icc, f, sub_nonpos, sub_nonneg] at hleft hright
    exact he (by unfold Kinetic.before; grind)
  obtain ⟨u,hu,eqn⟩ := hzero
  exact ⟨u,hu,sub_eq_zero.mp eqn⟩
theorem sum_flips_le [LinearOrder I] (w : X → I → ℝ) (i j : I) (e : ℕ)
    (hc : ∀ a ∈ D.strips, ∀ k, k=i ∨ k=j → ContinuousOn (fun u => w (D.point a u) k) (D.domain a))
    (hb : ∀ W : Finset X, (∀ x∈W, x∈D.carrier ∧ w x i = w x j) → W.card ≤ e) :
    ∑ a ∈ D.strips, Kinetic.flips (fun t => w (D.point a (D.time a t))) (D.site a).card j i ≤ 2*e := by
  classical
  let B a := (range ((D.site a).card-1)).filter fun t => ¬ (
    Kinetic.before (w (D.point a (D.time a t))) j i ↔ Kinetic.before (w (D.point a (D.time a (t+1)))) j i)
  let H : Finset ((a : A) × ℕ) := D.strips.sigma B
  have aux (s : (a : A) × ℕ) (hs : s∈H) : ∃u∈Set.Icc (D.time s.1 s.2) (D.time s.1 (s.2+1)), w (D.point s.1 u) i = w (D.point s.1 u) j := by
    obtain ⟨ha,hf⟩ := mem_sigma.mp hs
    obtain ⟨ht,he⟩ := mem_filter.mp hf
    exact D.meet_of_flip _ ha w i j (hc _ ha _ (Or.inl rfl)) (hc _ ha _ (Or.inr rfl)) (by have := mem_range.mp ht; omega) he
  let u (s : (a : A) × ℕ) : ℝ := if hs : s ∈ H then (aux s hs).choose else 0
  have hs {s : (a : A) × ℕ} (h : s∈H) : u s∈Set.Icc (D.time s.1 s.2) (D.time s.1 (s.2+1)) ∧ w (D.point s.1 (u s)) i = w (D.point s.1 (u s)) j := by
    simpa [u,h] using (aux s h).choose_spec
  have hlt {s : (a : A) × ℕ} (h : s∈H) : s.2+1 < (D.site s.1).card := by
    have := mem_range.mp (mem_filter.mp (mem_sigma.mp h).2).1; omega
  have hdom {s : (a : A) × ℕ} (h : s∈H) : u s ∈ D.domain s.1 := by
    have ha := (mem_sigma.mp h).1
    exact (D.ord _ ha).out (D.inside _ ha (D.time_mem (by have := hlt h; omega))) (D.inside _ ha (D.time_mem (hlt h))) (hs h).1
  let phys (s : (a : A) × ℕ) := D.point s.1 (u s)
  let W := H.image phys
  have hW : W.card ≤ e := hb W (by
    intro x hx; obtain ⟨s,hh,rfl⟩ := mem_image.mp hx; exact ⟨⟨_,(mem_sigma.mp hh).1,_,hdom hh,rfl⟩,(hs hh).2⟩)
  have hinj : H.card ≤ (W ×ˢ range 2).card := by
    apply card_le_card_of_injOn (fun s => (phys s,s.2%2))
    · intro s hh; exact mem_product.mpr ⟨mem_image_of_mem _ hh,mem_range.mpr (Nat.mod_lt _ (by decide))⟩
    · rintro ⟨a,t⟩ hp ⟨b,v⟩ hq he
      obtain ⟨he₁,he₂⟩ := Prod.mk.inj he
      obtain ⟨rfl,hu⟩ := D.joint a (mem_sigma.mp hp).1 b (mem_sigma.mp hq).1 _ (hdom hp) _ (hdom hq) he₁
      have hstep : ∀ s₁ s₂ : ℕ, ∀ h₁ : (⟨a,s₁⟩ : (a : A) × ℕ) ∈ H, ∀ h₂ : (⟨a,s₂⟩ : (a : A) × ℕ) ∈ H,
          u ⟨a,s₁⟩ = u ⟨a,s₂⟩ → s₁ ≤ s₂+1 := by
        intro s₁ s₂ h₁ h₂ hu'; by_contra! hn
        have htop := D.time_strict hn (lt_trans (Nat.lt_succ_self _) (hlt h₁))
        have hlow := (hs h₁).1.1; have hup := (hs h₂).1.2
        rw [hu'] at hlow
        exact htop.not_ge (hlow.trans hup)
      have hpq := hstep _ _ hp hq hu; have hqp := hstep _ _ hq hp hu.symm
      change t%2 = v%2 at he₂
      have : t=v := by omega
      subst v; rfl
  rw [card_product,card_range] at hinj
  have hcard : H.card = ∑ a ∈ D.strips, Kinetic.flips (fun t => w (D.point a (D.time a t))) (D.site a).card j i := card_sigma _ _
  omega
lemma time_inj {a : A} {i j : ℕ} (hi : i < (D.site a).card) (hj : j < (D.site a).card) (he : D.time a i = D.time a j) : i=j := by
  rcases lt_trichotomy i j with h|h|h
  · exact ((D.time_strict h hj).ne he).elim
  · exact h
  · exact ((D.time_strict h hi).ne he.symm).elim
lemma mass_le (P : Finset X) (hP : ∀ a ∈ D.strips, ∀ t∈D.site a, D.point a t ∈ P) :
    ∑ a ∈ D.strips, (D.site a).card ≤ P.card := by
  classical
  rw [← card_sigma]
  apply card_le_card_of_injOn (fun s => D.point s.1 s.2)
  · intro s h; exact hP _ (mem_sigma.mp h).1 _ (mem_sigma.mp h).2
  · rintro ⟨a,t⟩ ha ⟨b,u⟩ hb htu
    obtain ⟨ha,h₁⟩ := mem_sigma.mp ha; obtain ⟨hb,h₂⟩ := mem_sigma.mp hb
    obtain ⟨rfl,rfl⟩ := D.joint a ha b hb _ (D.inside _ ha h₁) _ (D.inside _ hb h₂) htu
    rfl
end Arcs
open EuclideanGeometry
open scoped Pointwise
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
lemma not_collinear_sphere {p q r c : X} (hpq : p≠q) (hpr : p≠r) (hqr : q≠r)
    (heq : dist q c = dist p c) (her : dist r c = dist p c) : ¬ Collinear ℝ ({p,q,r} : Set X) := by
  intro h
  have h' : Collinear ℝ ({p,r,q} : Set X) := by simpa only [Set.pair_comm r q] using h
  have h₁ := (h.wbtw_of_dist_eq_of_dist_le rfl heq.le her hpr).dist_add_dist
  have h₂ := (h'.wbtw_of_dist_eq_of_dist_le rfl her.le heq hpq).dist_add_dist
  rw [dist_comm r q] at h₂
  linarith [dist_pos.mpr hqr]
lemma three_anchors [FiniteDimensional ℝ X] (hd : Module.finrank ℝ X ≤ 3) (anchors : Set X) (B : Finset X)
    (hn : ¬ Collinear ℝ anchors) (hc : ∀ p∈B, ∀ q∈B, ∀ x∈anchors, dist p x = dist q x) :
    B.card ≤ 2 := by
  classical
  have hBA : vectorSpan ℝ (B:Set X) ≤ (vectorSpan ℝ anchors)ᗮ := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨p,hp,q,hq,rfl⟩
    change p -ᵥ q ∈ (vectorSpan ℝ anchors)ᗮ
    rw [Submodule.mem_orthogonal]; intro u hu
    induction hu using Submodule.span_induction with
    | mem v hv => obtain ⟨x,hx,y,hy,rfl⟩ := hv
                  exact inner_vsub_vsub_of_dist_eq_of_dist_eq (hc q hq p hp y hy) (hc q hq p hp x hx)
    | zero => simp
    | add u v hu hv ih₁ ih₂ => rw [inner_add_left,ih₁,ih₂,add_zero]
    | smul a u hu ih => rw [inner_smul_left,ih,mul_zero]
  have hnon : anchors.Nonempty := by
    by_contra he; apply hn
    rw [Set.not_nonempty_iff_eq_empty.mp he]; exact collinear_empty _ _
  rw [collinear_iff_finrank_le_one] at hn
  have hdA := (vectorSpan ℝ anchors).finrank_add_finrank_orthogonal
  have hdB := Submodule.finrank_mono hBA
  have hcol : Collinear ℝ (B:Set X) := collinear_iff_finrank_le_one.mpr (by omega)
  by_contra! h
  obtain ⟨p,hp,q,hq,r,hr,hpq,hpr,hqr⟩ := two_lt_card.mp h
  obtain ⟨c,hcanc⟩ := hnon
  apply not_collinear_sphere (c:=c) hpq hpr hqr (hc q hq p hp c hcanc) (hc r hr p hp c hcanc)
  exact hcol.subset (Set.insert_subset_iff.mpr ⟨hp,Set.insert_subset_iff.mpr ⟨hq,Set.singleton_subset_iff.mpr hr⟩⟩)
namespace Arcs
variable (D : Arcs A X) [FiniteDimensional ℝ X]
lemma queries_le_two (hd : Module.finrank ℝ X ≤ 3) (P : Finset X) (a:A) (S:Finset ℝ)
    (hn : ∀ t∈D.site a, ∀ u∈D.site a, ∀ v∈D.site a, t≠u → t≠v → u≠v →
      ¬ Collinear ℝ ({D.point a t,D.point a u,D.point a v}: Set X))
    (U : Finset (ℕ×ℝ)) (hU : U ∈ ((range (D.site a).card) ×ˢ S).powersetCard 3) :
    (P.filter fun p => ∀ y∈U, dist p (D.point a (D.time a y.1)) = y.2).card ≤ 2 := by
  classical
  let B := P.filter fun p => ∀ y∈U, dist p (D.point a (D.time a y.1)) = y.2
  change B.card ≤ 2
  by_cases hem : B.Nonempty
  · obtain ⟨p,hp⟩ := hem
    have ht {x : ℕ×ℝ} (hx:x∈U) : x.1 < (D.site a).card := mem_range.mp (mem_product.mp ((mem_powersetCard.mp hU).1 hx)).1
    have inj {x y : ℕ×ℝ} (hx:x∈U) (hy:y∈U) (hxy:x≠y) : D.time a x.1 ≠ D.time a y.1 := by
      intro h
      apply hxy
      have h' := D.time_inj (ht hx) (ht hy) h
      have h₁ := (mem_filter.mp hp).2 x hx; have h₂ := (mem_filter.mp hp).2 y hy
      exact Prod.ext h' (by rw [← h₁, ← h₂, h'])
    obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := two_lt_card.mp (show 2<U.card by rw [(mem_powersetCard.mp hU).2]; decide)
    let V : Set X := {D.point a (D.time a x.1),D.point a (D.time a y.1),D.point a (D.time a z.1)}
    apply three_anchors hd V _ (hn _ (D.time_mem (ht hx)) _ (D.time_mem (ht hy)) _ (D.time_mem (ht hz)) (inj hx hy hxy) (inj hx hz hxz) (inj hy hz hyz))
    intro i hi j hj w hw
    have HB (v : ℕ×ℝ) (hv:v∈U) : dist i (D.point a (D.time a v.1)) = dist j (D.point a (D.time a v.1)) :=
      ((mem_filter.mp hi).2 v hv).trans ((mem_filter.mp hj).2 v hv).symm
    rcases hw with h|h|h
    · rw [h]; exact HB _ hx
    · rw [h]; exact HB _ hy
    · change w=D.point a (D.time a z.1) at h; rw [h]; exact HB _ hz
  · simp [not_nonempty_iff_eq_empty.mp hem]
theorem dist_arcs_scaled (hd : Module.finrank ℝ X ≤ 3) (P : Finset X) {h K e : ℕ}
    (hh : 12 ≤ h) (hk : P.card ≤ K*h^6) (hp : 48*(distinctDistances P+1)*h^2 ≤ P.card) (h3 : h^3 ≤ P.card)
    (hc : ∀ a ∈ D.strips, ContinuousOn (D.point a) (D.domain a))
    (hs : ∀ a ∈ D.strips, ∀ t ∈ D.site a, D.point a t ∈ P)
    (hn : ∀ a ∈ D.strips, ∀ t∈D.site a, ∀ u∈D.site a, ∀ v∈D.site a, t≠u → t≠v → u≠v →
      ¬ Collinear ℝ ({D.point a t,D.point a u,D.point a v}: Set X))
    (hb : ∀ i ∈ P, ∀ j ∈ P,
      (∀ x ∈ D.carrier, dist i x = dist j x) ∨
      (∀ W : Finset X, (∀ x∈W, x∈D.carrier ∧ dist i x = dist j x) → W.card ≤ e)) :
    ∑ a ∈ D.strips, (D.site a).card ≤ 64*D.strips.card+192*K*(2*e)*h^3 := by
  classical
  let : LinearOrder X := linearOrderOfSTO WellOrderingRel
  let w (x i:X) := dist i x
  let S := insert 0 (distanceSet P)
  refine Kinetic.palette_arc_count D.strips (fun a => (D.site a).card) P S (fun a t => w (D.point a (D.time a t))) hh hk ?_ h3 ?_ ?_ ?_
  · exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 48 (card_insert_le _ _))) hp
  · intro a ha t ht i hi
    have hx := hs a ha _ (D.time_mem ht)
    by_cases he : i = D.point a (D.time a t)
    · simp [w,S,he]
    · apply mem_insert_of_mem
      exact mem_image.mpr ⟨(i,D.point a (D.time a t)),mem_offDiag.mpr ⟨hi,hx,he⟩,rfl⟩
  · intro a ha; exact D.queries_le_two hd P a S (hn a ha)
  · intro i hi j hj
    rcases hb i hi j hj with h|h
    · have H a (ha : a∈D.strips) t (ht : t < (D.site a).card) : w (D.point a (D.time a t)) i = w (D.point a (D.time a t)) j :=
        h _ ⟨a,ha,_,D.inside a ha (D.time_mem ht),rfl⟩
      refine le_trans (show ∑ a ∈ D.strips, Kinetic.flips _ _ j i = 0 from ?_).le (Nat.zero_le _)
      apply sum_eq_zero; intro a ha
      apply card_eq_zero.mpr; apply filter_eq_empty_iff.mpr
      intro t ht he
      have h₁ := mem_range.mp ht
      exact he (by simp [Kinetic.before,H a ha t (by omega),H a ha (t+1) (by omega)])
    · exact D.sum_flips_le w i j e (fun a ha k _ => by dsimp only [w]; fun_prop (disch := exact hc a ha)) h
private lemma scale_choice {s n:ℕ} (hlarge : 128^3*12^6 ≤ n) (hs : s^3 ≤ 8*n^2) :
    ∃ h:ℕ, 12≤h ∧ n≤(64*128^3)*h^6 ∧ 48*s*h^2 ≤ n ∧ h^3 ≤ n ∧ h^3 ≤ Nat.sqrt n := by
  let h := Nat.findGreatest (fun t:ℕ => 128^3*t^6 ≤ n) (n+1)
  have ht : 12 ≤ n+1 := by norm_num at hlarge; omega
  have H : 12 ≤ h := Nat.le_findGreatest ht hlarge
  have Hh : 128^3*h^6 ≤ n := Nat.findGreatest_spec (P := fun t:ℕ => 128^3*t^6 ≤ n) ht hlarge
  have hn : h^6 ≤ n := by norm_num at Hh; omega
  have hle : h ≤ n := le_trans (show h≤h^6 by simpa only [pow_one] using pow_le_pow_right' (by omega : 1≤h) (by decide : 1≤6)) hn
  have Hlt : n < 128^3*(h+1)^6 := lt_of_not_ge (Nat.findGreatest_is_greatest (P := fun t:ℕ => 128^3*t^6 ≤ n) (Nat.lt_succ_self h) (Nat.succ_le_succ hle))
  have HK : n≤(64*128^3)*h^6 := calc
    n ≤ 128^3*(h+1)^6 := Hlt.le
    _ ≤ 128^3*(2*h)^6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = _ := by ring
  have Hb : (48*s*h^2)^3 ≤ n^3 := calc
    _ ≤ s^3*(128^3 * h^6)/8 := by
      rw [Nat.le_div_iff_mul_le (by decide)]
      calc _ = (48^3*8)*(s^3*h^6) := by ring
           _ ≤ 128^3*(s^3*h^6) := Nat.mul_le_mul_right _ (by decide)
           _ = _ := by ring
    _ ≤ (8*n^2)*n/8 := by gcongr
    _ = _ := by rw [Nat.mul_assoc,Nat.mul_div_cancel_left _ (by decide)]; ring
  exact ⟨h,H,HK,(Nat.pow_le_pow_iff_left (by decide : 3≠0)).mp Hb, (pow_le_pow_right' (by omega : 1≤h) (by decide : 3≤6)).trans hn,
    Nat.le_sqrt'.mpr (by rw [← pow_mul]; exact hn)⟩
theorem dist_arcs (hd : Module.finrank ℝ X ≤ 3) (P : Finset X) {e : ℕ}
    (hs₀ : (distinctDistances P)^3 ≤ P.card^2)
    (hc : ∀ a ∈ D.strips, ContinuousOn (D.point a) (D.domain a))
    (hs : ∀ a ∈ D.strips, ∀ t ∈ D.site a, D.point a t ∈ P)
    (hn : ∀ a ∈ D.strips, ∀ t∈D.site a, ∀ u∈D.site a, ∀ v∈D.site a, t≠u → t≠v → u≠v →
      ¬ Collinear ℝ ({D.point a t,D.point a u,D.point a v}: Set X))
    (hb : ∀ i ∈ P, ∀ j ∈ P,
      (∀ x ∈ D.carrier, dist i x = dist j x) ∨
      (∀ W : Finset X, (∀ x∈W, x∈D.carrier ∧ dist i x = dist j x) → W.card ≤ e)) :
    ∑ a ∈ D.strips, (D.site a).card ≤ 64*D.strips.card+10^13*(1+e*Nat.sqrt P.card) := by
  by_cases hl : 128^3*12^6 ≤ P.card
  · have Hs : (distinctDistances P+1)^3 ≤ 8*P.card^2 := by
      by_cases h0 : distinctDistances P = 0
      · simp only [h0,zero_add,one_pow]; norm_num at hl; nlinarith
      · calc
          _ ≤ (2*distinctDistances P)^3 := Nat.pow_le_pow_left (by omega) _
          _ = 8*(distinctDistances P)^3 := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ hs₀
    obtain ⟨h,hh,HK,Hs',h3,h3'⟩ := scale_choice hl Hs
    apply (D.dist_arcs_scaled hd P hh HK Hs' h3 hc hs hn hb).trans
    grw [h3']; ring_nf; omega
  · have hc := D.mass_le P hs; norm_num at hl ⊢; omega
end Arcs
end Erdos1083.CurvePalette
end File_CurvePalette

section File_GenericFiberPrimes
/-  # Persistence of isolated components in a geometric generic fiber -/
namespace Erdos1083.GenericFiber
noncomputable section
variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
def StrictOnPrimes (f : R →+* A) : Prop :=
  ∀ {p q : Ideal A}, p.IsPrime → q.IsPrime → p < q → p.comap f < q.comap f
theorem StrictOnPrimes.comp {f : R →+* A} {g : A →+* B}
    (hg : StrictOnPrimes g) (hf : StrictOnPrimes f) : StrictOnPrimes (g.comp f) := by
  intro p q hp hq hlt
  have : p.IsPrime := hp
  have : q.IsPrime := hq
  simpa only [Ideal.comap_comap] using hf (p := p.comap g) (q := q.comap g)
    (Ideal.IsPrime.comap g) (Ideal.IsPrime.comap g) (hg hp hq hlt)
theorem strictOnPrimes_of_integral [Algebra R A] [Algebra.IsIntegral R A] :
    StrictOnPrimes (algebraMap R A) := by
  intro p q hp _ hlt
  have : p.IsPrime := hp
  exact Ideal.IsIntegral.comap_lt_comap hlt
theorem strictOnPrimes_of_localization (M : Submonoid R) [Algebra R A] [IsLocalization M A] :
    StrictOnPrimes (algebraMap R A) := by
  intro p q _ _ hlt
  exact lt_of_le_not_ge (Ideal.comap_mono hlt.le)
    (fun h ↦ hlt.not_ge ((IsLocalization.under_le_under_iff M A).mp h))
theorem StrictOnPrimes.mem_minimalPrimes_map {f : R →+* A} (hf : StrictOnPrimes f)
    {I : Ideal R} {Q : Ideal A} (hQ : Q.IsPrime) (h : Q.comap f ∈ I.minimalPrimes) :
    Q ∈ (I.map f).minimalPrimes := by
  refine ⟨⟨hQ, Ideal.map_le_iff_le_comap.mpr h.le⟩, ?_⟩
  rintro J ⟨hJ,hIJ⟩ hj
  by_contra hq
  have hlt := hf hJ hQ (lt_of_le_not_ge hj hq)
  have : J.IsPrime := hJ
  exact hlt.not_ge (h.2 ⟨Ideal.IsPrime.comap f, Ideal.map_le_iff_le_comap.mp hIJ⟩ hlt.le)
open MvPolynomial
attribute [local instance] MvPolynomial.algebraMvPolynomial
theorem strictOnPrimes_polynomial_generic {σ : Type*} (M : Submonoid R)
    [Algebra R A] [IsLocalization M A] [Algebra A B] [Algebra.IsIntegral A B] :
    StrictOnPrimes (map (σ := σ) ((algebraMap A B).comp (algebraMap R A))) := by
  have hloc : StrictOnPrimes (algebraMap (MvPolynomial σ R) (MvPolynomial σ A)) :=
    strictOnPrimes_of_localization (M.map C)
  have hgin : StrictOnPrimes (algebraMap (MvPolynomial σ A) (MvPolynomial σ B)) :=
    strictOnPrimes_of_integral
  have he : (algebraMap (MvPolynomial σ A) (MvPolynomial σ B)).comp
      (algebraMap (MvPolynomial σ R) (MvPolynomial σ A)) =
      map (σ := σ) ((algebraMap A B).comp (algebraMap R A)) := by
    apply RingHom.ext; intro p
    simp only [RingHom.comp_apply, MvPolynomial.algebraMap_def, MvPolynomial.map_map]
  rw [← he]
  intro p q hp hq hpq
  exact StrictOnPrimes.comp hgin hloc hp hq hpq
section Conjugates
variable {σ F L Ω : Type*} [Field F] [Field L] [Field Ω] [Algebra F L] [Algebra F Ω]
end Conjugates
end
end Erdos1083.GenericFiber
end File_GenericFiberPrimes

section File_GenericSlice
/-  # Polynomial charts on a geometric generic fiber -/
noncomputable section
namespace Erdos1083.GenericFiber
open Module MvPolynomial
section Basis
variable {K E ι τ : Type*} [Field K] [AddCommGroup E] [Module K E]
def basisForm (b : Basis ι K E) : E →ₗ[K] MvPolynomial ι K := b.constr K X
@[simp] theorem basisForm_apply_basis (b : Basis ι K E) (j : ι) :
    basisForm b (b j) = X j := b.constr_basis ..
theorem basisForm_eq_sum [Fintype ι] (b : Basis ι K E) (x : E) :
    basisForm b x = ∑ j, b.repr x j • X j := by
  conv_lhs => rw [← b.sum_repr x]
  simp only [map_sum, map_smul, basisForm_apply_basis]
def basisChange (b : Basis ι K E) (c : Basis τ K E) :
    MvPolynomial ι K →ₐ[K] MvPolynomial τ K := aeval (basisForm c ∘ b)
@[simp] theorem basisChange_X (b : Basis ι K E) (c : Basis τ K E) (i : ι) :
    basisChange b c (X i) = basisForm c (b i) := aeval_X ..
@[simp] theorem basisChange_form (b : Basis ι K E) (c : Basis τ K E) (v : E) :
    basisChange b c (basisForm b v) = basisForm c v := by
  have H : (basisChange b c).toLinearMap.comp (basisForm b) = basisForm c := by
    apply b.ext
    intro j
    simp
  exact LinearMap.congr_fun H v
private theorem basisChange_comp (b : Basis ι K E) (c : Basis τ K E) :
    (basisChange b c).comp (basisChange c b) = AlgHom.id K _ := by
  ext j
  simp
def basisEquiv (b : Basis ι K E) (c : Basis τ K E) : MvPolynomial ι K ≃ₐ[K] MvPolynomial τ K :=
  AlgEquiv.ofAlgHom (basisChange b c) (basisChange c b) (basisChange_comp b c) (basisChange_comp c b)
@[simp] theorem basisEquiv_form (b : Basis ι K E) (c : Basis τ K E) (v : E) :
    basisEquiv b c (basisForm b v) = basisForm c v := basisChange_form b c v
end Basis
section Rows
variable {K A σ ι : Type*} [Field K] [CommRing A] [Algebra K A]
theorem independent_rows [Fintype σ] (c : ι → σ → K) (x : σ → A)
    (hx : AlgebraicIndependent K (fun j ↦ ∑ i, c j i • x i)) : LinearIndependent K c :=
  LinearIndependent.of_comp (Fintype.linearCombination K x) hx.linearIndependent
@[simp] theorem sumExtend_inl (c : ι → σ → K) (hc : LinearIndependent K c) (i : ι) :
    Basis.sumExtend hc (.inl i) = c i := by
  simp [Basis.sumExtend]
  rfl
theorem finite_hidden_index [Finite σ] (c : ι → σ → K) (hc : LinearIndependent K c) :
    Finite (Basis.sumExtendIndex hc) := by
  have := Module.Finite.finite_basis (Basis.sumExtend hc)
  exact Finite.of_injective (Sum.inr : _ → ι ⊕ _) Sum.inr_injective
theorem card_complement [Fintype σ] [Fintype ι] {τ : Type*} [Fintype τ]
    (b : Basis (ι ⊕ τ) K (σ → K)) : Fintype.card σ = Fintype.card ι + Fintype.card τ := by
  simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum] using Module.finrank_eq_card_basis b
abbrev rowForm [Finite σ] : (σ → K) →ₗ[K] MvPolynomial σ K := basisForm (Pi.basisFun K σ)
theorem rowForm_eq_sum [Fintype σ] (u : σ → K) : rowForm u = ∑ i, u i • X i := by
  simp [rowForm, basisForm_eq_sum]
theorem rowForm_degree [Fintype σ] (u : σ → K) : (rowForm u).totalDegree ≤ 1 := by
  rw [rowForm_eq_sum]
  apply (totalDegree_finsetSum _ _).trans
  exact Finset.sup_le fun i _ ↦ (totalDegree_smul_le _ _).trans_eq (totalDegree_X _)
end Rows
section Slice
variable {K Ω σ ι τ : Type*} [Field K] [Field Ω] [Algebra K Ω] [Finite σ]
variable (b : Basis (ι ⊕ τ) K (σ → K))
variable (β : MvPolynomial ι K →ₐ[K] Ω)
def iterEquiv : MvPolynomial σ K ≃ₐ[K] MvPolynomial τ (MvPolynomial ι K) :=
  ((basisEquiv (Pi.basisFun K σ) b).trans (renameEquiv K (Equiv.sumComm ι τ))).trans
    (sumAlgEquiv K τ ι)
theorem iterEquiv_inl (j : ι) : iterEquiv b (rowForm (b (.inl j))) = C (X j) := by
  simp [iterEquiv, rowForm]
theorem iterEquiv_inr (j : τ) : iterEquiv b (rowForm (b (.inr j))) = X j := by
  simp [iterEquiv, rowForm]
def chart : MvPolynomial σ K →ₐ[K] MvPolynomial τ Ω :=
  (mapAlgHom β).comp (iterEquiv b).toAlgHom
@[simp] theorem chart_visible (j : ι) : chart b β (rowForm (b (.inl j))) = C (β (X j)) := by
  simp [chart, iterEquiv_inl, mapAlgHom_apply]
@[simp] theorem chart_hidden (j : τ) : chart b β (rowForm (b (.inr j))) = X j := by
  simp [chart, iterEquiv_inr, mapAlgHom_apply]
theorem chart_rowForm_degree [Fintype ι] [Fintype τ] (v : σ → K) :
    (chart b β (rowForm v)).totalDegree ≤ 1 := by
  rw [← b.sum_repr v]
  simp only [map_sum, map_smul]
  apply (totalDegree_finsetSum _ _).trans
  apply Finset.sup_le
  intro i _
  apply (totalDegree_smul_le _ _).trans
  cases i <;> simp
theorem chart_X_degree [Fintype ι] [Fintype τ] (i : σ) :
    (chart b β (X i)).totalDegree ≤ 1 := by
  have h := chart_rowForm_degree b β (Pi.basisFun K σ i)
  simpa only [rowForm, basisForm_apply_basis] using h
theorem totalDegree_algHom_le {K Ω σ τ : Type*} [Field K] [Field Ω] [Algebra K Ω]
    (H : MvPolynomial σ K →ₐ[K] MvPolynomial τ Ω) (hh : ∀ i, (H (X i)).totalDegree ≤ 1)
    (p : MvPolynomial σ K) : (H p).totalDegree ≤ p.totalDegree := by
  classical
  have hm (a : σ →₀ ℕ) (k : K) : (H (monomial a k)).totalDegree ≤ a.sum (fun _ n ↦ n) := by
    rw [monomial_eq, map_mul, ← algebraMap_eq, H.commutes, MvPolynomial.algebraMap_apply]
    apply (totalDegree_mul _ _).trans
    simp only [totalDegree_C, zero_add, Finsupp.prod, map_prod, map_pow]
    apply (totalDegree_finsetProd _ _).trans
    exact Finset.sum_le_sum fun i _ ↦ (totalDegree_pow _ _).trans <| by simpa [Nat.mul_comm] using Nat.mul_le_mul_left (a i) (hh i)
  conv_lhs => rw [as_sum p, map_sum]
  exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm' ↦ (hm m _).trans (le_totalDegree hm'))
theorem chart_degree [Fintype ι] [Fintype τ] (p : MvPolynomial σ K) :
    (chart b β p).totalDegree ≤ p.totalDegree := totalDegree_algHom_le _ (chart_X_degree b β) p
def rowValue (x : σ → Ω) (v : σ → K) := aeval x (rowForm v)
theorem rowValue_eq_sum [Fintype σ] (x : σ → Ω) (v : σ → K) :
    rowValue x v = ∑ i, v i • x i := by simp [rowValue, rowForm_eq_sum]
def fiberPoint (x : σ → Ω) : τ → Ω := fun j ↦ rowValue x (b (.inr j))
theorem eval_chart_eq (x : σ → Ω) (hx : ∀ j, rowValue x (b (.inl j)) = β (X j)) :
    ((aeval (fiberPoint b x) : MvPolynomial τ Ω →ₐ[Ω] Ω).restrictScalars K).comp (chart b β) =
      aeval x := by
  let g := ((aeval (fiberPoint b x) : MvPolynomial τ Ω →ₐ[Ω] Ω).restrictScalars K).comp (chart b β)
  have H : g.toLinearMap.comp rowForm = (aeval x).toLinearMap.comp rowForm := by
    apply b.ext
    rintro (j|j)
    · simpa [g, rowValue] using (hx j).symm
    · simp [g, fiberPoint, rowValue]
  ext i
  simpa [rowForm, g] using LinearMap.congr_fun H (Pi.basisFun K σ i)
theorem fiberPoint_injectiveOn : Set.InjOn (fiberPoint (Ω := Ω) b)
    {x | ∀ j, rowValue x (b (.inl j)) = β (X j)} := by
  intro x hx y hy he
  have H : aeval (R := K) x = aeval y := by rw [← eval_chart_eq b β x hx, ← eval_chart_eq b β y hy, he]
  funext i
  simpa using DFunLike.congr_fun H (X i)
theorem comap_chart_point (x : σ → Ω) (hx : ∀ j, rowValue x (b (.inl j)) = β (X j)) :
    (vanishingIdeal Ω {fiberPoint b x}).comap (chart b β).toRingHom =
      RingHom.ker (aeval x : MvPolynomial σ K →ₐ[K] Ω).toRingHom := by
  have h := eval_chart_eq b β x hx
  ext q
  rw [Ideal.mem_comap, mem_vanishingIdeal_singleton_iff, RingHom.mem_ker]
  exact iff_of_eq (congrArg (· = 0) (DFunLike.congr_fun h q))
theorem strictOnPrimes_of_surjective {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (hf : Function.Surjective f) : StrictOnPrimes f := by
  intro p q _ _ hlt
  exact lt_of_le_of_ne (Ideal.comap_mono hlt.le)
    (fun h ↦ hlt.ne (Ideal.comap_injective_of_surjective f hf h))
theorem chart_strictOnPrimes (h : StrictOnPrimes (map (σ := τ) β.toRingHom)) :
    StrictOnPrimes (chart b β).toRingHom :=
  StrictOnPrimes.comp h (strictOnPrimes_of_surjective _ (iterEquiv b).surjective)
theorem genericChart_point_minimalPrime (F : Type*) [Field F] [Algebra (MvPolynomial ι K) F]
    [IsFractionRing (MvPolynomial ι K) F] [Algebra F Ω] [Algebra.IsIntegral F Ω]
    (hβ : β.toRingHom = (algebraMap F Ω).comp (algebraMap (MvPolynomial ι K) F))
    (x : σ → Ω) (hx : ∀ j, rowValue x (b (.inl j)) = β (X j))
    {I : Ideal (MvPolynomial σ K)}
    (hI : RingHom.ker (aeval x : MvPolynomial σ K →ₐ[K] Ω).toRingHom ∈ I.minimalPrimes) :
    vanishingIdeal Ω {fiberPoint b x} ∈ (I.map (chart b β).toRingHom).minimalPrimes := by
  apply StrictOnPrimes.mem_minimalPrimes_map (chart_strictOnPrimes b β ?_) inferInstance
  · rwa [comap_chart_point b β x hx]
  · rw [hβ]
    exact strictOnPrimes_polynomial_generic (nonZeroDivisors (MvPolynomial ι K))
def rationalBaseMap {F G ι K : Type*} [Field K] [Field F] [Field G] [Algebra K F]
    [Algebra (MvPolynomial ι K) F] [IsScalarTower K (MvPolynomial ι K) F]
    [Algebra K G] [Algebra F G] [IsScalarTower K F G] : MvPolynomial ι K →ₐ[K] G :=
  (IsScalarTower.toAlgHom K F G).comp (IsScalarTower.toAlgHom K (MvPolynomial ι K) F)
@[simp] theorem rationalBaseMap_toRingHom {F G ι K : Type*} [Field K] [Field F] [Field G]
    [Algebra K F] [Algebra (MvPolynomial ι K) F] [IsScalarTower K (MvPolynomial ι K) F]
    [Algebra K G] [Algebra F G] [IsScalarTower K F G] :
    (rationalBaseMap (K := K) (F := F) (G := G) (ι := ι)).toRingHom =
      (algebraMap F G).comp (algebraMap (MvPolynomial ι K) F) := rfl
end Slice
end Erdos1083.GenericFiber
end
end File_GenericSlice

section File_FiberJet31
/-  # Generic-fiber multiplicity from bounded-degree interpolation -/
open MvPolynomial
namespace Erdos1083.FiberRank
noncomputable section
variable {K L A W σ τ ι : Type*} [Field K] [Field L] [Algebra K L]
  [CommRing A] [Algebra K A] [AddCommGroup W] [Module K W] [Module L W] [IsScalarTower K L W]
variable {V : Type*} [AddCommGroup V] [Module K V]
theorem choose_slice_lower_filtered [Finite σ] [Fintype ι] [Fintype τ]
    (φ : MvPolynomial σ K →ₗ[K] V) (J : MvPolynomial σ K →ₗ[K] W)
    (b : τ → MvPolynomial σ K) (hb : ∀ j, (b j).totalDegree ≤ 1)
    (u : τ → L) (hu : AlgebraicIndependent K u)
    (hcomm : ∀ j x, J (b j * x) = u j • J x)
    (v : ι → MvPolynomial σ K) (s t : ℕ) (hv : ∀ i, (v i).totalDegree ≤ s)
    (hi : LinearIndependent L (fun i => J (v i)))
    (hker : ∀ f : MvPolynomial σ K, f.totalDegree ≤ s + t → φ f = 0 → J f = 0) :
    Fintype.card ι * (Fintype.card τ + t).choose t ≤
      Module.finrank K ((restrictTotalDegree σ K (s+t)).map φ) := by
  classical
  let F : (ι → restrictTotalDegree τ K t) →ₗ[K] MvPolynomial σ K :=
    { toFun := fun p => ∑ i, aeval b (p i).1 * v i
      map_add' := by intro p q; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intro c p; simp [Finset.smul_sum] }
  have hd (p : ι → restrictTotalDegree τ K t) : (F p).totalDegree ≤ s+t := by
    apply totalDegree_finsetSum_le
    intro i _
    have h1 := (subst_totalDegree_le b hb (p i).1).trans ((mem_restrictTotalDegree _ _ _).mp (p i).2)
    exact (totalDegree_mul _ _).trans ((Nat.add_le_add h1 (hv i)).trans_eq <| Nat.add_comm _ _)
  let G := (φ.comp F).codRestrict ((restrictTotalDegree σ K (s+t)).map φ)
    (fun p => ⟨F p, (mem_restrictTotalDegree _ _ _).mpr (hd p), rfl⟩)
  have hG : Function.Injective G := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro p hp
    have hj := hker _ (hd p) (congrArg Subtype.val hp)
    change J (∑ i, aeval b (p i).1 * v i) = 0 at hj
    have hJ (f : MvPolynomial τ K) (x) : J (aeval b f * x) = aeval u f • J x :=
      eval_with_base (AlgHom.id K _) J b u hcomm _ _
    simp only [map_sum, hJ] at hj
    funext i
    apply Subtype.ext
    change (p i).1 = 0
    exact (algebraicIndependent_iff_injective_aeval.mp hu) <|
      (Fintype.linearIndependent_iff.mp hi _ hj i).trans (map_zero (aeval u)).symm
  simpa only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    finrank_restrictTotalDegree] using LinearMap.finrank_le_finrank_of_injective hG
variable {ν : Type*}
theorem exists_monomial_frame [FiniteDimensional L W] (Q : MvPolynomial ν L →ₗ[L] W)
    (s : ℕ) (hs : ∀ w, ∃ f : MvPolynomial ν L, f.totalDegree ≤ s ∧ Q f = w) :
    ∃ e : Fin (Module.finrank L W) → ν →₀ ℕ,
      (∀ i, (e i).sum (fun _ a => a) ≤ s) ∧
      LinearIndependent L (fun i => Q (monomial (e i) 1)) := by
  classical
  let S : Set W := {w | ∃ m : ν →₀ ℕ, m.sum (fun _ a => a) ≤ s ∧ Q (monomial m 1) = w}
  have hS : Submodule.span L S = ⊤ := by
    apply top_unique
    intro w _
    obtain ⟨f, hf, rfl⟩ := hs w
    rw [as_sum f, map_sum]
    apply Submodule.sum_mem
    intro m hm
    have h1 : Q (monomial m 1) ∈ Submodule.span L S :=
      Submodule.subset_span ⟨m, (le_totalDegree hm).trans hf, rfl⟩
    simpa only [← map_smul, smul_monomial, smul_eq_mul, mul_one] using
      (Submodule.span L S).smul_mem (coeff m f) h1
  obtain ⟨w, hw, _, hi⟩ := Submodule.exists_fun_fin_finrank_span_eq L S
  have hcard : Module.finrank L (Submodule.span L S) = Module.finrank L W := by
    rw [hS, finrank_top]
  let g := finCongr hcard.symm
  choose e he hev using fun i => hw (g i)
  refine ⟨e, he, ?_⟩
  simp_rw [hev]
  exact hi.comp _ g.injective
theorem choose_of_fiber [Finite σ] [Fintype τ] [FiniteDimensional L W]
    (φ : MvPolynomial σ K →ₗ[K] V)
    (chart : MvPolynomial σ K →ₐ[K] MvPolynomial ν L) (Q : MvPolynomial ν L →ₗ[L] W)
    (b : τ → MvPolynomial σ K) (hb : ∀ j, (b j).totalDegree ≤ 1)
    (u : τ → L) (hu : AlgebraicIndependent K u) (hbu : ∀ j, chart (b j) = C (u j))
    (y : ν → MvPolynomial σ K) (hy : ∀ j, (y j).totalDegree ≤ 1) (hxy : ∀ j, chart (y j) = X j)
    (s t : ℕ) (hs : ∀ w, ∃ f : MvPolynomial ν L, f.totalDegree ≤ s ∧ Q f = w)
    (hker : ∀ f : MvPolynomial σ K, f.totalDegree ≤ s+t → φ f = 0 → Q (chart f) = 0) :
    Module.finrank L W * (Fintype.card τ + t).choose t ≤
      Module.finrank K ((restrictTotalDegree σ K (s+t)).map φ) := by
  classical
  let J := (Q.restrictScalars K).comp chart.toLinearMap
  obtain ⟨e, he, hi⟩ := exists_monomial_frame Q s hs
  let v := fun i => aeval y (monomial (e i) (1 : K))
  have hX (i) : chart (v i) = monomial (e i) 1 := by
    dsimp only [v]
    simp only [aeval_monomial, map_one, one_mul, Finsupp.prod, map_prod, map_pow, hxy]
    rw [monomial_eq, C_1, one_mul]
    rfl
  have hJX : LinearIndependent L (fun i => J (v i)) := by
    change LinearIndependent L (fun i => Q (chart (v i)))
    simpa only [hX] using hi
  have hJb (j x) : J (b j * x) = u j • J x := by
    change Q (chart (b j * x)) = u j • Q (chart x)
    rw [map_mul, hbu, C_mul', map_smul]
  have hv (i) : (v i).totalDegree ≤ s :=
    (subst_totalDegree_le y hy _).trans ((totalDegree_monomial_le _ _).trans (he i))
  simpa only [Fintype.card_fin] using
    choose_slice_lower_filtered φ J b hb u hu hJb v s t hv hJX hker
noncomputable def firstDeriv (x d : ν → L) : MvPolynomial ν L →ₗ[L] L :=
  (aeval x).toLinearMap.comp (mkDerivation L (fun j => C (d j))).toLinearMap
@[simp] theorem firstDeriv_X (x d : ν → L) (j : ν) : firstDeriv x d (X j) = d j := by
  simp [firstDeriv]
@[simp] theorem firstDeriv_C (x d : ν → L) (c : L) : firstDeriv x d (C c) = 0 := by
  change aeval x ((mkDerivation L _ : Derivation L (MvPolynomial ν L) (MvPolynomial ν L))
    (algebraMap L (MvPolynomial ν L) c)) = 0
  simp
@[simp] theorem firstDeriv_mul (x d : ν → L) (f g : MvPolynomial ν L) :
    firstDeriv x d (f*g) = (aeval x f) * firstDeriv x d g + (aeval x g) * firstDeriv x d f := by
  simp [firstDeriv, Derivation.leibniz, smul_eq_mul]
private lemma firstDeriv_sq (x d : ν → L) (f : MvPolynomial ν L) :
    firstDeriv x d (f^2) = 2 * (aeval x f) * firstDeriv x d f := by
  rw [pow_two, firstDeriv_mul]
  ring
noncomputable def jetMap (x d : ι → ν → L) : MvPolynomial ν L →ₗ[L] ((ι → L) × (ι → L)) :=
  (LinearMap.pi fun i => (aeval (x i)).toLinearMap).prod (LinearMap.pi fun i => firstDeriv (x i) (d i))
theorem jetMap_surjective_bounded [Fintype ι] (x d : ι → ν → L) (hd : ∀ i, ∃ j, d i j ≠ 0)
    (s : ℕ) (δ : ι → MvPolynomial ν L) (hdeg : ∀ i, (δ i).totalDegree ≤ s)
    (hself : ∀ i, aeval (x i) (δ i) = 1) (hother : ∀ i j, i ≠ j → aeval (x j) (δ i) = 0)
    (w : (ι → L) × (ι → L)) :
    ∃ f : MvPolynomial ν L, f.totalDegree ≤ 2*s+1 ∧ jetMap x d f = w := by
  classical
  choose k hk using hd
  let γ (i) := (w.2 i - 2 * w.1 i * firstDeriv (x i) (d i) (δ i)) / d i (k i)
  let g (i) : MvPolynomial ν L := C (w.1 i) + C (γ i) * (X (k i) - C (x i (k i)))
  have hg (i) : (g i).totalDegree ≤ 1 := by
    apply (totalDegree_add _ _).trans
    apply max_le
    · simp
    · apply (totalDegree_mul _ _).trans
      simpa using (totalDegree_sub_C_le (X (R := L) (k i)) (x i (k i))).trans_eq (totalDegree_X _)
  have hg0 (i) : aeval (x i) (g i) = w.1 i := by simp [g]
  have hg1 (i) : firstDeriv (x i) (d i) (g i) = γ i * d i (k i) := by simp [g]
  refine ⟨∑ i, (δ i)^2 * g i, totalDegree_finsetSum_le (fun i _ => ?_), ?_⟩
  · exact (totalDegree_mul _ _).trans <| Nat.add_le_add
      ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2 (hdeg i))) (hg i)
  apply Prod.ext <;> funext j
  · change aeval (x j) (∑ i, (δ i)^2 * g i) = w.1 j
    simp only [map_sum, map_mul, map_pow]
    rw [Fintype.sum_eq_single j, hself, hg0]
    · ring
    · intro i hij
      simp [hother _ _ hij]
  · change firstDeriv (x j) (d j) (∑ i, (δ i)^2 * g i) = w.2 j
    simp only [map_sum, firstDeriv_mul, map_pow, firstDeriv_sq]
    rw [Fintype.sum_eq_single j, hself, hg0, hg1]
    · dsimp [γ]
      field_simp [hk]
      ring
    · intro i hij
      simp [hother _ _ hij]
noncomputable def fiberEval (x : ι → ν → L) : MvPolynomial ν L →ₗ[L] (ι → L) :=
  LinearMap.pi fun i => (aeval (x i)).toLinearMap
private theorem fiberEval_surjective_bounded [Fintype ι] (x : ι → ν → L) (s : ℕ)
    (δ : ι → MvPolynomial ν L) (hdeg : ∀ i, (δ i).totalDegree ≤ s)
    (hself : ∀ i, aeval (x i) (δ i) = 1) (hother : ∀ i j, i ≠ j → aeval (x j) (δ i) = 0)
    (w : ι → L) : ∃ f : MvPolynomial ν L, f.totalDegree ≤ s ∧ fiberEval x f = w := by
  classical
  refine ⟨∑ i, C (w i) * δ i, totalDegree_finsetSum_le (fun i _ => ?_), ?_⟩
  · exact (totalDegree_mul _ _).trans (by simpa using hdeg i)
  · funext j
    change aeval (x j) (∑ i, C (w i) * δ i) = w j
    simp only [map_sum, map_mul, aeval_C]
    change ∑ i, w i * aeval (x j) (δ i) = w j
    rw [Fintype.sum_eq_single j, hself, mul_one]
    intro i hij
    simp [hother _ _ hij]
theorem choose_of_separators [Finite σ] [Fintype τ] [Fintype ι]
    (φ : MvPolynomial σ K →ₗ[K] V) (chart : MvPolynomial σ K →ₐ[K] MvPolynomial ν L)
    (b : τ → MvPolynomial σ K) (hb : ∀ j, (b j).totalDegree ≤ 1)
    (u : τ → L) (hu : AlgebraicIndependent K u) (hbu : ∀ j, chart (b j) = C (u j))
    (y : ν → MvPolynomial σ K) (hy : ∀ j, (y j).totalDegree ≤ 1) (hxy : ∀ j, chart (y j) = X j)
    (x : ι → ν → L) (s t : ℕ) (δ : ι → MvPolynomial ν L) (hdeg : ∀ i, (δ i).totalDegree ≤ s)
    (hself : ∀ i, aeval (x i) (δ i) = 1) (hother : ∀ i j, i ≠ j → aeval (x j) (δ i) = 0)
    (hker : ∀ f : MvPolynomial σ K, f.totalDegree ≤ s+t → φ f = 0 → ∀ i, aeval (x i) (chart f) = 0) :
    Fintype.card ι * (Fintype.card τ + t).choose t ≤
      Module.finrank K ((restrictTotalDegree σ K (s+t)).map φ) := by
  simpa only [Module.finrank_pi] using choose_of_fiber φ chart (fiberEval x) b hb u hu hbu y hy hxy s t
    (fiberEval_surjective_bounded x s δ hdeg hself hother) (fun f hf h => funext (hker f hf h))
theorem choose_of_firstJets [Finite σ] [Fintype τ] [Fintype ι]
    (φ : MvPolynomial σ K →ₗ[K] V) (chart : MvPolynomial σ K →ₐ[K] MvPolynomial ν L)
    (b : τ → MvPolynomial σ K) (hb : ∀ j, (b j).totalDegree ≤ 1)
    (u : τ → L) (hu : AlgebraicIndependent K u) (hbu : ∀ j, chart (b j) = C (u j))
    (y : ν → MvPolynomial σ K) (hy : ∀ j, (y j).totalDegree ≤ 1) (hxy : ∀ j, chart (y j) = X j)
    (x d : ι → ν → L) (hd : ∀ i, ∃ j, d i j ≠ 0)
    (s t : ℕ) (δ : ι → MvPolynomial ν L) (hdeg : ∀ i, (δ i).totalDegree ≤ s)
    (hself : ∀ i, aeval (x i) (δ i) = 1) (hother : ∀ i j, i ≠ j → aeval (x j) (δ i) = 0)
    (hker : ∀ f : MvPolynomial σ K, f.totalDegree ≤ (2*s+1)+t → φ f = 0 →
      ∀ i, aeval (x i) (chart f) = 0 ∧ firstDeriv (x i) (d i) (chart f) = 0) :
    2 * Fintype.card ι * (Fintype.card τ + t).choose t ≤
      Module.finrank K ((restrictTotalDegree σ K ((2*s+1)+t)).map φ) := by
  have hz (f : MvPolynomial σ K) (hf : f.totalDegree ≤ (2*s+1)+t) (h : φ f = 0) :
      jetMap x d (chart f) = 0 := by
    apply Prod.ext
    · funext i
      change aeval (x i) (chart f) = 0
      exact (hker f hf h i).1
    · funext i
      change firstDeriv (x i) (d i) (chart f) = 0
      exact (hker f hf h i).2
  have hh := choose_of_fiber φ chart (jetMap x d) b hb u hu hbu y hy hxy (2*s+1) t
    (jetMap_surjective_bounded x d hd s δ hdeg hself hother) hz
  simpa only [Module.finrank_prod, Module.finrank_pi, two_mul] using hh
private lemma add_pow_succ_le (x y : ℕ) : ∀ k : ℕ,
    (x+y)^(k+1) ≤ x^(k+1) + (k+1)*y*(x+y)^k
  | 0 => by simp
  | k+1 => by
    have h₁ := Nat.mul_le_mul_right x (add_pow_succ_le x y k)
    have h₂ := Nat.mul_le_mul_left (((k+1)*y)*(x+y)^k) (Nat.le_add_right x y)
    calc
      (x+y)^(k+1+1) = (x+y)^(k+1)*x + (x+y)^(k+1)*y := by ring
      _ ≤ (x^(k+1)+(k+1)*y*(x+y)^k)*x + (x+y)^(k+1)*y := Nat.add_le_add_right h₁ _
      _ ≤ x^(k+1+1) + (k+1)*y*(x+y)^(k+1) + (x+y)^(k+1)*y := by
        have he : x^(k+1)*x = x^(k+1+1) := (pow_succ _ _).symm
        rw [add_mul, he]
        exact Nat.add_le_add_right (Nat.add_le_add_left (by simpa only [pow_succ, ← mul_assoc] using h₂) _) _
      _ = _ := by ring
theorem choose_five_fourths (k s t : ℕ) (h : 5*k*(s+k) ≤ t) :
    4*(k+(s+t)).choose (s+t) ≤ 5*(k+t).choose t := by
  have hratio : 4 * (s+t+k)^k ≤ 5 * t^k := by
    cases k with
    | zero => simp
    | succ k =>
      let y := s+(k+1)
      have hy : 5*(k+1)*y ≤ t+y := h.trans (Nat.le_add_right _ _)
      have h₁ := Nat.mul_le_mul_left 5 (add_pow_succ_le t y k)
      have h₂ := Nat.mul_le_mul_right ((t+y)^k) hy
      have he : (t+y) * (t+y)^k = (t+y)^(k+1) := (pow_succ' _ _).symm
      have hs : s+t+(k+1) = t+y := by dsimp [y]; omega
      rw [hs]
      rw [he] at h₂
      nlinarith only [h₁, h₂]
  have hlow : t^k ≤ (t+1).ascFactorial k :=
    (Nat.pow_le_pow_left (t.le_succ) _).trans (Nat.pow_succ_le_ascFactorial _ _)
  have hhigh := Nat.ascFactorial_le_pow_add (s+t) k
  have hsub : 4*(s+t+1).ascFactorial k ≤ 5*(t+1).ascFactorial k :=
    ((Nat.mul_le_mul_left 4 hhigh).trans hratio).trans (Nat.mul_le_mul_left _ hlow)
  rw [Nat.ascFactorial_eq_factorial_mul_choose, Nat.ascFactorial_eq_factorial_mul_choose] at hsub
  have he (n : ℕ) : (n+k).choose k = (k+n).choose n := by
    rw [Nat.add_comm n k, Nat.choose_symm_add]
  rw [he, he, mul_left_comm 4, mul_left_comm 5] at hsub
  exact Nat.le_of_mul_le_mul_left hsub (Nat.factorial_pos _)
theorem four_alternatives_le (k s t p q : ℕ) (ht : 5*k*(s+k) ≤ t)
    (hupper : (p+q)*(k+t).choose t ≤ p*(k+(s+t)).choose (s+t)) : 4*q ≤ p := by
  have h1 := Nat.mul_le_mul_left 4 hupper
  have h2 := Nat.mul_le_mul_left p (choose_five_fourths k s t ht)
  have h3 : (4*(p+q))*(k+t).choose t ≤ (5*p)*(k+t).choose t := by
    nlinarith only [h1, h2]
  have hpos : 0 < (k+t).choose t := Nat.choose_pos (Nat.le_add_left _ _)
  have := Nat.le_of_mul_le_mul_right h3 hpos
  omega
theorem exists_firstJet_witness [Finite σ] [Fintype τ] [Fintype ι] [Nonempty ι]
    (φ : MvPolynomial σ K →ₗ[K] V) (chart : MvPolynomial σ K →ₐ[K] MvPolynomial ν L)
    (b : τ → MvPolynomial σ K) (hb : ∀ j, (b j).totalDegree ≤ 1)
    (u : τ → L) (hu : AlgebraicIndependent K u) (hbu : ∀ j, chart (b j) = C (u j))
    (y : ν → MvPolynomial σ K) (hy : ∀ j, (y j).totalDegree ≤ 1) (hxy : ∀ j, chart (y j) = X j)
    (x d : ι → ν → L) (hd : ∀ i, ∃ j, d i j ≠ 0)
    (s t : ℕ) (δ : ι → MvPolynomial ν L) (hdeg : ∀ i, (δ i).totalDegree ≤ s)
    (hself : ∀ i, aeval (x i) (δ i) = 1) (hother : ∀ i j, i ≠ j → aeval (x j) (δ i) = 0)
    (hval : ∀ f : MvPolynomial σ K, φ f = 0 → ∀ i, aeval (x i) (chart f) = 0)
    (ht : 5 * Fintype.card τ * (2*s+1+Fintype.card τ) ≤ t)
    (hupper : Module.finrank K ((restrictTotalDegree σ K ((2*s+1)+t)).map φ) ≤
      Fintype.card ι * (Fintype.card τ + ((2*s+1)+t)).choose ((2*s+1)+t)) :
    ∃ f : MvPolynomial σ K, f.totalDegree ≤ (2*s+1)+t ∧ φ f = 0 ∧
      ∃ i, firstDeriv (x i) (d i) (chart f) ≠ 0 := by
  classical
  by_contra! hn
  have hL := choose_of_firstJets φ chart b hb u hu hbu y hy hxy x d hd s t δ hdeg hself hother
    (fun f hf h i => ⟨hval f h i, hn f hf h i⟩)
  have hq := four_alternatives_le (Fintype.card τ) (2*s+1) t (Fintype.card ι) (Fintype.card ι) ht
    (by simpa only [two_mul] using hL.trans hupper)
  have := Fintype.card_pos (α := ι)
  omega
end
end Erdos1083.FiberRank
end File_FiberJet31

section File_GenericVertical
/-  # Vertical derivatives on a fiber chart -/
noncomputable section
namespace Erdos1083.GenericFiber
open Module MvPolynomial
variable {K Ω σ vis hid : Type*} [Field K] [Field Ω] [Algebra K Ω]
section Naturality
variable {L : Type*} [Field L] [Algebra K L]
theorem map_rowValue [Finite σ] (e : L →ₐ[K] Ω) (x : σ → L) (w : σ → K) :
    e (rowValue x w) = rowValue (e ∘ x) w :=
  comp_aeval_apply x e (rowForm w)
theorem map_jet [Fintype σ] (e : L →ₐ[K] Ω) (x u : σ → L) (p : MvPolynomial σ K) :
    e (∑ i, u i * aeval x (pderiv i p)) = ∑ i, e (u i) * aeval (e ∘ x) (pderiv i p) := by
  simp only [map_sum, map_mul, comp_aeval_apply, Function.comp_def]
end Naturality
theorem jet_rowForm [Fintype σ] (x u : σ → Ω) (w : σ → K) :
    ∑ i, u i * aeval x (pderiv i (rowForm w)) = rowValue u w := by
  classical
  have hw (i : σ) : pderiv i (rowForm w) = C (w i) := by
    simp [rowForm_eq_sum, Pi.single_apply, smul_ite, C_eq_smul_one]
  simp only [hw, aeval_C, rowValue_eq_sum, Algebra.smul_def, mul_comm (u _)]
theorem exists_fiberPoint_ne_zero [Finite σ] (b : Basis (vis ⊕ hid) K (σ → K))
    (u : σ → Ω) (hne : u ≠ 0) (hu : ∀ j, rowValue u (b (.inl j)) = 0) :
    ∃ j, fiberPoint b u j ≠ 0 := by
  classical
  by_contra! h
  have H : (aeval u).toLinearMap.comp rowForm = (0 : (σ → K) →ₗ[K] Ω) := by
    apply b.ext
    rintro (j | j)
    · exact hu j
    · exact h j
  apply hne
  funext i
  simpa only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, rowForm, basisForm_apply_basis,
    aeval_X, LinearMap.zero_apply, Pi.zero_apply] using LinearMap.congr_fun H (Pi.basisFun K σ i)
private theorem firstDeriv_chart_rowForm [Finite σ] (b : Basis (vis ⊕ hid) K (σ → K))
    (β : MvPolynomial vis K →ₐ[K] Ω) (x u : σ → Ω)
    (hu : ∀ j, rowValue u (b (.inl j)) = 0) (w : σ → K) :
    FiberRank.firstDeriv (fiberPoint b x) (fiberPoint b u) (chart b β (rowForm w)) =
      rowValue u w := by
  let D := (FiberRank.firstDeriv (fiberPoint b x) (fiberPoint b u)).restrictScalars K
  have H : (D.comp (chart b β).toLinearMap).comp rowForm = (aeval u).toLinearMap.comp rowForm := by
    apply b.ext
    rintro (j | j)
    · simpa [D, rowValue] using (hu j).symm
    · simp [D, fiberPoint, rowValue]
  exact LinearMap.congr_fun H w
theorem firstDeriv_chart [Fintype σ] (b : Basis (vis ⊕ hid) K (σ → K))
    (β : MvPolynomial vis K →ₐ[K] Ω) (x u : σ → Ω)
    (hx : ∀ j, rowValue x (b (.inl j)) = β (X j))
    (hu : ∀ j, rowValue u (b (.inl j)) = 0) (p : MvPolynomial σ K) :
    FiberRank.firstDeriv (fiberPoint b x) (fiberPoint b u) (chart b β p) =
      ∑ i, u i * aeval x (pderiv i p) := by
  have hX (i : σ) := (firstDeriv_chart_rowForm b β x u hu (Pi.basisFun K σ i)).trans
    (jet_rowForm x u (Pi.basisFun K σ i)).symm
  simp only [rowForm, basisForm_apply_basis] at hX
  have he (q : MvPolynomial σ K) : aeval (fiberPoint b x) (chart b β q) = aeval x q :=
    DFunLike.congr_fun (eval_chart_eq b β x hx) q
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [← algebraMap_eq, (chart b β).commutes, MvPolynomial.algebraMap_apply,
      FiberRank.firstDeriv_C]
    simp
  | add p q hp hq => simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p j hp =>
    simp only [map_mul, FiberRank.firstDeriv_mul, he, hX, hp, pderiv_mul, map_add,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
end Erdos1083.GenericFiber
end
end File_GenericVertical

section File_FiberAmbient31
/-  # Generic-fiber conormal witnesses in the ambient coordinates -/
namespace Erdos1083.FiberRank
open MvPolynomial
noncomputable section
variable {K E L V σ ν τ ι : Type*} [Field K] [Field L] [Algebra K L]
  [Field E] [Algebra K E] [AddCommGroup V] [Module K V]
def dotGrad [Fintype σ] (x d : σ → L) (f : MvPolynomial σ K) : L :=
  ∑ i, d i * aeval x (pderiv i f)
end
end Erdos1083.FiberRank
end File_FiberAmbient31

