import Submission.E713.ConcentratedCounts

/-! # A dense core and star supply within one neighborhood -/
namespace E713.Pack.Conc
open SimpleGraph Finset Fan Gadget
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- A symmetric relation in a small set, with linear minimum degree and high codegree. -/
structure Pool (G : SimpleGraph V) (R K D M : ℕ) where
  S : Finset V
  F : V → V → Prop
  symm : ∀ {x y}, F x y → F y x
  small : S.card ≤ K*R
  nonempty : S.Nonempty
  degree : ∀ x ∈ S, R ≤ D*(S.filter (F x)).card
  weight : ∀ x ∈ S, ∀ y ∈ S, F x y → M ≤ w G x y

noncomputable def restricted (P : Finset (V × V)) (T : Finset V) :=
  P.filter fun p => p.1 ∈ T ∧ p.2 ∈ T

omit [Fintype V] in
private theorem erase_loss {P : Finset (V × V)} (hs : ∀ p ∈ P, p.swap ∈ P)
    (T : Finset V) (x : V) :
    (restricted P T).card ≤ (restricted P (T.erase x)).card + 2*(T.filter fun y => (x,y) ∈ P).card := by
  let U := T.filter fun y => (x,y) ∈ P
  have sub : restricted P T ⊆ restricted P (T.erase x) ∪ ({x} ×ˢ U ∪ U ×ˢ {x}) := by
    rintro ⟨a,b⟩ hp; obtain ⟨h,ha,hb⟩ := mem_filter.mp hp
    by_cases he : a = x
    · subst a; exact mem_union_right _ (mem_union_left _ (mem_product.mpr ⟨mem_singleton_self _,mem_filter.mpr ⟨hb,h⟩⟩))
    by_cases he' : b = x
    · subst b; exact mem_union_right _ (mem_union_right _ (mem_product.mpr ⟨mem_filter.mpr ⟨ha,hs _ h⟩,mem_singleton_self _⟩))
    exact mem_union_left _ (mem_filter.mpr ⟨h,mem_erase.mpr ⟨he,ha⟩,mem_erase.mpr ⟨he',hb⟩⟩)
  apply (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left ((card_union_le ..).trans ?_) _))
  simp [U,two_mul]

/-- Minimize the number of vertices among sets with positive excess, charging at
most two oriented pairs per neighbor when deleting a vertex. -/
theorem pool_of_heavy {R K C M : ℕ} (win : Window G R K) (hR : 0 < R)
    (cl : Clusters G) {a : V} (ha : a ∈ cl.marks) (hm : R^2 ≤ 2*C*(heavyAt cl M a).card) :
    ∃ P : Pool G R K (2*((2*C+1)*(K+1))) M, ∀ x y, P.F x y → M ≤ (cert cl (x,y)).card := by
  let pairs := heavyAt cl M a
  let S := N G a
  let A := (2*C+1)*(K+1)
  have all : restricted pairs S = pairs := by
    apply filter_true_of_mem; intro p hp
    obtain ⟨_,hx,hy,_⟩ := cl.good a ha p (mem_filter.mp hp).1
    exact ⟨(G.mem_neighborFinset ..).mpr hx,(G.mem_neighborFinset ..).mpr hy⟩
  have hs : ∀ p ∈ pairs, p.swap ∈ pairs := by
    intro p hp; obtain ⟨h,hw⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨cl.symm a p h,cert_swap cl p ▸ hw⟩
  have hS : S.card ≤ K*R := win.max_deg a
  let good := S.powerset.filter fun T => R*T.card < A*(restricted pairs T).card
  have hg : S ∈ good := by
    refine mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,?_⟩; rw [all]
    change R^2 ≤ 2*C*pairs.card at hm
    dsimp [A]; nlinarith only [Nat.mul_le_mul_left R hS,Nat.mul_le_mul_right (K+1) hm,sq_pos_of_pos hR]
  obtain ⟨T,hT,minT⟩ := exists_min_image good card ⟨S,hg⟩
  obtain ⟨hsub,ht⟩ := mem_filter.mp hT
  have deg (x : V) (hx : x ∈ T) : R ≤ (2*A)*(T.filter fun y => (x,y) ∈ pairs).card := by
    by_contra! h
    have hl := erase_loss hs T x
    have he := card_erase_add_one hx
    have hnew : T.erase x ∈ good := by
      apply mem_filter.mpr; refine ⟨mem_powerset.mpr ((erase_subset ..).trans (mem_powerset.mp hsub)),?_⟩
      nlinarith only [ht,Nat.mul_le_mul_left A hl,h,congrArg (R*·) he]
    have := minT _ hnew; omega
  have ne : T.Nonempty := by
    by_contra! h; simp [h,restricted] at ht
  let P : Pool G R K (2*A) M :=
    { S := T, F := fun x y => (x,y) ∈ pairs, symm := fun h => hs _ h,
      small := (card_le_card (mem_powerset.mp hsub)).trans hS, nonempty := ne, degree := fun x hx => by
        convert deg x hx using 1
        exact congrArg (fun X : Finset V => 2*A*X.card) (by ext y; simp),
      weight := fun x _ y _ h => (show M ≤ (cert cl (x,y)).card from (mem_filter.mp h).2).trans (card_le_card (cert_common cl _)) }
  exact ⟨P,fun _ _ h => (mem_filter.mp h).2⟩

/-- All two-paths between two specified sets, counted by their middle vertex. -/
private theorem paths (W S : Finset V) :
    (∑ x ∈ W, ∑ y ∈ S, w G x y) =
      ∑ z, (W.filter (G.Adj z)).card * (S.filter (G.Adj z)).card := by
  let i (z x : V) : ℕ := if G.Adj z x then 1 else 0
  have hx (x y : V) : w G x y = ∑ z, i z x * i z y := by
    have eqn : common G x y = univ.filter fun z => G.Adj z x ∧ G.Adj z y := by ext z; simp [adj_comm]
    change (common G x y).card = _; rw [eqn,card_filter]
    apply sum_congr rfl; intro z _; by_cases h : G.Adj z x <;> by_cases h' : G.Adj z y <;> simp [i,h,h']
  simp_rw [hx, sum_comm (s := S) (t := univ)]
  rw [sum_comm]; apply sum_congr rfl; intro z _
  simp only [card_filter, sum_mul, mul_sum,i]
  exact sum_comm

private theorem volume {R K : ℕ} (win : Window G R K) (S : Finset V) :
    (∑ z, (S.filter (G.Adj z)).card) ≤ S.card*(K*R) := by
  calc
    _ = ∑ p ∈ S, (univ.filter fun z => G.Adj z p).card := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj
    _ ≤ ∑ _ ∈ S, K*R := by
      apply sum_le_sum; intro p _
      have h : (univ.filter fun z => G.Adj z p) = N G p := by ext z; simp [adj_comm]
      rw [h]; exact win.max_deg p
    _ = _ := by simp

/-- If `R ≤ B |W|`, sufficiently large constant multiplicity forces a center
outside `Z` with `m` neighbors in `W` *also* outside `Z`. -/
theorem star_supply {R K D M B m t : ℕ} (win : Window G R K) (P : Pool G R K D M)
    (hR : 0 < R) (hM : B*D*(m+2*t)*K^2 < M)
    {W : Finset V} (sub : W ⊆ P.S) (size : R ≤ B*W.card) (Z : Finset V) (ht : Z.card ≤ t) :
    ∃ z ∉ Z, ∃ T ⊆ W, T.card = m ∧ (∀ x ∈ T, G.Adj z x) ∧ Disjoint T Z := by
  let d (A : Finset V) (z : V) := (A.filter (G.Adj z)).card
  have lo (x : V) (hx : x ∈ W) : R*M ≤ D*∑ y ∈ P.S, w G x y := by
    let U := P.S.filter (P.F x)
    have s : U.card*M ≤ ∑ y ∈ U, w G x y := by
      simpa using sum_le_sum (s := U) (fun y hy => P.weight x (sub hx) y (mem_filter.mp hy).1 (mem_filter.mp hy).2)
    have d := Nat.mul_le_mul_right M (P.degree x (sub hx))
    exact (by simpa only [Nat.mul_assoc,U] using d : R*M ≤ D*(U.card*M)) |>.trans
      (Nat.mul_le_mul_left D (s.trans (sum_le_sum_of_subset (filter_subset ..))))
  have lower : W.card*(R*M) ≤ D*∑ z, d W z*d P.S z := by
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id,← mul_sum,paths,d] using sum_le_sum lo
  suffices ex : ∃ z ∉ Z, m+t ≤ d W z by
    obtain ⟨z,hz,hh⟩ := ex
    have room : m ≤ ((W.filter (G.Adj z)) \ Z).card := by
      have h := card_le_card_sdiff_add_card (s := W.filter (G.Adj z)) (t := Z); unfold d at hh; omega
    obtain ⟨T,hT,sz⟩ := exists_subset_card_eq room
    exact ⟨z,hz,T,fun x hx => (mem_filter.mp (mem_sdiff.mp (hT hx)).1).1,sz,
      fun x hx => (mem_filter.mp (mem_sdiff.mp (hT hx)).1).2,disjoint_left.mpr fun _ hx => (mem_sdiff.mp (hT hx)).2⟩
  by_contra! no
  have ub (z : V) : d W z*d P.S z ≤ (m+t)*d P.S z + (if z ∈ Z then (K*R)^2 else 0) := by
    by_cases hz : z ∈ Z
    · rw [if_pos hz]; refine (Nat.mul_le_mul ((card_filter_le ..).trans ((card_le_card sub).trans P.small)) ((card_filter_le ..).trans P.small)).trans ?_
      rw [← sq]; omega
    · rw [if_neg hz,add_zero]; exact Nat.mul_le_mul_right _ (no z hz).le
  have upper : (∑ z, d W z*d P.S z) ≤ (m+2*t)*(K*R)^2 := calc
    _ ≤ _ := sum_le_sum fun z _ => ub z
    _ = (m+t)*(∑ z, d P.S z) + Z.card*(K*R)^2 := by
      rw [sum_add_distrib,← mul_sum,← sum_filter]; simp
    _ ≤ _ := by
      have v := (volume win P.S).trans (Nat.mul_le_mul_right _ P.small)
      change (∑ z, d P.S z) ≤ _ at v
      nlinarith only [Nat.mul_le_mul_left (m+t) v,Nat.mul_le_mul_right ((K*R)^2) ht]
  have bot := Nat.mul_le_mul_right (R*M) size
  have mid := Nat.mul_le_mul_left B lower
  have top := Nat.mul_le_mul_left (B*D) upper
  nlinarith only [bot,mid,top,Nat.mul_lt_mul_of_pos_right hM (sq_pos_of_pos hR)]

end E713.Pack.Conc
