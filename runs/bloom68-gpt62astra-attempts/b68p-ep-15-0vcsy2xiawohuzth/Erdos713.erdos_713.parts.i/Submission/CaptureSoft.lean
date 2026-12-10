import Submission.CaptureHigh

/-! # Test 2b: dispersed soft diagonals in an ordinary trimmed host -/
namespace E713.Capture
open Finset Function SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {Γ G : SimpleGraph V}

/-- An ordered square with diagonal pairs `(x,y)` and `(b,c)`; softness is always
measured in `G`, including when all four edges are required in a smaller graph. -/
structure SoftSq (Γ G : SimpleGraph V) (a : ℕ) (x y b c : V) : Prop where
  xy : x ≠ y
  bc : b ≠ c
  bx : Γ.Adj b x
  by' : Γ.Adj b y
  cx : Γ.Adj c x
  cy : Γ.Adj c y
  light : cg G x y ≤ a
  light' : cg G b c ≤ a

def Diag (Γ G : SimpleGraph V) (a : ℕ) (x y : V) := ∃ b c, SoftSq Γ G a x y b c
lemma diag_swap {a : ℕ} {x y : V} : Diag Γ G a x y → Diag Γ G a y x := by
  rintro ⟨b,c,h⟩; exact ⟨b,c,h.xy.symm,h.bc,h.by',h.bx,h.cy,h.cx,(cg_swap G x y) ▸ h.light,h.light'⟩

abbrev around (Γ : SimpleGraph V) (T : Finset V) := T.biUnion (N Γ)
lemma around_bound {M : ℕ} (deg : ∀ v, (N Γ v).card ≤ M) (T : Finset V) :
    (around Γ T).card ≤ T.card*M := card_biUnion_le_card_mul _ _ _ (fun i _ => deg i)

/-- Count *distinct ordered diagonals*. Once an adjacent position is hit there are at
most `M` choices for the other endpoint; a hit at the opposite block costs `a²`. -/
private lemma soft_fan [Nonempty V] {a M : ℕ} (sub : Γ ≤ G) (deg : ∀ v, (N Γ v).card ≤ M)
    (S Z T : Finset V) (many : Z.card*Fintype.card V + 2*T.card*Fintype.card V + T.card*M^2 +
        Fintype.card V*4000*M + Fintype.card V*10*(2*M+a^2) < (pairs (Diag Γ G a) S univ).card) :
    ∃ b : Fan → V, Injective b ∧ (∀ q, b q ∉ T) ∧ FanEdges Γ b ∧
      ∀ s, 4000 ≤ (nbrs Γ (S \ Z) (b (terminal s))).card := by
  let U := S \ Z
  let big (b : V) := 4000 ≤ (nbrs Γ U b).card
  by_contra fail
  have hit (b : V) : ∃ K : Finset V, K.card ≤ 10 ∧ (b ∉ T → big b → ∀ c x y, big c → SoftSq Γ G a x y b c →
      c ∈ T ∪ K ∨ x ∈ T ∪ K ∨ y ∈ T ∪ K) := by
    by_contra! h
    have hn := h ∅ (by simp); obtain ⟨nb,hb,_⟩ := hn
    apply fail; apply fan_of_branches T b nb big hb
    intro K hK; obtain ⟨_,_,c,x,y,hc,sq,nc,nx,ny⟩ := h K hK
    exact branch_of_square (big := big) _ ⟨nc,nx,ny⟩ hc sq.xy ⟨sq.bx,sq.cx,sq.by',sq.cy⟩
  choose K hK hhit using hit
  let opp (b c : V) := if cg G b c ≤ a then common G b c ×ˢ common G b c else ∅
  let catchB (b : V) := K b ×ˢ N Γ b ∪ N Γ b ×ˢ K b ∪ (K b).biUnion (opp b)
  let small (b : V) := if big b then ∅ else nbrs Γ U b ×ˢ N Γ b
  let mid := T.biUnion (fun b => N Γ b ×ˢ N Γ b)
  let ends := Z ×ˢ (univ : Finset V) ∪ T ×ˢ univ ∪ univ ×ˢ T
  have cov : pairs (Diag Γ G a) S univ ⊆ ends ∪ mid ∪ univ.biUnion small ∪ univ.biUnion catchB := by
    rintro ⟨x,y⟩ h
    obtain ⟨⟨hx,_⟩,b,c,q⟩ := (show (x ∈ S ∧ y ∈ (univ : Finset V)) ∧ Diag Γ G a x y by simpa only [pairs,mem_filter,mem_product] using h)
    simp only [mem_union,ends,mem_product,mem_univ,true_and,and_true]
    by_cases xz : x ∈ Z; · tauto
    by_cases xt : x ∈ T; · tauto
    by_cases yt : y ∈ T; · tauto
    have xu : x ∈ U := mem_sdiff.mpr ⟨hx,xz⟩
    have hm (v) (hv : v ∈ T) (ex : Γ.Adj v x) (ey : Γ.Adj v y) : (x,y) ∈ mid :=
      mem_biUnion.mpr ⟨_,hv,mem_product.mpr ⟨memN.mpr ex,memN.mpr ey⟩⟩
    by_cases bt : b ∈ T; · have := hm b bt q.bx q.by'; tauto
    by_cases ct : c ∈ T; · have := hm c ct q.cx q.cy; tauto
    have hs (v) (hv : ¬ big v) (ex : Γ.Adj v x) (ey : Γ.Adj v y) : (x,y) ∈ univ.biUnion small :=
      mem_biUnion.mpr ⟨_,mem_univ v,by simpa [small,hv,nbrs,row,xu] using And.intro ex ey⟩
    by_cases bb : big b; swap; · have := hs b bb q.bx q.by'; tauto
    by_cases cb : big c; swap; · have := hs c cb q.cx q.cy; tauto
    right; apply mem_biUnion.mpr; refine ⟨b,mem_univ _,?_⟩
    have hh := hhit b bt bb c x y cb q
    simp only [mem_union,ct,xt,yt,false_or] at hh
    rcases hh with hc|hxy|hxy
    · apply mem_union_right; apply mem_biUnion.mpr; refine ⟨c,hc,?_⟩
      simp [opp,q.light',sub q.bx,sub q.cx,sub q.by',sub q.cy]
    · exact mem_union_left _ (mem_union_left _ (mem_product.mpr ⟨hxy,memN.mpr q.by'⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_product.mpr ⟨memN.mpr q.bx,hxy⟩))
  have ho (b c : V) : (opp b c).card ≤ a^2 := by
    dsimp only [opp]; split_ifs with h
    · simpa [card_product,common_card,sq] using Nat.mul_le_mul h h
    · simp
  have cb (b : V) : (catchB b).card ≤ 10*(2*M+a^2) := calc
    _ ≤ ((K b ×ˢ N Γ b).card + (N Γ b ×ˢ K b).card) + (K b).card*a^2 :=
      (card_union_le ..).trans (Nat.add_le_add (card_union_le ..) (card_biUnion_le_card_mul _ _ _ (fun c _ => ho b c)))
    _ ≤ _ := by simp only [card_product]; nlinarith [Nat.mul_le_mul (hK b) (deg b),Nat.mul_le_mul_right (a^2) (hK b)]
  have sm (b : V) : (small b).card ≤ 4000*M := by
    dsimp [small]; split_ifs with h
    · simp
    · rw [card_product]; exact Nat.mul_le_mul (le_of_not_ge h) (deg b)
  have ec : ends.card ≤ Z.card*Fintype.card V + 2*T.card*Fintype.card V := by
    apply ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _)).trans
    simp only [card_product,card_univ]; linarith
  have mc : mid.card ≤ T.card*M^2 := card_biUnion_le_card_mul _ _ _ (fun b _ => by simpa [sq] using Nat.mul_le_mul (deg b) (deg b))
  have bd := (card_le_card cov).trans ((card_union_le ..).trans (Nat.add_le_add ((card_union_le ..).trans
    (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add ec mc)) (card_biUnion_le_card_mul _ _ _ (fun b _ => sm b))))
    (card_biUnion_le_card_mul _ _ _ (fun b _ => cb b))))
  simp only [card_univ,← mul_assoc] at bd; omega

/-- Finite dispersed-diagonal test. `D` bounds `Δ²/n`, and `a` is the absolute soft
codegree cutoff. The error is `O_{d,D}(n(1+Δ+a²))`. -/
abbrev softConst (d D : ℕ) := (2*d*(8*d)^8+1)*(10000+10000*(128*d*(D+1))+1000*D)

set_option maxHeartbeats 1200000 in
/-- Placement of all central squares and matching edges under the dispersed test. -/
theorem dispersedCentral {a d D M : ℕ} (sub : Γ ≤ G) (deg : ∀ v, (N Γ v).card ≤ M)
    (trim : M^2 ≤ D*Fintype.card V) (size : 128*(d+1) ≤ Fintype.card V)
    (density : (Fintype.card V)^2 ≤ d*(pairs (Diag Γ G a) univ univ).card)
    (scale : softConst d D * (1+M+a^2) < Fintype.card V) : Nonempty (Central Γ) := by
  let n := Fintype.card V
  have npos : 0 < n := by dsimp [n]; omega
  let : Nonempty V := Fintype.card_pos_iff.mp npos
  let R := Diag Γ G a
  obtain ⟨U,_,rows,du⟩ := dense_rows (R := R) (fun _ _ => diag_swap) univ (by simpa [R] using density)
  simp only [card_univ] at rows du
  let w (x : V) := (row R univ x).card
  have lower : n^2 ≤ 2*d*∑ x ∈ U, w x := du.trans (Nat.mul_le_mul_left _ (by
    rw [card_pairs]; apply sum_le_sum; intro x _; exact card_le_card (filter_subset_filter _ (subset_univ _))))
  have pos : 0 < ∑ x ∈ U, w x := by by_contra! h; rw [Nat.eq_zero_of_le_zero h,mul_zero] at lower; exact (Nat.not_lt_of_ge lower) (Nat.pow_pos npos)
  let L := 128*d*(D+1)
  let far (v : V) := univ.filter (fun x => L < cg Γ v x)
  let bad (F : Finset V) := F ∪ F.biUnion far
  have markov (v : V) : L*(far v).card ≤ M^2 := calc
    _ = ∑ _x ∈ far v, L := by simp [mul_comm]
    _ ≤ ∑ x ∈ far v, cg Γ v x := sum_le_sum fun x hx => le_of_lt (mem_filter.mp hx).2
    _ ≤ ∑ x, cg Γ v x := sum_le_sum_of_subset (subset_univ _)
    _ = ∑ b ∈ N Γ v, (N Γ b).card := by
      have hh (x : V) : cg Γ v x = ∑ b ∈ N Γ v, if Γ.Adj b x then 1 else 0 := by
        rw [sum_boole,← common_card]; congr 1; ext b; simp [Γ.adj_comm]
      simp_rw [hh]; rw [sum_comm]; apply sum_congr rfl; intro b _; rw [sum_boole]; apply congrArg Finset.card; ext; simp
    _ ≤ _ := (sum_le_sum (s := N Γ v) (fun b _ => deg b)).trans (by simpa [sq] using Nat.mul_le_mul_right M (deg v))
  have fbd (v : V) : 128*d*(far v).card ≤ n := by
    have le := (markov v).trans trim
    change 128*d*(D+1)*(far v).card ≤ D*n at le
    exact Nat.le_of_mul_le_mul_left (c := D+1) (by nlinarith only [le]) (by omega)
  obtain ⟨t,S,hS,_,sep,hr,score⟩ := sampleAnchors univ U R w (8*d) bad pos (by simpa using npos) (by
    intro F hF x hx
    have z := (card_union_le F (F.biUnion far)).trans (Nat.add_le_add_left card_biUnion_le _)
    have z' := Nat.mul_le_mul_left (128*d) z
    rw [mul_add,mul_sum] at z'
    have sb := sum_le_sum (s := F) fun y _ => fbd y
    simp only [sum_const,nsmul_eq_mul] at sb
    have sub : row R univ x \ bad F ⊆ row R (univ \ bad F) x := by intro y hy; simp only [row,mem_sdiff,mem_filter,mem_univ,true_and] at hy ⊢; tauto
    have bd := (card_le_card_sdiff_add_card (s := row R univ x) (t := bad F)).trans (Nat.add_le_add_right (card_le_card sub) _)
    have rr := rows x hx
    change 128*(d+1) ≤ n at size; change n ≤ 4*d*(row R univ x).card at rr
    rw [card_univ]; change n ≤ _
    change 128*d*(bad F).card ≤ _ at z'
    nlinarith only [rr,z',sb,Nat.mul_le_mul_left (4*d) bd,Nat.mul_le_mul_right n hF,Nat.mul_le_mul_left (128*d) hF,size])
    (fun _ => subset_union_left) (fun x y => cg Γ x y ≤ L) (fun x y h => (cg_swap Γ x y) ▸ h) (by
      intro F x hn y hy; by_contra! h; apply hn; apply mem_union_right; apply mem_biUnion.mpr
      exact ⟨y,hy,mem_filter.mpr ⟨mem_univ _,(cg_swap Γ x y) ▸ h⟩⟩)
  have denseS : n^2 ≤ 2*d*(8*d)^8*(pairs R S univ).card := by rw [card_pairs,mul_assoc (2*d)]; exact lower.trans (Nat.mul_le_mul_left _ score)
  let co (ij : Ln × Ln) := if ij.1 = ij.2 then ∅ else common Γ (t ij.1) (t ij.2)
  let both := univ.biUnion co
  have coBound : both.card ≤ 64*L := by
    apply (card_biUnion_le_card_mul _ _ L ?_).trans_eq (by simp [Ln])
    intro ij _; dsimp [co]; split_ifs with h; · simp
    exact sep _ _ h
  let AN := around Γ (univ.image t)
  have hAN : AN.card ≤ 8*M := (around_bound deg _).trans (Nat.mul_le_mul_right _ (card_image_le.trans (by simp [Ln])))
  apply central_of_patches t
  intro p T hT
  let X := T ∪ AN
  let Z := X ∪ around Γ T ∪ around Γ both
  have hX : X.card ≤ 300+8*M := (card_union_le ..).trans (Nat.add_le_add hT hAN)
  have hZ : Z.card ≤ 300+8*M+300*M+64*L*M := (card_union_le ..).trans (Nat.add_le_add ((card_union_le ..).trans
    (Nat.add_le_add hX ((around_bound deg _).trans (Nat.mul_le_mul_right _ hT)))) ((around_bound deg _).trans (Nat.mul_le_mul_right _ coBound)))
  have many : Z.card*n + 2*X.card*n + X.card*M^2 + n*4000*M + n*10*(2*M+a^2) < (pairs R S univ).card := by
    by_contra! h
    let C := 10000+10000*L+1000*D
    have bd : (pairs R S univ).card ≤ C*(1+M+a^2)*n := by
      dsimp only [C]; change M^2 ≤ D*n at trim
      have le := Nat.mul_le_mul hX trim
      apply h.trans
      calc _ ≤ (300+8*M+300*M+64*L*M)*n + 2*(300+8*M)*n + (300+8*M)*(D*n) + n*4000*M + n*10*(2*M+a^2) := by gcongr
           _ ≤ _ := by ring_nf; omega
    have upper := denseS.trans (Nat.mul_le_mul_left _ bd)
    rw [sq,← mul_assoc (2*d*(8*d)^8)] at upper
    have := Nat.le_of_mul_le_mul_right upper npos
    change (2*d*(8*d)^8+1)*C*(1+M+a^2) < n at scale
    exact (Nat.not_lt_of_ge this) (calc
      _ ≤ (2*d*(8*d)^8+1)*C*(1+M+a^2) := by rw [← mul_assoc]; gcongr; omega
      _ < n := scale)
  obtain ⟨b,bi,bt,fan,big⟩ := soft_fan sub deg S Z X many
  obtain ⟨s,si,hs⟩ := freshLabels (I := Ln) (univ.image b) (fun l => nbrs Γ (S \ Z) (b (terminal (pslot p l)))) (by
    intro l; have h : (univ.image b).card ≤ 10 := card_image_le.trans (by simp [Fan]); have := big (pslot p l); simp [Ln]; omega)
  have bs (l q) : s l ≠ b q := fun e => (hs l).2 (e ▸ mem_image_of_mem _ (mem_univ q))
  have inS (l) := (mem_sdiff.mp (mem_filter.mp (hs l).1).1).1
  have out (l) := notMem_union.mp (mem_sdiff.mp (mem_filter.mp (hs l).1).1).2
  have ex (l) := notMem_union.mp (notMem_union.mp (out l).1).1
  have an {l : Ln} {y} (h : Γ.Adj (t l) y) : y ∈ AN := mem_biUnion.mpr ⟨_,mem_image_of_mem _ (mem_univ l),memN.mpr h⟩
  have two (l : Ln) : ∃ f : Fin 2 → V, Injective f ∧ ∀ i, Γ.Adj (t l) (f i) ∧ Γ.Adj (s l) (f i) := by
    obtain ⟨v,z,h⟩ := hr _ (inS l) l
    refine ⟨![v,z],?_,?_⟩
    · intro i j e; fin_cases i <;> fin_cases j <;> simp_all [h.bc,h.bc.symm]
    · intro i; fin_cases i <;> simp [h.bx.symm,h.by'.symm,h.cx.symm,h.cy.symm]
  choose w wi we using two
  have inj : Injective (uncurry w) := by
    rintro ⟨l,i⟩ ⟨k,j⟩ e; change w l i = w k j at e
    by_cases lk : l = k
    · subst k; simp [wi l e]
    · apply False.elim; apply (out l).2; apply mem_biUnion.mpr; refine ⟨w l i,?_,memN.mpr (we l i).2.symm⟩
      apply mem_biUnion.mpr; refine ⟨(l,k),mem_univ _,?_⟩; simp [co,lk,(we l i).1,e ▸ (we k j).1]
  exact patch_of_parts b s (uncurry w) bi si inj bs
    (fun ⟨l,i⟩ q e => (notMem_union.mp (bt q)).2 (e ▸ an (we l i).1))
    (fun ⟨l,i⟩ k e => (ex k).2 (e ▸ an (we l i).1)) (fun q => (notMem_union.mp (bt q)).1) (fun l => (ex l).1)
    (fun ⟨l,i⟩ hn => (notMem_union.mp (out l).1).2 (mem_biUnion.mpr ⟨_,hn,memN.mpr (we l i).2.symm⟩))
    fan (fun l => (mem_filter.mp (hs l).1).2) we

/-- The dispersed-soft-diagonal embedding test, with ambient codegrees and ambient pins. -/
theorem dispersed {a d D M : ℕ} (ready : PinReady Γ G) (deg : ∀ v, (N Γ v).card ≤ M)
    (trim : M^2 ≤ D*Fintype.card V) (size : 128*(d+1) ≤ Fintype.card V)
    (density : (Fintype.card V)^2 ≤ d*(pairs (Diag Γ G a) univ univ).card)
    (scale : softConst d D * (1+M+a^2) < Fintype.card V) : Nonempty (H.Copy G) := by
  obtain ⟨c⟩ := dispersedCentral ready.sub deg trim size density scale
  exact pinExtension ready c

end
end E713.Capture
