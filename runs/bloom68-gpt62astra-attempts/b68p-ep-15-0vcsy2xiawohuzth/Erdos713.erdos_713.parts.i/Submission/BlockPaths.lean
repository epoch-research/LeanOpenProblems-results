import Submission.BlockClasses

/-! The three-walk count in the ordinary representative subgraph. The two diagonal
cutoffs are tested in the ambient graph, so its tail estimate pays for both losses. -/
namespace E713.Block
open Finset SimpleGraph Function Capture
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]

abbrev Net (V : Type*) := Finset (V × V)
def out (E : Net V) (x : V) := univ.filter (fun y => (x,y) ∈ E)
def inn (E : Net V) (y : V) := univ.filter (fun x => (x,y) ∈ E)
@[simp] lemma mem_out {E : Net V} {x y : V} : y ∈ out E x ↔ (x,y) ∈ E := by simp [out]
@[simp] lemma mem_inn {E : Net V} {x y : V} : x ∈ inn E y ↔ (x,y) ∈ E := by simp [inn]

/-- Both shores of a rectangular restriction can be peeled without relabeling. -/
lemma peel (E : Net V) (k : ℕ) : ∃ J ⊆ E, E.card ≤ J.card + 2*Fintype.card V*k ∧
    ∀ ⦃x y⦄, (x,y) ∈ J → k ≤ (out J x).card ∧ k ≤ (inn J y).card := by
  let n := Fintype.card V
  let cut (a b : Finset V) := E ∩ (a ×ˢ b)
  let score (s : Finset V × Finset V) := (cut s.1 s.2).card + (n-s.1.card)*k + (n-s.2.card)*k
  obtain ⟨⟨a,b⟩,_,best⟩ := univ.exists_max_image score univ_nonempty
  let J := cut a b
  have opt (a' b' : Finset V) := best (a',b') (mem_univ _)
  have init := opt univ univ
  change _ ≤ J.card + (n-a.card)*k + (n-b.card)*k at init
  simp only [score,cut,univ_product_univ,inter_univ,card_univ,n,tsub_self,zero_mul,add_zero] at init
  refine ⟨J,inter_subset_left,init.trans ?_,?_⟩
  · have h₁ := Nat.mul_le_mul_right k (Nat.sub_le n a.card); have h₂ := Nat.mul_le_mul_right k (Nat.sub_le n b.card)
    change _ ≤ J.card + 2*n*k; change _ ≤ J.card + (n-a.card)*k + (n-b.card)*k at init; nlinarith only [h₁,h₂]
  intro x y h
  obtain ⟨hx,hy⟩ := mem_product.mp (mem_inter.mp h).2
  constructor
  · have sub : J ⊆ cut (a.erase x) b ∪ (({x} : Finset V) ×ˢ out J x) := by
      rintro ⟨u,v⟩ he; obtain ⟨uv,hu,hv⟩ := (show (u,v) ∈ E ∧ u ∈ a ∧ v ∈ b by simpa [J,cut] using he)
      by_cases eq : u = x
      · subst u; exact mem_union_right _ (by simpa using he)
      exact mem_union_left _ (by simp [cut,uv,hu,hv,eq])
    have loss := (card_le_card sub).trans (card_union_le ..)
    simp only [card_product,card_singleton,one_mul] at loss
    have o := opt (a.erase x) b; change _ + (n-(a.erase x).card)*k + _ ≤ J.card + (n-a.card)*k + _ at o
    have add : n-(a.erase x).card = n-a.card+1 := by rw [card_erase_of_mem hx]; have := a.card_le_univ; have := card_pos.mpr ⟨_,hx⟩; omega
    dsimp only at o; rw [add,add_mul,one_mul] at o; omega
  · have sub : J ⊆ cut a (b.erase y) ∪ (inn J y ×ˢ ({y} : Finset V)) := by
      rintro ⟨u,v⟩ he; obtain ⟨uv,hu,hv⟩ := (show (u,v) ∈ E ∧ u ∈ a ∧ v ∈ b by simpa [J,cut] using he)
      by_cases eq : v = y
      · subst v; exact mem_union_right _ (by simpa using he)
      exact mem_union_left _ (by simp [cut,uv,hu,hv,eq])
    have loss := (card_le_card sub).trans (card_union_le ..)
    simp only [card_product,card_singleton,mul_one] at loss
    have o := opt a (b.erase y); change _ + _ + (n-(b.erase y).card)*k ≤ J.card + _ + (n-b.card)*k at o
    have add : n-(b.erase y).card = n-b.card+1 := by rw [card_erase_of_mem hy]; have := b.card_le_univ; have := card_pos.mpr ⟨_,hy⟩; omega
    dsimp only at o; rw [add,add_mul,one_mul] at o; omega

/-- Fibers with their keys attached, so the lower count is exact. -/
def keyed {α β : Type*} (s : Finset α) (L : α → Finset β) := s.biUnion (fun a => (L a).image (Prod.mk a))
@[simp] lemma mem_keyed {α β : Type*} {s : Finset α} {L : α → Finset β} {a : α} {b : β} :
    (a,b) ∈ keyed s L ↔ a ∈ s ∧ b ∈ L a := by simp [keyed]
lemma card_keyed {α β : Type*} (s : Finset α) (L : α → Finset β) : (keyed s L).card = ∑ a ∈ s, (L a).card := by
  unfold keyed; rw [card_biUnion]; · simp [card_image_of_injective _ (Prod.mk_right_injective _)]
  intro i _ j _ ne; change Disjoint _ _; rw [Finset.disjoint_left]; rintro _ h₁ h₂
  obtain ⟨b,_,rfl⟩ := mem_image.mp h₁; obtain ⟨_,_,eq⟩ := mem_image.mp h₂; exact ne (congrArg Prod.fst eq).symm

/-- The pair `(w,v)` indexes the middle edge in the walk `x,v,w,y` (left to right). -/
def capped (G : SimpleGraph V) (J : Net V) (T : ℕ) (x y : V) := J.filter (fun wv =>
  (x,wv.2) ∈ J ∧ (wv.1,y) ∈ J ∧ cg G x wv.1 ≤ T ∧ cg G y wv.2 ≤ T)

def usable (G : SimpleGraph V) (J : Net V) (T b : ℕ) (x y : V) := 2*b*T < (capped G J T x y).card

private def smallCommon (G : SimpleGraph V) (T : ℕ) (x w : V) := if cg G x w ≤ T then common G x w else ∅
private lemma small_size (G : SimpleGraph V) (T : ℕ) (x w : V) : (smallCommon G T x w).card ≤ T := by
  unfold smallCommon; split_ifs <;> simp_all [common_card]
private lemma small_mem {G : SimpleGraph V} {T : ℕ} {x w v : V} (xv : G.Adj x v) (wv : G.Adj w v) (h : cg G x w ≤ T) :
    v ∈ smallCommon G T x w := by simp [smallCommon,h,xv,wv]

/-- At most `T Δ` capped walks between given ends. -/
lemma capped_le {G : SimpleGraph V} {J : Net V} (sub : ∀ ⦃x y⦄, (x,y) ∈ J → G.Adj x y) (T : ℕ) (x y : V) :
    (capped G J T x y).card ≤ G.degree y * T := by
  apply coverCount _ (N G y) (fun w => {w} ×ˢ smallCommon G T x w) T
  · rintro ⟨w,v⟩ h; obtain ⟨wv,xv,wy,cap,_⟩ := mem_filter.mp h
    exact ⟨w,memN.mpr (sub wy).symm,mem_product.mpr ⟨mem_singleton_self _,small_mem (sub xv) (sub wv) cap⟩⟩
  · intro w _; simpa using small_size G T x w

/-- A hitting set of `b` ordinary labels costs at most `2 b T` capped walks. -/
lemma route {G : SimpleGraph V} {J : Net V} (sub : ∀ ⦃x y⦄, (x,y) ∈ J → G.Adj x y)
    {T b : ℕ} {x y : V} (h : usable G J T b x y) (F : Finset V) (hf : F.card ≤ b) :
    ∃ v ∉ F, ∃ w ∉ F, (x,v) ∈ J ∧ (w,v) ∈ J ∧ (w,y) ∈ J := by
  by_contra! fail
  let L (z : V) := {z} ×ˢ smallCommon G T x z ∪ smallCommon G T y z ×ˢ {z}
  have pay : (capped G J T x y).card ≤ F.card*(T+T) := by
    apply coverCount _ F L
    · rintro ⟨w,v⟩ hc; obtain ⟨wv,xv,wy,c1,c2⟩ := mem_filter.mp hc
      by_cases hw : w ∈ F
      · exact ⟨w,hw,mem_union_left _ (mem_product.mpr ⟨mem_singleton_self _,small_mem (sub xv) (sub wv) c1⟩)⟩
      have hv : v ∈ F := by by_contra hn; exact fail v hn w hw xv wv wy
      exact ⟨v,hv,mem_union_right _ (mem_product.mpr ⟨small_mem (sub wy).symm (sub wv).symm c2,mem_singleton_self _⟩)⟩
    · intro z _; exact (card_union_le ..).trans (by simpa using Nat.add_le_add (small_size G T x z) (small_size G T y z))
  change 2*b*T < _ at h; nlinarith only [pay,h,Nat.mul_le_mul_right T hf]

/-- Finite form of the shadow count. `k` is the minimum nonzero shore-degree, `M` the
maximum ambient degree. Walks through a heavy two-step segment are charged with
multiplicity to the tail; the two orientations cost at most `2 M tailMass`. -/
theorem walk_count {G : SimpleGraph V} {J : Net V} {k M : ℕ} (T b : ℕ)
    (sub : ∀ ⦃x y⦄, (x,y) ∈ J → G.Adj x y) (dg : ∀ x, G.degree x ≤ M)
    (big : ∀ ⦃x y⦄, (x,y) ∈ J → k ≤ (out J x).card ∧ k ≤ (inn J y).card) :
    J.card*k^2 ≤ 2*M*tailMass G T + (Fintype.card V)^2*(2*b*T) +
      (pairs (usable G J T b) univ univ).card*(M*T) := by
  let all := keyed J (fun e => inn J e.2 ×ˢ out J e.1)
  have lower : J.card*k^2 ≤ all.card := by
    rw [show all.card = _ from card_keyed ..]
    simpa only [sq,card_product,sum_const,nsmul_eq_mul,Nat.cast_id] using sum_le_sum (s := J)
      (fun e he => Nat.mul_le_mul (big (x := e.1) (y := e.2) he).2 (big he).1)
  let A (xw : V × V) := if T < cg G xw.1 xw.2 then common G xw.1 xw.2 ×ˢ N G xw.2 else ∅
  let high₁ (xw : V × V) := (A xw).image (fun vy => ((xw.2,vy.1),(xw.1,vy.2)))
  let high₂ (yv : V × V) := (A yv).image (fun wx => ((wx.1,yv.2),(wx.2,yv.1)))
  have pay : (∑ p, (A p).card) ≤ M*tailMass G T := by
    rw [Fintype.sum_prod_type]; unfold tailMass; simp only [mul_sum]; apply sum_le_sum; intro x _; apply sum_le_sum; intro w _
    dsimp only [A]; split_ifs with h
    · rw [card_product,common_card,mul_comm]; exact Nat.mul_le_mul_right _ (dg _)
    · simp
  let low (e : V × V) := (capped G J T e.1 e.2).image (fun wv => (wv,e))
  let good := pairs (usable G J T b) univ univ
  have cov : all ⊆ (univ.biUnion high₁ ∪ univ.biUnion high₂) ∪ univ.biUnion low := by
    rintro ⟨⟨w,v⟩,x,y⟩ he; obtain ⟨wv,xv,wy⟩ := (show (w,v) ∈ J ∧ (x,v) ∈ J ∧ (w,y) ∈ J by simpa [all] using he)
    by_cases h₁ : T < cg G x w
    · apply mem_union_left; apply mem_union_left; apply mem_biUnion.mpr; refine ⟨(x,w),mem_univ _,mem_image_of_mem _ (a := (v,y)) ?_⟩
      simp [A,h₁,sub xv,sub wv,sub wy]
    by_cases h₂ : T < cg G y v
    · apply mem_union_left; apply mem_union_right; apply mem_biUnion.mpr; refine ⟨(y,v),mem_univ _,mem_image_of_mem _ (a := (w,x)) ?_⟩
      simp [A,h₂,(sub wy).symm,(sub wv).symm,(sub xv).symm]
    apply mem_union_right; apply mem_biUnion.mpr; refine ⟨(x,y),mem_univ _,mem_image_of_mem _ (a := (w,v)) ?_⟩
    exact mem_filter.mpr ⟨wv,xv,wy,le_of_not_gt h₁,le_of_not_gt h₂⟩
  have lc (e : V × V) : (low e).card ≤ 2*b*T + if e ∈ good then M*T else 0 := by
    apply card_image_le.trans; by_cases h : usable G J T b e.1 e.2
    · have hg : e ∈ good := by simpa [good,pairs] using h
      rw [if_pos hg]; exact ((capped_le sub ..).trans (Nat.mul_le_mul_right _ (dg _))).trans (Nat.le_add_left ..)
    · have := le_of_not_gt h; omega
  have lpay := sum_le_sum (s := univ) (fun e _ => lc e)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_prod,nsmul_eq_mul,Nat.cast_id,←sum_filter,filter_mem_eq_inter,univ_inter] at lpay
  have hpay₁ : (univ.biUnion high₁).card ≤ M*tailMass G T := card_biUnion_le.trans ((sum_le_sum (fun _ _ => card_image_le)).trans pay)
  have hpay₂ : (univ.biUnion high₂).card ≤ M*tailMass G T := card_biUnion_le.trans ((sum_le_sum (fun _ _ => card_image_le)).trans pay)
  have hi := lower.trans ((card_le_card cov).trans ((card_union_le ..).trans (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add hpay₁ hpay₂)) (card_biUnion_le.trans lpay))))
  nlinarith only [hi]

end
end E713.Block
