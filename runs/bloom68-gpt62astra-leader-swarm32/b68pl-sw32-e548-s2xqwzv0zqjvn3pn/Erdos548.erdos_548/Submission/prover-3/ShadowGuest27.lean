import Submission.EdgeInduction
import Submission.ShadowLaws27

/-! # The integrated-shadow embedding bound for a finite guest tree -/

open SimpleGraph Finset
namespace Erdos548.ShadowGuest
variable {V W : Type*} [DecidableEq V] [DecidableEq W] (T : SimpleGraph V) (H : SimpleGraph W)

/-- Rooted embeddings supported on a set of nonanchor host labels. -/
def Fits (S : Finset V) (a b : V) (x y : W) (Q : Finset W) : Prop :=
  ∃ f : V → W, f a = x ∧ f b = y ∧
    (∀ i ∈ S, ∀ j ∈ S, f i = f j → i = j) ∧
    (∀ i ∈ S, ∀ j ∈ S, T.Adj i j → H.Adj (f i) (f j)) ∧
    ∀ i ∈ S, i ≠ a → i ≠ b → f i ∈ Q

omit [DecidableEq V] [DecidableEq W] in
private lemma fits_mono S a b x y : Monotone (Fits T H S a b x y) := by
  rintro Q R hQR ⟨f,ha,hb,hinj,had,hs⟩
  exact ⟨f,ha,hb,hinj,had,fun _ hi hia hib ↦ hQR (hs _ hi hia hib)⟩

omit [DecidableEq V] [DecidableEq W] in
private lemma fits_flip S a b x y : Fits T H S b a x y = Fits T H S a b y x := by
  funext Q; apply propext
  constructor <;> rintro ⟨f,ha,hb,hi,had,hs⟩ <;>
    exact ⟨f,hb,ha,hi,had,fun _ hz h1 h2 ↦ hs _ hz h2 h1⟩

omit [DecidableEq W] in
private lemma fits_base {a b} (hab : T.Adj a b) {x y} (hxy : H.Adj x y) :
    Fits T H {a,b} a b x y = (fun _ ↦ True) := by
  funext _; apply propext; simp only [iff_true]
  let f : V → W := fun v ↦ if v = a then x else y
  have fa : f a = x := by simp [f]
  have fb : f b = y := by simp [f,hab.ne.symm]
  refine ⟨f,fa,fb,?_,?_,?_⟩
  · intro i hi j hj h; simp only [mem_insert,mem_singleton] at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> simp_all [hxy.ne.symm]
  · intro i hi j hj h; simp only [mem_insert,mem_singleton] at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> simp_all [hxy.symm]
  · intro i hi h1 h2; simp_all

private lemma fits_join {A B : Finset V} {a b : V} {x y : W} {Q R : Finset W}
    (ha : a∈A) (hb : b∈A) (he : A∩B={a,b})
    (hc : ∀ i∈A, i∉B → ∀ j∈B,j∉A → ¬T.Adj i j) (hQR : Disjoint Q R)
    (fA : Fits T H A a b x y Q) (fB : Fits T H B a b x y R) :
    Fits T H (A∪B) a b x y (Q∪R) := by
  obtain ⟨f,fa,fb,fi,fd,fs⟩ := fA
  obtain ⟨g,ga,gb,gi,gd,gs⟩ := fB
  have eq {i} (hA : i∈A) (hB : i∈B) : i=a ∨ i=b := by
    have hm := Finset.mem_inter.mpr ⟨hA,hB⟩; rwa [he,mem_insert,mem_singleton] at hm
  let F (i : V) := if i∈A then f i else g i
  have l {i} (h : i∈A) : F i=f i := if_pos h
  have r {i} (h : i∈B) : F i=g i := by
    by_cases h' : i∈A
    · rcases eq h' h with rfl|rfl <;> simp_all [F]
    exact if_neg h'
  have cross {i j} (hi : i∈A) (hj : j∈B) (h : F i = F j) : i = j := by
    by_cases ha' : j∈A
    · exact fi _ hi _ ha' ((l hi).symm.trans (h.trans (l ha')))
    by_cases hb' : i∈B
    · exact gi _ hb' _ hj ((r hb').symm.trans (h.trans (r hj)))
    have hi' : i ≠ a ∧ i ≠ b := by
      have : a∈B ∧ b∈B := by
        have hm : a∈A∩B ∧ b∈A∩B := by simp [he]
        exact ⟨(mem_inter.mp hm.1).2,(mem_inter.mp hm.2).2⟩
      grind
    have hj' : j ≠ a ∧ j ≠ b := by grind
    have eq' := (l hi).symm.trans (h.trans (r hj))
    exact (Finset.disjoint_left.mp hQR (fs _ hi hi'.1 hi'.2) (eq' ▸ gs _ hj hj'.1 hj'.2)).elim
  have edgeCross {i j} (hi : i ∈ A) (hj : j ∈ B) (h : T.Adj i j) : H.Adj (F i) (F j) := by
    by_cases hi' : i ∈ B
    · simpa only [r hi',r hj] using gd _ hi' _ hj h
    by_cases hj' : j ∈ A
    · simpa only [l hi,l hj'] using fd _ hi _ hj' h
    exact (hc i hi hi' j hj hj' h).elim
  refine ⟨F,(l ha).trans fa,(l hb).trans fb,?_,?_,?_⟩
  · intro i hi j hj h
    rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
    · exact fi _ hi _ hj (by simpa only [l hi,l hj] using h)
    · exact cross hi hj h
    · exact (cross hj hi h.symm).symm
    · exact gi _ hi _ hj (by simpa only [r hi,r hj] using h)
  · intro i hi j hj h
    rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
    · simpa only [l hi,l hj] using fd _ hi _ hj h
    · exact edgeCross hi hj h
    · exact (edgeCross hj hi h.symm).symm
    · simpa only [r hi,r hj] using gd _ hi _ hj h
  · intro i hi h1 h2
    rcases mem_union.mp hi with hi|hi
    · rw [l hi]; exact mem_union_left _ (fs _ hi h1 h2)
    · rw [r hi]; exact mem_union_right _ (gs _ hi h1 h2)

private lemma fits_swing {S : Finset V} {w a b : V} (ha : a∈S) (hb : b∉S)
    (only : ∀ z∈S, T.Adj b z → z=a) {x y z : W} (hxy : H.Adj x y) (hzy : z ≠ y)
    {Q : Finset W} (hyQ : y∉Q) (hF : Fits T H S w a z x Q) :
    Fits T H (insert b S) a b x y (insert z Q) := by
  obtain ⟨f,fw,fa,fi,fd,fs⟩ := hF
  let F (i : V) := if i=b then y else f i
  have F_old {i} (hi : i∈S) : F i=f i := if_neg (fun (h : i=b) ↦ hb (h ▸ hi))
  have F_b : F b = y := if_pos rfl
  have fresh {i} (hi : i∈S) : f i ≠ y := by
    by_cases h : i=w
    · simpa only [h,fw] using hzy
    by_cases h' : i=a
    · simpa only [h',fa] using hxy.ne
    exact fun hiy ↦ hyQ (hiy ▸ fs i hi h h')
  refine ⟨F,(F_old ha).trans fa,F_b,?_,?_,?_⟩
  · intro i hi j hj he
    rcases mem_insert.mp hi with hIb|hiS <;> rcases mem_insert.mp hj with hJb|hjS
    · exact hIb.trans hJb.symm
    · exact (fresh hjS (by simpa only [hIb,F_b,F_old hjS] using he.symm)).elim
    · exact (fresh hiS (by simpa only [hJb,F_b,F_old hiS] using he)).elim
    · exact fi _ hiS _ hjS (by simpa only [F_old hiS,F_old hjS] using he)
  · intro i hi j hj had
    rcases mem_insert.mp hi with hIb|hiS <;> rcases mem_insert.mp hj with hJb|hjS
    · exact (had.ne (hIb.trans hJb.symm)).elim
    · have hja := only j hjS (hIb ▸ had)
      simpa only [hja,hIb,F_b,F_old ha,fa] using hxy.symm
    · have hia := only i hiS (hJb ▸ had.symm)
      simpa only [hia,hJb,F_b,F_old ha,fa] using hxy
    · simpa only [F_old hiS,F_old hjS] using fd _ hiS _ hjS had
  · intro i hi h1 h2
    rcases mem_insert.mp hi with h|hi
    · contradiction
    rw [F_old hi]; by_cases hh : i=w
    · simp [hh,fw]
    · exact mem_insert_of_mem (fs i hi hh h1)

variable [Fintype W] [DecidableRel H.Adj]

private def dartSum (f : W → W → ℕ) := ∑ x, ∑ y ∈ H.neighborFinset x, f x y

omit [DecidableEq W] in
private lemma swap_sum (f : W → W → ℕ) : dartSum H (fun x y ↦ f y x) = dartSum H f := by
  unfold dartSum
  simp_rw [neighborFinset_eq_filter, sum_filter]
  rw [sum_comm]; apply sum_congr rfl; intro x _; apply sum_congr rfl; intro y _
  by_cases h : H.Adj x y <;> simp [h,H.adj_comm]

omit [DecidableRel H.Adj] in
private lemma pal_swap (x y : W) : pal x y = pal y x := by
  ext z; simp only [pal,mem_erase,mem_univ,and_true]; tauto

private def tally (cost : Finset W → (Finset W → Prop) → ℕ) (S : Finset V) (a b : V) :=
  dartSum H fun x y ↦ cost (pal x y) (Fits T H S a b x y)

private lemma two_le_of_mem {A : Finset V} {a b : V} (h : a ≠ b) (ha : a∈A) (hb : b∈A) :
    2 ≤ A.card := by
  have hsub : {a,b} ⊆ A := by
    intro x hx; simp only [mem_insert,mem_singleton] at hx; rcases hx with rfl|rfl <;> assumption
  simpa [h] using card_le_card hsub

private theorem rules {scale : ℕ} {cost : Finset W → (Finset W → Prop) → ℕ} (L : Laws H scale cost) :
    EdgeInduction.Rules T (fun S a b ↦ tally T H cost S a b ≤ (S.card-2)*(Fintype.card W * scale)) where
  base a b hab := by
    simp only [tally,dartSum]
    apply (show (∑ x : W, ∑ y ∈ H.neighborFinset x, cost (pal x y) (Fits T H {a,b} a b x y)) = 0 from ?_).le.trans (Nat.zero_le _)
    apply sum_eq_zero; intro x _; apply sum_eq_zero; intro y hy
    rw [fits_base T H hab ((H.mem_neighborFinset ..).mp hy), L.unit_cost]
  flip {S a b} _ _ _ h := by
    have eq : (fun x y : W ↦ cost (pal x y) (Fits T H S b a x y)) =
        (fun x y : W ↦ cost (pal y x) (Fits T H S a b y x)) := by
      funext x y; rw [fits_flip T H S a b x y, pal_swap x y]
    unfold tally at h ⊢
    rw [eq,swap_sum]; exact h
  swing {S w a b} hw ha hb hwa hab only h := by
    let F : W → W → ℕ := fun z x ↦ cost (pal z x) (Fits T H S w a z x)
    have hs (x : W) : (∑ y ∈ H.neighborFinset x, cost (pal x y) (Fits T H (insert b S) a b x y)) ≤
        scale + ∑ z ∈ H.neighborFinset x, F z x := by
      calc
        _ ≤ scale + ∑ z ∈ H.neighborFinset x, cost (pal x z) (Fits T H S w a z x) := by
          apply L.transfer x (fun z ↦ Fits T H S w a z x) _
          · exact fun _ ↦ fits_mono ..
          · exact fun _ ↦ fits_mono ..
          · intro z hz y hy hzy A hAp hyA hF
            exact fits_swing T H ha hb only ((H.mem_neighborFinset ..).mp hy) hzy hyA hF
        _ = _ := by congr 1; apply sum_congr rfl; intro z hz; change cost (pal x z) _ = cost (pal z x) _; rw [pal_swap x z]
    have hc := two_le_of_mem hwa.ne hw ha
    have hcard : (insert b S).card - 2 = S.card - 2 + 1 := by rw [card_insert_of_notMem hb]; omega
    change dartSum H _ ≤ _
    calc
      _ ≤ ∑ x : W, (scale + ∑ z ∈ H.neighborFinset x, F z x) := sum_le_sum fun x _ ↦ hs x
      _ = Fintype.card W * scale + dartSum H (fun x y ↦ F y x) := by simp [dartSum,sum_add_distrib]
      _ ≤ Fintype.card W * scale + (S.card-2)*(Fintype.card W*scale) := by rewrite [swap_sum]; exact Nat.add_le_add_left h _
      _ = _ := by rw [hcard,Nat.add_mul]; omega
  join {A B a b} ha hb ha' hb' had hAB hc hA hB := by
    have hsum (x y : W) : cost (pal x y) (Fits T H (A∪B) a b x y) ≤
        cost (pal x y) (Fits T H A a b x y) + cost (pal x y) (Fits T H B a b x y) :=
      L.product _ _ _ _ (fits_mono ..) (fits_mono ..) (fits_mono ..) fun _ _ ↦ fits_join T H ha hb hAB hc
    have hcard : (A∪B).card-2 = (A.card-2)+(B.card-2) := by
      have hi := card_union_add_card_inter A B
      rw [hAB,card_pair had.ne] at hi
      have := two_le_of_mem had.ne ha hb
      have := two_le_of_mem had.ne ha' hb'
      omega
    calc
      tally T H cost (A∪B) a b ≤ ∑ x, ∑ y ∈ H.neighborFinset x, (cost (pal x y) (Fits T H A a b x y) + cost (pal x y) (Fits T H B a b x y)) :=
        sum_le_sum fun _ _ ↦ sum_le_sum fun _ _ ↦ hsum ..
      _ = tally T H cost A a b + tally T H cost B a b := by simp [tally,dartSum,sum_add_distrib]
      _ ≤ _ := by rw [hcard,Nat.add_mul]; exact add_le_add hA hB

/-- Noncontainment forces the sharp density inequality under the counting API. -/
theorem bound [Fintype V] {scale : ℕ} (hs : 0 < scale) {cost : Finset W → (Finset W → Prop) → ℕ}
    (L : Laws H scale cost) (ht : T.IsTree) {a b : V} (hab : T.Adj a b) (no : ¬ T.IsContained H) :
    2 * H.edgeFinset.card ≤ (Fintype.card V - 2) * Fintype.card W := by
  have he : ∀ x y : W, Fits T H univ a b x y = fun _ ↦ False := by
    intro x y; funext Q; apply propext; simp only [iff_false]
    rintro ⟨f,_,_,fi,fd,_⟩; exact no ⟨⟨⟨f,fun {i j} h ↦ fd i (mem_univ _) j (mem_univ _) h⟩,
      fun i j ↦ fi i (mem_univ _) j (mem_univ _)⟩⟩
  have heq : tally T H cost univ a b = 2 * H.edgeFinset.card * scale := by
    unfold tally dartSum; rw [←H.sum_degrees_eq_twice_card_edges,sum_mul]
    apply sum_congr rfl; intro x _
    calc
      _ = ∑ _y ∈ H.neighborFinset x, scale := sum_congr rfl fun y hy ↦ by dsimp only; rw [he,L.empty_cost x y ((H.mem_neighborFinset ..).mp hy)]
      _ = _ := by simp [sum_const]
  have h := EdgeInduction.generate ht (rules T H L) a b hab
  rw [heq,card_univ,← Nat.mul_assoc] at h
  exact Nat.le_of_mul_le_mul_right h hs

/-- Application to the exact rational threshold, with only the shadow-law instance pending. -/
theorem spec_of_laws (n k : ℕ) (hk : k+1 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (H : ((k:ℚ)-1)/2*n+1 ≤ (G.edgeSet.ncard : ℚ)) (T : SimpleGraph (Fin (k+1))) (ht : T.IsTree)
    {scale : ℕ} (hs : 0 < scale) {cost : Finset (Fin n) → (Finset (Fin n) → Prop) → ℕ}
    (L : Laws G scale cost) : T.IsContained G := by
  cases k with
  | zero =>
    let : Subsingleton (Fin (0 + 1)) := ⟨fun a b ↦ Fin.ext (by omega)⟩
    let w : Fin n := ⟨0,by omega⟩
    exact ⟨⟨⟨fun _ ↦ w,fun {a b} hab ↦ (hab.ne (Subsingleton.elim a b)).elim⟩,
      fun _ _ _ ↦ Subsingleton.elim ..⟩⟩
  | succ k =>
    by_contra hn
    obtain ⟨b, hb⟩ := ht.connected.preconnected.exists_adj_of_nontrivial (0 : Fin (k+1+1))
    have hh := bound T G hs L ht hb hn
    simp only [Fintype.card_fin] at hh
    rw [show (k+1+1)-2=k by omega] at hh
    have hE : G.edgeSet.ncard = G.edgeFinset.card := by
      simp [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, edgeFinset_card]
    rw [hE] at H
    have hQ : (2 : ℚ)*G.edgeFinset.card ≤ (k:ℚ)*n := by exact_mod_cast hh
    push_cast at H
    linarith

end Erdos548.ShadowGuest
