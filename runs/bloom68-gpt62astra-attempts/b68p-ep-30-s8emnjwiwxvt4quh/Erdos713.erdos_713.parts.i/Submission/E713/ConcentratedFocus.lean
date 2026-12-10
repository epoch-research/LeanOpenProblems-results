import Submission.E713.ConcentratedPool

/-! # One focusing step, with a multiplicative bound on pool shrinkage -/
namespace E713.Pack.Conc
open SimpleGraph Finset Fan Gadget
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- An upper bound split according to a popularity test. -/
private theorem popular_bound {α : Type*} (S : Finset α) (p : α → Prop) [DecidablePred p] (f : α → ℕ) {a b : ℕ}
    (small : ∀ x ∈ S, ¬p x → f x ≤ a) (all : ∀ x ∈ S, f x ≤ b) :
    (∑ x ∈ S, f x) ≤ S.card*a + (S.filter p).card*b := calc
  _ ≤ ∑ x ∈ S, (a + if p x then b else 0) := by
    apply sum_le_sum; intro x hx; split_ifs with h
    · exact (all x hx).trans (Nat.le_add_left ..)
    · simpa using small x hx h
  _ = _ := by rw [sum_add_distrib,← sum_filter]; simp

def factor (K D : ℕ) := 2*D*(K+1)
def fanout (K D k : ℕ) := 2*factor K D*(k+1)
def nextDen (K D k B : ℕ) := B*(2*factor K D)*2^(fanout K D k)

/-- Linearly many vertices see a fixed fraction of any nonempty pool. -/
private theorem candidates {R K D M : ℕ} (P : Pool G R K D M) (hD : 0 < D)
    {Q : Finset V} (sub : Q ⊆ P.S) (ne : Q.Nonempty) :
    ∃ W ⊆ P.S, R ≤ 2*D*W.card ∧ ∀ p ∈ W, Q.card ≤ factor K D*(Q.filter (P.F p)).card := by
  let A := factor K D
  have hA : 0 < A := by dsimp [A,factor]; positivity
  let f (p : V) := A*(Q.filter (P.F p)).card
  let ok (p : V) := Q.card ≤ f p
  let W := P.S.filter ok
  have lo : Q.card*R ≤ D*∑ p ∈ P.S, (Q.filter (P.F p)).card := by
    have flip : (∑ x ∈ Q, (P.S.filter (P.F x)).card) = ∑ p ∈ P.S, (Q.filter (P.F p)).card := calc
      _ = ∑ p ∈ P.S, (Q.filter fun x => P.F x p).card := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow P.F
      _ = _ := by
        apply sum_congr rfl; intro p _; congr 1; ext x; simp only [mem_filter]; exact and_congr_right fun _ => ⟨P.symm,P.symm⟩
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id,← mul_sum,flip] using sum_le_sum (s := Q) (fun x hx => P.degree x (sub hx))
  have hi : (∑ p ∈ P.S, f p) ≤ P.S.card*Q.card + W.card*(A*Q.card) :=
    popular_bound P.S ok f (fun _ _ hn => (lt_of_not_ge hn).le) (fun p _ => Nat.mul_le_mul_left _ (card_filter_le ..))
  have e : (A*R)*Q.card ≤ (D*P.S.card + D*W.card*A)*Q.card := by
    simp only [f,← mul_sum] at hi
    nlinarith only [Nat.mul_le_mul_left A lo,Nat.mul_le_mul_left D hi]
  have e' := Nat.le_of_mul_le_mul_right e (card_pos.mpr ne)
  have absorb : 2*D*P.S.card ≤ A*R := by
    dsimp [A,factor]; nlinarith only [Nat.mul_le_mul_left (2*D) P.small,Nat.zero_le (D*R)]
  refine ⟨W,filter_subset ..,Nat.le_of_mul_le_mul_right ?_ hA,fun _ hp => (mem_filter.mp hp).2⟩
  nlinarith only [e',absorb]

/-- A star on `I` named leaves. -/
structure HostStar (G : SimpleGraph V) (I : Type*) where
  lab : Option I ↪ V
  adj : ∀ i, G.Adj (lab none) (lab (some i))

variable {I : Type*} [Fintype I]

omit [Fintype V] in
private theorem star_from {T Z : Finset V} {z : V} (hz : z ∉ Z) (d : Disjoint T Z)
    (size : Fintype.card I ≤ T.card) (adj : ∀ x ∈ T, G.Adj z x) :
    ∃ s : HostStar G I, (∀ i, s.lab i ∉ Z) ∧ ∀ i, s.lab (some i) ∈ T := by
  obtain ⟨leaves,h⟩ := Function.Embedding.exists_of_card_le_finset size
  have mem (i : I) : leaves i ∈ T := h ⟨_,rfl⟩
  let lab : Option I → V := fun o => o.elim z leaves
  have inj : Function.Injective lab := by
    rintro (_|i) (_|j) he
    · rfl
    · exact ((adj _ (mem j)).ne he).elim
    · exact ((adj _ (mem i)).ne he.symm).elim
    · exact congrArg some (leaves.injective he)
  refine ⟨⟨⟨lab,inj⟩,fun i => adj _ (mem i)⟩,?_,mem⟩
  rintro (_|i); exact hz; exact disjoint_left.mp d (mem i)

theorem plain_star {R K D M B t : ℕ} (win : Window G R K) (P : Pool G R K D M)
    (hR : 0 < R) (hM : B*D*(Fintype.card I+2*t)*K^2 < M) {Q : Finset V} (sub : Q ⊆ P.S)
    (size : R ≤ B*Q.card) (Z : Finset V) (ht : Z.card ≤ t) :
    ∃ s : HostStar G I, (∀ i, s.lab i ∉ Z) ∧ ∀ i, s.lab (some i) ∈ Q := by
  obtain ⟨z,hz,T,hT,sz,adj,d⟩ := star_supply win P hR hM sub size Z ht
  obtain ⟨s,fresh,mem⟩ := star_from hz d sz.ge adj
  exact ⟨s,fresh,fun i => hT (mem i)⟩

/-- Request a large star on popular vertices. Partition the current pool by its
exact trace on the leaves and keep a populous trace containing enough named leaves. -/
theorem focus_star {R K D M B t : ℕ} (win : Window G R K) (P : Pool G R K D M)
    (hR : 0 < R) (hD : 0 < D) (hM : (2*D)*D*(fanout K D (Fintype.card I)+2*t)*K^2 < M)
    {Q : Finset V} (sub : Q ⊆ P.S) (size : R ≤ B*Q.card) (Z : Finset V) (ht : Z.card ≤ t) :
    ∃ s : HostStar G I, (∀ i, s.lab i ∉ Z) ∧ ∃ Q' ⊆ Q, R ≤ nextDen K D (Fintype.card I) B*Q'.card ∧
      ∀ i x, x ∈ Q' → P.F (s.lab (some i)) x := by
  let A := factor K D
  let k := Fintype.card I
  let m := fanout K D k
  have hA : 0 < A := by dsimp [A,factor]; positivity
  have hm : 0 < m := by change 0 < 2*A*(k+1); positivity
  have ne : Q.Nonempty := by by_contra! h; simp [h] at size; omega
  obtain ⟨W,hW,large,pop⟩ := candidates P hD sub ne
  obtain ⟨z,hz,T,hT,cardT,adj,d⟩ := star_supply win P hR hM hW large Z ht
  change T.card = m at cardT
  let tr (x : V) := T.filter fun p => P.F p x
  let good := Q.filter fun x => k ≤ (tr x).card
  have flip : (∑ p ∈ T, (Q.filter (P.F p)).card) = ∑ x ∈ Q, (tr x).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow P.F
  have lo : m*Q.card ≤ A*∑ x ∈ Q, (tr x).card := by
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id,← mul_sum,flip,cardT] using sum_le_sum (s := T) (fun p hp => pop p (hT hp))
  have hi : (∑ x ∈ Q, (tr x).card) ≤ Q.card*k + good.card*m :=
    popular_bound Q (fun x => k ≤ (tr x).card) (fun x => (tr x).card) (fun _ _ hn => (lt_of_not_ge hn).le) (fun _ _ => (card_filter_le ..).trans_eq cardT)
  have val : Q.card ≤ (2*A)*good.card := by
    apply Nat.le_of_mul_le_mul_right _ hm
    have ab : 2*A*k*Q.card ≤ m*Q.card := by
      change _ ≤ (2*A*(k+1))*Q.card; nlinarith only [Nat.zero_le (A*Q.card)]
    nlinarith only [ab,lo,Nat.mul_le_mul_left A hi]
  have hg : good.Nonempty := by
    by_contra! h; rw [h,card_empty,mul_zero] at val; exact (not_lt_of_ge val) (card_pos.mpr ne)
  let F := good.image tr
  let fiber (t : Finset V) := good.filter fun x => tr x = t
  obtain ⟨t,ht',mx⟩ := exists_max_image F (fun t => (fiber t).card) (hg.image tr)
  have fib : good.card ≤ 2^m*(fiber t).card := calc
    _ = ∑ t ∈ F, (fiber t).card := card_eq_sum_card_image tr good
    _ ≤ F.card*(fiber t).card := by simpa using sum_le_sum (s := F) (fun a ha => mx a ha)
    _ ≤ _ := by
      apply Nat.mul_le_mul_right
      rw [← cardT,← card_powerset]; apply card_le_card
      intro a ha; obtain ⟨x,_,rfl⟩ := mem_image.mp ha; exact mem_powerset.mpr (filter_subset ..)
  obtain ⟨x,hx,he⟩ := mem_image.mp ht'
  have tsub : t ⊆ T := he ▸ filter_subset ..
  have enough : k ≤ t.card := he ▸ (mem_filter.mp hx).2
  obtain ⟨s,fresh,mem⟩ := star_from hz (disjoint_of_subset_left tsub d) enough (fun p hp => adj p (tsub hp))
  refine ⟨s,fresh,fiber t,fun y hy => (mem_filter.mp (mem_filter.mp hy).1).1,?_,?_⟩
  · change R ≤ (B*(2*A)*2^m)*(fiber t).card
    have result := size.trans (Nat.mul_le_mul_left B (val.trans (Nat.mul_le_mul_left (2*A) fib)))
    simpa only [mul_assoc] using result
  · intro i y hy; have h := mem i; rw [← (mem_filter.mp hy).2] at h; exact (mem_filter.mp h).2

end E713.Pack.Conc
