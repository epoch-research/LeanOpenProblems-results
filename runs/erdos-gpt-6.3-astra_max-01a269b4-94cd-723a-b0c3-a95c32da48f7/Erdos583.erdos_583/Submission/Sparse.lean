import Submission.Fan

/-!
## Prescribed endpoint counts with sparse zeros

Suppose we have two more ends at `x` than prescribed. Open the edge at the
start of a path ending there, then rotate at the new end of the shortened
path. The excess pair moves to that new end, so we can repeat with a shorter
path. A failure requires two prescribed zeros in the same neighborhood.
-/

namespace Erdos583
open SimpleGraph
variable {V : Type*} {x y : V} {E : Multiset (Sym2 V)} {t r : Multiset V} {n : ℕ}

/-- No vertex has two distinct neighbors without prescribed ends. -/
def Sparse (E : Multiset (Sym2 V)) (t : Multiset V) : Prop :=
  ∀ y x z : V, s(y,x) ∈ E → s(y,z) ∈ E → x ∉ t → z ∉ t → x = z

def Simple (E : Multiset (Sym2 V)) : Prop := E.Nodup ∧ ∀ x : V, s(x,x) ∉ E

theorem Sparse.mono (hs : Sparse E t) (h : t ⊆ r) : Sparse E r :=
  fun y x z hyx hyz hx hz => hs y x z hyx hyz (fun he => hx (h he)) (fun he => hz (h he))

theorem Sparse.mass [DecidableEq V] (hs : Sparse E t) (X : Finset V)
    (hx : ∀ v ∈ X, s(y,v) ∈ E) : X.card ≤ t.countP (· ∈ X) + 1 := by
  have hp : (X.filter (· ∈ t)).val ≤ t.filter (· ∈ X) := by
    apply (Multiset.le_iff_subset (Finset.nodup _)).mpr
    intro a ha
    exact Multiset.mem_filter.mpr (Finset.mem_filter.mp ha).symm
  have hz : (X.filter (· ∉ t)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨ha,ha'⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb,hb'⟩ := Finset.mem_filter.mp hb
    exact hs y a b (hx _ ha) (hx _ hb) ha' hb'
  rw [← Finset.card_filter_add_card_filter_not (s := X) (· ∈ t), Multiset.countP_eq_card_filter]
  exact Nat.add_le_add (Multiset.card_le_card hp) hz

variable [Fintype V]

theorem Marked.move (d : Marked y n E (y ::ₘ x ::ₘ t)) (hd : Simple (s(y,x) ::ₘ E))
    (hs : Sparse (s(y,x) ::ₘ E) t) : Marked y n (s(y,x) ::ₘ E) (y ::ₘ y ::ₘ t) := by
  classical
  rw [Multiset.cons_swap] at d
  obtain ⟨A,f,k,ha,hk⟩ := d.arms
  rcases ha.fan hd.1 (hd.2 y) with ⟨B,f',k',hb,hsub⟩|⟨X,hx,hne,hcnt⟩
  · exact hb.mark (hsub hk)
  · have h := hs.mass X hne
    have hny : y ∉ X := fun hy => hd.2 y (hne _ hy)
    rw [Multiset.countP_cons_of_pos _ hx, Multiset.countP_cons_of_neg _ hny] at hcnt
    exact False.elim (Nat.not_succ_le_self _ (hcnt.trans h))

theorem Marked.trim (d : Marked x n E (x ::ₘ x ::ₘ t)) (hd : Simple E)
    (hs : Sparse E t) : Pack E t := by
  induction n generalizing x with
  | zero =>
    obtain ⟨_,L,_,_,p,h,_⟩ := d
    rw [List.length_eq_zero_iff] at h
    subst L
    cases p.fst
  | succ n ih =>
    obtain ⟨b,L,F,r,p,hlen,he,ht,d'⟩ := d
    obtain ⟨K,rfl⟩ := List.head?_eq_some_iff.mp p.fst
    have h' := (Multiset.cons_inj_right x).mp ht
    cases K with
    | nil =>
      have : x = b := Option.some.inj p.lst
      subst b
      have : t = r := (Multiset.cons_inj_right _).mp h'
      subst r
      simpa [he] using d'
    | cons y K =>
      have p' : Line y b (y :: K) :=
        ⟨(List.nodup_cons.mp p.nd).2,rfl,List.getLast?_cons_cons.symm.trans p.lst⟩
      rw [links_cons, Multiset.cons_add, Sym2.eq_swap] at he
      have mark : Marked y n (links (y :: K) + F) (y ::ₘ x ::ₘ t) :=
        ⟨_,_,_,_,p',Nat.succ.inj hlen,rfl, by rw [h'],d'⟩
      subst E
      exact ih (mark.move hd hs)

theorem Pack.trim (d : Pack E (x ::ₘ x ::ₘ t)) (hd : Simple E) (hs : Sparse E t) : Pack E t := by
  obtain ⟨_,h⟩ := d.mark_of_mem (Multiset.mem_cons_self _ _)
  exact h.trim hd hs

theorem Pack.trim_many (d : Pack E (r + r + t)) (hd : Simple E) (hs : Sparse E t) : Pack E t := by
  induction r using Multiset.induction_on with
  | empty => simpa using d
  | cons x r ih =>
    rw [Multiset.cons_add, Multiset.add_cons, Multiset.cons_add, Multiset.cons_add] at d
    exact ih (d.trim hd (hs.mono (Multiset.subset_of_le (Multiset.le_add_left _ _))))

omit [Fintype V] in
theorem Pack.pad (d : Pack E t) (u : Multiset V) : Pack E (u + u + t) := by
  induction u using Multiset.induction_on with
  | empty => simpa using d
  | cons x u ih =>
    rw [Multiset.cons_add, Multiset.add_cons, Multiset.cons_add, Multiset.cons_add]
    exact ih.point x

/-- Encode nonnegative integer counts by a multiset. -/
def tally (s : V → ℕ) := ∑ v, Multiset.replicate (s v) v

@[simp] theorem count_tally [DecidableEq V] (s : V → ℕ) (v : V) :
    (tally s).count v = s v := by
  simp [tally, Multiset.count_sum', Multiset.count_replicate]

theorem card_tally (s : V → ℕ) : (tally s).card = ∑ v, s v := by
  classical
  rw [← Multiset.sum_count_eq_card (s := Finset.univ) (fun a _ => Finset.mem_univ a)]
  simp

omit [Fintype V] in
theorem Pack.singletons [DecidableEq V] (hE : ∀ x, s(x,x) ∉ E) :
    ∃ t, Pack E t ∧ ∀ v : V, t.count v = E.countP (v ∈ ·) := by
  induction E using Multiset.induction_on with
  | empty => exact ⟨_,.nil,by simp⟩
  | cons e E ih =>
    induction e using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨t,d,h⟩ := ih fun x hx => hE x (Multiset.mem_cons_of_mem hx)
      have hab : a ≠ b := by rintro rfl; exact hE a (Multiset.mem_cons_self _ _)
      refine ⟨_,d.edge hab,fun v => ?_⟩
      rw [Multiset.count_cons, Multiset.count_cons, h, Multiset.countP_cons]
      simp only [Sym2.mem_iff]
      split_ifs <;> first | omega | grind

/-- Realize a parity-compatible multiset of ends when the zeros are sparse. -/
theorem Pack.sparse [DecidableEq V] (hd : Simple E) (hs : Sparse E t)
    (hp : ∀ v : V, t.count v % 2 = E.countP (v ∈ ·) % 2) : Pack E t := by
  obtain ⟨r,d,hr⟩ := Pack.singletons hd.2
  let u := tally fun v => t.count v / 2
  let w := tally fun v => r.count v / 2
  have h : u + u + r = w + w + t := by
    apply Multiset.ext'
    intro v
    simp only [Multiset.count_add, u, w, count_tally, hr]
    have := hp v
    omega
  have h' := d.pad u
  rw [h] at h'
  exact h'.trim_many hd hs

variable [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
theorem simple_edges : Simple G.edgeFinset.val := by
  refine ⟨G.edgeFinset.nodup,fun x hx => ?_⟩
  exact (G.mem_edgeSet.mp (mem_edgeFinset.mp hx)).ne rfl

theorem countP_edges (v : V) : G.edgeFinset.val.countP (v ∈ ·) = G.degree v := by
  rw [Multiset.countP_eq_card_filter, ← G.card_incidenceFinset_eq_degree, G.incidenceFinset_eq_filter]
  rfl

/-- The prescribed sparse-zero theorem, expressed using graph degrees. -/
theorem pack_sparse (s : V → ℕ) (hp : ∀ v, s v % 2 = G.degree v % 2)
    (hs : ∀ y x z : V, G.Adj y x → G.Adj y z → s x = 0 → s z = 0 → x = z) :
    Pack G.edgeFinset.val (tally s) := by
  refine Pack.sparse (simple_edges G) ?_ ?_
  · intro y x z ha hb h1 h2
    simp only [Finset.mem_val, mem_edgeFinset, mem_edgeSet] at ha hb
    rw [← Multiset.count_eq_zero, count_tally] at h1 h2
    exact hs y x z ha hb h1 h2
  · simpa only [count_tally, countP_edges] using hp

/-- It suffices to find a parity-correct sparse profile with the required budget. -/
theorem gallai_of_sparse (s : V → ℕ) (hp : ∀ v, s v % 2 = G.degree v % 2)
    (hs : ∀ y x z : V, G.Adj y x → G.Adj y z → s x = 0 → s z = 0 → x = z)
    (hc : ∑ v, s v ≤ Fintype.card V + 1) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, ∃ u v, ∃ p : G.Walk u v, p.IsPath ∧ H = p.toSubgraph) ∧
      IsDecomposition G D ∧ D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  apply (pack_sparse G s hp hs).solution G
  rwa [card_tally]

/-- A sufficient condition stated in terms of the even-degree vertices alone.
In particular this proves the conjecture when all degrees are odd, or when
there are at most three vertices of even degree. -/
theorem gallai_of_zeros (Z : Finset V) (he : ∀ z ∈ Z, G.degree z % 2 = 0)
    (hs : ∀ y x z : V, G.Adj y x → G.Adj y z → x ∈ Z → z ∈ Z → x = z)
    (hc : (Finset.univ.filter (fun v => G.degree v % 2 = 0)).card ≤ Z.card * 2 + 1) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, ∃ u v, ∃ p : G.Walk u v, p.IsPath ∧ H = p.toSubgraph) ∧
      IsDecomposition G D ∧ D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  let s (v : V) : ℕ := if v ∈ Z then 0 else if G.degree v % 2 = 0 then 2 else 1
  apply gallai_of_sparse G s
  · intro v
    by_cases h : v ∈ Z
    · simp [s,h,he v h]
    · unfold s; split_ifs <;> omega
  · intro y x z hx hz h1 h2
    apply hs _ _ _ hx hz
    · unfold s at h1; split_ifs at h1 ; simp_all
    · unfold s at h2; split_ifs at h2 ; simp_all
  · have hadd : ∀ v, s v + ((if v ∈ Z then 1 else 0) * 2) =
        1 + if G.degree v % 2 = 0 then 1 else 0 := by
      intro v
      by_cases h : v ∈ Z
      · simp [s,h,he v h]
      · unfold s; split_ifs <;> omega
    have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun v _ => hadd v)
    simp only [Finset.sum_add_distrib, mul_two, ← Finset.card_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, mul_one] at hsum
    omega

end Erdos583
