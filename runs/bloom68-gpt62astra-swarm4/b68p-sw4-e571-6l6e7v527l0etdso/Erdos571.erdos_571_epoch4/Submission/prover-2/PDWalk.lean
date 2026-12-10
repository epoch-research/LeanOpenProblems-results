import FormalConjecturesUtil

/-!
# Counting vertex tuples for Erdős 571

A walk of length `k` is represented by its `k+1` vertices. This makes restrictions to
intervals independent of any graph, and allows bounds for arbitrary lists of subwalks.
-/

namespace Erdos571

abbrev PDW (V : Type*) (j : ℕ) := Fin (j+1) → V

/-- The subtuple starting at vertex `i` and taking `j` steps. -/
def pdSeg {V : Type*} {k : ℕ} (w : PDW V k) (i j : ℕ) (h : i+j ≤ k) : PDW V j :=
  fun p ↦ w ⟨i+p.val, by omega⟩

noncomputable def pdWalks {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    Finset (PDW V k) := by
  classical
  exact Finset.univ.filter fun w ↦ ∀ p : Fin k, G.Adj (w p.castSucc) (w p.succ)

noncomputable def pdPaths {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    Finset (PDW V k) := by
  classical
  exact (pdWalks G k).filter Function.Injective

noncomputable def pdFib {V : Type*} [Fintype V] {j : ℕ} (S : Finset (PDW V j))
    (u v : V) : Finset (PDW V j) := by
  classical
  exact S.filter fun w ↦ w 0 = u ∧ w (Fin.last j) = v

section Tuple

variable {V : Type*} {k : ℕ}

@[simp] theorem pdSeg_zero (w : PDW V k) (i j : ℕ) (h : i+j ≤ k) :
    pdSeg w i j h 0 = w ⟨i, by omega⟩ := rfl

@[simp] theorem pdSeg_last (w : PDW V k) (i j : ℕ) (h : i+j ≤ k) :
    pdSeg w i j h (Fin.last j) = w ⟨i+j, by omega⟩ := rfl

@[simp] theorem pdSeg_full (w : PDW V k) : pdSeg w 0 k (by omega) = w := by
  funext p
  simp [pdSeg]

@[simp] theorem pdSeg_pdSeg (w : PDW V k) (i j : ℕ) (h : i+j ≤ k)
    (a b : ℕ) (hab : a+b ≤ j) :
    pdSeg (pdSeg w i j h) a b hab = pdSeg w (i+a) b (by omega) := by
  funext p
  simp [pdSeg, Nat.add_assoc]

/-- Agreement on a slice gives agreement at each index of its closed vertex interval. -/
theorem pdSeg_agree {w w' : PDW V k} {i j : ℕ} {h : i+j ≤ k}
    (he : pdSeg w i j h = pdSeg w' i j h) (p : Fin (k+1))
    (h₁ : i ≤ p.val) (h₂ : p.val ≤ i+j) : w p = w' p := by
  let a : Fin (j+1) := ⟨p.val-i, by omega⟩
  have ha : (⟨i+a.val, by have := a.isLt; omega⟩ : Fin (k+1)) = p :=
    Fin.ext (by dsimp [a]; omega)
  simpa only [pdSeg, ha] using congrFun he a

/-- Cutting at a fixed vertex embeds full tuples into prefix/suffix pairs. No adjacency
or endpoint hypotheses are needed for this injection. -/
theorem pdSeg_pair_injective (i : ℕ) (hi : i ≤ k) : Function.Injective
    (fun w : PDW V k ↦ (pdSeg w 0 i (by omega), pdSeg w i (k-i) (by omega))) := by
  intro w w' he
  funext p
  by_cases hp : p.val ≤ i
  · exact pdSeg_agree (i := 0) (j := i) (h := by omega) (congrArg Prod.fst he) p (by omega) (by omega)
  · exact pdSeg_agree (i := i) (j := k-i) (h := by omega) (congrArg Prod.snd he) p (by omega) (by have := p.isLt; omega)

/-- Use a prefix fiber `P` and a suffix fiber `Q` at a fixed cut to count arbitrary
families `A`: the shared vertex and the external endpoints can already be pinned in
`P` and `Q`. No gluing-surjectivity is needed. -/
theorem card_le_of_pdSeg_pair (i : ℕ) (hi : i ≤ k) (A : Finset (PDW V k))
    (P : Finset (PDW V i)) (Q : Finset (PDW V (k-i)))
    (hP : ∀ w ∈ A, pdSeg w 0 i (by omega) ∈ P)
    (hQ : ∀ w ∈ A, pdSeg w i (k-i) (by omega) ∈ Q) :
    A.card ≤ P.card * Q.card := by
  rw [← Finset.card_product]
  exact Finset.card_le_card_of_injOn _
    (fun w hw ↦ Finset.mem_product.mpr ⟨hP w hw, hQ w hw⟩) (pdSeg_pair_injective i hi).injOn

/-- After both endpoints are fixed, deleting them loses no information. -/
theorem pdSeg_inner_ext {j : ℕ} {w w' : PDW V (j+2)} (h0 : w 0 = w' 0)
    (he : pdSeg w 1 j (by omega) = pdSeg w' 1 j (by omega))
    (hL : w (Fin.last (j+2)) = w' (Fin.last (j+2))) : w = w' := by
  funext p
  by_cases hp : p.val = 0
  · simpa only [show p = 0 from Fin.ext hp] using h0
  by_cases hq : p.val = j+2
  · simpa only [show p = Fin.last (j+2) from Fin.ext hq] using hL
  exact pdSeg_agree he p (by omega) (by have := p.isLt; omega)

/-- Two exterior slices determine a full tuple if its specified interior slice is fixed. -/
theorem pdSeg_three_ext {w w' : PDW V k} (i j : ℕ) (h : i+j ≤ k)
    (hP : pdSeg w 0 i (by omega) = pdSeg w' 0 i (by omega))
    (hM : pdSeg w i j h = pdSeg w' i j h)
    (hQ : pdSeg w (i+j) (k-(i+j)) (by omega) = pdSeg w' (i+j) (k-(i+j)) (by omega)) :
    w = w' := by
  funext p
  by_cases hp : p.val ≤ i
  · exact pdSeg_agree hP p (by omega) (by omega)
  by_cases hq : p.val ≤ i+j
  · exact pdSeg_agree hM p (by omega) hq
  exact pdSeg_agree hQ p (by omega) (by have := p.isLt; omega)

/-- A vertex and the suffix after it determine the tuple. -/
theorem pdSeg_tail_ext {j : ℕ} {w w' : PDW V (j+1)} (h0 : w 0 = w' 0)
    (he : pdSeg w 1 j (by omega) = pdSeg w' 1 j (by omega)) : w = w' := by
  funext p
  by_cases hp : p.val = 0
  · simpa only [show p = 0 from Fin.ext hp] using h0
  exact pdSeg_agree he p (by omega) (by have := p.isLt; omega)

end Tuple

section Membership

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ} {w : PDW V k}

@[simp] theorem mem_pdWalks : w ∈ pdWalks G k ↔ ∀ p : Fin k, G.Adj (w p.castSucc) (w p.succ) := by
  classical
  simp [pdWalks]

@[simp] theorem mem_pdPaths : w ∈ pdPaths G k ↔ w ∈ pdWalks G k ∧ Function.Injective w := by
  classical
  simp only [pdPaths, Finset.mem_filter]

@[simp] theorem mem_pdFib {S : Finset (PDW V k)} {u v : V} :
    w ∈ pdFib S u v ↔ w ∈ S ∧ w 0 = u ∧ w (Fin.last k) = v := by
  classical
  simp [pdFib]

theorem pdSeg_mem_walks (hw : w ∈ pdWalks G k) (i j : ℕ) (h : i+j ≤ k) :
    pdSeg w i j h ∈ pdWalks G j := by
  exact mem_pdWalks.mpr fun p ↦ mem_pdWalks.mp hw ⟨i+p.val, by have := p.isLt; omega⟩

omit [Fintype V] in
theorem pdSeg_injective (hw : Function.Injective w) (i j : ℕ) (h : i+j ≤ k) :
    Function.Injective (pdSeg w i j h) := by
  intro p q he
  apply Fin.ext
  have hh := congrArg Fin.val (hw he)
  dsimp at hh
  omega

theorem pdSeg_mem_paths (hw : w ∈ pdPaths G k) (i j : ℕ) (h : i+j ≤ k) :
    pdSeg w i j h ∈ pdPaths G j :=
  mem_pdPaths.mpr ⟨pdSeg_mem_walks (mem_pdPaths.mp hw).1 i j h,
    pdSeg_injective (mem_pdPaths.mp hw).2 i j h⟩

end Membership

section Counting

open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

section UpperBounds

variable [DecidableEq V]

/-- From a prescribed initial vertex there are at most `D^k` walks of length `k`. -/
theorem card_pdWalks_first_le (hD : ∀ x, G.degree x ≤ D) (k : ℕ) (x : V) :
    ((pdWalks G k).filter (fun w ↦ w 0 = x)).card ≤ D^k := by
  induction k generalizing x with
  | zero =>
    rw [pow_zero, Finset.card_le_one_iff]
    intro a b ha hb
    funext p
    rw [show p = 0 from Fin.ext (by have := p.isLt; simp only [Fin.val_zero]; omega)]
    exact (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
  | succ k ih =>
    let T := (pdWalks G k).filter (fun w ↦ w 0 ∈ G.neighborFinset x)
    have hT : ((pdWalks G (k+1)).filter (fun w ↦ w 0 = x)).card ≤ T.card := by
      apply Finset.card_le_card_of_injOn (fun w ↦ pdSeg w 1 k (by omega))
      · intro w hw
        obtain ⟨hw, hw0⟩ := Finset.mem_filter.mp hw
        refine Finset.mem_filter.mpr ⟨pdSeg_mem_walks hw _ _ (by omega), ?_⟩
        apply (G.mem_neighborFinset _ _).mpr
        rw [← hw0]
        exact mem_pdWalks.mp hw 0
      · intro a ha b hb hab
        exact pdSeg_tail_ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) hab
    calc
      _ ≤ T.card := hT
      _ = ∑ y ∈ G.neighborFinset x, ((pdWalks G k).filter (fun w ↦ w 0 = y)).card :=
        (Finset.sum_card_fiberwise_eq_card_filter _ _ _).symm
      _ ≤ ∑ _y ∈ G.neighborFinset x, D^k := Finset.sum_le_sum fun y _ ↦ ih y
      _ = G.degree x * D^k := by simp
      _ ≤ D * D^k := Nat.mul_le_mul_right _ (hD x)
      _ = D^(k+1) := by rw [pow_succ']

/-- Reversal gives the same bound at the terminal vertex. -/
theorem card_pdWalks_last_le (hD : ∀ x, G.degree x ≤ D) (k : ℕ) (x : V) :
    ((pdWalks G k).filter (fun w ↦ w (Fin.last k) = x)).card ≤ D^k := by
  refine le_trans ?_ (card_pdWalks_first_le hD k x)
  apply Finset.card_le_card_of_injOn (fun w : PDW V k ↦ w ∘ Fin.rev)
  · intro w hw
    obtain ⟨hw, hend⟩ := Finset.mem_filter.mp hw
    refine Finset.mem_filter.mpr ⟨mem_pdWalks.mpr (fun p ↦ ?_), by simpa using hend⟩
    simpa only [Function.comp_apply, Fin.rev_castSucc, Fin.rev_succ] using
      (mem_pdWalks.mp hw p.rev).symm
  · intro a _ b _ he
    funext p
    simpa only [Function.comp_apply, Fin.rev_rev] using congrFun he p.rev

/-- For a *particular* specified interior tuple, choices outside it consist of a backward
walk ending at its start and a forward walk beginning at its end. -/
theorem card_pdWalks_seg_eq_le (hD : ∀ x, G.degree x ≤ D) {k : ℕ}
    (i j : ℕ) (h : i+j ≤ k) (s : PDW V j) :
    ((pdWalks G k).filter (fun w ↦ pdSeg w i j h = s)).card ≤ D^(k-j) := by
  let P := (pdWalks G i).filter (fun w ↦ w (Fin.last i) = s 0)
  let Q := (pdWalks G (k-(i+j))).filter (fun w ↦ w 0 = s (Fin.last j))
  have hh : ((pdWalks G k).filter (fun w ↦ pdSeg w i j h = s)).card ≤ (P ×ˢ Q).card := by
    apply Finset.card_le_card_of_injOn
      (fun w : PDW V k ↦ (pdSeg w 0 i (by omega), pdSeg w (i+j) (k-(i+j)) (by omega)))
    · intro w hw
      obtain ⟨hw, hseg⟩ := Finset.mem_filter.mp hw
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨pdSeg_mem_walks hw _ _ (by omega), ?_⟩,
        Finset.mem_filter.mpr ⟨pdSeg_mem_walks hw _ _ (by omega), ?_⟩⟩
      · simpa only [pdSeg_zero, pdSeg_last, Nat.zero_add] using congrFun hseg 0
      · simpa only [pdSeg_zero, pdSeg_last] using congrFun hseg (Fin.last j)
    · intro a ha b hb he
      exact pdSeg_three_ext i j h (congrArg Prod.fst he)
        ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) (congrArg Prod.snd he)
  calc
    _ ≤ (P ×ˢ Q).card := hh
    _ = P.card * Q.card := Finset.card_product _ _
    _ ≤ D^i * D^(k-(i+j)) := Nat.mul_le_mul (card_pdWalks_last_le hD i _)
      (card_pdWalks_first_le hD _ _)
    _ = D^(k-j) := by rw [← pow_add, show i+(k-(i+j)) = k-j by omega]

/-- Any prescribed list of length-`j` interior tuples has at most `|S| D^(k-j)`
length-`k` walk extensions when its initial index `i` is fixed. -/
theorem card_pdWalks_seg_le (hD : ∀ x, G.degree x ≤ D) {k : ℕ}
    (i j : ℕ) (h : i+j ≤ k) (S : Finset (PDW V j)) :
    ((pdWalks G k).filter (fun w ↦ pdSeg w i j h ∈ S)).card ≤ S.card * D^(k-j) := by
  calc
    _ = ∑ s ∈ S, ((pdWalks G k).filter (fun w ↦ pdSeg w i j h = s)).card :=
      (Finset.sum_card_fiberwise_eq_card_filter _ _ _).symm
    _ ≤ ∑ _s ∈ S, D^(k-j) := Finset.sum_le_sum fun s _ ↦ card_pdWalks_seg_eq_le hD i j h s
    _ = _ := by simp

end UpperBounds

omit [DecidableRel G.Adj] in
/-- Append one fresh neighbor to an injective walk. -/
theorem pdSnoc_mem_paths {k : ℕ} {w : PDW V k} {x : V} (hw : w ∈ pdPaths G k)
    (ha : G.Adj (w (Fin.last k)) x) (hf : x ∉ Set.range w) :
    Fin.snoc (α := fun _ ↦ V) w x ∈ pdPaths G (k+1) := by
  obtain ⟨hw, hi⟩ := mem_pdPaths.mp hw
  refine mem_pdPaths.mpr ⟨mem_pdWalks.mpr (fun p ↦ ?_), Fin.snoc_injective_of_injective hi hf⟩
  refine Fin.lastCases ?_ (fun t ↦ ?_) p
  · simpa only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last] using ha
  · simpa only [← Fin.castSucc_succ, Fin.snoc_castSucc] using mem_pdWalks.mp hw t

@[simp] theorem card_pdPaths_zero (G : SimpleGraph V) : (pdPaths G 0).card = Fintype.card V := by
  have h : pdPaths G 0 = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro w
    refine mem_pdPaths.mpr ⟨mem_pdWalks.mpr (fun p ↦ p.elim0), ?_⟩
    intro a b _
    exact Fin.ext (by have := a.isLt; have := b.isLt; omega)
  simp [h, PDW]

/-- At most `k+1` vertices have already been used, so at least `d-(k+1)` distinct
extensions of each path survive. Snoc is injective on (old path, new vertex) pairs. -/
theorem card_pdPaths_grow {d : ℕ} (hd : ∀ x, d ≤ G.degree x) (k : ℕ) :
    (pdPaths G k).card * (d-(k+1)) ≤ (pdPaths G (k+1)).card := by
  let A := pdPaths G k
  let N (w : PDW V k) := G.neighborFinset (w (Fin.last k)) \ Finset.univ.image w
  have hN (w : PDW V k) : d-(k+1) ≤ (N w).card := by
    have hb : (Finset.univ.image w).card ≤ k+1 := by
      simpa only [Finset.card_univ, Fintype.card_fin] using (Finset.card_image_le (s := Finset.univ) (f := w))
    have hsub := Finset.le_card_sdiff (Finset.univ.image w) (G.neighborFinset (w (Fin.last k)))
    rw [G.card_neighborFinset_eq_degree] at hsub
    have := hd (w (Fin.last k))
    dsimp only [N]
    omega
  calc
    _ = ∑ _w ∈ A, (d-(k+1)) := by simp [A]
    _ ≤ ∑ w ∈ A, (N w).card := Finset.sum_le_sum fun w _ ↦ hN w
    _ = (A.sigma N).card := (Finset.card_sigma _ _).symm
    _ ≤ _ := by
      apply Finset.card_le_card_of_injOn (fun t : Sigma (fun _ : PDW V k ↦ V) ↦
        Fin.snoc (α := fun _ ↦ V) t.1 t.2)
      · intro ⟨w,x⟩ ht
        obtain ⟨hw, hx⟩ := Finset.mem_sigma.mp ht
        obtain ⟨hn, hf⟩ := Finset.mem_sdiff.mp hx
        refine pdSnoc_mem_paths hw ((G.mem_neighborFinset _ _).mp hn) ?_
        rintro ⟨p, he⟩
        exact hf (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, he⟩)
      · intro ⟨w,x⟩ _ ⟨z,y⟩ _ he
        obtain ⟨h₁,h₂⟩ := Fin.snoc_inj.mp he
        change w = z at h₁
        change x = y at h₂
        subst z
        subst y
        rfl

/-- A uniform branching factor valid at every one of the `k` extension steps. -/
theorem card_pdPaths_greedy {d : ℕ} (hd : ∀ x, d ≤ G.degree x) (k : ℕ) :
    Fintype.card V * (d-k)^k ≤ (pdPaths G k).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Nat.mul_assoc]
    apply le_trans _ (card_pdPaths_grow hd k)
    exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by omega : d-(k+1) ≤ d-k) k)).trans ih)

/-- Denominator-free path lower bound at the density scale. Take `k = L+2`. -/
theorem card_pdPaths_lower {d : ℕ} (hd : ∀ x, d ≤ G.degree x) (k : ℕ) (hk : 2*(k+1) ≤ d) :
    Fintype.card V * d^k ≤ 2^k * (pdPaths G k).card := by
  calc
    _ ≤ Fintype.card V * (2*(d-k))^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = 2^k * (Fintype.card V * (d-k)^k) := by rw [mul_pow]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (card_pdPaths_greedy hd k)

/-- Integer-division version; even `d = 2*k` suffices. -/
theorem card_pdPaths_lower_half {d : ℕ} (hd : ∀ x, d ≤ G.degree x) (k : ℕ) (hk : 2*k ≤ d) :
    Fintype.card V * (d/2)^k ≤ (pdPaths G k).card :=
  (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : d/2 ≤ d-k) k)).trans
    (card_pdPaths_greedy hd k)

end Counting

section FiberTools

variable {V : Type*} [Fintype V] {k : ℕ}

theorem pdFib_subset (A : Finset (PDW V k)) (x y : V) : pdFib A x y ⊆ A :=
  fun _ hw ↦ (mem_pdFib.mp hw).1

theorem pdFib_mono {A B : Finset (PDW V k)} (h : A ⊆ B) (x y : V) : pdFib A x y ⊆ pdFib B x y :=
  fun _ hw ↦ mem_pdFib.mpr ⟨h (mem_pdFib.mp hw).1, (mem_pdFib.mp hw).2⟩

/-- Length-one fibers need no graph or regularity assumption. -/
theorem card_pdFib_one_le (A : Finset (PDW V 1)) (x y : V) : (pdFib A x y).card ≤ 1 := by
  rw [Finset.card_le_one_iff]
  intro a b ha hb
  obtain ⟨_,ha0,ha1⟩ := mem_pdFib.mp ha
  obtain ⟨_,hb0,hb1⟩ := mem_pdFib.mp hb
  funext p
  fin_cases p
  · exact ha0.trans hb0.symm
  · exact ha1.trans hb1.symm

theorem card_eq_sum_card_pdFib (A : Finset (PDW V k)) :
    A.card = ∑ z : V × V, (pdFib A z.1 z.2).card := by
  classical
  let f (w : PDW V k) := (w 0, w (Fin.last k))
  rw [Finset.card_eq_sum_card_fiberwise (s := A) (t := Finset.univ) (f := f)
    (fun _ _ ↦ Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro z _
  congr 1
  ext w
  simp [f, Prod.ext_iff]

/-- Pick dense ordered endpoints without introducing rounded division. -/
theorem exists_card_le_pdFib [Nonempty V] (A : Finset (PDW V k)) :
    ∃ x y : V, A.card ≤ (Fintype.card V)^2 * (pdFib A x y).card := by
  classical
  obtain ⟨z, _, hz⟩ := Finset.exists_max_image Finset.univ
    (fun z : V × V ↦ (pdFib A z.1 z.2).card) Finset.univ_nonempty
  refine ⟨z.1, z.2, ?_⟩
  calc
    _ = ∑ p : V × V, (pdFib A p.1 p.2).card := card_eq_sum_card_pdFib A
    _ ≤ ∑ _p : V × V, (pdFib A z.1 z.2).card := Finset.sum_le_sum hz
    _ = _ := by simp [pow_two]

variable [DecidableEq V]

/-- Pin an additional vertex `z` at the cut `i` in a common-endpoint family. If each
proper segment image has fibers of size at most `B`, the right hand side is at most `B²`. -/
theorem card_pdFib_pin_le (A : Finset (PDW V k)) (i : ℕ) (hi : i ≤ k) (x y z : V) :
    ((pdFib A x y).filter (fun w ↦ w ⟨i, by omega⟩ = z)).card ≤
      (pdFib (A.image (fun w ↦ pdSeg w 0 i (by omega))) x z).card *
      (pdFib (A.image (fun w ↦ pdSeg w i (k-i) (by omega))) z y).card := by
  apply card_le_of_pdSeg_pair i hi
  · intro w hw
    obtain ⟨hw, hz⟩ := Finset.mem_filter.mp hw
    obtain ⟨hw, h0, _⟩ := mem_pdFib.mp hw
    exact mem_pdFib.mpr ⟨Finset.mem_image_of_mem _ hw, h0, by simpa only [pdSeg_last, Nat.zero_add] using hz⟩
  · intro w hw
    obtain ⟨hw, hz⟩ := Finset.mem_filter.mp hw
    obtain ⟨hw, _, hL⟩ := mem_pdFib.mp hw
    refine mem_pdFib.mpr ⟨Finset.mem_image_of_mem _ hw, hz, ?_⟩
    rw [pdSeg_last]
    exact (congrArg w (Fin.ext (by change i+(k-i) = k; omega))).trans hL

/-- For fixed external endpoints, the multiplicity of an ordered pair of adjacent-to-end
vertices is bounded by its fiber in the central segment image. -/
theorem card_pdFib_inner_pair_le {j : ℕ} (A : Finset (PDW V (j+2))) (x y a b : V) :
    ((pdFib A x y).filter (fun w ↦ w ⟨1, by omega⟩ = a ∧ w ⟨j+1, by omega⟩ = b)).card ≤
      (pdFib (A.image (fun w ↦ pdSeg w 1 j (by omega))) a b).card := by
  apply Finset.card_le_card_of_injOn (fun w : PDW V (j+2) ↦ pdSeg w 1 j (by omega))
  · intro w hw
    obtain ⟨hw, ha, hb⟩ := Finset.mem_filter.mp hw
    exact mem_pdFib.mpr ⟨Finset.mem_image_of_mem _ (mem_pdFib.mp hw).1, ha,
      by simpa only [pdSeg_last, Nat.add_comm 1 j] using hb⟩
  · intro w hw w' hw' he
    obtain ⟨_, h0, hL⟩ := mem_pdFib.mp (Finset.mem_filter.mp hw).1
    obtain ⟨_, h0', hL'⟩ := mem_pdFib.mp (Finset.mem_filter.mp hw').1
    exact pdSeg_inner_ext (h0.trans h0'.symm) he (hL.trans hL'.symm)

end FiberTools

end Erdos571
