import Submission.Bose

/-! # Microscopic ordered gap tests for three-sum uniqueness

Three disjointly labelled vertices with successive gaps in prescribed short windows
make a tri-coloured sum-free record. The triangle removal lemma limits the number
of these records independently of the positions of the windows.
-/

open Finset SimpleGraph SimpleGraph.TripartiteFromTriangles
namespace Erdos241.GapTriples

/-- A version of arithmetic triangle removal for a list of disjoint sum triples. -/
theorem arithmetic_matching {ι G : Type*} [Fintype ι] [AddCommGroup G] [Fintype G]
    (x y : ι → G)
    (hm : ∀ i j h, x i + y j = x h + y h → i = h ∧ j = h)
    (ε : ℝ) (hε : 0 < ε) (hG : cornersTheoremBound ε ≤ Fintype.card G) :
    (Fintype.card ι : ℝ) < ε * Fintype.card G := by
  classical
  have hi : Function.Injective x := fun i j h ↦ (hm i j j (by rw [h])).1
  have hj : Function.Injective y := fun i j h ↦ (hm j i j (by rw [h])).2
  have hs : Function.Injective (fun i ↦ x i + y i) := fun i j h ↦ (hm i i j h).1
  let φ (z : ι × G) := (z.2,z.2+x z.1,z.2+(x z.1+y z.1))
  let t := univ.image φ
  have hmem {a b c : G} : (a,b,c) ∈ t ↔ ∃ i, b=a+x i ∧ c=b+y i := by
    change (a,b,c) ∈ univ.image φ ↔ _
    simp only [mem_image, mem_univ, true_and, Prod.exists, φ, Prod.mk.injEq]
    constructor
    · rintro ⟨i,_,rfl,rfl,rfl⟩
      exact ⟨i,rfl,(add_assoc ..).symm⟩
    · rintro ⟨i,rfl,rfl⟩
      exact ⟨i,_,rfl,rfl,(add_assoc ..).symm⟩
  have inj : Function.Injective φ := by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    simp only [φ,Prod.mk.injEq] at h
    obtain ⟨rfl,e,_⟩ := h
    exact Prod.ext (hi (add_left_cancel e)) rfl
  have hc : t.card = Fintype.card ι * Fintype.card G := by simp [t,card_image_of_injective _ inj]
  let : ExplicitDisjoint t := by
    constructor
    · intro a b c a' h h'
      obtain ⟨i,ei,fi⟩ := hmem.mp h
      obtain ⟨j,ej,fj⟩ := hmem.mp h'
      have ij : i=j := hj (add_left_cancel (fi.symm.trans fj))
      subst j
      exact add_right_cancel (ei.symm.trans ej)
    · intro a b c b' h h'
      obtain ⟨i,rfl,rfl⟩ := hmem.mp h
      obtain ⟨j,rfl,e⟩ := hmem.mp h'
      simp only [add_assoc,add_right_inj] at e
      rw [hs e]
    · intro a b c c' h h'
      obtain ⟨i,rfl,rfl⟩ := hmem.mp h
      obtain ⟨j,e,rfl⟩ := hmem.mp h'
      rw [hi (add_left_cancel e)]
  let : NoAccidental t := by
    constructor
    intro a a' b b' c c' habc hb hc
    obtain ⟨i,h'b,hi'⟩ := hmem.mp habc
    obtain ⟨j,rfl,hj'⟩ := hmem.mp hb
    obtain ⟨l,rfl,hl⟩ := hmem.mp hc
    have he := hi'.symm.trans hj'
    rw [add_assoc,add_assoc] at he
    exact Or.inr (Or.inl (congrArg (a+·) (congrArg x (hm l i j (add_left_cancel he)).1)))
  have hic := Fintype.card_le_of_injective x hi
  have hg0 := Fintype.card_pos (α := G)
  by_contra! bad
  have he1 : ε ≤ 1 := by
    apply (mul_le_mul_iff_left₀ (show 0 < (Fintype.card G : ℝ) by positivity)).mp
    · simpa using bad.trans (Nat.cast_le.mpr hic)
  have hfar : (graph t).FarFromTriangleFree (ε/9) := by
    apply farFromTriangleFree
    rw [hc]; push_cast
    nlinarith only [mul_le_mul_of_nonneg_right bad (show (0:ℝ)≤Fintype.card G by positivity)]
  have hrem := hfar.le_card_cliqueFinset
  rw [card_triangles,hc] at hrem
  rw [cornersTheoremBound,Nat.add_one_le_iff,Nat.floor_lt' (by omega),inv_lt_iff_one_lt_mul₀' (by positivity)] at hG
  apply hG.not_ge
  apply (mul_le_mul_iff_left₀ (show 0 < (Fintype.card G : ℝ)^2 by positivity)).mp
  · have h₁ := hrem.trans (Nat.cast_le.mpr (Nat.mul_le_mul_right _ hic))
    convert h₁ using 1 <;> simp <;> ring

/-- In a family of blocks of three ordered labels, the two successive gaps cannot
both recur to `H`-site precision on a positive fraction of `H` blocks. -/
theorem short_gap_blocks {A I : Finset ℕ} (hu : UniqueSums A 3) (a : ℕ → ℕ)
    (hmono : StrictMono a) {L R H : ℕ} (ha : ∀ i ∈ I,
      a (3*i) ∈ A ∧ a (3*i+1) ∈ A ∧ a (3*i+2) ∈ A)
    (hgap : ∀ i ∈ I, let x := a (3*i+1)-a (3*i); let y := a (3*i+2)-a (3*i+1)
      L ≤ x ∧ x ≤ L+H ∧ R ≤ y ∧ y ≤ R+H)
    (ε : ℝ) (hε : 0 < ε) (hH : cornersTheoremBound ε ≤ 2*H+1) :
    (I.card : ℝ) < ε*(2*H+1) := by
  classical
  let N := 2*H+1
  let x (i : I) := a (3*i.val+1)-a (3*i.val)-L
  let y (i : I) := a (3*i.val+2)-a (3*i.val+1)-R
  have hx (i : I) : x i ≤ H := by dsimp [x]; have := (hgap i i.2).2.1; omega
  have hy (i : I) : y i ≤ H := by dsimp [y]; have := (hgap i i.2).2.2.2; omega
  have hm (i j h : I) : (x i : ZMod N) + y j = (x h : ZMod N) + y h → i=h ∧ j=h := by
    intro e
    have e' : x i + y j = x h + y h := CharP.natCast_injOn_Iio (ZMod N) N
        (show x i+y j < N by dsimp [N]; have := hx i; have := hy j; omega)
        (show x h+y h < N by dsimp [N]; have := hx h; have := hy h; omega) (by push_cast; exact e)
    dsimp [x,y] at e'
    have up (u : I) : a (3*u.val) ≤ a (3*u.val+1) ∧ a (3*u.val+1) ≤ a (3*u.val+2) :=
      ⟨hmono.monotone (by omega),hmono.monotone (by omega)⟩
    have e'' : a (3*i.val+1) + a (3*j.val+2) + a (3*h.val) =
        a (3*i.val) + a (3*j.val+1) + a (3*h.val+2) := by
      have := (hgap i i.2).1; have := (hgap j j.2).2.2.1
      have := (hgap h h.2).1; have := (hgap h h.2).2.2.1
      have := up i; have := up j; have := up h
      omega
    let P : Multiset ℕ := {a (3*i.val+1),a (3*j.val+2),a (3*h.val)}
    let Q : Multiset ℕ := {a (3*i.val),a (3*j.val+1),a (3*h.val+2)}
    have eq : P=Q := by
      apply hu
      · simp [P]
      · simp [Q]
      · simp [P,(ha i i.2).2.1,(ha j j.2).2.2,(ha h h.2).1]
      · simp [Q,(ha i i.2).1,(ha j j.2).2.1,(ha h h.2).2.2]
      · simpa [P,Q,add_assoc] using e''
    have hi : a (3*h.val) ∈ Q := eq ▸ (show a (3*h.val) ∈ P by simp [P])
    have hj : a (3*j.val+2) ∈ Q := eq ▸ (show a (3*j.val+2) ∈ P by simp [P])
    simp [Q,hmono.injective.eq_iff] at hi hj
    exact ⟨(hi.resolve_right (by omega)).symm, hj.resolve_left (by omega)⟩
  let : NeZero N := ⟨by dsimp [N]; omega⟩
  have := arithmetic_matching (fun i : I ↦ (x i : ZMod N)) (fun i : I ↦ (y i : ZMod N)) hm ε hε
    (show cornersTheoremBound ε ≤ Fintype.card (ZMod N) by simpa [N] using hH)
  simpa [N] using this

private lemma sum_three_blocks (g : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ range n, (g (3*i) + g (3*i+1)) ≤ ∑ j ∈ range (3*n), g j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 3*(n+1) = 3*n+1+1+1 by omega, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ]
    omega

/-- Uniformly over increasing `B₃` rulers with `k` gaps, the maximum gap exceeds
the mean gap by `ω(k)`. In particular this does not assume a cubic diameter. -/
theorem eventually_largest_gap (C : ℕ) : ∀ᶠ k : ℕ in Filter.atTop,
    ∀ (A : Finset ℕ) (a : ℕ → ℕ) (G : ℕ), UniqueSums A 3 → StrictMono a →
      (∀ i ≤ k, a i ∈ A) → (∀ i < k, a (i+1) - a i ≤ G) →
      a k - a 0 + C*k^2 ≤ k*G := by
  let b := 12*(C+1)
  let ε := (36*(b:ℝ))⁻¹
  have hb : 0 < b := by dsimp [b]; omega
  have hε : 0 < ε := by dsimp [ε]; positivity
  filter_upwards [Filter.eventually_ge_atTop (12 : ℕ),Filter.eventually_ge_atTop (cornersTheoremBound ε)] with k hk hkb
  intro A a G hu hmono hmem hbound
  let H := b*k
  let n := k/3
  let g (i : ℕ) := a (i+1)-a i
  let s (i : ℕ) := G - g i
  let good := (range n).filter fun i ↦ G-H ≤ g (3*i) ∧ G-H ≤ g (3*i+1)
  have ihk (i : ℕ) (hi : i < n) : 3*i+2 < k := by dsimp [n] at hi; omega
  have hG' : cornersTheoremBound ε ≤ 2*H+1 := by
    have : k ≤ H := Nat.le_mul_of_pos_left _ hb
    omega
  have ht := short_gap_blocks (I := good) hu a hmono (H := H) (L := G-H) (R := G-H)
    (by intro i hi; have := ihk i (mem_range.mp (mem_filter.mp hi).1); exact ⟨hmem _ (by omega),hmem _ (by omega),hmem _ (by omega)⟩)
    (by
      intro i hi
      obtain ⟨hin,hx,hy⟩ := mem_filter.mp hi
      have hi' := ihk i (mem_range.mp hin)
      have h₂ := hbound (3*i) (by omega)
      have h₃ := hbound (3*i+1) (by omega)
      have he : 3*i+1+1 = 3*i+2 := by omega
      rw [he] at h₃
      exact ⟨hx,by omega,hy,by omega⟩) ε hε hG'
  have hg : good.card * 12 ≤ k := by
    have ht' : (good.card : ℝ) * (36*b) < 2*((b:ℝ)*k)+1 := by
      change (good.card:ℝ) < (36*(b:ℝ))⁻¹ * (2*((b*k:ℕ):ℝ)+1) at ht
      rw [Nat.cast_mul b k,inv_mul_eq_div] at ht
      exact (lt_div_iff₀ (by positivity)).mp ht
    have ht'' : good.card*(36*b) ≤ 2*(b*k) := by
      have : good.card*(36*b) < 2*(b*k)+1 := by exact_mod_cast ht'
      omega
    apply Nat.le_of_mul_le_mul_left (c := b) _ hb
    nlinarith only [ht'']
  have hcount : H * (n-good.card) ≤ ∑ i ∈ range n, (s (3*i) + s (3*i+1)) := by
    let bad := (range n) \ good
    have hbc : bad.card = n-good.card := by
      dsimp [bad]; rw [card_sdiff_of_subset (filter_subset ..),card_range]
    rw [← hbc, Nat.mul_comm, ← Nat.nsmul_eq_mul, ← sum_const]
    apply le_trans (Finset.sum_le_sum (g := fun i ↦ s (3*i) + s (3*i+1)) ?_) (sum_le_sum_of_subset (show bad ⊆ range n from sdiff_subset))
    · intro i hi
      have hnot := (mem_sdiff.mp hi).2
      have hin := (mem_sdiff.mp hi).1
      by_cases e : G-H ≤ g (3*i)
      · have f : ¬ G-H ≤ g (3*i+1) := fun f ↦ hnot (mem_filter.mpr ⟨hin,e,f⟩)
        dsimp [s]; omega
      · dsimp [s]; omega
  have hlen : ∑ i ∈ range k, (s i + g i) = k*G := by
    trans ∑ _ ∈ range k, G
    · apply sum_congr rfl
      intro i hi
      exact Nat.sub_add_cancel (hbound _ (mem_range.mp hi))
    · simp
  rw [sum_add_distrib, show (∑ i ∈ range k, g i)=a k - a 0 from sum_range_tsub hmono.monotone k] at hlen
  have htall : H * (n-good.card) ≤ ∑ i ∈ range k, s i := hcount.trans <|
    (sum_three_blocks s n).trans <| sum_le_sum_of_subset (range_subset_range.mpr (by dsimp [n]; omega))
  have hng : k ≤ 12*(n-good.card) := by dsimp [n]; omega
  have hck : C*k^2 ≤ H*(n-good.card) := by
    dsimp [H,b]; nlinarith only [Nat.mul_le_mul_left (C*k) hng]
  omega

end Erdos241.GapTriples
