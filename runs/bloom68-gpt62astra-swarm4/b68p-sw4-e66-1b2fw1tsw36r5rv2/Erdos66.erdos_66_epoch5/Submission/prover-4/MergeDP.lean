import Submission.MergeLimbs

/-!
# From row bounds to counts of actual residues

Below position `l` the physical gates are trivial. If the tag modulus `U`
divides the bottom physical modulus `D`, every residue in the full physical
period has three limbs: tag, free middle digit of radix `W = D/U`, and active
physical quotient. `cyclicCount_bounds` applies `globalCount_bounds` to the
two outer lanes. Its multiplicative factors are `W-1` and `W+1`.
-/

noncomputable section
namespace Erdos66.Radix
open Finset

/-- Keep the physical positions aligned with the tags, but replace each
unconstrained position below `l` by the unit radix. -/
def clipBase (M : ℕ → ℕ) (l f : ℕ) : ℕ := if f < l then 1 else M f

@[simp] theorem clipBase_of_lt (M : ℕ → ℕ) {l f : ℕ} (hf : f < l) : clipBase M l f = 1 :=
  if_pos hf

@[simp] theorem clipBase_of_le (M : ℕ → ℕ) {l f : ℕ} (hf : l ≤ f) : clipBase M l f = M f :=
  if_neg (not_lt.mpr hf)

theorem prodBase_clipBase_one (M : ℕ → ℕ) {l j : ℕ} (hj : j ≤ l) :
    prodBase (clipBase M l) j = 1 :=
  prod_eq_one fun _ hf ↦ clipBase_of_lt M ((mem_range.mp hf).trans_le hj)

/-- The upper-limb radix has the correct size, including `l = j`. -/
theorem prodBase_mul_clipBase (M : ℕ → ℕ) {l j : ℕ} (hj : l ≤ j) :
    prodBase M l * prodBase (clipBase M l) j = prodBase M j := by
  induction j, hj using Nat.le_induction with
  | base => rw [prodBase_clipBase_one M le_rfl, mul_one]
  | succ j hj ih => rw [prodBase_succ, clipBase_of_le M hj, ←mul_assoc, ih, prodBase_succ]

theorem prodBase_clipBase (M : ℕ → ℕ) {l j : ℕ} (hj : l ≤ j) (hM : ∀ f, 0 < M f) :
    prodBase (clipBase M l) j = prodBase M j / prodBase M l := by
  rw [←prodBase_mul_clipBase M hj, Nat.mul_div_cancel_left _ (prodBase_pos M l (fun f _ ↦ hM f))]

@[simp] theorem digit_clipBase_of_lt (M : ℕ → ℕ) {l f : ℕ} (hf : f < l) (q : ℕ) :
    digit (clipBase M l) f q = 0 := by simp only [digit,clipBase_of_lt M hf,Nat.mod_one]

/-- On the active positions the DP target (and likewise each upper limb)
has the actual physical digit, with no reindexing or carry correction. -/
theorem digit_clipBase (M : ℕ → ℕ) {l f : ℕ} (hf : l ≤ f) (n : ℕ) :
    digit (clipBase M l) f (n / prodBase M l) = digit M f n := by
  simp only [digit, clipBase_of_le M hf, Nat.div_div_eq_div_mul, prodBase_mul_clipBase M hf]

theorem prodBase_dvd (q : ℕ → ℕ) {i j : ℕ} (h : i ≤ j) : prodBase q i ∣ prodBase q j := by
  induction j, h using Nat.le_induction with
  | base => rfl
  | succ j _ ih => rw [prodBase_succ]; exact dvd_mul_of_dvd_left ih _

/-- Any multiple of the tag/physical prefix modulus is a period of each earlier digit. -/
theorem digit_mod_of_dvd (q : ℕ → ℕ) {f m : ℕ} (hd : prodBase q (f+1) ∣ m) (n : ℕ) :
    digit q f (n % m) = digit q f n := by
  have e (a : ℕ) : digit q f a = a % prodBase q (f+1) / prodBase q f := by
    rw [prodBase_succ, Nat.mod_mul_right_div_self]; rfl
  rw [e, e n, Nat.mod_mod_of_dvd n hd]

theorem digit_mod_prodBase (q : ℕ → ℕ) {f j : ℕ} (hf : f < j) (n : ℕ) :
    digit q f (n % prodBase q j) = digit q f n := digit_mod_of_dvd q (prodBase_dvd q hf) n

/-- Ordered pairs of actual residues in the full physical period, independently
tested on the tag and physical digits of each endpoint. -/
def cyclicSet (K M : ℕ → ℕ) (A B : ℕ → ℕ → ℕ → Prop) (j n : ℕ) :
    Finset (Fin (prodBase M j) × Fin (prodBase M j)) := by
  classical exact univ.filter fun xy ↦
    (xy.1.val + xy.2.val) % prodBase M j = n % prodBase M j ∧
    ∀ f < j, A f (digit K f xy.1) (digit M f xy.1) ∧ B f (digit K f xy.2) (digit M f xy.2)

@[simp] theorem mem_cyclicSet {K M : ℕ → ℕ} {A B : ℕ → ℕ → ℕ → Prop} {j n : ℕ}
    {xy : Fin (prodBase M j) × Fin (prodBase M j)} :
    xy ∈ cyclicSet K M A B j n ↔
      (xy.1.val + xy.2.val) % prodBase M j = n % prodBase M j ∧
      ∀ f < j, A f (digit K f xy.1) (digit M f xy.1) ∧ B f (digit K f xy.2) (digit M f xy.2) := by
  classical simp only [cyclicSet, mem_filter, mem_univ, true_and]

def cyclicCount (K M : ℕ → ℕ) (A B : ℕ → ℕ → ℕ → Prop) (j n : ℕ) : ℕ :=
  (cyclicSet K M A B j n).card

private theorem pack_gate (K M : ℕ → ℕ) (P : ℕ → ℕ → ℕ → Prop) {l j W : ℕ}
    (hK : ∀ f, 0 < K f) (hM : ∀ f, 0 < M f)
    (hfree : ∀ f < l, ∀ i < K f, ∀ d < M f, P f i d)
    (hD : prodBase K j * W = prodBase M l)
    (hC : prodBase K j * (W * prodBase (clipBase M l) j) = prodBase M j)
    {f : ℕ} (hf : f < j) (x : Fin (prodBase K j)) (w : Fin W) (y : Fin (prodBase (clipBase M l) j)) :
    let a := (Merge.pack hC (x,w,y)).val
    P f (digit K f a) (digit M f a) ↔ P f (digit K f x) (digit (clipBase M l) f y) := by
  intro a
  have et : digit K f a = digit K f x := by
    rw [←digit_mod_prodBase K hf a]; exact congrArg (digit K f) (Merge.pack_mod hC x w y)
  rw [et]
  by_cases hfl : f < l
  · rw [digit_clipBase_of_lt M hfl]
    exact iff_of_true (hfree f hfl _ (digit_lt K f x (hK f)) _ (digit_lt M f a (hM f)))
      (hfree f hfl _ (digit_lt K f x (hK f)) 0 (hM f))
  · have ep := digit_clipBase M (not_lt.mp hfl) a
    have eh : a / prodBase M l = y.val := hD ▸ Merge.pack_div hC x w y
    rw [eh] at ep
    rw [ep]

/-- The merge step only needs bounds for the ordinary outer-lane counts at the
two possible incoming physical carries. No hypothesis conditions on the tag exit. -/
theorem cyclicCount_bounds_of_global (K M : ℕ → ℕ) (A B : ℕ → ℕ → ℕ → Prop)
    (l j n : ℕ) (lo hi : ℝ) (hlj : l ≤ j) (hK : ∀ f, 0 < K f) (hM : ∀ f, 0 < M f)
    (hdvd : prodBase K j ∣ prodBase M l)
    (hfree : ∀ f < l, ∀ i < K f, ∀ d < M f, A f i d ∧ B f i d)
    (hg : ∀ b ≤ 1, (globalCount K (clipBase M l) A B j n (n / prodBase M l) 0 b : ℝ) ∈ Set.Icc lo hi) :
    (cyclicCount K M A B j n : ℝ) ∈ Set.Icc
      ((((prodBase M l / prodBase K j : ℕ) : ℝ) - 1) * lo)
      ((((prodBase M l / prodBase K j : ℕ) : ℝ) + 1) * hi) := by
  classical
  let U := prodBase K j
  let W := prodBase M l / U
  let V := prodBase (clipBase M l) j
  have hD : U*W = prodBase M l := Nat.mul_div_cancel' hdvd
  have hC : U*(W*V) = prodBase M j := by rw [←mul_assoc,hD]; exact prodBase_mul_clipBase M hlj
  have hW : 0 < W := Nat.div_pos (Nat.le_of_dvd (prodBase_pos M l (fun f _ ↦ hM f)) hdvd)
    (prodBase_pos K j (fun f _ ↦ hK f))
  let H : Fin W := ⟨n/U % W, Nat.mod_lt _ hW⟩
  let G (b : GuardedCell.Bit) := globalSet K (clipBase M l) A B j n (n/prodBase M l) 0 b.val (fun _ _ ↦ True)
  have hm (w w' : Fin W) (z : Quad U V) :
      Merge.packPair hC ((w,w'),z) ∈ cyclicSet K M A B j n ↔
        w' = GuardedCell.mate H w (Merge.tagCarry z) ∧ z ∈ G (GuardedCell.bump H w (Merge.tagCarry z)) := by
    rw [mem_cyclicSet]
    simp only [Merge.packPair, Equiv.coe_fn_mk]
    rw [Merge.pack_sum_iff hC n H rfl w w' z, Nat.div_div_eq_div_mul n U W, hD]
    simp only [G, globalSet, mem_filter, mem_univ, true_and, and_true]
    have gates (f : ℕ) (hf : f < j) := and_congr
      (pack_gate K M A hK hM (fun a ha i hi d hd ↦ (hfree a ha i hi d hd).1) hD hC hf z.x w z.y)
      (pack_gate K M B hK hM (fun a ha i hi d hd ↦ (hfree a ha i hi d hd).2) hD hC hf z.x' w' z.y')
    have eqg := forall_congr' fun f ↦ forall_congr' (gates f)
    rw [eqg]
    tauto
  unfold cyclicCount
  rw [Merge.card_eq_sum_slices (Merge.packPair hC) _ G Merge.tagCarry H hm]
  exact Merge.sum_slices_bounds G Merge.tagCarry H (fun b ↦ hg b.val (Nat.le_of_lt_succ b.isLt))

/-- **Complete-cell count from local row bounds.** Each row is tested at the
digits of the same full targets `n` and `n/D`. All input bits are covered;
the two endpoint gates can impose different restrictions, including an extra
first-endpoint test. The lower bound remains valid even when `W = 1`. -/
theorem cyclicCount_bounds (K M : ℕ → ℕ) (A B : ℕ → ℕ → ℕ → Prop)
    (l j n : ℕ) (L H : ℕ → ℝ) (hlj : l ≤ j) (hK : ∀ f, 0 < K f) (hM : ∀ f, 0 < M f)
    (hdvd : prodBase K j ∣ prodBase M l)
    (hfree : ∀ f < l, ∀ i < K f, ∀ d < M f, A f i d ∧ B f i d)
    (hL : ∀ f < j, 0 ≤ L f)
    (hrow : ∀ f < j, ∀ b1 ≤ 1, ∀ b2 ≤ 1,
      (rowCount (K f) (clipBase M l f) (A f) (B f) (digit K f n)
        (digit (clipBase M l) f (n / prodBase M l)) b1 b2 : ℝ) ∈ Set.Icc (L f) (H f)) :
    (cyclicCount K M A B j n : ℝ) ∈ Set.Icc
      ((((prodBase M l / prodBase K j : ℕ) : ℝ) - 1) * ∏ f ∈ range j, L f)
      ((((prodBase M l / prodBase K j : ℕ) : ℝ) + 1) * ∏ f ∈ range j, H f) := by
  apply cyclicCount_bounds_of_global K M A B l j n _ _ hlj hK hM hdvd hfree
  intro b hb
  exact globalCount_bounds K (clipBase M l) A B j n (n / prodBase M l) 0 b L H (by decide) hb hL hrow

/-- A modular digit sum with a fixed first digit and incoming carry has exactly
one possible second digit. -/
private theorem mod_iff_mate {m : ℕ} (H a b : Fin m) (c : GuardedCell.Bit) :
    (a.val + b.val + c.val) % m = H.val ↔ b = GuardedCell.mate H a c := by
  constructor
  · intro e
    apply (GuardedCell.mate_unique (q := GuardedCell.bitQuot a.isLt b.isLt c) ?_).1
    rw [←e]; exact (Nat.mod_add_div _ _).symm
  · rintro rfl
    rw [GuardedCell.mate_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt H.isLt]

/-- Both tests are vacuous on bounded entries: exactly one partner for each
pair of first digits. Applies to radices `1` as well as ordinary radices. -/
theorem rowCount_unconstrained {k m t p b1 b2 : ℕ} (P Q : ℕ → ℕ → Prop)
    (ht : t < k) (hp : p < m) (hb1 : b1 ≤ 1) (hb2 : b2 ≤ 1)
    (hfree : ∀ i < k, ∀ d < m, P i d ∧ Q i d) : rowCount k m P Q t p b1 b2 = k*m := by
  classical
  let T : Fin k := ⟨t,ht⟩; let H : Fin m := ⟨p,hp⟩
  let b : GuardedCell.Bit := ⟨b1,Nat.lt_succ_of_le hb1⟩
  let c : GuardedCell.Bit := ⟨b2,Nat.lt_succ_of_le hb2⟩
  have mem (z : Quad k m) : z ∈ rowSet k m P Q t p b1 b2 ↔
      z.x' = GuardedCell.mate T z.x b ∧ z.y' = GuardedCell.mate H z.y c := by
    unfold rowSet
    constructor
    · intro h
      obtain ⟨hx,hy,_,_⟩ := (mem_filter.mp h).2
      exact ⟨(mod_iff_mate T z.x z.x' b).1 hx,(mod_iff_mate H z.y z.y' c).1 hy⟩
    · rintro ⟨hx,hy⟩
      exact mem_filter.mpr ⟨mem_univ _,(mod_iff_mate T z.x z.x' b).2 hx,(mod_iff_mate H z.y z.y' c).2 hy,
        (hfree z.x z.x.isLt z.y z.y.isLt).1,(hfree z.x' z.x'.isLt z.y' z.y'.isLt).2⟩
  calc rowCount k m P Q t p b1 b2 = (univ : Finset (Fin k × Fin m)).card := by
         apply card_bij (fun z _ ↦ (z.x,z.y)) (fun _ _ ↦ mem_univ _)
         · intro z hz u hu eq
           obtain ⟨hx,hy⟩ := Prod.mk.inj eq
           obtain ⟨hx₁,hy₁⟩ := (mem z).1 hz
           obtain ⟨hx₂,hy₂⟩ := (mem u).1 hu
           exact Quad.ext hx (by rw [hx₁,hx₂,hx]) hy (by rw [hy₁,hy₂,hy])
         · rintro ⟨x,y⟩ _
           let z : Quad k m := ⟨x,GuardedCell.mate T x b,y,GuardedCell.mate H y c⟩
           exact ⟨z,(mem z).2 ⟨rfl,rfl⟩,rfl⟩
       _ = _ := by simp

/-- Inactive rows still count *all* `K f` first tag entries. -/
theorem rowCount_clipBase_of_lt (K M : ℕ → ℕ) (A B : ℕ → ℕ → ℕ → Prop)
    {l f : ℕ} (hf : f < l) (hK : 0 < K f) (hM : 0 < M f)
    (hfree : ∀ i < K f, ∀ d < M f, A f i d ∧ B f i d) (n b1 b2 : ℕ) (hb1 : b1 ≤ 1) (hb2 : b2 ≤ 1) :
    rowCount (K f) (clipBase M l f) (A f) (B f) (digit K f n)
      (digit (clipBase M l) f (n / prodBase M l)) b1 b2 = K f := by
  rw [digit_clipBase_of_lt M hf,clipBase_of_lt M hf,
    rowCount_unconstrained (A f) (B f) (digit_lt K f n hK) (by decide : 0 < 1) hb1 hb2
      (fun i hi d hd ↦ hfree i hi d (lt_of_lt_of_le hd hM)),mul_one]

/-- Reduce two actual endpoints to residues in the physical period. -/
def residuePair {C : ℕ} (hC : 0 < C) (a b : ℕ) : Fin C × Fin C :=
  (⟨a % C,Nat.mod_lt _ hC⟩,⟨b % C,Nat.mod_lt _ hC⟩)

/-- Pointwise gate transport for actual representations, independent of `l`:
only periodicity of the two digit families is used. -/
theorem residuePair_mem_iff (K M : ℕ → ℕ) (A B : ℕ → ℕ → ℕ → Prop) {j n a : ℕ}
    (hC : 0 < prodBase M j) (hper : prodBase K j ∣ prodBase M j) (ha : a ≤ n) :
    residuePair hC a (n-a) ∈ cyclicSet K M A B j n ↔
      ∀ f < j, A f (digit K f a) (digit M f a) ∧ B f (digit K f (n-a)) (digit M f (n-a)) := by
  rw [mem_cyclicSet]; dsimp only [residuePair]
  rw [←Nat.add_mod,Nat.add_sub_of_le ha]
  simp only [true_and]
  apply forall_congr'; intro f; apply forall_congr'; intro hf
  simp only [digit_mod_of_dvd K ((prodBase_dvd K hf).trans hper), digit_mod_prodBase M hf]

/-- The eligible first endpoints in a shifted complete physical period.
`blockSet_card_eq` requires the block to lie in `[0,n]`, so the `n-a` here
is actual natural subtraction, not a negative endpoint reduced modulo a period. -/
def blockSet (K M : ℕ → ℕ) (A B : ℕ → ℕ → ℕ → Prop) (j n start : ℕ) : Finset ℕ := by
  classical exact (Ico start (start + prodBase M j)).filter fun a ↦
    ∀ f < j, A f (digit K f a) (digit M f a) ∧ B f (digit K f (n-a)) (digit M f (n-a))

@[simp] theorem mem_blockSet {K M : ℕ → ℕ} {A B : ℕ → ℕ → ℕ → Prop} {j n start a : ℕ} :
    a ∈ blockSet K M A B j n start ↔
      a ∈ Ico start (start + prodBase M j) ∧
      ∀ f < j, A f (digit K f a) (digit M f a) ∧ B f (digit K f (n-a)) (digit M f (n-a)) := by
  classical simp only [blockSet, mem_filter]

private theorem exists_block_rep {C : ℕ} (start : ℕ) (x : Fin C) :
    ∃ a ∈ Ico start (start+C), a % C = x.val := by
  let r : Fin C := ⟨start % C, Nat.mod_lt _ x.pos⟩
  let t := GuardedCell.mate x r 0
  refine ⟨start+t.val,mem_Ico.mpr ⟨Nat.le_add_right _ _,Nat.add_lt_add_left t.isLt _⟩,?_⟩
  simpa only [r,Fin.val_zero,add_zero,Nat.mod_add_mod] using (mod_iff_mate x r t 0).2 rfl

/-- A complete block at *any* offset (not necessarily aligned to zero), with
actual second endpoint `n-a`, has exactly the cyclic pair count. The hypotheses
`U ∣ D` and `l ≤ j` of `cyclicCount_bounds` imply `hper` by `prodBase_dvd`. -/
theorem blockSet_card_eq (K M : ℕ → ℕ) (A B : ℕ → ℕ → ℕ → Prop) (j n start : ℕ)
    (hC : 0 < prodBase M j) (hper : prodBase K j ∣ prodBase M j)
    (hblock : start + prodBase M j ≤ n+1) :
    (blockSet K M A B j n start).card = cyclicCount K M A B j n := by
  let C := prodBase M j
  let R (a : ℕ) := residuePair hC a (n-a)
  have hle {a : ℕ} (ha : a ∈ Ico start (start+C)) : a ≤ n := by
    have h := (mem_Ico.mp ha).2
    change start+C ≤ n+1 at hblock; omega
  unfold cyclicCount
  apply card_bij (fun a _ ↦ R a)
  · intro a ha
    obtain ⟨hm,hg⟩ := mem_blockSet.mp ha
    exact (residuePair_mem_iff K M A B hC hper (hle hm)).2 hg
  · intro a ha b hb e
    obtain ⟨a₀,a₁⟩ := mem_Ico.mp (mem_blockSet.mp ha).1
    obtain ⟨b₀,b₁⟩ := mem_Ico.mp (mem_blockSet.mp hb).1
    have eq : a ≡ b [MOD C] := congrArg (fun z : Fin C × Fin C ↦ z.1.val) e
    exact le_antisymm (eq.le_of_lt_add (by dsimp [C]; omega)) (eq.symm.le_of_lt_add (by dsimp [C]; omega))
  · rintro ⟨x,y⟩ hxy
    obtain ⟨a,hm,ex⟩ := exists_block_rep start x
    have ha := hle hm
    have hs : x.val+y.val ≡ n [MOD C] := (mem_cyclicSet.mp hxy).1
    have ex' : a ≡ x.val [MOD C] := ex.trans (Nat.mod_eq_of_lt x.isLt).symm
    have es : a+(n-a) ≡ x.val+y.val [MOD C] := by rw [Nat.add_sub_of_le ha]; exact hs.symm
    have ey : (n-a) % C = y.val := Eq.trans (ex'.add_left_cancel es) (Nat.mod_eq_of_lt y.isLt)
    have ep : R a = (x,y) := Prod.ext (Fin.ext ex) (Fin.ext ey)
    have hR : R a ∈ cyclicSet K M A B j n := by rwa [ep]
    exact ⟨a,mem_blockSet.mpr ⟨hm,(residuePair_mem_iff K M A B hC hper ha).1 hR⟩,ep⟩

end Erdos66.Radix
