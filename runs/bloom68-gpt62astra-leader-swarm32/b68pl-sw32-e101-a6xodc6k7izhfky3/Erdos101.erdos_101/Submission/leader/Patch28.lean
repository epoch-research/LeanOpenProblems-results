import FormalConjecturesUtil

/-! # Kinetic blocks and repeated incidence patterns in a three-arm affine sweep -/

namespace Erdos101.Patch28
open Finset
noncomputable section

/-- A positive proportion of all ordered-center incidences is in one window of
`k` centers that sees only a bounded average number of pair-order changes. -/
theorem hot_strip {L k n s : ℕ} (hn : n = L * k) (hnpos : 0 < n)
    (mass swaps : Fin L → ℕ) (hden : n*n ≤ s * ∑ h, mass h)
    (hcap : ∀ h, mass h ≤ 3*n*k) (htot : ∑ h, swaps h ≤ 9*n*n) :
    ∃ h, n*k ≤ 2*s * mass h ∧ swaps h ≤ 100*s*n*k := by
  by_contra! hyp
  have hp (h : Fin L) : 30*s * mass h ≤ 15*n*k + swaps h := by
    by_cases H : n*k ≤ 2*s * mass h
    · have ht := hyp h H
      have hh := Nat.mul_le_mul_left (30*s) (hcap h)
      nlinarith
    · nlinarith [Nat.lt_of_not_ge H]
  have hsum := sum_le_sum (s := (univ : Finset (Fin L))) fun h _ => hp h
  rw [← Finset.mul_sum] at hsum
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  have hLn : L * (15*n*k) = 15*n*n := by rw [hn]; ring
  rw [hLn] at hsum
  nlinarith

/-- A pattern of large mass is repeated on `r` different blocks. The type `Z`
may include a bounded-coloring tag guaranteeing disjoint support in those blocks. -/
theorem hot_repetition {I Z : Type*} [Fintype I] [Fintype Z] [DecidableEq Z]
    (enc : I → Z) (wt : Z → ℕ) {A C M r : ℕ}
    (hw : ∀ z, wt z ≤ M) (hbig : A * Fintype.card I + C*M*r * Fintype.card Z <
      C * ∑ i, wt (enc i)) :
    ∃ z, A ≤ C * wt z ∧ r ≤ ((univ : Finset I).filter fun i => enc i = z).card := by
  classical
  by_contra! h
  let fib (z : Z) := ((univ : Finset I).filter fun i => enc i = z).card
  have aux (z : Z) : C * (wt z * fib z) ≤ A * fib z + C*M*r := by
    by_cases hd : A ≤ C*wt z
    · have hr : fib z < r := h z hd
      have := Nat.mul_le_mul (Nat.mul_le_mul_left C (hw z)) hr.le
      nlinarith only [this, Nat.zero_le (A * fib z)]
    · have := Nat.mul_le_mul_right (fib z) (Nat.le_of_not_ge hd)
      nlinarith only [this,Nat.zero_le (C*M*r)]
  have hsum := sum_le_sum (s := (univ : Finset Z)) fun z _ => aux z
  have htf : ∑ z, fib z = Fintype.card I := by
    simpa only [fib,card_univ] using (card_eq_sum_card_fiberwise
      (s := (univ : Finset I)) (t := (univ : Finset Z)) (f := enc) (by simp)).symm
  have htw : ∑ z, wt z * fib z = ∑ i, wt (enc i) := by
    have hfiber (z : Z) : ∑ i ∈ (univ : Finset I) with enc i = z, wt (enc i) = fib z * wt z := by
      rw [← smul_eq_mul, ← sum_const]
      exact sum_congr rfl fun i hi => congrArg wt (mem_filter.mp hi).2
    rw [← sum_fiberwise_of_maps_to (s := (univ : Finset I)) (t := (univ : Finset Z))
      (g := enc) (by simp) (fun i => wt (enc i))]
    exact sum_congr rfl fun z _ => by rw [hfiber, Nat.mul_comm]
  simp only [sum_add_distrib, ← Finset.mul_sum, sum_const, card_univ, smul_eq_mul] at hsum
  rw [htw,htf] at hsum
  nlinarith only [hsum,hbig]
 

/-- Coordinates needed by a marked pattern, excluding unused padding indices. -/
def used {k u : ℕ} (P : Finset (Fin k × (Fin 3 → Fin u))) (x : Fin u) : Prop :=
  ∃ p ∈ P, ∃ j : Fin 3, p.2 j = x

/-- Version of repeated-pattern packing for one rank-ordered center strip.
Edges in `E` already use the local center indices `Fin k` and the initial
ranks `Fin q`. Only their transverse rank spread `w` is used here. -/
theorem local_bundle {k q w n m s : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    (hkw : k ≤ w) (hqn : q ≤ 3*n)
    (E : Finset (Fin k × (Fin 3 → Fin q))) (hden : n*k ≤ 4*s * E.card)
    (spread : ∀ e ∈ E, ∀ j, (e.2 0).val ≤ (e.2 j).val + w ∧ (e.2 j).val ≤ (e.2 0).val + w)
    (hbig : 64*s * Fintype.card (Fin k × (Fin 3 → Fin (3*w))) * m *
      Fintype.card (Fin 3 × Finset (Fin k × (Fin 3 → Fin (3*w)))) ≤ n*k) :
    ∃ P : Finset (Fin k × (Fin 3 → Fin (3*w))), k*k ≤ 64*s * P.card ∧
      ∃ g : Fin m → Fin (3*w) → Fin q,
        (∀ t p, p ∈ P → (p.1,fun j => g t (p.2 j)) ∈ E) ∧
        (∀ t t' x x', used P x → used P x' → g t x = g t' x' → t = t' ∧ x = x') := by
  classical
  have hw : 0 < w := by omega
  have hn : 0 < n := by omega
  let B := Fin (q/w+1)
  let K := Fin k × (Fin 3 → Fin (3*w))
  let Z := Fin 3 × Finset K
  let b (e : ↥E) : B := ⟨(e.val.2 0).val / w,
    Nat.lt_succ_of_le (Nat.div_le_div_right ((e.val.2 0).isLt.le))⟩
  have bh (e : ↥E) : (b e).val*w ≤ (e.val.2 0).val ∧ (e.val.2 0).val < (b e).val*w + w := by
    have hh := Nat.mod_add_div (e.val.2 0).val w
    rw [Nat.mul_comm w _] at hh
    have hm := Nat.mod_lt (e.val.2 0).val hw
    dsimp [b]
    omega
  have offbounds (e : ↥E) (j : Fin 3) : (b e).val * w ≤ (e.val.2 j).val + w ∧
      (e.val.2 j).val + w - (b e).val * w < 3*w := by
    obtain ⟨hl,hu⟩ := bh e
    obtain ⟨hs,hs'⟩ := spread _ e.property j
    omega
  let off (e : ↥E) (j : Fin 3) : Fin (3*w) :=
    ⟨(e.val.2 j).val+w-(b e).val*w,(offbounds e j).2⟩
  have restore (e : ↥E) (j : Fin 3) : (b e).val*w + (off e j).val = (e.val.2 j).val+w := by
    have h := (offbounds e j).1
    dsimp [off]
    omega
  let code (e : ↥E) : K := (e.val.1, off e)
  let fiber (i : B) := (univ : Finset ↥E).filter fun e => b e = i
  let pat (i : B) := (fiber i).image code
  have code_inj (i : B) : Set.InjOn code (fiber i : Set ↥E) := by
    intro e he f hf heq
    have hbe := (mem_filter.mp he).2
    have hbf := (mem_filter.mp hf).2
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · exact congrArg (fun k : K => k.1) heq
    funext j
    apply Fin.ext
    have h1 := restore e j
    have h2 := restore f j
    have h3 : off e j = off f j := congrFun (congrArg Prod.snd heq) j
    rw [hbe,h3] at h1
    rw [hbf] at h2
    omega
  have numpat (i : B) : (pat i).card = (fiber i).card := card_image_of_injOn (code_inj i)
  have totalpat : ∑ i, (pat i).card = E.card := by
    simp only [numpat]
    simpa only [fiber,card_univ,Fintype.card_coe] using (card_eq_sum_card_fiberwise
      (s := (univ : Finset ↥E)) (t := (univ : Finset B)) (f := b) (by simp)).symm
  let enc (i : B) : Z := (⟨i.val % 3,Nat.mod_lt _ (by decide)⟩,pat i)
  let wt (z : Z) := z.2.card
  have hI : k*k*Fintype.card B ≤ 4*n*k := by
    have hm := Nat.mul_le_mul_left (q/w) hkw
    have hq := Nat.div_mul_le_self q w
    simp only [B,Fintype.card_fin]
    have hkq : q/w*k ≤ q := hm.trans hq
    have hkn' : k * (q/w + 1) ≤ 4*n := by nlinarith only [hkq,hqn,hkn]
    nlinarith only [Nat.mul_le_mul_left k hkn']
  have hwts (z : Z) : wt z ≤ Fintype.card K := card_le_univ _
  have big' : k*k*Fintype.card B + 64*s * Fintype.card K * m * Fintype.card Z <
      64*s * ∑ i, wt (enc i) := by
    change _ < 64*s * ∑ i, (pat i).card
    rw [totalpat]
    dsimp only [K,Z] at *
    nlinarith only [hI,hbig,hden,Nat.mul_pos hk hn]
  obtain ⟨z,hz,hfib⟩ := hot_repetition enc wt hwts big'
  obtain ⟨U,hU,hcU⟩ := exists_subset_card_eq hfib
  let ix (t : Fin m) : B := ((U.equivFinOfCardEq hcU).symm t).val
  have hix : Function.Injective ix := Subtype.coe_injective.comp (U.equivFinOfCardEq hcU).symm.injective
  have ht (t : Fin m) : enc (ix t) = z := (mem_filter.mp (hU ((U.equivFinOfCardEq hcU).symm t).property)).2
  have hpat (t : Fin m) : pat (ix t) = z.2 := congrArg Prod.snd (ht t)
  have hmod (t : Fin m) : (ix t).val % 3 = z.1.val := congrArg (fun y : Z => y.1.val) (ht t)
  have hqpos : 0 < q := by
    by_contra! hnq
    have he : E.Nonempty := card_pos.mp (by nlinarith only [hden,Nat.mul_pos hn hk])
    obtain ⟨e,_⟩ := he
    have h := (e.2 0).isLt
    omega
  let g (t : Fin m) (x : Fin (3*w)) : Fin q :=
    if h : (ix t).val*w + x.val - w < q then ⟨_,h⟩ else ⟨0,hqpos⟩
  have decode (t : Fin m) {e : ↥E} (hb : b e = ix t) (j : Fin 3) :
      g t (off e j) = e.val.2 j := by
    have h0 := restore e j
    rw [hb] at h0
    have h1 : (ix t).val*w + (off e j).val -w = (e.val.2 j).val := by omega
    apply Fin.ext
    simp [g,h1]
  have repr' (t : Fin m) (p : K) (hp : p ∈ z.2) :
      ∃ e : ↥E, b e = ix t ∧ code e = p := by
    rw [← hpat t] at hp
    obtain ⟨e,he,hep⟩ := mem_image.mp hp
    exact ⟨e,(mem_filter.mp he).2,hep⟩
  refine ⟨z.2,hz,g,?_,?_⟩
  · intro t p hp
    obtain ⟨e,hb,rfl⟩ := repr' t p hp
    change (e.val.1, _) ∈ E
    convert e.property using 1
    refine Prod.ext ?_ ?_
    · rfl
    funext j
    exact decode _ hb _
  · have step (t : Fin m) (x : Fin (3*w)) (hx : used z.2 x) :
        (ix t).val*w + x.val = (g t x).val+w := by
      obtain ⟨p,hp,j,rfl⟩ := hx
      obtain ⟨e,hb,rfl⟩ := repr' t p hp
      change (ix t).val*w + (off e j).val = (g t (off e j)).val + w
      rw [decode t hb,←hb,restore]
    intro t t' x x' hx hx' heq
    have h1 := step t x hx
    have h2 := step t' x' hx'
    rw [heq] at h1
    have he : ix t = ix t' := by
      apply Fin.ext
      have md := (hmod t).trans (hmod t').symm
      have lt3 (i j : ℕ) (hi : i*w < j*w+3*w) : i < j+3 := by
        by_contra! h
        have := Nat.mul_le_mul_right w h
        nlinarith only [hi,this]
      have h12 := lt3 (ix t).val (ix t').val (by have := x'.isLt; omega)
      have h21 := lt3 (ix t').val (ix t).val (by have := x.isLt; omega)
      omega
    exact ⟨hix he, Fin.ext (by rw [he] at h1; omega)⟩


/-- All labels that meet the indicated graph somewhere in the closed strip,
with the label itself removed. Simultaneous multiple crossings are counted
one other label at a time. -/
def conflicts {q : ℕ} (f : Fin q → ℝ → ℝ) (lo hi : ℝ) (v : Fin q) : Finset (Fin q) :=
  by classical exact univ.filter fun u => u ≠ v ∧ ∃ t ∈ Set.Icc lo hi, f u t = f v t

private theorem reversal {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {lo t hi : ℝ} (ht : t ∈ Set.Icc lo hi) (hl : f lo ≤ g lo) (hr : g t ≤ f t) :
    ∃ s ∈ Set.Icc lo hi, f s = g s := by
  have h0 : (0:ℝ) ∈ Set.Icc (f lo - g lo) (f t - g t) := ⟨by linarith,by linarith⟩
  obtain ⟨x,hx,hz⟩ := intermediate_value_Icc (f := f-g) ht.1 (hf.sub hg).continuousOn h0
  exact ⟨x,⟨hx.1,hx.2.trans ht.2⟩,sub_eq_zero.mp hz⟩

/-- If two graph ordinates coincide in a strip, all labels with strictly
intermediate initial ranks have met one or the other endpoint in that strip.
This statement does not require distinct ordinates at the initial position. -/
theorem rank_bounds {q : ℕ} (f : Fin q → ℝ → ℝ) (hf : ∀ i, Continuous (f i))
    {lo t hi : ℝ} (ht : t ∈ Set.Icc lo hi) (ord : Equiv.Perm (Fin q))
    (hs : Monotone (fun r => f (ord r) lo)) {a b : Fin q} (hab : f a t = f b t) :
    (ord.symm b).val ≤ (ord.symm a).val + (conflicts f lo hi a).card + (conflicts f lo hi b).card + 1 := by
  classical
  let I := Ioo (ord.symm a) (ord.symm b)
  have img : I.map ord.toEmbedding ⊆ conflicts f lo hi a ∪ conflicts f lo hi b := by
    intro u hu
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hu
    have ⟨h1,h2⟩ := mem_Ioo.mp hv
    have hne1 : ord v ≠ a := fun he => (ne_of_gt h1) ((ord.eq_symm_apply).mpr he)
    have hne2 : ord v ≠ b := fun he => (ne_of_lt h2) ((ord.eq_symm_apply).mpr he)
    have fst : f a lo ≤ f (ord v) lo := by simpa using hs h1.le
    have lst : f (ord v) lo ≤ f b lo := by simpa using hs h2.le
    apply mem_union.mpr
    by_cases hh : f (ord v) t ≤ f a t
    · left
      obtain ⟨z,hz,hc⟩ := reversal (hf a) (hf _) ht fst hh
      exact mem_filter.mpr ⟨mem_univ _,hne1,z,hz,hc.symm⟩
    · right
      exact mem_filter.mpr ⟨mem_univ _,hne2,
        reversal (hf _) (hf b) ht lst (le_trans hab.ge (le_of_not_ge hh))⟩
  have hc := (card_le_card img).trans (card_union_le _ _)
  simp only [card_map,I,Fin.card_Ioo] at hc
  omega

/-- Delete labels incident to too many swaps while keeping a positive fraction
of a hot strip. At one anchor a fixed label in one slot costs at most one edge. -/
theorem keep_slow {k q n s : ℕ} (hs : 0 < s)
    (E : Finset (Fin k × (Fin 3 → Fin q))) (deg : Fin q → ℕ)
    (hpair : ∀ j, Set.InjOn (fun e : Fin k × (Fin 3 → Fin q) => (e.1,e.2 j)) E)
    (hden : n*k ≤ 2*s * E.card) (hsum : ∑ v, deg v ≤ 100*s*n*k) :
    ∃ G ⊆ E, n*k ≤ 4*s * G.card ∧ ∀ e ∈ G, ∀ j, deg (e.2 j) ≤ 1200*s*s*k := by
  classical
  let H := 1200*s*s*k
  let bad := (univ : Finset (Fin q)).filter fun v => H < deg v
  let G := E.filter fun e => ∀ j, deg (e.2 j) ≤ H
  let drop (j : Fin 3) := E.filter fun e => e.2 j ∈ bad
  have cap (j : Fin 3) : (drop j).card ≤ k * bad.card := by
    have h := card_le_card_of_injOn (s := drop j) (t := (univ : Finset (Fin k)) ×ˢ bad)
      (fun e => (e.1,e.2 j)) (fun e he => mem_product.mpr ⟨mem_univ _,(mem_filter.mp he).2⟩)
      ((hpair j).mono (by exact_mod_cast filter_subset _ _))
    simpa using h
  have sub : E ⊆ G ∪ univ.biUnion drop := by
    intro e he
    by_cases h : ∀ j, deg (e.2 j) ≤ H
    · exact mem_union_left _ (mem_filter.mpr ⟨he,h⟩)
    · push Not at h
      obtain ⟨j,hj⟩ := h
      exact mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨he,
        mem_filter.mpr ⟨mem_univ _,hj⟩⟩⟩)
  have hdrop : E.card ≤ G.card + 3*k*bad.card := by
    have hc := (card_le_card sub).trans (card_union_le _ _)
    have hh := (card_biUnion_le (s := univ) (t := drop)).trans
      (sum_le_sum fun j _ => cap j)
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hh
    rw [Nat.mul_assoc 3 k bad.card]
    omega
  have hslow : H * bad.card ≤ ∑ v, deg v := by
    have hle := sum_le_sum (s := bad) (f := fun _ => H) fun v hv =>
      (show H < deg v from (mem_filter.mp hv).2).le
    have hh := hle.trans (sum_le_sum_of_subset (f := deg) (subset_univ bad))
    simpa [Nat.mul_comm] using hh
  have hb' : 12*s*k*bad.card ≤ n*k := by
    apply Nat.le_of_mul_le_mul_left (c := 100*s) ?_ (by positivity)
    calc
      _ = H * bad.card := by dsimp [H]; ring
      _ ≤ 100*s*n*k := hslow.trans hsum
      _ = _ := by ring
  have hm := Nat.mul_le_mul_left (4*s) hdrop
  exact ⟨G, filter_subset _ _, by nlinarith only [hden,hb',hm],fun _ he => (mem_filter.mp he).2⟩


/-- Ordered-graph model with a quadratic crossing budget. The parameter `n` is
`L*k`; points in the center family are `(h,a) : Fin L × Fin k` and the three
intersecting graphs are indexed in a single alphabet `Fin q`. A marked event
in `E h` involves one center from window `h` and three distinct-slot labels;
only center/slot injectivity is required. -/
def wsize (s k : ℕ) : ℕ := 2400*s*s*k+1

/-- Number of bounded pattern types times a simple mass bound, sufficient for
`m` equal copies. It depends on `s,k,m` but not on `n`. -/
def patch_threshold (s k m : ℕ) : ℕ :=
  64*s * Fintype.card (Fin k × (Fin 3 → Fin (3*wsize s k))) * m *
    Fintype.card (Fin 3 × Finset (Fin k × (Fin 3 → Fin (3*wsize s k))))

/-- `m` disjoint copies of a positively dense synchronized pattern through
the same `k` centers in an ordered sweep. The copies remain incidences in
`E`, so this transfers to any other realization of the same abstract events. -/
theorem sweep_bundle {L k n q s m : ℕ} (hn : n = L*k) (hk : 0 < k) (hkn : k ≤ n)
    (hs : 0 < s) (hq : q ≤ 3*n) (hbig : patch_threshold s k m ≤ n*k)
    (E : Fin L → Finset (Fin k × (Fin 3 → Fin q)))
    (dens : n*n ≤ s * ∑ h, (E h).card)
    (hpair : ∀ h j, Set.InjOn (fun e : Fin k × (Fin 3 → Fin q) => (e.1,e.2 j)) (E h))
    (f : Fin q → ℝ → ℝ) (hf : ∀ v, Continuous (f v))
    (lo hi : Fin L → ℝ) (x : Fin L → Fin k → ℝ)
    (hx : ∀ h a, x h a ∈ Set.Icc (lo h) (hi h))
    (hevent : ∀ h, ∀ e ∈ E h, ∀ j, f (e.2 j) (x h e.1) = f (e.2 0) (x h e.1))
    (swaps : ∑ h, ∑ v, (conflicts f (lo h) (hi h) v).card ≤ 9*n*n) :
    ∃ (_h : Fin L) (P : Finset (Fin k × (Fin 3 → Fin (3*wsize s k)))), k*k ≤ 64*s * P.card ∧
      ∃ g : Fin m → Fin (3*wsize s k) → Fin q,
        (∀ t p, p ∈ P → (p.1,fun j => g t (p.2 j)) ∈ E _h) ∧
        (∀ t t' u u', used P u → used P u' → g t u = g t' u' → t = t' ∧ u = u') := by
  classical
  have hcap (h : Fin L) : (E h).card ≤ 3*n*k := by
    have hh := card_le_card_of_injOn (f := fun e : Fin k × (Fin 3 → Fin q) => (e.1,e.2 0))
      (t := (univ : Finset (Fin k × Fin q))) (fun _ _ => mem_univ _) (hpair h 0)
    simp only [card_univ,Fintype.card_prod,Fintype.card_fin] at hh
    nlinarith only [hh,Nat.mul_le_mul_left k hq]
  obtain ⟨h,hden,hcost⟩ := hot_strip hn (hk.trans_le hkn) _ _ dens hcap swaps
  let deg (v : Fin q) := (conflicts f (lo h) (hi h) v).card
  obtain ⟨G,hGE,hm,hslo⟩ := keep_slow hs (E h) deg (hpair h) hden hcost
  let ord := Tuple.sort (fun v => f v (lo h))
  have hsort : Monotone (fun r => f (ord r) (lo h)) := Tuple.monotone_sort (fun v => f v (lo h))
  let reidx (e : Fin k × (Fin 3 → Fin q)) := (e.1,fun j => ord.symm (e.2 j))
  have hinj : Function.Injective reidx := by
    intro p v h'
    apply Prod.ext
    · have hh := congrArg (fun p : Fin k × (Fin 3 → Fin q) => p.1) h'
      exact hh
    · funext j
      exact ord.symm.injective (congrFun (congrArg Prod.snd h') j)
  let E' := G.image reidx
  have hc : E'.card = G.card := card_image_of_injective _ hinj
  have hkw : k ≤ wsize s k := by
    dsimp [wsize]
    have h1 : k ≤ s*k := by simpa using Nat.mul_le_mul_right k hs
    have h2 : s*k ≤ s*(s*k) := Nat.mul_le_mul_left s h1
    nlinarith only [h1,h2,Nat.zero_le (s*(s*k))]
  have spread (p : Fin k × (Fin 3 → Fin q)) (hp : p ∈ E') (j : Fin 3) :
      (p.2 0).val ≤ (p.2 j).val + wsize s k ∧ (p.2 j).val ≤ (p.2 0).val + wsize s k := by
    obtain ⟨e,he,rfl⟩ := mem_image.mp hp
    have hit := hevent h e (hGE he) j
    have h1 := rank_bounds f hf (hx h e.1) ord hsort hit
    have h2 := rank_bounds f hf (hx h e.1) ord hsort hit.symm
    have g1 := hslo e he j
    have g2 := hslo e he 0
    dsimp only [reidx,wsize,deg] at *
    constructor <;> nlinarith only [h1,h2,g1,g2]
  obtain ⟨P,hP,g,hg,hgi⟩ := local_bundle (m := m) hk hkn hkw hq E' (by rwa [hc]) spread hbig
  refine ⟨h,P,hP,fun t u => ord (g t u),?_,?_⟩
  · intro t p hp
    obtain ⟨e,he,hcode⟩ := mem_image.mp (hg t p hp)
    convert hGE he using 1
    apply Prod.ext
    · exact (congrArg Prod.fst hcode).symm
    · funext j
      have hj := congrFun (congrArg Prod.snd hcode) j
      exact (ord.eq_symm_apply).mp hj.symm
  · intro t t' u u' hu hu' h'
    exact hgi t t' u u' hu hu' (ord.injective h')

/-- Pair-disjoint center windows and at-most-one intersection for each pair
of red graphs imply the universal quadratic conflict budget. -/
theorem conflict_sum_le {L q : ℕ} (f : Fin q → ℝ → ℝ) (lo hi : Fin L → ℝ)
    (sep : ∀ h h', h ≠ h' → Disjoint (Set.Icc (lo h) (hi h)) (Set.Icc (lo h') (hi h')))
    (single : ∀ v u, u ≠ v → ∀ {r t}, f u r = f v r → f u t = f v t → r=t) :
    ∑ h, ∑ v, (conflicts f (lo h) (hi h) v).card ≤ q*q := by
  classical
  have cap (v : Fin q) : ∑ h, (conflicts f (lo h) (hi h) v).card ≤ q := by
    have pd : (↑(univ : Finset (Fin L)) : Set (Fin L)).PairwiseDisjoint
        (fun h => conflicts f (lo h) (hi h) v) := by
      intro h _ h' _ hne
      apply Finset.disjoint_left.mpr
      intro u hu hu'
      obtain ⟨hne',t,ht,hut⟩ := (show u ≠ v ∧ ∃ t ∈ Set.Icc (lo h) (hi h), f u t = f v t
        from (mem_filter.mp hu).2)
      obtain ⟨_,t',ht',hut'⟩ := (show u ≠ v ∧ ∃ t' ∈ Set.Icc (lo h') (hi h'), f u t' = f v t'
        from (mem_filter.mp hu').2)
      have hh := single v u hne' hut hut'
      exact Set.disjoint_left.mp (sep _ _ hne) ht (hh ▸ ht')
    simpa only [← card_biUnion pd,Fintype.card_fin] using
      card_le_univ ((univ : Finset (Fin L)).biUnion (fun h => conflicts f (lo h) (hi h) v))
  rw [sum_comm]
  simpa only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] using
    sum_le_sum (s := (univ : Finset (Fin q))) fun v _ => cap v

/-- The repeated-patch conclusion for three marked red affine graphs crossing
at each of a quadratic number of events on a set of parallel center lines.
The red affine labels must be distinct but there is no cap in this model. -/
theorem parallel_bundle {L k n q s m : ℕ} (hn : n = L*k) (hk : 0 < k) (hkn : k ≤ n)
    (hs : 0 < s) (hq : q ≤ 3*n) (hbig : patch_threshold s k m ≤ n*k)
    (E : Fin L → Finset (Fin k × (Fin 3 → Fin q)))
    (dens : n*n ≤ s * ∑ h, (E h).card)
    (hpair : ∀ h j, Set.InjOn (fun e : Fin k × (Fin 3 → Fin q) => (e.1,e.2 j)) (E h))
    (red : Fin q → ℝ × ℝ) (hred : Function.Injective red)
    (lo hi : Fin L → ℝ) (x : Fin L → Fin k → ℝ)
    (sep : ∀ h h', h ≠ h' → Disjoint (Set.Icc (lo h) (hi h)) (Set.Icc (lo h') (hi h')))
    (hx : ∀ h a, x h a ∈ Set.Icc (lo h) (hi h))
    (hevent : ∀ h, ∀ e ∈ E h, ∀ j, (red (e.2 j)).1 * (x h e.1) + (red (e.2 j)).2 =
      (red (e.2 0)).1 * (x h e.1) + (red (e.2 0)).2) :
    ∃ (_h : Fin L) (P : Finset (Fin k × (Fin 3 → Fin (3*wsize s k)))), k*k ≤ 64*s * P.card ∧
      ∃ g : Fin m → Fin (3*wsize s k) → Fin q,
        (∀ t p, p ∈ P → (p.1,fun j => g t (p.2 j)) ∈ E _h) ∧
        (∀ t t' u u', used P u → used P u' → g t u = g t' u' → t = t' ∧ u = u') := by
  let f (v : Fin q) (t : ℝ) := (red v).1 * t + (red v).2
  have uniq (v u : Fin q) (hne : u ≠ v) {r t : ℝ} (hr : f u r = f v r) (ht : f u t = f v t) : r=t := by
    dsimp [f] at hr ht
    have hprod : ((red u).1-(red v).1)*(r-t) = 0 := by linear_combination hr-ht
    rcases mul_eq_zero.mp hprod with h|h
    · have hh := sub_eq_zero.mp h
      rw [hh] at hr
      exact (hne (hred (Prod.ext hh (add_left_cancel hr)))).elim
    · exact sub_eq_zero.mp h
  apply sweep_bundle hn hk hkn hs hq hbig E dens hpair f (fun v => by dsimp [f]; fun_prop) lo hi x hx hevent
  have hcross := conflict_sum_le f lo hi sep (fun v u hu _ _ hr ht => uniq v u hu hr ht)
  have hsq := Nat.mul_le_mul hq hq
  nlinarith only [hcross,hsq]

#print axioms parallel_bundle

end
end Erdos101.Patch28
