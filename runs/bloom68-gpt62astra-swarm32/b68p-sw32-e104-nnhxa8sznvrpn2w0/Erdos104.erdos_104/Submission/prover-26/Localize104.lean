import Submission.RankBlocks104

/-!
# From rank paths to small rich subsystems
-/
namespace Erdos104.Localize
open Finset Erdos104.RankBlocks

/-- Disjoint families of sites, each with its own small local support of object labels. -/
def Patches {α β : Type*} (P : Finset α) (C : Finset β) (inc : β → Finset α)
    (d k : ℕ) : Prop :=
  ∃ (G : Finset Rank) (W : Rank → Finset α) (Z : Rank → Finset β),
    P.card ^ 2 ≤ 2*d*k^2*G.card ∧
    (∀ b ∈ G, W b ⊆ P ∧ (W b).card ≤ 48*d*k ∧ Z b ⊆ C ∧ k^2 ≤ 36*d*(Z b).card ∧
      ∀ c ∈ Z b, inc c ⊆ W b) ∧
    (∀ b b', b ≠ b' → Disjoint (Z b) (Z b'))

lemma Patches.mono {α β : Type*} {P : Finset α} {C C' : Finset β} {inc : β → Finset α}
    {d d' k : ℕ} (hh : Patches P C inc d k) (hC : C ⊆ C') (hd : d ≤ d') :
    Patches P C' inc d' k := by
  obtain ⟨G,W,Z,hN,hb,hD⟩ := hh
  refine ⟨G,W,Z,hN.trans (by gcongr),?_,hD⟩
  intro b hb'
  obtain ⟨ha,hb,hc,he,hd'⟩ := hb _ hb'
  exact ⟨ha,hb.trans (by gcongr),hc.trans hC,he.trans (by gcongr),hd'⟩

/-- Lift a rank model back to arbitrary primary labels and sites. -/
theorem patches_of_rank {α β γ : Type*} (P : Finset α) (C : Finset β)
    (inc : β → Finset α) (r : β → Rank) (T : Finset γ) (tag : γ → α) (paths : γ → List Rank)
    {d k : ℕ} (hk : 0 < k) (hkn : k ≤ P.card) (hden : P.card ^ 2 ≤ d * C.card)
    (hr : Set.InjOn r C) (hbound : ∀ c ∈ C, (r c).1 < P.card ∧ (r c).2 < P.card)
    (hT : T.card ≤ 4*P.card) (htag : ∀ t ∈ T, tag t ∈ P)
    (hvar : ∑ a ∈ T, variation rdist (paths a) ≤ 8*P.card^2)
    (hocc : ∀ c ∈ C, ∀ p ∈ inc c, ∃ t ∈ T, tag t = p ∧ r c ∈ paths t) : Patches P C inc d k := by
  classical
  let E := C.image r
  have hEc : E.card = C.card := card_image_of_injOn hr
  obtain ⟨h,hh,hg⟩ := many_dense_rank_blocks T paths E hk hkn hT (by simpa [E] using hbound) hvar (hEc ▸ hden)
  let G := (blocks P.card k).filter fun b => k^2 ≤ 36*d*load k h E b ∧ (labels T paths k h b).card ≤ 48*d*k
  let W := fun b => (labels T paths k h b).image tag
  let Z := fun b => C.filter fun c => cell k h (r c) = b
  refine ⟨G,W,Z,hg,?_,?_⟩
  · intro b hb
    have h1 := (mem_filter.mp hb).2
    have hW : W b ⊆ P := by
      rintro p hp
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
      exact htag t (mem_filter.mp ht).1
    have hZe : (Z b).card = load k h E b := by
      rw [← card_image_of_injOn (hr.mono (show (Z b : Set β) ⊆ C from fun x hx => (mem_filter.mp hx).1))]
      unfold load
      congr 1
      ext x
      simp [Z,E]
      aesop
    refine ⟨hW,card_image_le.trans h1.2,filter_subset ..,by simpa only [hZe] using h1.1,?_⟩
    intro c hc p hp
    obtain ⟨t,ht,he,hmem⟩ := hocc _ (mem_filter.mp hc).1 _ hp
    exact mem_image.mpr ⟨t,mem_filter.mpr ⟨ht,(mem_filter.mp hc).2 ▸ (by simpa only [visited, List.mem_toFinset] using (List.mem_map.mpr ⟨r c,hmem,rfl⟩ : cell k h (r c) ∈ (paths t).map (cell k h)))⟩,he⟩
  · intro b b' hne
    exact disjoint_filter.mpr fun c _ hc hc' => hne (hc.symm.trans hc')

/-- Nondecreasing finite schedule of any finite set of real abscissas. -/
lemma mono_schedule (S : Finset ℝ) : ∃ (m : ℕ) (t : ℕ → ℝ), Monotone t ∧ ∀ x ∈ S, ∃ j ≤ m, t j = x := by
  rcases S.eq_empty_or_nonempty with rfl|hs
  · exact ⟨0,fun _ => 0,monotone_const,by simp⟩
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (card_pos.mpr hs).ne'
  let f := S.orderIsoOfFin hm
  let i := fun n : ℕ => (⟨min n m,by omega⟩ : Fin (m+1))
  refine ⟨m,fun n => (f (i n) : ℝ),?_,?_⟩
  · intro a b hab
    exact f.monotone (min_le_min_right m hab : (i a).val ≤ (i b).val)
  · intro x hx
    let j := f.symm ⟨x,hx⟩
    refine ⟨j.val,by exact Nat.lt_succ_iff.mp j.isLt,?_⟩
    have he : i j.val = j := Fin.ext (min_eq_left (Nat.lt_succ_iff.mp j.isLt))
    simp [he,j]

lemma variation_map_range (r : ℕ → Rank) (m : ℕ) :
    variation rdist ((List.range (m+1)).map r) = ∑ i ∈ range m, rdist (r i) (r (i+1)) := by
  induction m generalizing r with
  | zero => simp [variation,List.range_succ_eq_map]
  | succ m ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    have hn : ((List.range (m+1)).map (r ∘ Nat.succ)).head? = some (r 1) := by
      rw [List.range_succ_eq_map]; simp
    generalize hl : (List.range (m+1)).map (r ∘ Nat.succ) = l at hn
    cases l with
    | nil => simp at hn
    | cons y l =>
      simp only [List.head?_cons, Option.some.injEq] at hn
      rw [variation, ← hl, ih, hn, sum_range_succ']
      simp [Nat.add_comm]

/-- Abstract hypotheses for the ordered profile ranking; `ranker` is the two-rank map. -/
theorem patches_of_ordered_paths {α β γ : Type*} (P : Finset α) (C : Finset β) (inc : β → Finset α)
    (pos : β → ℝ × ℝ) (ranker : ℝ × ℝ → Rank) (T : Finset γ) (tag : γ → α) (f : γ → ℝ → ℝ)
    {d k : ℕ} (hk : 0 < k) (hkn : k ≤ P.card) (hden : P.card ^ 2 ≤ d*C.card)
    (hinj : Set.InjOn (ranker ∘ pos) C)
    (hbound : ∀ c ∈ C, (ranker (pos c)).1 < P.card ∧ (ranker (pos c)).2 < P.card)
    (hT : T.card ≤ 2*P.card) (htag : ∀ t ∈ T, tag t ∈ P)
    (hvar : ∀ a ∈ T, ∀ t : ℕ → ℝ, Monotone t → ∀ m,
      (∑ i ∈ range m, rdist (ranker (t i,f a (t i))) (ranker (t (i+1),f a (t (i+1))))) ≤ 4*P.card)
    (hocc : ∀ c ∈ C, ∀ p ∈ inc c, ∃ a ∈ T, tag a = p ∧ f a (pos c).1 = (pos c).2) :
    Patches P C inc d k := by
  classical
  obtain ⟨m,t,ht,hm⟩ := mono_schedule (C.image (fun c => (pos c).1))
  let paths := fun a => (List.range (m+1)).map (fun i => ranker (t i,f a (t i)))
  apply patches_of_rank P C inc (ranker ∘ pos) T tag paths hk hkn hden hinj hbound (by omega) htag
  · have h1 : ∀ a ∈ T, variation rdist (paths a) ≤ 4*P.card := by
      intro a ha; simpa [paths,variation_map_range] using hvar a ha t ht m
    calc
      _ ≤ ∑ _ ∈ T, 4*P.card := sum_le_sum h1
      _ ≤ _ := by simp; nlinarith only [Nat.mul_le_mul_right (4*P.card) hT]
  · intro c hc p hp
    obtain ⟨a,ha,rfl,hf⟩ := hocc c hc p hp
    obtain ⟨j,hjm,hj⟩ := hm (pos c).1 (mem_image_of_mem _ hc)
    refine ⟨a,ha,rfl,List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),?_⟩⟩
    simp only [hj,hf, Function.comp_apply]

/-- Finite pigeonhole without rounding the average. -/
lemma exists_large_fiber {α β : Type*} [DecidableEq β] (S : Finset α) (T : Finset β) (f : α → β)
    (ht : T.Nonempty) (hf : ∀ x ∈ S, f x ∈ T) :
    ∃ y ∈ T, S.card ≤ T.card * (S.filter fun x => f x = y).card := by
  classical
  obtain ⟨y,hy,hmax⟩ := T.exists_max_image (fun y => (S.filter fun x => f x = y).card) ht
  refine ⟨y,hy,?_⟩
  have h := card_le_mul_card_image_of_maps_to hf _ (fun b hb => hmax b hb)
  simpa only [Nat.mul_comm] using h

/-- Two disjoint consecutive ranges of primary ranks capture a positive fraction of a dense
bounded-multiplicity collection of ordered pairs. -/
theorem select_bins {α β : Type*} [DecidableEq α] [DecidableEq β]
    (P : Finset α) (E : Finset β) (idx : α → ℕ) (a b : β → α) {d : ℕ}
    (hd : 0 < d) (hdn : 16*d ≤ P.card) (hden : P.card^2 ≤ d*E.card)
    (hidx : Set.InjOn idx P) (hbound : ∀ p ∈ P, idx p < P.card)
    (ha : ∀ e ∈ E, a e ∈ P) (hb : ∀ e ∈ E, b e ∈ P)
    (hpair : ∀ p q, (E.filter (fun e => a e = p ∧ b e = q)).card ≤ 2) :
    ∃ (L H : Finset α) (U : Finset β), L ⊆ P ∧ H ⊆ P ∧ Disjoint L H ∧
      ((∀ x ∈ L, ∀ y ∈ H, idx x < idx y) ∨ (∀ x ∈ L, ∀ y ∈ H, idx y < idx x)) ∧
      U ⊆ E ∧ (∀ e ∈ U, a e ∈ L ∧ b e ∈ H) ∧ P.card^2 ≤ 2048 * d^3 * U.card := by
  classical
  let n := P.card
  let g := n / (8*d)
  have hn : 16*d ≤ n := hdn
  have hd8 : 0 < 8*d := by positivity
  have hg : 0 < g := (Nat.div_pos_iff.mpr ⟨hd8,by omega⟩)
  have hg1 : 8*d*g ≤ n := Nat.mul_div_le n (8*d)
  have hdiv := Nat.div_add_mod n (8*d)
  have hmod := Nat.mod_lt n hd8
  have hnlt : n < 16*d*g + 1 := by change 8*d*g + n % (8*d) = n at hdiv; nlinarith only [hdiv,hmod,hg,hd8, Nat.mul_le_mul_left (8*d) hg]
  let box := fun p => idx p / g
  let bad := E.filter fun e => box (a e) = box (b e)
  let key := fun e => (idx (a e), idx (b e) % g)
  have hbad : bad.card ≤ 2 * (n * g) := by
    have maps : ∀ e ∈ bad, key e ∈ range n ×ˢ range g := fun e he => mem_product.mpr
      ⟨mem_range.mpr (hbound _ (ha _ (mem_filter.mp he).1)), mem_range.mpr (Nat.mod_lt _ hg)⟩
    refine (card_le_mul_card_image_of_maps_to maps 2 ?_).trans_eq (by simp)
    intro t _
    let F := bad.filter fun e => key e = t
    rcases F.eq_empty_or_nonempty with hf|hf
    · change F.card ≤ 2; simp [hf]
    obtain ⟨e0,he0⟩ := hf
    refine (card_le_card (s := F) (t := E.filter (fun e => a e = a e0 ∧ b e = b e0)) ?_).trans (hpair _ _)
    intro e he
    have he' := mem_filter.mp (mem_filter.mp he).1
    have he0' := mem_filter.mp (mem_filter.mp he0).1
    have heq := (mem_filter.mp he).2.trans (mem_filter.mp he0).2.symm
    have hx : idx (a e) = idx (a e0) := congrArg Prod.fst heq
    have hz : idx (b e) % g = idx (b e0) % g := congrArg Prod.snd heq
    have hy : idx (b e)/g = idx (b e0)/g := he'.2.symm.trans ((congrArg (· / g) hx).trans he0'.2)
    have hrem := Nat.div_add_mod (idx (b e)) g
    rw [hy,hz,Nat.div_add_mod] at hrem
    exact mem_filter.mpr ⟨he'.1,hidx (ha _ he'.1) (ha _ he0'.1) hx,
      hidx (hb _ he'.1) (hb _ he0'.1) hrem.symm⟩
  let good := E.filter fun e => ¬ box (a e) = box (b e)
  have hsum : bad.card + good.card = E.card := card_filter_add_card_filter_not _
  have hgood : n^2 ≤ 2*d*good.card := by
    change n^2 ≤ d*E.card at hden
    nlinarith only [hden, Nat.mul_le_mul_right n hg1, Nat.mul_le_mul_left (4*d) hbad,
      congrArg (4*d * ·) hsum]
  let xy := fun e => (box (a e), box (b e))
  have hbox {p} (hp : p ∈ P) : box p < 32*d := (Nat.div_lt_iff_lt_mul hg).mpr (by
    have hp' : idx p < n := hbound p hp
    nlinarith only [hnlt,hp'])
  obtain ⟨t,ht,ht'⟩ := exists_large_fiber good (range (32*d) ×ˢ range (32*d)) xy
    ⟨(0,0),by simp [hd]⟩ (fun e he => mem_product.mpr
      ⟨mem_range.mpr (hbox (ha _ (mem_filter.mp he).1)),mem_range.mpr (hbox (hb _ (mem_filter.mp he).1))⟩)
  let U := good.filter (fun e => xy e = t)
  have hU : n^2 ≤ 2048*d^3*U.card := by
    simp only [card_product,card_range] at ht'
    change good.card ≤ (32*d*(32*d))*U.card at ht'
    nlinarith only [hgood,Nat.mul_le_mul_left (2*d) ht']
  have hUpos : U.Nonempty := card_pos.mp (by
    by_contra! h; rw [Nat.le_zero.mp h] at hU; simp at hU; omega)
  have hneq : t.1 ≠ t.2 := by
    obtain ⟨e,he⟩ := hUpos
    have h := (mem_filter.mp (mem_filter.mp he).1).2
    rw [← (mem_filter.mp he).2]
    exact h
  let bins := fun j => P.filter fun p => box p = j
  refine ⟨bins t.1,bins t.2,U,filter_subset ..,filter_subset ..,
    disjoint_filter.mpr (fun p _ h₁ h₂ => hneq (h₁.symm.trans h₂)),?_,
    (filter_subset ..).trans (filter_subset ..),?_,hU⟩
  · have ord' (i j) (hij : i < j) {x y} (hx : x ∈ bins i) (hy : y ∈ bins j) : idx x < idx y := by
      have hx' := (mem_filter.mp hx).2
      have hy' := (mem_filter.mp hy).2
      by_contra! h
      have hr := Nat.div_le_div_right (c := g) h
      change box y ≤ box x at hr
      omega
    rcases lt_or_gt_of_ne hneq with h|h
    · exact .inl fun _ hx _ hy => ord' _ _ h hx hy
    · exact .inr fun _ hx _ hy => ord' _ _ h hy hx
  · intro e he
    have heE := (mem_filter.mp (mem_filter.mp he).1).1
    have hkey := (mem_filter.mp he).2
    exact ⟨mem_filter.mpr ⟨ha _ heE,congrArg Prod.fst hkey⟩,mem_filter.mpr ⟨hb _ heE,congrArg Prod.snd hkey⟩⟩

noncomputable def xindex {α : Type*} (P : Finset α) (f : α → ℝ × ℝ) (x : α) :=
  (P.filter (fun y => toLex (f y) < toLex (f x))).card
lemma xindex_lt_of_lt {α : Type*} (P : Finset α) (f : α → ℝ × ℝ) {x y : α} (hx : x ∈ P)
    (hxy : toLex (f x) < toLex (f y)) : xindex P f x < xindex P f y := by
  apply card_lt_card
  refine ⟨fun z hz => ?_,?_⟩
  · obtain ⟨h₁,h₂⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨h₁,h₂.trans hxy⟩
  · intro hs
    have hh := hs (mem_filter.mpr ⟨hx,hxy⟩)
    exact lt_irrefl _ (mem_filter.mp hh).2
lemma xindex_lt_card {α : Type*} (P : Finset α) (f : α → ℝ × ℝ) {x : α} (hx : x ∈ P) :
    xindex P f x < P.card := by
  apply card_lt_card
  refine ⟨filter_subset ..,?_⟩
  intro hs
  exact lt_irrefl _ (mem_filter.mp (hs hx)).2
lemma xindex_injOn {α : Type*} (P : Finset α) (f : α → ℝ × ℝ) (hf : Function.Injective f) :
    Set.InjOn (xindex P f) P := by
  intro x hx y hy h
  rcases lt_trichotomy (toLex (f x)) (toLex (f y)) with h'|h'|h'
  · exact False.elim ((xindex_lt_of_lt _ _ hx h').ne h)
  · exact hf (toLex.injective h')
  · exact False.elim ((xindex_lt_of_lt _ _ hy h').ne h.symm)
lemma fst_le_of_xindex_lt {α : Type*} (P : Finset α) (f : α → ℝ × ℝ) {x y : α} (hy : y ∈ P)
    (hxy : xindex P f x < xindex P f y) : (f x).1 ≤ (f y).1 := by
  have hl : toLex (f x) ≤ toLex (f y) := by
    by_contra! hn
    exact hxy.asymm (xindex_lt_of_lt _ _ hy hn)
  exact (Prod.Lex.toLex_le_toLex'.mp hl).1

noncomputable def lev (S : Finset (ℝ × ℝ)) (a : (ℝ × ℝ) → ℝ → ℝ) (p : ℝ × ℝ) : ℕ :=
  (S.filter fun s => a s p.1 < p.2).card

def crossSet (B D : Finset (ℝ × ℝ)) (g : (ℝ × ℝ) → ℝ → ℝ) : Set (ℝ × ℝ) :=
  {r | (∃ p ∈ B, g p r.1 = r.2) ∧ ∃ p ∈ D, g p r.1 = r.2}

/-- Analytic input for ordered-profile localization. -/
structure Profiles (α : Type*) (Adj : α → α → Prop) where
  chart : Fin 4 → α → ℝ × ℝ
  chart_inj : ∀ i, Function.Injective (chart i)
  arc : Bool → (ℝ × ℝ) → ℝ → ℝ
  cover : ∀ c (U : Finset α), U.card ≤ 3 → (∀ x ∈ U, Adj x c) →
    ∃ i : Fin 4, ∀ x ∈ U, ∃ s : Bool, arc s (chart i x) (chart i c).1 = (chart i c).2
  inj : ∀ s : Bool, ∀ B D : Finset (ℝ × ℝ), Disjoint B D →
    (∀ p ∈ B, ∀ q ∈ D, if s then p.1 ≤ q.1 else q.1 ≤ p.1) →
    Set.InjOn (fun r => (lev B (arc s) r,lev D (arc s) r)) (crossSet B D (arc s))
  var : ∀ s j : Bool, ∀ S : Finset (ℝ × ℝ), ∀ q : ℝ × ℝ, ∀ t : ℕ → ℝ,
    Monotone t → ∀ m, ∑ i ∈ range m, Nat.dist
      (lev S (arc s) (t i,arc j q (t i))) (lev S (arc s) (t (i+1),arc j q (t (i+1)))) ≤ 2*S.card

lemma lev_lt_card {S : Finset (ℝ × ℝ)} {g : (ℝ × ℝ) → ℝ → ℝ} {p : ℝ × ℝ}
    (h : ∃ s ∈ S, g s p.1 = p.2) : lev S g p < S.card := by
  obtain ⟨s,hs,he⟩ := h
  apply card_lt_card
  refine ⟨filter_subset ..,?_⟩
  exact fun h => (mem_filter.mp (h hs)).2.ne he

lemma inj_any_order {α : Type*} {Adj : α → α → Prop} (G : Profiles α Adj)
    (s : Bool) (B D : Finset (ℝ × ℝ)) (hBD : Disjoint B D)
    (h : (∀ p ∈ B, ∀ q ∈ D, p.1 ≤ q.1) ∨ (∀ p ∈ B, ∀ q ∈ D, q.1 ≤ p.1)) :
    Set.InjOn (fun r => (lev B (G.arc s) r,lev D (G.arc s) r)) (crossSet B D (G.arc s)) := by
  have hs : (∀ p ∈ B, ∀ q ∈ D, if s then p.1 ≤ q.1 else q.1 ≤ p.1) ∨
    (∀ q ∈ D, ∀ p ∈ B, if s then q.1 ≤ p.1 else p.1 ≤ q.1) := by
    cases s <;> rcases h with h|h
    · exact .inr fun q hq p hp => h p hp q hq
    · exact .inl h
    · exact .inl h
    · exact .inr fun q hq p hp => h p hp q hq
  rcases hs with hs|hs
  · exact G.inj _ _ _ hBD hs
  · intro r hr r' hr' he
    exact G.inj s D B hBD.symm hs (show r ∈ crossSet D B (G.arc s) from ⟨hr.2,hr.1⟩)
      (show r' ∈ crossSet D B (G.arc s) from ⟨hr'.2,hr'.1⟩)
      (Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he))

lemma dup_bool {α : Type*} (T : Finset α) (t : α → Bool) (hT : 3 ≤ T.card) :
    ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ t x = t y := by
  by_contra! hn
  have hh : Set.InjOn t T := fun x hx y hy he => by by_contra hne; exact hn x hx y hy hne he
  have hle := card_le_card (Finset.subset_univ (T.image t))
  rw [card_image_of_injOn hh] at hle
  simpa using (show 3 ≤ (univ : Finset Bool).card from hT.trans hle)

/-- A dense subarrangement equipped with injective bounded rank cells; every actual
incidence on it lies on one of two scalar-ordered paths per true primary label. -/
structure OrderedData {α : Type*} (P S : Finset α) (tri : α → Finset α) where
  pos : α → ℝ × ℝ
  ranker : ℝ × ℝ → Rank
  f : α → Bool → ℝ → ℝ
  inj : Set.InjOn (ranker ∘ pos) S
  bound : ∀ c ∈ S, (ranker (pos c)).1 < P.card ∧ (ranker (pos c)).2 < P.card
  var : ∀ p : α, ∀ s : Bool, ∀ t : ℕ → ℝ, Monotone t → ∀ m,
    (∑ i ∈ range m, rdist (ranker (t i,f p s (t i)))
      (ranker (t (i+1),f p s (t (i+1))))) ≤ 4*P.card
  occ : ∀ c ∈ S, ∀ p ∈ tri c, ∃ j : Bool, f p j (pos c).1 = (pos c).2
  pos_inj : Function.Injective pos

/-- Select one dense chart-and-bin fiber without forgetting its ordering data. -/
theorem ordered_data_of_profiles {α : Type*} [DecidableEq α] {Adj : α → α → Prop} (G : Profiles α Adj)
    (P C : Finset α) (tri : α → Finset α)
    (htri : ∀ c ∈ C, tri c ⊆ P ∧ (tri c).card = 3 ∧ ∀ p ∈ tri c, Adj p c)
    (hpair : ∀ x y, x ≠ y → (C.filter (fun c => x ∈ tri c ∧ y ∈ tri c)).card ≤ 2)
    (d : ℕ) (hd : 0 < d) (hlarge : 128*d ≤ P.card) (hden : P.card^2 ≤ d*C.card) :
    ∃ S ⊆ C, P.card^2 ≤ 2048*(8*d)^3*S.card ∧ Nonempty (OrderedData P S tri) := by
  classical
  have hsel (c) : ∃ (i : Fin 4) (s : Bool) (a b : α), c ∈ C →
      a ∈ tri c ∧ b ∈ tri c ∧ a ≠ b ∧
      G.arc s (G.chart i a) (G.chart i c).1 = (G.chart i c).2 ∧
      G.arc s (G.chart i b) (G.chart i c).1 = (G.chart i c).2 ∧
      ∀ p ∈ tri c, ∃ j, G.arc j (G.chart i p) (G.chart i c).1 = (G.chart i c).2 := by
    by_cases hc : c ∈ C
    · obtain ⟨i,hi⟩ := G.cover c (tri c) (htri c hc).2.1.le (htri c hc).2.2
      have hex (p) : ∃ j, p ∈ tri c → G.arc j (G.chart i p) (G.chart i c).1 = (G.chart i c).2 := by
        by_cases hp : p ∈ tri c
        · obtain ⟨j,hj⟩ := hi p hp; exact ⟨j,fun _ => hj⟩
        · exact ⟨false,fun h => (hp h).elim⟩
      choose j hj using hex
      obtain ⟨x,hx,y,hy,hne,hjxy⟩ := dup_bool (tri c) j (htri c hc).2.1.ge
      exact ⟨i,j x,x,y,fun _ => ⟨hx,hy,hne,hj _ hx,hjxy ▸ hj _ hy,hi⟩⟩
    · exact ⟨0,false,c,c,fun h => (hc h).elim⟩
  choose i s a b H using hsel
  let color := fun c => (i c,s c)
  obtain ⟨u,_,hu⟩ := exists_large_fiber C (univ : Finset (Fin 4 × Bool)) color univ_nonempty (by simp)
  let E := C.filter fun c => color c = u
  have hE : C.card ≤ 8 * E.card := by simpa only [card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] using hu
  let F := G.chart u.1
  have hD : P.card^2 ≤ (8*d)*E.card := by nlinarith only [hden,Nat.mul_le_mul_left d hE]
  have hE' {e} (he : e ∈ E) : e ∈ C := (mem_filter.mp he).1
  obtain ⟨L,H',S,hL,hH,hLH,hor,hSE,hs,hS⟩ := select_bins P E (xindex P F) a b (d := 8*d) (by omega)
    (by omega) hD (xindex_injOn _ _ (G.chart_inj _)) (fun _ hp => xindex_lt_card _ _ hp)
    (fun e he => (htri _ (hE' he)).1 (H e (hE' he)).1) (fun e he => (htri _ (hE' he)).1 (H e (hE' he)).2.1) (by
      intro x y
      by_cases hne : x = y
      · suffices E.filter (fun e => a e = x ∧ b e = y) = ∅ by simp [this]
        apply eq_empty_iff_forall_notMem.mpr
        intro e he
        have hh := (mem_filter.mp he).2
        exact (H e (hE' (mem_filter.mp he).1)).2.2.1 (hh.1.trans (hne.trans hh.2.symm))
      · refine (card_le_card (t := C.filter (fun c => x ∈ tri c ∧ y ∈ tri c)) ?_).trans (hpair _ _ hne)
        intro e he
        have he' := hE' (mem_filter.mp he).1
        have hh := (mem_filter.mp he).2
        exact mem_filter.mpr ⟨he', hh.1 ▸ (H e he').1, hh.2 ▸ (H e he').2.1⟩)
  let B := L.image F
  let D := H'.image F
  have hBC : Disjoint B D := by
    refine disjoint_left.mpr ?_
    rintro _ hp hq
    obtain ⟨p,hpL,rfl⟩ := mem_image.mp hp
    obtain ⟨q,hqH,heq⟩ := mem_image.mp hq
    have he : q = p := G.chart_inj _ heq
    exact disjoint_left.mp hLH hpL (he ▸ hqH)
  have hOrd : (∀ p ∈ B, ∀ q ∈ D, p.1 ≤ q.1) ∨ (∀ p ∈ B, ∀ q ∈ D, q.1 ≤ p.1) := by
    rcases hor with hor|hor
    · left; intro p hp q hq
      obtain ⟨p',hp',rfl⟩ := mem_image.mp hp; obtain ⟨q',hq',rfl⟩ := mem_image.mp hq
      exact fst_le_of_xindex_lt P F (hH hq') (hor _ hp' _ hq')
    · right; intro p hp q hq
      obtain ⟨p',hp',rfl⟩ := mem_image.mp hp; obtain ⟨q',hq',rfl⟩ := mem_image.mp hq
      exact fst_le_of_xindex_lt P F (hL hp') (hor _ hp' _ hq')
  let g := G.arc u.2
  let R := fun p => (lev B g p, lev D g p)
  have hinS {e} (he : e ∈ S) : i e = u.1 ∧ s e = u.2 :=
    ⟨congrArg Prod.fst (mem_filter.mp (hSE he)).2,congrArg Prod.snd (mem_filter.mp (hSE he)).2⟩
  have hcross {e} (he : e ∈ S) : F e ∈ crossSet B D g := by
    obtain ⟨hal,hbh⟩ := hs e he
    have hc := H e (hE' (hSE he))
    have hv := hinS he
    exact ⟨⟨_,mem_image_of_mem F hal,by simpa [g,F,hv.1,hv.2] using hc.2.2.2.1⟩,
      ⟨_,mem_image_of_mem F hbh,by simpa [g,F,hv.1,hv.2] using hc.2.2.2.2.1⟩⟩
  have hBc : B.card ≤ P.card := card_image_le.trans (card_le_card hL)
  have hDc : D.card ≤ P.card := card_image_le.trans (card_le_card hH)
  refine ⟨S,hSE.trans (filter_subset ..),hS,⟨F,R,fun p s => G.arc s (F p),?_,?_,?_,?_,G.chart_inj _⟩⟩
  · intro e he e' he' hh
    exact G.chart_inj _ (inj_any_order G _ _ _ hBC hOrd (hcross he) (hcross he') hh)
  · exact fun c hc => ⟨(lev_lt_card (hcross hc).1).trans_le hBc,(lev_lt_card (hcross hc).2).trans_le hDc⟩
  · intro p j t ht m
    unfold rdist
    rw [sum_add_distrib]
    have h1 := G.var u.2 j B (F p) t ht m
    have h2 := G.var u.2 j D (F p) t ht m
    exact (Nat.add_le_add h1 h2).trans (by omega)
  · intro c hc p hp
    have heC := hE' (hSE hc)
    obtain ⟨j,hj⟩ := (H c heC).2.2.2.2.2 p hp
    exact ⟨j,by simpa [F,(hinS hc).1] using hj⟩

/-- Main qualitative localization theorem for arrangements admitting ordered profiles. The number of
intersections of any fixed pair of objects is assumed at most two on the selected triples. -/
theorem patches_of_profiles {α : Type*} [DecidableEq α] {Adj : α → α → Prop} (G : Profiles α Adj)
    (P C : Finset α) (tri : α → Finset α)
    (htri : ∀ c ∈ C, tri c ⊆ P ∧ (tri c).card = 3 ∧ ∀ p ∈ tri c, Adj p c)
    (hpair : ∀ x y, x ≠ y → (C.filter (fun c => x ∈ tri c ∧ y ∈ tri c)).card ≤ 2)
    (d k : ℕ) (hd : 0 < d) (hk : 0 < k) (hkn : k ≤ P.card) (hlarge : 128*d ≤ P.card)
    (hden : P.card^2 ≤ d*C.card) : Patches P C tri (2048*(8*d)^3) k := by
  classical
  obtain ⟨S,hSC,hS,⟨A⟩⟩ := ordered_data_of_profiles G P C tri htri hpair d hd hlarge hden
  apply Patches.mono (C := S) (d := 2048*(8*d)^3) _ hSC le_rfl
  apply patches_of_ordered_paths P S tri A.pos A.ranker (P ×ˢ univ) Prod.fst
      (fun a : α × Bool => A.f a.1 a.2) hk hkn hS A.inj A.bound
  · simp [Nat.mul_comm]
  · exact fun a ha => (mem_product.mp ha).1
  · exact fun a _ => A.var a.1 a.2
  · intro c hc p hp
    obtain ⟨j,hj⟩ := A.occ c hc p hp
    exact ⟨(p,j),mem_product.mpr ⟨(htri _ (hSC hc)).1 hp,mem_univ _⟩,rfl,hj⟩

end Erdos104.Localize
