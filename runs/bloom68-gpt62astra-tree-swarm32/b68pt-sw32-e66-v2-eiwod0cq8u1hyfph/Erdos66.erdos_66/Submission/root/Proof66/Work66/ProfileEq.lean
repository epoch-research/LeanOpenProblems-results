import Submission.Proof66.Work66.Assemble
import Submission.Proof66.Work66.Pair
/-! Compression of targets: regular representation kernels are invariant under equality
of the small local tables, without recording the horizontal root values. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

open Finset
noncomputable section
namespace E66.Layout
variable (L : Layout)
/-- An intrinsic description of equality of the observable parts of the targets. -/
structure SameProf (i j n n' : ℕ) : Prop where
  hi : n /L.M i = n'/L.M i
  lo : n %L.D j = n'%L.D j
  guards : ∀ s ∈ L.active i ∩ L.active j,
    let l := L.slot s
    l.gx (L.dig s n)=l.gx (L.dig s n') ∧ l.gy (L.dig s n)=l.gy (L.dig s n')
  tab : ∀ s ∈ L.active i ∩ L.active j, ∀ u < L.J i, ∀ v < L.J j,
    (u+v) % L.J i = n%L.J i → (L.slot s).TableEq u v (L.dig s n) (L.dig s n')

theorem SameProf.symm {i j n n' : ℕ} (h : L.SameProf i j n n') (hd : L.J i ∣ L.D j) :
    L.SameProf i j n' n := by
  refine ⟨h.hi.symm,h.lo.symm, ?_,?_⟩
  · intro s hs; exact ⟨(h.guards s hs).1.symm,(h.guards s hs).2.symm⟩
  · intro s hs u hu v hv hmod e he f hf
    have hji : n%L.J i=n'%L.J i := by rw [←Nat.mod_mod_of_dvd n hd,h.lo,Nat.mod_mod_of_dvd _ hd]
    have h' := h.tab s hs u hu v hv (hmod.trans hji.symm) e he f hf
    exact ⟨h'.1.symm,h'.2.symm⟩

private theorem add_tag {i j a b : ℕ} (h : L.J i ∣ L.J j) : (L.tag i a+L.tag j b)%L.J i=(a+b)%L.J i := by
  rw [tag,tag,Nat.add_mod,Nat.mod_mod,Nat.mod_mod_of_dvd _ h,←Nat.add_mod]

private theorem sameProf_aux {i j a b n' : ℕ} (hij : i ≤ j) (hbot : L.bot i ≤ L.bot j)
    (hJ : L.J i ∣ L.J j) (hp : L.SameProf i j (a+b) n')
    (hA : L.eligible i a) (hB : L.eligible j b) (hr : L.regularPair i j a b) (s : ℕ) :
    ∃ da db, da < (L.slot s).size ∧ db < (L.slot s).size ∧
      da+db+Radix.carry (L.M s) a b=L.dig s n'+(L.slot s).size*Radix.carry (L.M (s+1)) a b ∧
      (s < L.bot j ∨ i ≤ s → da=L.dig s a ∧ db=L.dig s b) ∧
      (s ∈ L.active i → (L.slot s).mask (L.tag i a) da ∧
        (L.slot s).obs (L.tag i a) da = (L.slot s).obs (L.tag i a) (L.dig s a)) ∧
      (s ∈ L.active j → (L.slot s).mask (L.tag j b) db ∧
        (L.slot s).obs (L.tag j b) db = (L.slot s).obs (L.tag j b) (L.dig s b)) ∧
      (s ∈ L.active i ∩ L.active j → (L.slot s).pairReg (L.tag i a) (L.tag j b) da db) := by
  have hsum : L.dig s a + L.dig s b +Radix.carry (L.M s) a b=L.dig s (a+b)+(L.slot s).size*Radix.carry (L.M (s+1)) a b := by
    rw [L.M_succ]; exact Radix.digit_sum (L.M_pos _) (Nat.zero_lt_one.trans (L.slot s).size_gt_one) _ _
  by_cases hmem : s ∈ L.active i ∩ L.active j
  · have ⟨hi,hj⟩ := mem_inter.mp hmem
    have ht := hp.tab s hmem _ (Nat.mod_lt _ (L.hJ _)) _ (Nat.mod_lt _ (L.hJ _)) (L.add_tag hJ)
    obtain ⟨da,db,daLt,dbLt,h',ma,mb,ca,cb,reg⟩ := (L.slot s).transport (L.dig_lt ..) (L.dig_lt ..)
      (L.dig_lt ..) (L.dig_lt ..) (Radix.carry_le_one ..) hsum ht (hp.guards s hmem).1 (hp.guards s hmem).2
      (hA s hi) (hB s hj) (hr s hmem)
    refine ⟨da,db,daLt,dbLt,h', fun D => ?_, fun _=>⟨ma,ca⟩, fun _ => ⟨mb,cb⟩, fun _ =>reg⟩
    simp only [active,mem_Ico] at hi hj; omega
  · have hlow : s < L.bot j ∨ i ≤ s := by
      contrapose! hmem
      exact mem_inter.mpr ⟨mem_Ico.mpr ⟨hbot.trans hmem.1,hmem.2⟩,mem_Ico.mpr ⟨hmem.1,hmem.2.trans_le hij⟩⟩
    have hs : L.dig s (a+b) = L.dig s n' := hlow.elim
      (fun h => L.dig_eq_below h hp.lo) (fun h => L.dig_eq_above h hp.hi)
    refine ⟨L.dig s a,L.dig s b,L.dig_lt ..,L.dig_lt ..,hs ▸ hsum, fun _=>⟨rfl,rfl⟩,
      fun hm=>⟨hA _ hm,rfl⟩, fun hm=>⟨hB _ hm,rfl⟩, fun hm=>(hmem hm).elim⟩

/-- For a good representation, another target with the same profile admits a good
representation with exactly the same cell indices and prescribed cell observations. -/
theorem sameProf_realize {i j a b n' : ℕ} (hij : i≤j) (hb : L.bot i ≤ L.bot j)
    (hbi : L.bot j ≤ i) (hJi : L.J i ∣ L.D i) (hJj : L.J j ∣ L.D j) (hJ : L.J i ∣ L.J j)
    (hp : L.SameProf i j (a+b) n') (hA : L.eligible i a) (hB : L.eligible j b) (hr : L.regularPair i j a b) :
    ∃ a' b', a'+b'=n' ∧ L.cell i a' = L.cell i a ∧ L.cell i b' = L.cell i b ∧
      L.want i a'=L.want i a ∧ L.want j b'=L.want j b ∧ L.eligible i a' ∧ L.eligible j b' ∧ L.regularPair i j a' b' := by
  classical
  choose da db hda hdb hsum hfix ha hb' hreg using L.sameProf_aux hij hb hJ hp hA hB hr
  let x := L.glueWords da i a
  let y := L.glueWords db i b
  have hx : x / L.M i = a/L.M i := L.glue_div hda _ _
  have hy : y / L.M i = b/L.M i := L.glue_div hdb _ _
  have dx (s : ℕ) : L.dig s x = da s := by
    by_cases h : s < i
    · exact L.glue_dig hda h a
    · exact (L.dig_eq_above (le_of_not_gt h) hx).trans (hfix s (.inr (le_of_not_gt h))).1.symm
  have dy (s : ℕ) : L.dig s y = db s := by
    by_cases h : s < i
    · exact L.glue_dig hdb h b
    · exact (L.dig_eq_above (le_of_not_gt h) hy).trans (hfix s (.inr (le_of_not_gt h))).2.symm
  have lx : x%L.D i=a%L.D i := (L.glue_mod hda (L.bot_le i) a).trans
    ((L.buildLow_congr fun s hs => (hfix s (.inl (hs.trans_le hb))).1).trans (L.buildLow_dig ..))
  have ly : y%L.D j=b%L.D j := (L.glue_mod hdb hbi b).trans
    ((L.buildLow_congr fun s hs => (hfix s (.inl hs)).2).trans (L.buildLow_dig ..))
  have tx : L.tag i x=L.tag i a := by rw [tag,tag,←Nat.mod_mod_of_dvd x hJi,lx,Nat.mod_mod_of_dvd _ hJi]
  have ty : L.tag j y=L.tag j b := by rw [tag,tag,←Nat.mod_mod_of_dvd y hJj,ly,Nat.mod_mod_of_dvd _ hJj]
  refine ⟨x,y,L.glue_add hp.hi.symm (fun s _ => hsum s),hx,hy,?_,?_,?_,?_,?_⟩
  · apply Prod.ext (Fin.ext lx)
    funext s
    dsimp only [want]; rw [dx,tx]; exact (ha s s.prop).2
  · apply Prod.ext (Fin.ext ly)
    funext s
    dsimp only [want]; rw [dy,ty]; exact (hb' s s.prop).2
  · intro s hs; rw [tx,dx]; exact (ha _ hs).1
  · intro s hs; rw [ty,dy]; exact (hb' _ hs).1
  · intro s hs; rw [tx,ty,dx,dy]; exact hreg s hs
end E66.Layout

namespace E66.Layout
open Finset
variable (L : Layout)
private theorem cmp_div_eq {d m a b : ℕ} (hd : 0<d) (hm : d ∣ m) (he : a/d=b/d) :
    (m ≤ a ↔ m ≤ b) := by
  obtain ⟨q,rfl⟩ := hm
  simpa only [Nat.le_div_iff_mul_le hd, Nat.mul_comm q d] using (show q ≤ a/d ↔ q ≤ b/d by rw [he])

theorem inStage_congr {i a b : ℕ} (hc : L.cell i a=L.cell i b) : L.InStage i a ↔ L.InStage i b := by
  have low := cmp_div_eq (L.M_pos i) (L.N_dvd_cell (le_refl i)) hc
  have high := cmp_div_eq (L.M_pos i) (L.N_dvd_cell (Nat.le_succ i)) hc
  simp only [InStage,low,lt_iff_not_ge,high]

/-- Transport one good pair; the same earlier and later gates are tested. -/
theorem lift_goodPair {i j a b n n' : ℕ} (hij : i≤j) (hb : L.bot i ≤ L.bot j)
    (hbi : L.bot j ≤ i) (hJi : L.J i ∣ L.D i) (hJj : L.J j ∣ L.D j) (hJ : L.J i ∣ L.J j)
    (hp : L.SameProf i j n n') (h : (a,b)∈L.goodPairs i j n) :
    ∃ q ∈ L.goodPairs i j n', L.cell i q.1=L.cell i a ∧ L.cell j q.2=L.cell j b ∧
      L.want i q.1=L.want i a ∧ L.want j q.2=L.want j b := by
  classical
  simp only [goodPairs,nearPairs,mem_filter,mem_truePairs] at h
  obtain ⟨⟨⟨hn,hai,hbj,hae,hbe⟩,ha,hs⟩,hr⟩ := h
  obtain ⟨a',b',hsum,hca,hcb,hwa,hwb,hea,heb,reg⟩ :=
    L.sameProf_realize hij hb hbi hJi hJj hJ (hn ▸ hp) hae hbe hr
  have hcb' : L.cell j b'=L.cell j b := L.div_eq_above hij hcb
  refine ⟨(a',b'), ?_, hca, hcb', hwa,hwb⟩
  simp only [goodPairs,nearPairs,mem_filter,mem_truePairs]
  refine ⟨⟨⟨hsum, (L.inStage_congr hca).2 hai, (L.inStage_congr hcb').2 hbj, hea,heb⟩,
    (cmp_div_eq (L.M_pos i) (L.M_dvd_M hij) hca).2 ha, ?_⟩, reg⟩
  simpa only [sides,hca,hcb',← hp.hi] using hs

theorem pairKernel_good_pos_iff {i j n h g : ℕ} {u : L.State i} {v : L.State j} :
    0<L.pairKernel i j (L.goodPairs i j n) h g u v ↔
    ∃ q ∈ L.goodPairs i j n, L.cell i q.1=h ∧ L.cell j q.2=g ∧ L.want i q.1=u ∧ L.want j q.2=v := by
  classical
  simp only [pairKernel,Finset.card_pos,Finset.Nonempty,mem_filter,and_assoc]

theorem pairKernel_eq_of_sameProf {i j n n' : ℕ} (hij : i≤j) (hb : L.bot i ≤ L.bot j)
    (hbi : L.bot j ≤ i) (hJi : L.J i ∣ L.D i) (hJj : L.J j ∣ L.D j) (hJ : L.J i ∣ L.J j)
    (hp : L.SameProf i j n n') (h g : ℕ) (u : L.State i) (v : L.State j)
    (hcap : ∀ m, L.pairKernel i j (L.goodPairs i j m) h g u v ≤ 1) :
    L.pairKernel i j (L.goodPairs i j n) h g u v=L.pairKernel i j (L.goodPairs i j n') h g u v := by
  have dir (m m' : ℕ) (H : L.SameProf i j m m') (ht : 0<L.pairKernel i j (L.goodPairs i j m) h g u v) :
      0<L.pairKernel i j (L.goodPairs i j m') h g u v := by
    obtain ⟨⟨a,b⟩,hh,ea,eb,wa,wb⟩ := L.pairKernel_good_pos_iff.1 ht
    obtain ⟨q,hq,ca,cb,da,db⟩ := L.lift_goodPair hij hb hbi hJi hJj hJ H hh
    exact L.pairKernel_good_pos_iff.2 ⟨q,hq,ca.trans ea,cb.trans eb,da.trans wa,db.trans wb⟩
  have h₁ := dir n n' hp
  have h₂ := dir n' n (hp.symm L (hJ.trans hJj))
  have := hcap n; have := hcap n'; omega
end E66.Layout

namespace E66.Layout
open Finset
variable (L : Layout)
/-- Uniformly in the sampled labels, changing a target within its profile does not
change its observed number of good representations. -/
theorem chosen_eq_of_sameProf {i j n n' : ℕ} (hij : i≤j) (hb : L.bot i ≤ L.bot j)
    (hbi : L.bot j ≤ i) (hJi : L.J i ∣ L.D i) (hJj : L.J j ∣ L.D j) (hJ : L.J i ∣ L.J j)
    (hp : L.SameProf i j n n') (ω : L.Sample)
    (hcap : ∀ m h g u v, L.pairKernel i j (L.goodPairs i j m) h g u v ≤ 1) :
    L.chosen i j (L.goodPairs i j n) ω = L.chosen i j (L.goodPairs i j n') ω := by
  classical
  let Z (m : ℕ) := (L.goodPairs i j m).filter (fun q => ω (i,L.cell i q.1)=some (L.want i q.1) ∧
      ω (j,L.cell j q.2)=some (L.want j q.2))
  let key (q : ℕ × ℕ) := (L.cell i q.1,L.cell j q.2)
  have inj (m : ℕ) : Set.InjOn key ↑(Z m) := by
    intro a ha b ha' he
    have h₁ : L.cell i a.1=L.cell i b.1 := congrArg Prod.fst he
    have h₂ : L.cell j a.2=L.cell j b.2 := congrArg Prod.snd he
    obtain ⟨Aa,h₃,h₄⟩ := mem_filter.mp ha
    obtain ⟨Bb,h₅,h₆⟩ := mem_filter.mp ha'
    rw [h₁] at h₃; rw [h₂] at h₄
    have H := hcap m (L.cell i b.1) (L.cell j b.2) (L.want i b.1) (L.want j b.2)
    exact Finset.card_le_one.mp H a (mem_filter.mpr ⟨Aa,h₁,h₂,Option.some.inj (h₃.symm.trans h₅),Option.some.inj (h₄.symm.trans h₆)⟩)
      b (mem_filter.mpr ⟨Bb,rfl,rfl,rfl,rfl⟩)
  have dir (m m' : ℕ) (H : L.SameProf i j m m') : (Z m).image key ⊆ (Z m').image key := by
    intro t ht
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp ht
    obtain ⟨eq,hw,hv⟩ := mem_filter.mp hab
    obtain ⟨q,hq,ca,cb,wa,wb⟩ := L.lift_goodPair hij hb hbi hJi hJj hJ H eq
    refine mem_image.mpr ⟨q,mem_filter.mpr ⟨hq,?_,?_⟩,Prod.ext ca cb⟩
    · change ω (i,L.cell i q.1)=some (L.want i q.1)
      rw [ca,wa]
      exact hw
    · change ω (j,L.cell j q.2)=some (L.want j q.2)
      rw [cb,wb]
      exact hv
  change (Z n).card = (Z n').card
  rw [←card_image_of_injOn (inj n),←card_image_of_injOn (inj n'),
      Finset.Subset.antisymm (dir n n' hp) (dir n' n (hp.symm L (hJ.trans hJj)))]
end E66.Layout
