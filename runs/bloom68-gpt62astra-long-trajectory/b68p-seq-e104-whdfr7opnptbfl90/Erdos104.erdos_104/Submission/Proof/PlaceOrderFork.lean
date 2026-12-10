import Submission.Proof.PlaceOrderTags
/-! # Bounded menus for three-child fork marks
A landmark in the parent ball reads the split level on at least two pins. We
average over *all* physical landmarks, avoiding a logarithmic heavy-path loss. -/
namespace PlaceOrder
noncomputable section
open SecantZoom Finset
open scoped Classical WithZero
set_option backward.isDefEq.respectTransparency false
variable {T : Table}

structure Fork (T : Table) (c : ℂ → ℤ) where
  ball : ℂ → Finset ℂ
  tag : ℂ → ℂ → ℤ
  pins : ∀ h, ball h ⊆ T.pins
  second : ∀ h∈T.sites, T.w h 1∈ball h
  nested : ∀ f∈T.sites, ∀ g∈T.sites, T.w f 0=T.w g 0 → c g≤c f → ball f ⊆ ball g
  reads : ∀ h∈T.sites, ∀ p∈ball h,
    let ok i := tag p (T.w h i)=c h
    (ok 0 ∧ ok 1) ∨ (ok 0 ∧ ok 2) ∨ (ok 1 ∧ ok 2)

private theorem all_cells {I : Type*} (T : Table) (c : ℂ → I) : ∑ r∈cells T c, (fiber T c r).card=T.sites.card := (card_eq_sum_card_fiberwise (fun _ hh => mem_image_of_mem c hh)).symm
private theorem cell_hit {I : Type*} {T : Table} {c : ℂ → I} {h r} (hh : h∈T.sites) (eq : c h=r) : r∈cells T c := mem_image.mpr ⟨h,hh,eq⟩

/-- Ambient pins need not be used after restriction. -/
theorem fork_bill {c : ℂ → ℤ} (F : Fork T c) (S : Finset ℂ) (hs : S⊆T.sites)
    {δ η M : ℝ} (hd : 0<δ) (he : 0<η) (hm : 0≤M) (cap : ∀ r, ((S.filter (fun h => c h=r)).card:ℝ) ≤ M) :
    (S.card:ℝ) ≤ 2*δ*(size T)^2+(6*η*(size T)^2+3*M/η)/δ := by
  let n := size T; let small h := ((F.ball h).card:ℝ) ≤ δ*n
  let A := S.filter small; let B := S.filter (fun h => ¬small h)
  have sm : (A.card:ℝ) ≤ 2*δ*n^2 := by
    have sub h (hh:h∈A) := hs (mem_filter.mp hh).1
    have lands : Set.MapsTo (fun h => T.w h 0) A T.pins := fun h hh => T.pin_mem h (sub h hh) 0
    have bound (p) : ((A.filter (fun h => T.w h 0=p)).card:ℝ) ≤ 2*δ*n := by
      let R := A.filter (fun h => T.w h 0=p)
      rcases R.eq_empty_or_nonempty with zz|hn
      · change (R.card:ℝ) ≤ _; rw [zz]; simp; positivity
      obtain ⟨g,hg,least⟩ := exists_min_image R c hn
      have toV : Set.MapsTo (fun h => T.w h 1) R (F.ball g) := by
        intro f hf; have h₁ := (mem_filter.mp hf).1; have h₂ := (mem_filter.mp hg).1
        apply F.nested _ (sub _ h₁) _ (sub _ h₂) ((mem_filter.mp hf).2.trans (mem_filter.mp hg).2.symm) (least _ hf) (F.second _ (sub _ h₁))
      have cc := card_le_mul_card_image_of_maps_to toV 2 (fun q hq => (card_le_card (show R.filter (fun h => T.w h 1=q) ⊆ T.sites.filter (fun h => T.w h 0=p ∧ T.w h 1=q) from by
        intro h hh; obtain ⟨hr,e⟩ := mem_filter.mp hh; exact mem_filter.mpr ⟨sub _ (mem_filter.mp hr).1,(mem_filter.mp hr).2,e⟩)).trans (pair_cap T Subset.rfl (by decide : (0:Fin 3)≠1) p q))
      have s : small g := (mem_filter.mp (mem_filter.mp hg).1).2
      change ((F.ball g).card:ℝ) ≤ _ at s; exact (by exact_mod_cast cc : (R.card:ℝ) ≤ 2*(F.ball g).card).trans (by linarith)
    rw [card_eq_sum_card_fiberwise lands,Nat.cast_sum]; apply (sum_le_sum (fun p _ => bound p)).trans; simp only [sum_const,nsmul_eq_mul]; change n*(2*δ*n) ≤ _; ring_nf; rfl
  let visits p := B.filter (fun h => p∈F.ball h)
  let ok p (i : Fin 3) h := F.tag p (T.w h i)=c h
  let jobs p i j := (visits p).filter (fun h => ok p i h ∧ ok p j h)
  have bill p i j (ne : i≠j) : ((jobs p i j).card:ℝ) ≤ 2*η*n^2+M/η := by
    let R := jobs p i j; have rS : R ⊆ S := (filter_subset ..).trans ((filter_subset ..).trans (filter_subset ..))
    let T' := T.restrict R (rS.trans hs)
    have b := menu_bill T' c (F.tag p) (F.tag p) ne (fun h hh => (mem_filter.mp hh).2.1.symm) (fun h hh => (mem_filter.mp hh).2.2.symm) he hm (fun r =>
      (Nat.cast_le.mpr (card_le_card (fun h hh => mem_filter.mpr ⟨rS (fiber_sub T' c r hh),fiber_eq hh⟩)) : ((fiber T' c r).card:ℝ) ≤ (S.filter (fun h => c h=r)).card).trans (cap r))
    have le : size T' ≤ n := Nat.cast_le.mpr (card_le_card (T.used_subset (rS.trans hs)))
    exact b.trans (add_le_add_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) le 2) (by positivity)) _)
  have vc p : ((visits p).card:ℝ) ≤ 6*η*n^2+3*M/η := by
    have sub : visits p ⊆ jobs p 0 1 ∪ jobs p 0 2 ∪ jobs p 1 2 := by
      intro h hh; have hit := F.reads h (hs (mem_filter.mp (mem_filter.mp hh).1).1) p (mem_filter.mp hh).2
      simpa only [jobs,mem_union,mem_filter,and_iff_right hh,or_assoc] using hit
    have b : (visits p).card ≤ (jobs p 0 1).card+(jobs p 0 2).card+(jobs p 1 2).card := (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))
    have b' : ((visits p).card:ℝ) ≤ (jobs p 0 1).card+(jobs p 0 2).card+(jobs p 1 2).card := by exact_mod_cast b
    rw [show 3*M/η=3*(M/η) by ring]; linarith only [b',bill p 0 1 (by decide),bill p 0 2 (by decide),bill p 1 2 (by decide)]
  have charge : δ*n*(B.card:ℝ) ≤ n*(6*η*n^2+3*M/η) := by
    let r h p := p∈F.ball h
    have eq (h) : T.pins.bipartiteAbove r h = F.ball h := by ext p; simp only [bipartiteAbove,mem_filter,r]; exact and_iff_right_of_imp (fun hp => F.pins h hp)
    have count := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s:=B) (t:=T.pins) r; simp only [eq] at count
    have eq' : ∑ h∈B, ((F.ball h).card:ℝ) = ∑ p∈T.pins, ((visits p).card:ℝ) := by exact_mod_cast count
    have lo := sum_le_sum (s:=B) (fun h hh => (not_le.mp ((mem_filter.mp hh).2 : ¬small h)).le); rw [sum_const,nsmul_eq_mul,mul_comm,eq'] at lo
    exact lo.trans ((sum_le_sum (s:=T.pins) (fun p _ => vc p)).trans_eq (by simp only [sum_const,nsmul_eq_mul]; rfl))
  rcases eq_or_lt_of_le (Nat.cast_nonneg T.pins.card (α:=ℝ)) with z|pos
  · have np : T.pins.card=0 := by exact_mod_cast z.symm
    have sz := (card_le_card hs).trans T.sites_le; rw [np] at sz; have zz : S.card=0 := by simpa using sz
    rw [zz]; simp [size,np]; positivity
  have m := le_of_mul_le_mul_left (a:=n) (show n*(δ*B.card) ≤ n*(6*η*n^2+3*M/η) by linarith only [charge]) pos
  have le : ((B.card:ℝ)) ≤ (6*η*n^2+3*M/η)/δ := (le_div_iff₀ hd).mpr (by linarith only [m])
  have eq : (A.card:ℝ)+B.card=S.card := by exact_mod_cast card_filter_add_card_filter_not (s:=S) small
  change _ ≤ 2*δ*n^2+_; linarith

/-- For any loss, one menu of bounded cardinality. This statement does not
use either counting input. -/
theorem fork_menu {ε : ℝ} (he : 0<ε) : ∃ L : ℝ, 0≤L ∧ ∀ {T : Table} {c : ℂ → ℤ}, Fork T c →
    ∃ U : Finset ℤ, (U.card:ℝ) ≤ L ∧ ((T.sites.filter (fun h => c h ∉ U)).card:ℝ) ≤ ε*(size T)^2 := by
  let δ := ε/8; let η := ε*δ/24; let γ := ε*δ*η/12
  have dp : 0<δ := by dsimp [δ]; positivity
  have ep : 0<η := by dsimp [η]; positivity
  have gp : 0<γ := by dsimp [γ]; positivity
  refine ⟨1/γ,by positivity,fun {T c} F => ?_⟩
  by_cases hn : 0<size T
  · let U := (cells T c).filter (fun r => γ*(size T)^2 ≤ (fiber T c r).card)
    have hw := sum_le_sum (s:=U) (fun r (hr:r∈U) => (mem_filter.mp hr).2); rw [sum_const,nsmul_eq_mul] at hw
    have cs : ∑ r∈U, (fiber T c r).card ≤ T.sites.card := by
      exact (sum_le_sum_of_subset (filter_subset ..)).trans_eq (all_cells T c)
    have upper : ∑ r∈U, ((fiber T c r).card:ℝ) ≤ (size T)^2 := by exact_mod_cast cs.trans T.sites_le
    refine ⟨U,?_,?_⟩
    · apply (le_div_iff₀ gp).mpr; apply le_of_mul_le_mul_right (a:=(size T)^2) _ (sq_pos_of_pos hn); linarith only [hw,upper]
    let S := T.sites.filter (fun h => c h∉U); apply (fork_bill F S (filter_subset ..) dp ep (mul_nonneg gp.le (sq_nonneg (size T))) ?_).trans
    · dsimp only [γ,η]; field_simp; dsimp [δ]; nlinarith only [he]
    · intro r; by_cases hr : r∈U
      · have zz : S.filter (fun h => c h=r)=∅ := eq_empty_iff_forall_notMem.mpr (fun h hh => (mem_filter.mp (mem_filter.mp hh).1).2 ((mem_filter.mp hh).2 ▸ hr)); simp [zz]; positivity
      by_cases hm : r ∈ cells T c
      · exact (Nat.cast_le.mpr (card_le_card (fun h hh => fiber_mem (mem_filter.mp (mem_filter.mp hh).1).1 (mem_filter.mp hh).2)) : ((S.filter (fun h => c h=r)).card:ℝ) ≤ (fiber T c r).card).trans (le_of_not_ge (fun h => hr (mem_filter.mpr ⟨hm,h⟩)))
      · have zz : S.filter (fun h => c h=r)=∅ := eq_empty_iff_forall_notMem.mpr (fun h hh => hm (cell_hit (mem_filter.mp (mem_filter.mp hh).1).1 (mem_filter.mp hh).2)); simp [zz]; positivity
  · have np : T.pins.card=0 := Nat.eq_zero_of_not_pos (by exact_mod_cast hn); have ss := T.sites_le; rw [np] at ss; have zz : T.sites=∅ := card_eq_zero.mp (by simpa using ss); exact ⟨∅,by simp [gp.le],by simp [zz,size,np]⟩
end
end PlaceOrder
