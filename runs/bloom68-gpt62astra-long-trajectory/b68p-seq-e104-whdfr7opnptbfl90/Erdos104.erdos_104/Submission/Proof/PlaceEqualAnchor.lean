import Submission.Proof.PlaceEqualFrame

/-! # Choosing a reference in the *low-pair* LCA
The closed ball has the depth of the low-pair difference, not the raw spoke
order. Only the two endpoints are forbidden. Physical codegree pays small balls.
-/
namespace PlaceEqual
noncomputable section
open SecantZoom PlaceOrder Finset
open scoped Classical
variable {K : Type*} [Field K] {T : Table} {C : Clock K} {B : Bars (K:=K) T}
set_option backward.isDefEq.respectTransparency false

abbrev spoke (B : Bars (K:=K) T) (h : ℂ) (i : Fin 3) := (B.site h).1-(B.pin (T.w h i)).1

def EqualLow (B : Bars (K:=K) T) (C : Clock K) (h : ℂ) :=
  B.order C h 0=B.order C h 1 ∧ B.order C h 1<B.order C h 2 ∧ Res C (spoke B h 0/spoke B h 1) 1

abbrev splitDepth (B : Bars (K:=K) T) (C : Clock K) (h : ℂ) := C.ord ((B.pin (T.w h 0)).1-(B.pin (T.w h 1)).1)
def ball (B : Bars (K:=K) T) (C : Clock K) (h : ℂ) := T.pins.filter fun p => (G C).Near (splitDepth B C h) ((B.pin p).1-(B.pin (T.w h 0)).1)
def anchors (B : Bars (K:=K) T) (C : Clock K) (h : ℂ) := ((ball B C h).erase (T.w h 0)).erase (T.w h 1)
def visits (B : Bars (K:=K) T) (C : Clock K) (p : ℂ) := T.sites.filter fun h => p∈anchors B C h

theorem split_at {h : ℂ} (hh : h∈T.sites) : (G C).At (splitDepth B C h) ((B.pin (T.w h 0)).1-(B.pin (T.w h 1)).1) :=
  clock_at C _ (sub_ne_zero.mpr (B.px.ne (T.pin_mem _ hh 0) (T.pin_mem _ hh 1) ((T.distinct _ hh).ne (by decide : (0:Fin 3)≠1))))

theorem split_deeper {h : ℂ} (hh : h∈T.sites) (eq : EqualLow B C h) : B.order C h 1<splitDepth B C h := by
  have u := res_sub eq.2.2 (show Res C 1 1 from ⟨one_mem _,map_one _⟩); rw [sub_self] at u
  have v := deep_mul (deep_res.mpr u) (clock_at C _ (B.bar h hh 1).xn)
  have e : (spoke B h 0/spoke B h 1-1)*spoke B h 1=(B.pin (T.w h 1)).1-(B.pin (T.w h 0)).1 := by
    rw [sub_mul,div_mul_cancel₀ _ (B.bar h hh 1).xn,one_mul]; dsimp [spoke]; ring
  rw [show 0+C.ord (spoke B h 1)=B.order C h 1 by simp [Bars.order],e] at v
  exact (G C).anti.lt_iff_gt.mp ((split_at (B:=B) (C:=C) hh).flip.symm.trans_lt v)

/-- Every actual inside reference supplies the entire frame. No pin depth is
attached until *after* its offset from this single reference is taken. -/
theorem visit_frame (H : ∀ h∈T.sites, EqualLow B C h) (p : ℂ) :
    Frame (G C) (B.cut (visits B C p) (filter_subset ..)) (B.pin p).1 (fun q => C.ord ((B.pin q).1-(B.pin p).1))
      (fun h => B.order C h 1) (fun h => B.order C h 2) := by
  let s := (B.pin p).1; let t q := C.ord ((B.pin q).1-s)
  have info {h} (hh : h∈visits B C p) := by
    obtain ⟨hs,hb⟩ := mem_filter.mp hh
    obtain ⟨p1,p0,hp,hb⟩ := (show p≠T.w h 1 ∧ p≠T.w h 0 ∧ p∈T.pins ∧ (G C).Near (splitDepth B C h) (s-(B.pin (T.w h 0)).1) from by simpa only [anchors,ball,mem_erase,mem_filter] using hb)
    let S (i : Fin 3) := (B.pin (T.w h i)).1; let c := splitDepth B C h; let a := B.order C h 1
    have v {i : Fin 3} (ne : p≠T.w h i) : (G C).At (t (T.w h i)) (S i-s) := clock_at C _ (sub_ne_zero.mpr (B.px.ne (T.pin_mem _ hs _) hp ne.symm))
    have v0 := v p0; have v1 := v p1; have split := split_at (C:=C) (B:=B) hs; have e := H h hs; have ac : a<c := split_deeper hs e
    have n0 := near_flip hb
    have n1 : (G C).Near c (S 1-s) := by simpa only [sub_add_sub_cancel] using near_add split.flip.le n0
    have c0 := (G C).anti.le_iff_ge.mp (v0.symm.trans_le n0); have c1 := (G C).anti.le_iff_ge.mp (v1.symm.trans_le n1)
    have va : (G C).At a (spoke B h 0) := by change (G C).At (B.order C h 1) _; rw [← e.1]; exact clock_at C _ (B.bar _ hs 0).xn
    have site : (G C).At a ((B.site h).1-s) := by simpa only [sub_add_sub_cancel] using va.add_small (n0.deep ac)
    have raw := clock_at C _ (B.bar _ hs 2).xn
    have one := site.changeLeft (deep_flip (raw.deep e.2.1))
    have like (eq : t (T.w h 0)=t (T.w h 1)) : (G C).At (t (T.w h 1)) (S 0-S 1) := by
      have q := (G C).fork v0 v1 split; rw [eq,min_self] at q; exact (le_antisymm q c1) ▸ split
    exact And.intro site (And.intro one (And.intro raw (And.intro e.2.1 (And.intro (And.intro v0 (ac.trans_le c0)) (And.intro (And.intro v1 (ac.trans_le c1)) like)))))
  refine ⟨fun _ hh => (info hh).1,fun _ hh => (info hh).2.1,fun _ hh => (info hh).2.2.1,fun _ hh => (info hh).2.2.2.1,?_,fun _ hh => (info hh).2.2.2.2.2.2⟩
  intro h hh i ne; fin_cases i
  · exact (info hh).2.2.2.2.1
  · exact (info hh).2.2.2.2.2.1
  · exact False.elim (ne rfl)

/-- If each *single* reference can pay `M` old sites, this is the total bill.
The reference may run over all physical pins, including pins unused in a cut. -/
theorem anchor_bill (B : Bars (K:=K) T) (C : Clock K) {δ M : ℝ} (hd : 0<δ) (hm : 0≤M) (cap : ∀ p∈T.pins, ((visits B C p).card:ℝ)≤M) :
    mass T ≤ 2*δ*(size T)^2+4*size T+M/δ := by
  let n := size T; let c := splitDepth B C; let U := ball B C
  let small h := ((U h).card:ℝ)≤δ*n+2; let A := T.sites.filter small; let V := T.sites.filter fun h => ¬small h
  have sm : (A.card:ℝ) ≤ 2*n*(δ*n+2) := by
    have sub : A⊆T.sites := filter_subset ..
    have lands : Set.MapsTo (fun h => T.w h 0) A T.pins := fun _ hh => T.pin_mem _ (sub hh) _
    have bound (p) : ((A.filter (fun h => T.w h 0=p)).card:ℝ) ≤ 2*(δ*n+2) := by
      let R := A.filter (fun h => T.w h 0=p)
      rcases R.eq_empty_or_nonempty with zz|hn
      · change (R.card:ℝ)≤_; rw [zz]; simp; positivity
      obtain ⟨g,hg,least⟩ := exists_min_image R c hn
      have land : Set.MapsTo (fun h => T.w h 1) R (U g) := by
        intro h hh; have hS := sub (mem_filter.mp hh).1; have eq := (mem_filter.mp hh).2.trans (mem_filter.mp hg).2.symm
        refine mem_filter.mpr ⟨T.pin_mem _ hS _,?_⟩
        change (G C).Near (c g) ((B.pin (T.w h 1)).1-(B.pin (T.w g 0)).1); rw [← eq]
        exact (split_at (B:=B) (C:=C) hS).flip.le.trans ((G C).anti.antitone (least h hh))
      have cc := card_le_mul_card_image_of_maps_to land 2 (fun q _ => (card_le_card (show R.filter (fun h => T.w h 1=q) ⊆ T.sites.filter (fun h => T.w h 0=p ∧ T.w h 1=q) from by
        intro h hh; obtain ⟨hr,e⟩ := mem_filter.mp hh; exact mem_filter.mpr ⟨sub (mem_filter.mp hr).1,(mem_filter.mp hr).2,e⟩)).trans (pair_cap T Subset.rfl (by decide : (0:Fin 3)≠1) p q))
      have b : ((U g).card:ℝ)≤δ*n+2 := (mem_filter.mp (mem_filter.mp hg).1).2
      exact (by exact_mod_cast cc : (R.card:ℝ)≤2*(U g).card).trans (by linarith only [b])
    rw [card_eq_sum_card_fiberwise lands,Nat.cast_sum]; exact (sum_le_sum (fun p (_:p∈T.pins) => bound p)).trans_eq (by simp [n,size]; ring)
  have heavy : δ*n*V.card ≤ n*M := by
    let r h p := p∈anchors B C h
    have eq h : T.pins.bipartiteAbove r h=anchors B C h := by
      ext p; simp only [bipartiteAbove,mem_filter,r,and_iff_right_of_imp (show p∈anchors B C h → p∈T.pins from fun hp => (mem_filter.mp (mem_erase.mp (mem_erase.mp hp).2).2).1)]
    have eq' : ∑ h∈V, ((anchors B C h).card:ℝ) = ∑ p∈T.pins, ((V.bipartiteBelow r p).card:ℝ) := by
      exact_mod_cast show ∑ h∈V, (anchors B C h).card = _ from by simpa only [eq] using sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s:=V) (t:=T.pins) r
    have lb h (hh : h∈V) : δ*n ≤ ((anchors B C h).card:ℝ) := by
      have a := pred_card_le_card_erase (s:=U h) (a:=T.w h 0); have b := pred_card_le_card_erase (s:=(U h).erase (T.w h 0)) (a:=T.w h 1)
      have c : ((U h).card:ℝ) ≤ (anchors B C h).card+2 := by exact_mod_cast (show (U h).card≤(anchors B C h).card+2 by change _≤(((U h).erase _).erase _).card+2; omega)
      have l := not_le.mp ((mem_filter.mp hh).2 : ¬small h); change δ*n+2 < _ at l; linarith only [l,c]
    have b p (hp:p∈T.pins) : ((V.bipartiteBelow r p).card:ℝ)≤M :=
      (Nat.cast_le.mpr (card_le_card (show V.bipartiteBelow r p⊆visits B C p from fun h hh => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hh).1).1,(mem_filter.mp hh).2⟩))).trans (cap p hp)
    have sum := (sum_le_sum lb).trans (eq'.le.trans (sum_le_sum b)); simpa only [sum_const,nsmul_eq_mul,mul_comm (V.card:ℝ)] using sum
  rcases eq_or_lt_of_le (Nat.cast_nonneg T.pins.card (α:=ℝ)) with z|pos
  · have np : T.pins.card=0 := by exact_mod_cast z.symm
    have ss := T.sites_le; rw [np] at ss; have vs : mass T=0 := by exact_mod_cast (show T.sites.card=0 by simpa using ss)
    simp [vs,size,np]; exact div_nonneg hm hd.le
  have m := le_of_mul_le_mul_left (a:=n) (show n*(δ*V.card)≤n*M by linarith only [heavy]) pos
  have le := (le_div_iff₀ hd).mpr (show (V.card:ℝ)*δ≤M by linarith only [m])
  have eq : (A.card:ℝ)+V.card=mass T := by exact_mod_cast card_filter_add_card_filter_not (s:=T.sites) small
  change mass T≤2*δ*n^2+4*n+M/δ; linarith only [sm,le,eq]

/-- A single physical reference for a nonempty table. Every site counted on
its right has this *same* reference strictly different from both endpoints
in the closed low-pair LCA. No structural incidence hypothesis for that
reference itself is needed. -/
theorem common_reference (B : Bars (K:=K) T) (C : Clock K) (ne : T.sites.Nonempty) {δ : ℝ} (hd : 0<δ) :
    ∃ p∈T.pins, mass T ≤ 2*δ*(size T)^2+4*size T+((visits B C p).card:ℝ)/δ := by
  obtain ⟨h,hh⟩ := ne
  obtain ⟨p,hp,mx⟩ := exists_max_image T.pins (fun q => (visits B C q).card) ⟨_,T.pin_mem h hh 0⟩
  exact ⟨p,hp,anchor_bill B C hd (Nat.cast_nonneg _) (fun q hq => Nat.cast_le.mpr (mx q hq))⟩
end
end PlaceEqual
