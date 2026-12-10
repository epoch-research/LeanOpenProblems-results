import Submission.DenseInput104
import Submission.OrderedCycles104

/-! # Finite exact marked rank arrays of rich unit circles -/
namespace Erdos104.FiniteInput
open Finset RankBlocks Filter
open scoped EuclideanGeometry Classical

noncomputable section

/-- Ordinary (not modular) Manhattan cost on the finite rank square. -/
def rankDist {m : ℕ} (a b : Fin m × Fin m) : ℕ :=
  rdist (a.1.val, a.2.val) (b.1.val, b.2.val)

/-- One slot per incidence and three ordered slots at each occupied rank cell. -/
abbrev Slot {m : ℕ} (U : Finset (Fin m × Fin m)) := ↥U × Fin 3

/-- An exact finite input for rank-grid compactness. Cycles are on incidence slots, not just cells. -/
structure Array (m : ℕ) where
  sites : Finset (Fin m × Fin m)
  center : ↥sites ↪ ℝ²
  label : Slot sites → ℝ²
  distinct : ∀ u : sites, Function.Injective (fun j => label (u,j))
  unit : ∀ v, dist (label v) (center v.1) = 1
  primaries : Finset ℝ²
  primaries_card : primaries.card = m
  label_mem : ∀ v, label v ∈ primaries
  step : Equiv.Perm (Slot sites)
  cycle : ∀ p, step.IsCycleOn {v | label v = p}
  cost : ∑ v, rankDist v.1.val (step v).1.val ≤ 12*m^2

def Array.Avoids {m} (A : Array m) (F : Finset (Polynomial ℚ)) : Prop :=
  ∀ (u : A.sites) (i j : Fin 3), i ≠ j → ∀ f ∈ F, f ≠ 0 →
    Polynomial.aeval (dist (A.label (u,i)) (A.label (u,j)) ^ 2) f ≠ 0

theorem Array.label_step {m} (A : Array m) (v : Slot A.sites) : A.label (A.step v) = A.label v :=
  ((A.cycle (A.label v)).apply_mem_iff).mpr rfl

/-- Polynomial squared-distance form on the ordered pair of ordinary Cartesian coordinates. -/
theorem coord_sq_dist (x y : ℝ²) :
    (x 0 - y 0)^2 + (x 1 - y 1)^2 = dist x y ^2 := by
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_two]; simp only [Real.dist_eq,sq_abs]

/-- Two distinct primary labels appear together on at most two occupied sites. -/
theorem Array.pair_cap {m} (A : Array m) {p q : ℝ²} (hpq : p ≠ q) :
    (univ.filter (fun u : A.sites =>
      (∃ i, A.label (u,i) = p) ∧ (∃ j, A.label (u,j) = q))).card ≤ 2 := by
  classical
  let C := univ.image A.center
  refine (card_le_card_of_injOn A.center (t := C.filter fun c => dist p c = 1 ∧ dist q c = 1) ?_
    A.center.injective.injOn).trans (Localize.card_unit_centers_through_pair_le_two C hpq)
  intro u hu
  obtain ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩ := (mem_filter.mp hu).2
  exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _),A.unit (u,i),A.unit (u,j)⟩

/-- A short nontrivial return under the successor permutation. -/
def Array.ReturnsWithin {m} (A : Array m) (k : ℕ) (v : Slot A.sites) : Prop :=
  ∃ t ∈ Icc 1 k, (A.step ^ t) v = v

/-- Points returning to themselves in at most `k` steps are on at most `m` cycles, of
length at most `k` each; in particular finite cycles disappear at a uniform rank root. -/
theorem Array.short_cycles {m} (A : Array m) (k : ℕ) :
    (univ.filter (A.ReturnsWithin k)).card ≤ k*m := by
  let B := univ.filter (A.ReturnsWithin k)
  apply le_trans (b := k * A.primaries.card) _ (by rw [A.primaries_card])
  change B.card ≤ k * A.primaries.card
  apply card_le_mul_card_image_of_maps_to (s := B) (t := A.primaries) (f := A.label) (fun v _ => A.label_mem v) k
  intro p _
  let V := univ.filter fun v : Slot A.sites => A.label v = p
  have hsub : B.filter (fun v => A.label v = p) ⊆ V := fun _ hv =>
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩
  rcases (B.filter (fun v => A.label v = p)).eq_empty_or_nonempty with h|⟨v,hv⟩
  · simp [h]
  · have hmem : v ∈ B := (mem_filter.mp hv).1
    have hh := (mem_filter.mp hmem).2
    obtain ⟨t, ht, hfix⟩ : ∃ t ∈ Icc 1 k, (A.step ^ t) v = v := hh
    have cyc : A.step.IsCycleOn (V : Set (Slot A.sites)) := by simpa [V] using A.cycle p
    exact (card_le_card hsub).trans ((Nat.le_of_dvd (mem_Icc.mp ht).1
      ((cyc.pow_apply_eq (hsub hv)).mp hfix)).trans (mem_Icc.mp ht).2)

/-- A cycle on each collection of centers inducing the same true label gives one
permutation on labeled slots. Use uniqueness of a slot from its label-center pair. -/
private theorem slot_perm {α β V : Type*} [Finite V] (lab : V → α) (ctr : V → β)
    (fiber : α → Finset β) (huniq : ∀ v w, lab v = lab w → ctr v = ctr w → v = w)
    (hmem : ∀ v, ctr v ∈ fiber (lab v))
    (hall : ∀ a b, b ∈ fiber a → ∃ v, lab v = a ∧ ctr v = b)
    (s : α → Equiv.Perm β) (hs : ∀ a, (s a).IsCycleOn (fiber a : Set β)) :
    ∃ t : Equiv.Perm V, (∀ v, lab (t v) = lab v ∧ ctr (t v) = s (lab v) (ctr v)) ∧
      ∀ a, t.IsCycleOn {v | lab v = a} := by
  classical
  choose g hgl hgc using fun v => hall _ _ (((hs _).apply_mem_iff).mpr (hmem v))
  have hginj : Function.Injective g := by
    intro v w h
    have hl := (hgl v).symm.trans ((congrArg lab h).trans (hgl w))
    have hc := (hgc v).symm.trans ((congrArg ctr h).trans (hgc w))
    rw [hl] at hc
    exact huniq _ _ hl ((s _).injective hc)
  let t := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
  have ht (v : V) : lab (t v) = lab v ∧ ctr (t v) = s (lab v) (ctr v) := ⟨hgl _,hgc _⟩
  have hpow (v : V) (n : ℕ) : lab ((t^n) v) = lab v ∧ ctr ((t^n) v) = ((s (lab v))^n) (ctr v) := by
    induction n with
    | zero => simp
    | succ n ih => simpa only [pow_succ',Equiv.Perm.mul_apply,(ht _).1,(ht _).2,ih.1,ih.2] using
        (show lab v = lab v ∧ (s (lab v)) (((s (lab v))^n) (ctr v)) = (s (lab v)) (((s (lab v))^n) (ctr v)) from ⟨rfl,rfl⟩)
  refine ⟨t,ht,fun a => ⟨t.bijOn (fun v => by simp only [Set.mem_ofPred_eq,(ht v).1]),?_⟩⟩
  intro v hv w hw
  change lab v = a at hv; change lab w = a at hw
  obtain ⟨n,_,hn⟩ := (hs a).exists_pow_eq (a := ctr v) (b := ctr w) (hv ▸ hmem v) (hw ▸ hmem w)
  refine ⟨(n : ℤ),?_⟩
  rw [zpow_natCast]
  exact huniq _ _ ((hpow v n).1.trans (hv.trans hw.symm)) (by rw [(hpow v n).2,hv,hn])

/-- Build a rank array without any change to the actual triples retained on its sites. -/
private theorem mkArray (P S : Finset ℝ²) (tri : ℝ² → Finset ℝ²) (r : ℝ² → Rank)
    (σ : ℝ² → Equiv.Perm ℝ²) (hinj : Set.InjOn r S)
    (hbound : ∀ c ∈ S, (r c).1 < P.card ∧ (r c).2 < P.card)
    (hc : ∀ p, (σ p).IsCycleOn {c | c ∈ S ∧ p ∈ tri c})
    (hcost : ∀ p, ∑ c ∈ S.filter (fun c => p ∈ tri c), rdist (r c) (r (σ p c)) ≤ 12*P.card)
    (htri : ∀ c ∈ S, tri c ⊆ P ∧ (tri c).card = 3 ∧ ∀ p ∈ tri c, dist p c = 1)
    (F : Finset (Polynomial ℚ)) (hF : ∀ c ∈ S, ∀ p ∈ tri c, ∀ q ∈ tri c, p ≠ q →
      ∀ f ∈ F, f ≠ 0 → Polynomial.aeval (dist p q ^ 2) f ≠ 0) :
    ∃ A : Array P.card, A.sites.card = S.card ∧ A.Avoids F := by
  classical
  let toRank (c : S) : Fin P.card × Fin P.card :=
    (⟨(r c).1,(hbound c c.2).1⟩,⟨(r c).2,(hbound c c.2).2⟩)
  have hri : Function.Injective toRank := fun c c' h => Subtype.ext
    (hinj c.2 c'.2 (Prod.ext (congrArg (fun b => (b.1 : Fin P.card).val) h)
      (congrArg (fun b => (b.2 : Fin P.card).val) h)))
  let U := univ.image toRank
  let g (c : S) : U := ⟨toRank c, mem_image.mpr ⟨c,mem_univ _,rfl⟩⟩
  have hgb : Function.Bijective g := by
    constructor
    · intro c c' hc; exact hri (congrArg Subtype.val hc)
    · intro b; obtain ⟨c,_,h⟩ := mem_image.mp b.2; exact ⟨c,Subtype.ext h⟩
  let e := Equiv.ofBijective g hgb
  let ctr (u : U) : ℝ² := (e.symm u).val
  have hctr (u : U) : ctr u ∈ S := (e.symm u).2
  have hcinj : Function.Injective ctr := fun _ _ h => e.symm.injective (Subtype.ext h)
  have hrank (u : U) : (u.val.1.val,u.val.2.val) = r (ctr u) := by
    have hv := congrArg (fun a : U => (a.val.1.val,a.val.2.val)) (e.apply_symm_apply u)
    exact hv.symm
  let sel (u : U) : Fin 3 ≃ tri (ctr u) := (equivFinOfCardEq (htri _ (hctr u)).2.1).symm
  let lab (v : Slot U) : ℝ² := (sel v.1 v.2).val
  have hlmem (v : Slot U) : lab v ∈ tri (ctr v.1) := (sel v.1 v.2).2
  have hli (u : U) : Function.Injective (fun j => lab (u,j)) := fun _ _ h => (sel u).injective (Subtype.ext h)
  let ctrv (v : Slot U) := ctr v.1
  let B (p : ℝ²) := S.filter fun c => p ∈ tri c
  have huniq (v w : Slot U) (hl : lab v = lab w) (h : ctrv v = ctrv w) : v = w := by
    rcases v with ⟨u,i⟩; rcases w with ⟨u',j⟩; obtain rfl : u = u' := hcinj h
    exact Prod.ext rfl (hli _ hl)
  have hmem (v : Slot U) : ctrv v ∈ B (lab v) := mem_filter.mpr ⟨hctr _,hlmem _⟩
  have hall (a b : ℝ²) (h : b ∈ B a) : ∃ v : Slot U, lab v = a ∧ ctrv v = b := by
    let c : S := ⟨b,(mem_filter.mp h).1⟩
    let u := e c
    have he : ctr u = b := congrArg Subtype.val (e.symm_apply_apply c)
    let p : tri (ctr u) := ⟨a,he ▸ (mem_filter.mp h).2⟩
    refine ⟨(u,(sel u).symm p),congrArg Subtype.val ((sel u).apply_symm_apply p),he⟩
  have hs (p : ℝ²) : (σ p).IsCycleOn (B p : Set ℝ²) := by simpa only [B,coe_filter] using hc p
  obtain ⟨s,hnext,hcyc⟩ := slot_perm lab ctrv B huniq hmem hall σ hs
  have rank_cost (v : Slot U) : rankDist v.1.val (s v).1.val = rdist (r (ctrv v)) (r ((σ (lab v)) (ctrv v))) := by
    change rdist (_,_) (_,_) = _
    rw [hrank,hrank]; exact congrArg (fun z => rdist _ (r z)) (hnext v).2
  have cost (p : ℝ²) : (∑ v ∈ univ.filter (fun v => lab v = p), rankDist v.1.val (s v).1.val) ≤ 12*P.card := by
    refine le_trans ?_ (hcost p)
    apply le_of_eq <| sum_bij (fun v _ => ctrv v) ?_ ?_ ?_ ?_
    · intro v hv; exact (mem_filter.mp hv).2 ▸ hmem v
    · intro v hv w hw h; exact huniq _ _ ((mem_filter.mp hv).2.trans (mem_filter.mp hw).2.symm) h
    · intro b hb; obtain ⟨v,hv,hh⟩ := hall p b hb; exact ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩,hh⟩
    · intro v hv; simpa only [(mem_filter.mp hv).2] using rank_cost v
  have hLP (v : Slot U) : lab v ∈ P := (htri _ (hctr _)).1 (hlmem v)
  have htotal : (∑ v, rankDist v.1.val (s v).1.val) ≤ 12*P.card^2 := by
    rw [← sum_fiberwise_of_maps_to (fun v (_ : v ∈ univ) => hLP v)]
    exact (sum_le_sum (fun p (_ : p ∈ P) => cost p)).trans (by simp; ring_nf; rfl)
  let A : Array P.card := ⟨U,⟨ctr,hcinj⟩,lab,hli,fun v => (htri _ (hctr _)).2.2 _ (hlmem v),P,rfl,hLP,s,hcyc,htotal⟩
  refine ⟨A,?_,?_⟩
  · simp [A,U,card_image_of_injective _ hri]
  · exact fun u i j hij => hF (ctr u) (hctr u) _ (hlmem (u,i)) _ (hlmem (u,j)) (fun h => hij (hli u h))

/-- Contrapositive input to the stationary argument. Denominators and jump constants are
uniform in the minimum size and the finite polynomial avoidance list. -/
theorem array_of_not_littleO
    (h : ¬ (fun n : ℕ => (Count n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ 2)) :
    ∃ d : ℕ, 0 < d ∧ ∀ N : ℕ, ∀ F : Finset (Polynomial ℚ), ∃ m ≥ N,
      ∃ A : Array m, m^2 ≤ d*A.sites.card ∧ A.Avoids F := by
  obtain ⟨d,hd,h0⟩ := dense_of_not_littleO h
  refine ⟨2048*(8*d)^3,by positivity,?_⟩
  intro N F
  obtain ⟨P,C,tri,hn,ht,hunit,hF⟩ := h0 (max N (128*d)) F
  obtain ⟨S,hS,hden,r,σ,hi,hb,hc,hcost⟩ := Localize.exists_unit_cycles P C tri hunit d hd (le_of_max_le_right hn) ht
  obtain ⟨A,hAc,hAF⟩ := mkArray P S tri r σ hi hb hc hcost (fun c hc => hunit c (hS hc)) F (fun c hc => hF c (hS hc))
  exact ⟨P.card,le_of_max_le_left hn,A,by simpa only [hAc] using hden,hAF⟩

/-- One sequence passing every finite chord test eventually, with nonempty growing boxes. -/
theorem array_sequence_of_not_littleO
    (h : ¬ (fun n : ℕ => (Count n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ 2)) :
    ∃ d : ℕ, 0 < d ∧ ∃ (m : ℕ → ℕ) (A : ∀ n, Array (m n)),
      (∀ n, n < m n) ∧ (∀ n, (m n)^2 ≤ d*(A n).sites.card) ∧
      (∀ F : Finset (Polynomial ℚ), ∀ᶠ n in atTop, (A n).Avoids F) := by
  classical
  obtain ⟨d, hd, H⟩ := array_of_not_littleO h
  let _ : Countable (Polynomial ℚ) :=
    (AddMonoidAlgebra.coeff_injective.comp Polynomial.toFinsupp_injective).countable
  obtain ⟨g,hg⟩ := exists_surjective_nat (Polynomial ℚ)
  let L (n : ℕ) := (range n).image g
  choose m hm A hA hAF using fun n => H (n+1) (L n)
  refine ⟨d,hd,m,A,hm,hA,?_⟩
  intro F
  have hh (f : Polynomial ℚ) : ∀ᶠ n in atTop, f ∈ L n := by
    obtain ⟨k,rfl⟩ := hg f
    exact eventually_atTop.mpr ⟨k+1,fun n hn => mem_image_of_mem g (mem_range.mpr hn)⟩
  filter_upwards [F.eventually_all.mpr (fun f _ => hh f)] with n hn
  exact fun u i j hij f hf hne => hAF n u i j hij f (hn f hf) hne

end
end Erdos104.FiniteInput
