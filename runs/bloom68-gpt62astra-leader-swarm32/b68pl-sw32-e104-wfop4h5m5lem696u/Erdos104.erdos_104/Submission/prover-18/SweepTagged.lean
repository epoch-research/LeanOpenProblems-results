import Submission.SweepGaps

/-! Refining each vertical sweep cell by the signs of its permanent guard curves. -/
namespace Erdos104.Sweep
open Finset
set_option linter.unusedSectionVars false
variable {A : Type*} [DecidableEq A]

def tag (G : Finset A) (x : A→ℤ) (g : A×A) : Finset A := G.filter fun a=>x a ≤ x g.1

def tagGaps (S G : Finset A) (x : A→ℤ) := (gaps S x).image (fun g=>(g,tag G x g))

lemma tag_changed {S G : Finset A} (hs : G ⊆ S) {x y : A→ℤ}
    (hx : Function.Injective x) (hy : Function.Injective y) {g : A×A}
    (hg : g.1∈S) (h : tag G x g ≠ tag G y g) :
    ∃ r ∈ G, (r,g.1)∈invs S x y ∨ (g.1,r)∈invs S x y := by
  by_contra! hf
  apply h; ext r
  simp only [tag,mem_filter]
  by_cases hr : r∈G
  · have hb := hf r hr
    by_cases he : r=g.1
    · simp [he]
    · have hxne := hx.ne he; have hyne := hy.ne he
      constructor
      · rintro ⟨hr,he⟩; refine ⟨hr,le_of_not_gt (fun h'=>hb.1 (mem_invs.mpr ⟨hs hr,hg,lt_of_le_of_ne he hxne,h'⟩))⟩
      · rintro ⟨hr,he⟩; refine ⟨hr,le_of_not_gt (fun h'=>hb.2 (mem_invs.mpr ⟨hg,hs hr,h',lt_of_le_of_ne he hyne⟩))⟩
  · simp [hr]

lemma card_tag_gained_le (S G : Finset A) (hs : G ⊆ S) {x y : A→ℤ}
    (hx : Function.Injective x) (hy : Function.Injective y) :
    ((tagGaps S G y) \ (tagGaps S G x)).card ≤ 8*(invs S x y).card := by
  let I := invs S x y
  let inc := incident S y
  let B := I.biUnion (fun h=>inc h.1 ∪ inc h.2)
  have bnd : B.card ≤ 4*I.card := by
    apply card_biUnion_le.trans
    calc ∑ i ∈ I, (inc i.1 ∪ inc i.2).card ≤ ∑ _ ∈ I, 4 := sum_le_sum fun i _ =>
               (card_union_le ..).trans (by have h := card_incident_le S hy i.1; have h' := card_incident_le S hy i.2; dsimp [inc]; omega)
         _ = _ := by simp [mul_comm]
  let M := (gaps S y \ gaps S x) ∪ B
  have sub : tagGaps S G y \ tagGaps S G x ⊆ M.image (fun g=>(g,tag G y g)) := by
    rintro u hu; obtain ⟨ha,hb⟩ := mem_sdiff.mp hu
    obtain ⟨g,hg,rfl⟩:=mem_image.mp ha
    refine mem_image.mpr ⟨g,?_,rfl⟩
    by_cases hc : g ∈ gaps S x
    · have hne : tag G x g ≠ tag G y g := fun he=>hb (mem_image.mpr ⟨g,hc,Prod.ext rfl he⟩)
      obtain ⟨r,hr,hd⟩:=tag_changed hs hx hy (mem_product.mp (mem_filter.mp hg).1).1 hne
      apply mem_union_right; apply mem_biUnion.mpr
      rcases hd with ht|ht
      · exact ⟨_,ht,mem_union_right _ (mem_filter.mpr ⟨hg,Or.inl rfl⟩)⟩
      · exact ⟨_,ht,mem_union_left _ (mem_filter.mpr ⟨hg,Or.inl rfl⟩)⟩
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hg,hc⟩)
  apply (card_le_card sub).trans <| card_image_le.trans <| (card_union_le ..).trans _
  have h := card_gained_le S hx hy
  dsimp [I] at bnd; omega

def tagStarts (S G : Finset A) (x : ℕ → A → ℤ) (k : ℕ) :=
  if k=0 then tagGaps S G (x 0) else tagGaps S G (x k) \ tagGaps S G (x (k-1))

lemma total_tag_starts (S G : Finset A) (hs : G⊆S) (x : ℕ→A→ℤ) (N D : ℕ)
    (hx : ∀t, Function.Injective (x t))
    (hflip : ∀ a ∈ S, ∀ b ∈ S, ((range N).filter (fun k=>x k a < x k b ∧ x (k+1) b < x (k+1) a)).card ≤ D) :
    ∑ k ∈ range (N+1), (tagStarts S G x k).card ≤ S.card + 8*S.card^2*D := by
  rw [sum_range_succ']
  simp only [tagStarts,add_tsub_cancel_right,Nat.add_one_ne_zero,↓reduceIte]
  have step := sum_le_sum (s:=range N) fun t _ => card_tag_gained_le S G hs (hx t) (hx (t+1))
  rw [←mul_sum] at step
  have h0 : (tagGaps S G (x 0)).card ≤ S.card := card_image_le.trans <| card_gaps_le S (hx 0)
  linarith [Nat.mul_le_mul_left 8 (sum_card_invs_le S x N D hflip)]

variable [Fintype A] [LinearOrder A]

def Tagged (N : ℕ) (x : ℕ→A→ℤ) (G : Finset A) :=
  {p : Cell N x G × Finset A // ∃ k, p.1.1.atInterval k ∧ tag G (x k) p.1.1.g=p.2}

noncomputable instance {N} {x : ℕ→A→ℤ} {G} : Fintype (Tagged N x G) := by
  classical
  unfold Tagged; infer_instance

namespace Tagged
variable {N : ℕ} {x : ℕ→A→ℤ} {G : Finset A}

abbrev cell (t : Tagged N x G) := t.val.1
abbrev sides (t : Tagged N x G) := t.val.2
noncomputable def start (t : Tagged N x G) := by classical exact Nat.find t.2

lemma at_start (t : Tagged N x G) : t.cell.1.atInterval t.start ∧ tag G (x t.start) t.cell.1.g = t.sides := by
  classical exact Nat.find_spec t.2

lemma Key.unique_at {R : Finset A} {t u : Key A N} {k : ℕ}
    (ht : t.occurs x R) (hu : u.occurs x R) (hg : t.g=u.g) (h₁ : t.atInterval k) (h₂ : u.atInterval k) : t=u := by
  have hle {t u : Key A N} (ht : t.run x R) (hu : u.run x R) (hg : t.g = u.g)
      (h₁ : t.atInterval k) (h₂ : u.atInterval k) : t.lo ≤ u.lo := by
    by_contra! hh
    have hh' : (u.lo:ℕ)<(t.lo:ℕ) := hh
    apply (ht.2.2.1.resolve_left (by omega))
    rw [hg]; apply hu.2.1
    obtain ⟨a,b⟩:=h₁; obtain ⟨c,d⟩:=h₂
    exact ⟨by omega,by omega⟩
  exact Erdos104.Sweep.Key.start_inj x ht hu hg (le_antisymm (hle ht.1 hu.1 hg h₁ h₂) (hle hu.1 ht.1 hg.symm h₂ h₁))

lemma mem_starts {t : Tagged N x G} {R : Finset A} (h : t.cell.appears R) :
    (t.cell.1.g,t.sides) ∈ tagStarts (R∪G) G x t.start := by
  classical
  have ht := ((t.cell.appears_iff R).mp h).1
  have hg := ht.2.1 t.start t.at_start.1
  have hp : (t.cell.1.g,t.sides) ∈ tagGaps (R∪G) G (x t.start) := mem_image.mpr ⟨_,hg,Prod.ext rfl t.at_start.2⟩
  by_cases h0 : t.start=0
  · simpa [tagStarts,h0] using hp
  · simp only [tagStarts,h0,↓reduceIte]
    apply mem_sdiff.mpr ⟨hp,?_⟩; intro hbad
    obtain ⟨g,hg',he⟩:=mem_image.mp hbad
    have h' := congrArg Prod.fst he
    have he' := congrArg Prod.snd he
    change g=t.cell.1.g at h'; subst g
    have hk : t.cell.1.atInterval (t.start-1) := by
      obtain ⟨hl,hr⟩:=t.at_start.1
      have hh : (t.cell.1.lo:ℕ) ≠ t.start := by
        intro hhs; exact ht.2.2.1.elim (fun e=>h0 (hhs.symm.trans e)) (fun e=>e (hhs.symm ▸ hg'))
      exact ⟨by omega,by omega⟩
    exact (Nat.find_min t.2 (show t.start-1<t.start by omega)) ⟨hk,he'⟩

lemma sample_count (R : Finset A) (d : ℕ) (hx : ∀ k, Function.Injective (x k))
    (hflip : ∀ a ∈ R ∪ G, ∀ b ∈ R ∪ G,
      ((range N).filter (fun k=>x k a < x k b ∧ x (k+1) b < x (k+1) a)).card ≤ d) :
    (∑ t : Tagged N x G, if t.cell.appears R then 1 else 0 : ℝ) ≤
      (9:ℝ)*(d+1)*(1+R.card+G.card)^2 := by
  classical
  let allTags := (range (N+1)).sigma (tagStarts (R∪G) G x)
  let f (t : Tagged N x G) : Σ _ : ℕ, (A×A)×Finset A := ⟨t.start,t.cell.1.g,t.sides⟩
  have hb : (univ.filter (fun t:Tagged N x G=>t.cell.appears R)).card ≤ allTags.card := by
    apply card_le_card_of_injOn f
    · intro t ht
      refine mem_sigma.mpr ⟨mem_range.mpr ?_,mem_starts (mem_filter.mp ht).2⟩
      exact lt_of_le_of_lt t.at_start.1.2 t.cell.1.hi.isLt
    · intro t ht u hu h
      have he := congrArg Sigma.fst h
      have hg := congrArg (fun z : Σ _ : ℕ, (A×A)×Finset A => z.2.1) h
      have hside := congrArg (fun z : Σ _ : ℕ, (A×A)×Finset A => z.2.2) h
      apply Subtype.ext (Prod.ext _ hside); apply Subtype.ext
      exact Key.unique_at ((t.cell.appears_iff R).mp (mem_filter.mp ht).2) ((u.cell.appears_iff R).mp (mem_filter.mp hu).2)
        hg t.at_start.1 ((show t.start=u.start from he).symm ▸ u.at_start.1)
  rw [Finset.sum_boole]
  dsimp [allTags] at hb; rw [Finset.card_sigma] at hb
  have h := hb.trans (total_tag_starts (R∪G) G Finset.subset_union_right x N d hx hflip)
  exact_mod_cast (h.trans (show (R∪G).card + 8*(R∪G).card^2*d ≤ 9*(d+1)*(1+R.card+G.card)^2 by
    have h₁ := card_union_le R G; have h₂ := Nat.pow_le_pow_left h₁ 2
    calc _ ≤ (R.card+G.card) + 8*(R.card+G.card)^2*d := by gcongr
         _ ≤ _ := by ring_nf; omega))

variable {Q : Type*} [Fintype Q]

noncomputable def marks (t : Tagged N x G) (k : Q→ℕ) (H : Q→Finset A) :=
  (t.cell.marks k H).filter (fun q=>tag G (x (k q)) t.cell.1.g = t.sides)

lemma mem_marks {t : Tagged N x G} {k : Q→ℕ} {H : Q→Finset A} {q : Q} :
    q∈t.marks k H ↔ t.cell.covers (k q) (H q) ∧ tag G (x (k q)) t.cell.1.g=t.sides := by simp [marks,Cell.mem_marks]

lemma marks_sq_le (t : Tagged N x G) (k : Q→ℕ) (H : Q→Finset A)
    (hp : ∀ q, 2 ≤ (H q).card)
    (hcap : ∀ a b, a ≠ b → (univ.filter (fun q=>a∈H q ∧ b∈H q)).card ≤ 2) :
    (t.marks k H).card ≤ t.cell.conflicts.card^2 :=
  (card_le_card (filter_subset ..)).trans (t.cell.marks_sq_le k H hp hcap)

lemma mem_sides_iff {t : Tagged N x G} {k : Q→ℕ} {H : Q→Finset A} {q : Q}
    (hq : q ∈ t.marks k H) {b a : A} (hb : b ∈ H q) (ha : a∈G) :
    a ∈ t.sides ↔ x (k q) a < x (k q) b := by
  obtain ⟨hc,ht⟩:=mem_marks.mp hq
  rw [←ht, tag,mem_filter,and_iff_right ha]
  have hp := hc.2 b hb
  constructor
  · exact fun h=>lt_of_le_of_lt h hp.1
  · intro h
    by_contra! hh
    obtain ⟨R,hR,ht⟩ := t.cell.2
    exact (Key.mem_iff.mp (ht.1.2.1 (k q) hc.1)).2.2.2.notMem_of_mem_left_finset (hR ha) (mem_filter.mpr ⟨mem_univ a,hh,h.trans hp.2⟩)

set_option maxHeartbeats 1000000 in
lemma sample_cover (k : Q→ℕ) (H : Q→Finset A) (hk : ∀ q,k q ≤ N)
    (hx : ∀ j, Function.Injective (x j)) (p : Q→A) (hp : ∀ q,p q ∈ H q) (hG : ∀ q, Disjoint G (H q))
    (hbelow : ∀ q, ∃ a ∈ G, x (k q) a < x (k q) (p q)) (habove : ∀ q, ∃ a ∈ G, x (k q) (p q) < x (k q) a)
    (hc : ∀ q, ∀ a ∈ H q, ∀ b ∈ H q, ∀ r, x (k q) a < x (k q) r → x (k q) r < x (k q) b → r ∈ H q)
    (R : Finset A) : (∑ q : Q, if Disjoint R (H q) then 1 else 0 : ℝ) ≤
      ∑ t : Tagged N x G, if t.cell.appears R then ((t.marks k H).card:ℝ) else 0 := by
  classical
  let W := univ.filter (fun q:Q=>Disjoint R (H q))
  let T := univ.filter (fun t:Tagged N x G=>t.cell.appears R)
  have sub : W ⊆ T.biUnion (fun t=>t.marks k H) := by
    intro q hq
    obtain ⟨t,ht,hcv⟩ := Cell.exists_cover R (H q) _ (hk q) (hx _) _ (hp q) (mem_filter.mp hq).2 (hG q) (hbelow q) (habove q) (hc q)
    let u : Tagged N x G := ⟨(t,tag G (x (k q)) t.1.g),k q,hcv.1,rfl⟩
    exact mem_biUnion.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,ht⟩,mem_marks.mpr ⟨hcv,rfl⟩⟩
  rw [Finset.sum_boole, ← Finset.sum_filter]
  exact_mod_cast (card_le_card sub).trans (Finset.card_biUnion_le (s:=T) (t:=fun t : Tagged N x G=>t.marks k H))

end Tagged
end Erdos104.Sweep
#print axioms Erdos104.Sweep.Tagged.sample_count
#print axioms Erdos104.Sweep.Tagged.sample_cover
#print axioms Erdos104.Sweep.Tagged.mem_sides_iff
