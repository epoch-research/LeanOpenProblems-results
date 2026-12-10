import FormalConjecturesUtil

/-! Passing from actual affine subspaces on Euclidean space in the statement
to finite graphs of affine functions in a common sheared coordinate system;
all five-site noncollinearity information is preserved. -/

namespace Erdos101.ShearedWeb12
open EuclideanGeometry
abbrev P := ℝ × ℝ
abbrev Space := AffineSubspace ℝ ℝ²

def On (e p : P) := p.2 = e.1*p.1 + e.2
noncomputable instance (e p : P) : Decidable (On e p) := Classical.propDecidable _

noncomputable def shear (t : ℝ) : P ≃ₗ[ℝ] P where
  toFun p := (p.1+t*p.2,p.2)
  invFun p := (p.1-t*p.2,p.2)
  left_inv p := by simp
  right_inv p := by simp
  map_add' p q := by ext <;> simp; ring
  map_smul' a p := by ext <;> simp; ring

noncomputable def coords (t : ℝ) : ℝ² ≃ₗ[ℝ] P :=
  ((EuclideanSpace.equiv (Fin 2) ℝ).toLinearEquiv.trans (LinearEquiv.finTwoArrow ℝ ℝ)).trans (shear t)

lemma coord_fst (t : ℝ) (p : ℝ²) : (coords t p).1 = p 0 + t * p 1 := rfl
lemma coord_snd (t : ℝ) (p : ℝ²) : (coords t p).2 = p 1 := rfl

private theorem mem_trans {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (g : V ≃ₗ[ℝ] W) (a b x : V) : x ∈ line[ℝ, a, b] ↔ g x ∈ line[ℝ, g a, g b] := by
  simp only [mem_affineSpan_pair_iff_exists_lineMap_eq, AffineMap.lineMap_apply_module]
  constructor
  · rintro ⟨s,rfl⟩; exact ⟨s, by simp⟩
  · rintro ⟨s,h⟩; exact ⟨s,g.injective (by simpa using h)⟩

noncomputable def through (p q : P) : P :=
  let m := (q.2 - p.2)/(q.1-p.1)
  (m,p.2-m*p.1)

theorem on_iff {p q : P} (h : p.1 ≠ q.1) (x : P) : On (through p q) x ↔ x ∈ line[ℝ, p, q] := by
  let e := through p q
  have hp : On e p := by dsimp [On,e,through]; ring
  have hq : On e q := by
    dsimp [On,e,through]; field_simp [sub_ne_zero.mpr h.symm]; ring
  change p.2 = e.1*p.1+e.2 at hp
  change q.2 = e.1*q.1+e.2 at hq
  change x.2 = e.1*x.1+e.2 ↔ _
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · intro hx
    let s := (x.1-p.1)/(q.1-p.1)
    have hs : (1-s)*p.1+s*q.1=x.1 := by dsimp [s]; field_simp [sub_ne_zero.mpr h.symm]; ring
    refine ⟨s,?_⟩
    rw [AffineMap.lineMap_apply_module]
    apply Prod.ext hs
    change (1-s)*p.2+s*q.2=x.2
    linear_combination (1-s)*hp + s*hq - hx + e.1*hs
  · rintro ⟨s,rfl⟩
    rw [AffineMap.lineMap_apply_module]
    change (1-s)*p.2+s*q.2=e.1*((1-s)*p.1+s*q.1)+e.2
    linear_combination (1-s)*hp+s*hq

/-- Finite source webs including faithful actual cap, all four disjoint
ordered parts, and a true source geometric line for every marked event. -/
structure Web where
  S : Finset P
  M : Finset P
  part : Fin 4 → Finset P
  sub : ∀ i, part i ⊆ S
  sep : ∀ i j, i < j → ∀ p ∈ part i, ∀ q ∈ part j, p.1 < q.1
  hit : ∀ e ∈ M, ∀ i, ∃ p ∈ part i, On e p
  cap : ∀ A : Finset P, A ⊆ S → Collinear ℝ (A : Set P) → A.card ≤ 4

private theorem map_collinear {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (f : V →ₗ[ℝ] W) (s : Set V) (hs : Collinear ℝ s) : Collinear ℝ (f '' s) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at *
  obtain ⟨a,v,h⟩ := hs
  refine ⟨f a,f v,?_⟩
  rintro _ ⟨x,hx,rfl⟩; obtain ⟨t,ht⟩ := h x hx
  exact ⟨t, by rw [ht]; simp⟩

private theorem true_cap (t : ℝ) (S : Set ℝ²) (hS : S.Finite) (h5 : NonCollinearFor 5 S) :
    ∀ A : Finset P, A ⊆ hS.toFinset.image (coords t) → Collinear ℝ (A : Set P) → A.card ≤ 4 := by
  classical
  intro A ha hc
  by_contra! hgt
  obtain ⟨B,hB,hfive⟩ := Finset.exists_subset_card_eq (show 5 ≤ A.card by omega)
  let g := (coords t).symm
  let T := g '' (B : Set P)
  have hTS : T ⊆ S := by
    rintro _ ⟨p,hp,rfl⟩
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp (ha (hB hp))
    simpa only [g,LinearEquiv.symm_apply_apply] using hS.mem_toFinset.mp hq
  apply h5 T hTS (B.finite_toSet.image g) (by
    change (g '' (B : Set P)).ncard = 5
    rw [Set.ncard_image_of_injective _ g.injective,Set.ncard_coe_finset,hfive])
  exact map_collinear g.toLinearMap (B : Set P) (hc.subset hB)

/-- Convert finite data from `many_lines_in_separated_sectors` to one actual
slope-intercept web with exactly the same line and point counts. -/
theorem of_source (S : Set ℝ²) (hS : S.Finite) (h5 : NonCollinearFor 5 S) (t : ℝ)
    (A : Fin 4 → Set ℝ²) (E : Set Space) (hE : E.Finite)
    (hdet : ∀ L ∈ E, ∃ u v : ℝ², line[ℝ,u,v] = L)
    (hs : ∀ i, A i ⊆ S) (hsep : ∀ i j, i < j → ∀ p ∈ A i, ∀ q ∈ A j, p 0+t*p 1 < q 0+t*q 1)
    (hh : ∀ L ∈ E, ∀ i, ((L : Set ℝ²) ∩ A i).Nonempty) :
    ∃ W : Web, W.S.card = S.ncard ∧ W.M.card = E.ncard := by
  classical
  let _ := hE.fintype
  let g := coords t
  let U := hS.toFinset.image g
  let V (i : Fin 4) := (hS.subset (hs i)).toFinset.image g
  have hv {i : Fin 4} {z : P} : z ∈ V i ↔ ∃ p ∈ A i, g p = z := by simp [V]
  have H (L : E) (i : Fin 4) : ∃ p : ℝ², p ∈ L.1 ∧ p ∈ A i := hh L L.2 i
  choose pick hp hA using H
  let e (L : E) := through (g (pick L 0)) (g (pick L 1))
  have inc (L : E) (p : ℝ²) : On (e L) (g p) ↔ p ∈ L.1 := by
    have hc : (g (pick L 0)).1 < (g (pick L 1)).1 := hsep 0 1 (by decide) _ (hA _ _) _ (hA _ _)
    have hn : pick L 0 ≠ pick L 1 := fun h => hc.ne (congrArg (fun a => (g a).1) h)
    obtain ⟨u,v,hl⟩ := hdet L L.2
    have hd : line[ℝ,pick L 0,pick L 1] = L.1 := hl ▸
      affineSpan_pair_eq_of_mem_of_mem_of_ne (hl.symm ▸ hp _ _) (hl.symm ▸ hp _ _) hn
    rw [on_iff hc.ne, ← mem_trans g, hd]
  have ei : Function.Injective e := by
    intro L M he; apply Subtype.ext; ext p
    rw [← inc L p, ← inc M p, he]
  let W : Web := {
    S := U, M := Finset.univ.image e, part := V,
    sub := by intro i p h; obtain ⟨q,hq,rfl⟩ := hv.mp h; exact Finset.mem_image_of_mem _ (hS.mem_toFinset.mpr (hs i hq)),
    sep := by intro i j hij p hp q hq; obtain ⟨a,ha,rfl⟩ := hv.mp hp; obtain ⟨b,hb,rfl⟩ := hv.mp hq; exact hsep i j hij _ ha _ hb,
    hit := by intro z hz i; obtain ⟨L,_,rfl⟩ := Finset.mem_image.mp hz; exact ⟨g (pick L i),hv.mpr ⟨_,hA L i,rfl⟩,(inc L _).mpr (hp L i)⟩,
    cap := true_cap t S hS h5 }
  exact ⟨W,(Finset.card_image_of_injective _ g.injective).trans (Set.ncard_eq_toFinset_card S hS).symm,
    (Finset.card_image_of_injective _ ei).trans (by rw [Finset.card_univ,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq])⟩

namespace Web
variable (W : Web)

noncomputable def label (i : Fin 4) (e : W.M) : P := (W.hit e e.2 i).choose

theorem label_mem (i : Fin 4) (e : W.M) : W.label i e ∈ W.part i := (W.hit e e.2 i).choose_spec.1
theorem label_on (i : Fin 4) (e : W.M) : On e (W.label i e) := (W.hit e e.2 i).choose_spec.2

theorem ordered (e f : W.M) {i j : Fin 4} (h : i<j) : (W.label i e).1 < (W.label j f).1 :=
  W.sep i j h _ (W.label_mem i e) _ (W.label_mem j f)

theorem unique_line {e f p q : P} (h : p.1 < q.1) (a : On e p) (b : On e q) (c : On f p) (d : On f q) : e = f := by
  dsimp [On] at *
  have he : (e.1-f.1)*(q.1-p.1)=0 := by linear_combination a - b - c + d
  have he' : e.1=f.1 := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr h.ne'))
  exact Prod.ext he' (by linarith only [a,c,congrArg (fun m => m*p.1) he'])

theorem label_pair (i j : Fin 4) (hh : i ≠ j) (e f : W.M) (ha : W.label i e = W.label i f)
    (hb : W.label j e = W.label j f) : e=f := by
  apply Subtype.ext
  rcases lt_or_gt_of_ne hh with h|h
  · exact unique_line (W.ordered e e h) (W.label_on _ e) (W.label_on _ e) (ha ▸ W.label_on _ f) (hb ▸ W.label_on _ f)
  · exact unique_line (W.ordered e e h) (W.label_on _ e) (W.label_on _ e) (hb ▸ W.label_on _ f) (ha ▸ W.label_on _ f)

/-- Every marked graph contains exactly four sites, one in each role. -/
theorem chosen_all (e : W.M) : W.S.filter (On e) = Finset.univ.image (fun i => W.label i e) := by
  classical
  have hsub : Finset.univ.image (fun i => W.label i e) ⊆ W.S.filter (On e) := by
    intro q hq; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hq
    exact Finset.mem_filter.mpr ⟨W.sub i (W.label_mem i e),W.label_on i e⟩
  have hi : Function.Injective (fun i => W.label i e) := by
    intro i j h
    apply le_antisymm
    · exact le_of_not_gt fun hn => (W.ordered e e hn).ne (congrArg Prod.fst h.symm)
    · exact le_of_not_gt fun hn => (W.ordered e e hn).ne (congrArg Prod.fst h)
  have hc : Collinear ℝ (↑(W.S.filter (On e)) : Set P) := by
    apply (collinear_iff_exists_forall_eq_smul_vadd _).2
    refine ⟨(0,e.1.2),(1,e.1.1),?_⟩
    intro p hp; refine ⟨p.1,?_⟩
    obtain ⟨_,h⟩ := Finset.mem_filter.mp hp
    ext <;> simp_all [On,mul_comm]
  apply Eq.symm
  apply Finset.eq_of_subset_of_card_le hsub
  rw [Finset.card_image_of_injective _ hi]
  exact W.cap _ (Finset.filter_subset _ _) hc

noncomputable def rnk (A : Finset P) (e : P) : ℕ := (A.filter (fun p => p.2 ≤ e.1*p.1+e.2)).card

private lemma rank_lt {A : Finset P} {e f : P} (hf : ∃ p ∈ A, On f p)
    (ha : ∀ p ∈ A, e.1*p.1+e.2 < f.1*p.1+f.2) : rnk A e < rnk A f := by
  classical
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro p hp
    obtain ⟨h,q⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨h,q.trans (ha p h).le⟩
  · obtain ⟨p,hp,ho⟩ := hf
    intro eq
    have hh : p ∈ A.filter (fun z => z.2 ≤ f.1*z.1+f.2) := Finset.mem_filter.mpr ⟨hp,ho.le⟩
    have h' := (Finset.mem_filter.mp (eq ▸ hh : p ∈ A.filter (fun z => z.2 ≤ e.1*z.1+e.2))).2
    exact (ha p hp).not_ge (ho ▸ h')

/-- Occupied ordinal site corresponding to a true event. Signed clocks
below are coordinate projections on these integer sites, not metric times. -/
noncomputable def pos (e : W.M) : ℤ × ℤ := (rnk (W.part 0) e, rnk (W.part 2) e)

def time (i : Fin 4) (z : ℤ × ℤ) : ℤ := if i=0 then z.2 else -z.1

private lemma sign_right {p q e f : P} (he : On e p) (hf : On f p) (hm : e.1 < f.1) (hx : p.1 < q.1) :
    e.1*q.1+e.2 < f.1*q.1+f.2 := by
  dsimp [On] at he hf
  nlinarith [mul_pos (sub_pos.mpr hm) (sub_pos.mpr hx)]

private lemma sign_left {p q e f : P} (he : On e p) (hf : On f p) (hm : e.1 < f.1) (hx : q.1 < p.1) :
    f.1*q.1+f.2 < e.1*q.1+e.2 := by
  dsimp [On] at he hf
  nlinarith [mul_pos (sub_pos.mpr hm) (sub_pos.mpr hx)]

theorem clock_lt (i : Fin 4) (e f : W.M) (hr : W.label i e=W.label i f) (h : e.val.1 < f.val.1) :
    time i (W.pos e) < time i (W.pos f) := by
  have he := W.label_on i e
  have hf := hr ▸ W.label_on i f
  by_cases h0 : i=0
  · subst i
    change (rnk (W.part 2) e : ℤ) < (rnk (W.part 2) f : ℤ)
    exact_mod_cast rank_lt (W.hit f f.2 2) (fun p hp => sign_right he hf h (W.sep 0 2 (by decide) _ (W.label_mem _ _) p hp))
  · simp only [time,if_neg h0,pos,neg_lt_neg_iff,Nat.cast_lt]
    exact rank_lt (W.hit e e.2 0) (fun p hp => sign_left he hf h (W.sep 0 i (Fin.pos_iff_ne_zero.mpr h0) _ hp _ (W.label_mem _ _)))

/-- Time ordering agrees inside every source row. -/
theorem clock_inj (i : Fin 4) (e f : W.M) (hr : W.label i e = W.label i f)
    (ht : time i (W.pos e) = time i (W.pos f)) : e=f := by
  rcases lt_trichotomy e.val.1 f.val.1 with h|h|h
  · exact False.elim (ht.not_lt (W.clock_lt i e f hr h))
  · have he := W.label_on i e
    have hf : On f (W.label i e) := hr ▸ W.label_on i f
    dsimp [On] at he hf
    apply Subtype.ext; apply Prod.ext h
    rw [h] at he; linarith only [he,hf]
  · exact False.elim (ht.symm.not_lt (W.clock_lt i f e hr.symm h))

private lemma witness_of_rank {A : Finset P} {e f : P} (hh : ∃p∈A,On e p) (h : rnk A e ≤ rnk A f) :
    ∃ p ∈ A, e.1*p.1+e.2 ≤ f.1*p.1+f.2 := by
  by_contra! na; exact h.not_gt (rank_lt hh na)

/-- Two ranks already distinguish all genuine events in the web. -/
theorem pos_injective : Function.Injective W.pos := by
  intro e f eq
  have q0 := congrArg Prod.fst eq
  have q2 := congrArg Prod.snd eq
  change (rnk (W.part 0) e : ℤ) = (rnk (W.part 0) f : ℤ) at q0
  change (rnk (W.part 2) e : ℤ) = (rnk (W.part 2) f : ℤ) at q2
  have h0 : rnk (W.part 0) e = rnk (W.part 0) f := by exact_mod_cast q0
  have h2 : rnk (W.part 2) e = rnk (W.part 2) f := by exact_mod_cast q2
  obtain ⟨a,ha,h⟩ := witness_of_rank (W.hit e e.2 0) h0.le
  obtain ⟨a',ha',h'⟩ := witness_of_rank (W.hit f f.2 0) h0.ge
  obtain ⟨b,hb,k⟩ := witness_of_rank (W.hit e e.2 2) h2.le
  obtain ⟨b',hb',k'⟩ := witness_of_rank (W.hit f f.2 2) h2.ge
  have he : e.val.1 = f.val.1 := by
    rcases lt_trichotomy e.val.1 f.val.1 with H|H|H
    · have hx := W.sep 0 2 (by decide) _ ha _ hb'
      nlinarith [mul_pos (sub_pos.mpr hx) (sub_pos.mpr H)]
    · exact H
    · have hx := W.sep 0 2 (by decide) _ ha' _ hb
      nlinarith [mul_pos (sub_pos.mpr hx) (sub_pos.mpr H)]
  apply Subtype.ext; apply Prod.ext he; rw [he] at h h'; linarith
end Web

/-- Conclusion of the four-consecutive-sector extraction, specialized by
`many_lines_in_separated_sectors` to the actual four-point lines. -/
def SectorInput (m : Set ℝ² → Set Space) : Prop :=
  ∀ (S : Set ℝ²), S.Finite → ∀ {k : ℕ}, 0<k → 4*k ≤ S.ncard → S.ncard^2 ≤ k*(m S).ncard →
    ∃ t : ℝ, ∃ (A : Fin 4 → Set ℝ²) (E : Set Space), (∀ i, A i ⊆ S) ∧ E ⊆ m S ∧
      (m S).ncard ≤ (2 * (4*k+1)^4)*E.ncard ∧
      (∀ i j, i<j → ∀ p∈A i, ∀ q∈A j, p 0+t*p 1<q 0+t*q 1) ∧
      (∀ L∈E, ∀ i, ((L : Set ℝ²) ∩ A i).Nonempty)

/-- From failure of the uniform little-o condition to separated finite
Euclidean *webs*, with a fixed integer reciprocal density, and unbounded
site counts. The `suff` and `hsec` fields are precisely the little-o and
sector reduction lemmas already supplied for the two real problem defs. -/
theorem counter_web (m : Set ℝ² → Set Space) (hsec : SectorInput m)
    (determined : ∀ S L, L ∈ m S → ∃ u ∈ S, ∃ v ∈ S, line[ℝ,u,v] = L)
    {goal : Prop} (suff : (∀ ε : ℝ, 0<ε → ∃ N : ℕ, ∀ S : Set ℝ², N ≤ S.ncard → S.Finite →
        NonCollinearFor 5 S → ((m S).ncard : ℝ) ≤ ε*(S.ncard : ℝ)^2) → goal) (bad : ¬goal) :
    ∃ K : ℕ, 0<K ∧ ∀ B : ℕ, ∃ W : Web, B ≤ W.S.card ∧ W.S.card^2 ≤ K * W.M.card := by
  classical
  have fail := mt suff bad
  push Not at fail
  obtain ⟨ε,hε,fail⟩ := fail
  let k : ℕ := ⌈ε⁻¹⌉₊+1
  have hk : 0<k := Nat.zero_lt_succ _
  have hr : ε⁻¹ ≤ (k : ℝ) := by
    dsimp [k]; exact (Nat.le_ceil _).trans (by push_cast; linarith)
  have hkε : (1 : ℝ) ≤ k*ε := by
    simpa [hε.ne'] using mul_le_mul_of_nonneg_right hr hε.le
  refine ⟨k*(2*(4*k+1)^4), by positivity, ?_⟩
  intro B
  obtain ⟨S,hB,hS,h5,hm⟩ := fail (max B (4*k))
  have hd : S.ncard^2 ≤ k*(m S).ncard := by
    exact_mod_cast (calc
      (S.ncard : ℝ)^2 ≤ ((k:ℝ)*ε)*(S.ncard:ℝ)^2 := by simpa using mul_le_mul_of_nonneg_right hkε (sq_nonneg (S.ncard:ℝ))
      _ = (k:ℝ)*(ε*(S.ncard:ℝ)^2) := mul_assoc _ _ _
      _ ≤ k*((m S).ncard:ℝ) := mul_le_mul_of_nonneg_left hm.le (by positivity))
  obtain ⟨t,A,E,hA,hE,hc,hs,hi⟩ := hsec S hS hk (le_of_max_le_right hB) hd
  let g : ℝ²×ℝ² → Space := fun uv => line[ℝ,uv.1,uv.2]
  have fg : E.Finite := ((hS.prod hS).image g).subset (by
    intro L hL; obtain ⟨u,hu,v,hv,h⟩ := determined S L (hE hL); exact ⟨(u,v),⟨hu,hv⟩,h⟩)
  obtain ⟨W,hW,hM⟩ := of_source S hS h5 t A E fg (by
    intro L hL; obtain ⟨u,_,v,_,h⟩ := determined S L (hE hL); exact ⟨u,v,h⟩) hA hs hi
  refine ⟨W,hW ▸ le_of_max_le_left hB,?_⟩
  rw [hW,hM,mul_assoc]
  exact hd.trans (Nat.mul_le_mul_left k hc)

end Erdos101.ShearedWeb12
