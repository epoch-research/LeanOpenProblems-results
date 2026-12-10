import Mathlib
/-! Paired circumcircles. -/
namespace Erdos104.TwinRows
abbrev Pt (K : Type*) := K × K
variable {K : Type*} [Field K]
def d (x y : Pt K) := (x.1-y.1)*(x.2-y.2)
def disc (x y : Pt K) := d x y * (d x y - 4)
def root (q x y : Pt K) := (2*q.1-x.1-y.1)*(y.2-x.2)
theorem d_comm (x y : Pt K) : d x y = d y x := by unfold d; ring
private theorem quad {u v x y : K} (h : x*y=1) (h' : (x-u)*(y-v)=1) : v*x^2-u*v*x+u=0 := by
  linear_combination (x-u)*h - x*h'
private theorem coord_ne {u v x y : K} (hn : u ≠ 0 ∨ v ≠ 0)
    (h₁ : x*y=1) (h₂ : (x-u)*(y-v)=1) : u ≠ 0 ∧ v ≠ 0 := by
  have hx : x ≠ 0 := by grind
  have hy : y ≠ 0 := by grind
  constructor
  · rintro rfl
    simp only [sub_zero] at h₂ hn
    have : x*v=0 := by linear_combination h₁-h₂
    rcases mul_eq_zero.mp this with hx'|hv' <;> simp_all
  · rintro rfl
    simp only [sub_zero] at h₂ hn
    have : y*u=0 := by linear_combination h₁-h₂
    rcases mul_eq_zero.mp this with hy'|hu' <;> simp_all
theorem coord_ne_of_hit {q a b : Pt K} (hab : a ≠ b) (ha : d q a = 1) (hb : d q b = 1) :
    b.1-a.1 ≠ 0 ∧ b.2-a.2 ≠ 0 := by
  apply coord_ne (x := q.1-a.1) (y := q.2-a.2) _ ha
  · convert hb using 1; dsimp [d]; ring
  · by_contra! hn
    exact hab (Prod.ext (sub_eq_zero.mp hn.1).symm (sub_eq_zero.mp hn.2).symm)
theorem root_sq {q a b : Pt K} (ha : d q a=1) (hb : d q b=1) : (root q a b)^2=disc a b := by
  have h := quad (u:=b.1-a.1) (v:=b.2-a.2) ha (by simpa [d] using hb)
  dsimp [root, disc, d]
  linear_combination (4*(b.2-a.2))*h
theorem alternatives {q q' a b : Pt K} (hab : a ≠ b)
    (ha : d q a=1) (hb : d q b=1) (ha' : d q' a=1) (hb' : d q' b=1) :
    q'=q ∨ q'=a+b-q := by
  have hv := (coord_ne_of_hit hab ha hb).2
  have H (p : Pt K) (hp : d p a=1) (hp' : d p b=1) :
      (b.2-a.2)*(p.1-a.1)^2-(b.1-a.1)*(b.2-a.2)*(p.1-a.1)+(b.1-a.1)=0 := by
    apply quad hp
    convert hp' using 1; dsimp [d]; ring
  have hu : (b.2-a.2)*((q'.1-q.1)*(q'.1-(a.1+b.1-q.1)))=0 := by
    linear_combination H q' ha' hb' - H q ha hb
  have heq (p p' : Pt K) (hp : d p a=1) (hp' : d p' a=1) (hx : p.1 = p'.1) : p=p' := by
    refine Prod.ext hx ?_
    dsimp [d] at hp hp'
    rw [hx] at hp
    have hn : p'.1-a.1 ≠ 0 := by intro h; simp [h] at hp
    exact sub_left_inj.mp (mul_left_cancel₀ hn (hp.trans hp'.symm))
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hu).resolve_left hv) with h|h
  · exact Or.inl (heq _ _ ha' ha (sub_eq_zero.mp h))
  · refine Or.inr (heq _ _ ha' ?_ (sub_eq_zero.mp h))
    rw [← hb]; dsimp [d]; ring
theorem unique_center {q q' a b c : Pt K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : d q a=1 ∧ d q b=1 ∧ d q c=1) (h' : d q' a=1 ∧ d q' b=1 ∧ d q' c=1) : q'=q := by
  by_contra hn
  have H := (alternatives hab h.1 h.2.1 h'.1 h'.2.1).resolve_left hn
  have G := (alternatives hac h.1 h.2.2 h'.1 h'.2.2).resolve_left hn
  exact hbc (add_left_cancel (sub_left_inj.mp (H.symm.trans G)))
structure Star (a b c c' q r : Pt K) : Prop where
  qa : d q a = 1
  qb : d q b = 1
  qc : d q c = 1
  ra : d r a = 1
  rb : d r b = 1
  rc : d r c' = 1
  opp : q+r = a+b
def Fits (a b c c' : Pt K) := ∃ q r : Pt K, Star a b c c' q r
theorem Star.fits {a b c c' q r : Pt K} (H : Star a b c c' q r) : Fits a b c c' := ⟨q,r,H⟩
theorem Star.symm {a b c c' q r : Pt K} (H : Star a b c c' q r) : Star b a c c' q r :=
  ⟨H.qb,H.qa,H.qc,H.rb,H.ra,H.rc, by rw [add_comm b a]; exact H.opp⟩
theorem Star.choices {a b c c' q r x : Pt K} (H : Star a b c c' q r) (hac : a ≠ c)
    (hac' : a ≠ c') (h : Fits a x c c') : x=b ∨ x=c+r-q ∨ x=c'+q-r ∨ x=c+c'-b := by
  obtain ⟨q',r',G⟩ := h
  have he := H.opp
  have he' := G.opp
  rcases alternatives hac H.qa H.qc G.qa G.qc with e|e <;>
    rcases alternatives hac' H.ra H.rc G.ra G.rc with f|f <;>
    rw [e,f] at he' <;> grind only [cases Or]
variable {I J : Type*}
private theorem two_count (s : Finset I) (q : I → Pt K) (hq : Set.InjOn q s)
    {b u : Pt K} (hbu : b ≠ u) (hb : ∀ e∈s, d (q e) b = 1) (hu : ∀ e∈s, d (q e) u = 1) :
    s.card ≤ 2 := by
  classical
  obtain hh|⟨e,he⟩ := s.eq_empty_or_nonempty
  · simp [hh]
  rw [← Finset.card_image_of_injOn hq]
  refine (Finset.card_le_card (t := {q e,b+u-q e}) ?_).trans ?_
  · intro p hp
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hp
    simpa using alternatives hbu (hb _ he) (hu _ he) (hb _ ht) (hu _ ht)
  · simpa using Finset.card_insert_le (q e) {b+u-q e}
attribute [local instance low] Classical.propDecidable in
theorem single_count (s : Finset I) (a c c' q r : I → Pt K) (b u : Pt K) (hbu : b ≠ u)
    (H : ∀ e∈s, Star (a e) b (c e) (c' e) (q e) (r e)) (hq : Set.InjOn q s) (hr : Set.InjOn r s) :
    (s.filter fun e => u=c e+r e-q e ∨ u=c' e+q e-r e).card ≤ 4 := by
  classical
  let s₁ := s.filter fun e => u=c e+r e-q e
  let s₂ := s.filter fun e => u=c' e+q e-r e
  have h₁ : s₁.card ≤ 2 := by
    apply two_count s₁ r (hr.mono (Finset.filter_subset ..)) hbu
    · exact fun e he => (H e (Finset.mem_filter.mp he).1).rb
    · intro e he
      obtain ⟨he,hh⟩ := Finset.mem_filter.mp he
      rw [hh]
      convert (H e he).qc using 1; dsimp [d]; ring
  have h₂ : s₂.card ≤ 2 := by
    apply two_count s₂ q (hq.mono (Finset.filter_subset ..)) hbu
    · exact fun e he => (H e (Finset.mem_filter.mp he).1).qb
    · intro e he
      obtain ⟨he,hh⟩ := Finset.mem_filter.mp he
      rw [hh]
      convert (H e he).rc using 1; dsimp [d]; ring
  rw [Finset.filter_or]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add h₁ h₂)
def Clean (a a' c c' g g' : Pt K) : Prop :=
  ∀ x y z : Pt K,
    Fits a x c c' ∧ Fits a' x g g' → Fits a y c c' ∧ Fits a' y g g' →
      Fits a z c c' ∧ Fits a' z g g' → x=y ∨ y=z ∨ x=z
lemma clean_iff {a a' b c c' g g' : Pt K} (hb : Fits a b c c' ∧ Fits a' b g g') :
    Clean a a' c c' g g' ↔ ∀ x y : Pt K, x ≠ b → y ≠ b →
      Fits a x c c' ∧ Fits a' x g g' → Fits a y c c' ∧ Fits a' y g g' → x=y := by
  constructor
  · intro h x y hx hy hx' hy'
    exact ((h x y b hx' hy' hb).resolve_right (not_or.mpr ⟨hy,hx⟩))
  · intro h x y z hx hy hz
    by_cases hxb : x=b <;> by_cases hyb : y=b <;> by_cases hzb : z=b <;> grind
attribute [local instance low] Classical.propDecidable in
theorem dirty_count (s : Finset I) (a c c' q r : I → Pt K) (b : Pt K)
    (H : ∀ e∈s, Star (a e) b (c e) (c' e) (q e) (r e))
    (ac : ∀ e∈s, a e≠c e) (ac' : ∀ e∈s, a e≠c' e)
    (hq : Set.InjOn q s) (hr : Set.InjOn r s) (i : I) (hi : i∈s) :
    (s.filter fun j => ¬ Clean (a i) (a j) (c i) (c' i) (c j) (c' j)).card ≤ 12 := by
  classical
  let T : Finset (Pt K) := ({c i+r i-q i, c' i+q i-r i, c i+c' i-b} : Finset _).erase b
  let S (x : Pt K) := s.filter fun e => x=c e+r e-q e ∨ x=c' e+q e-r e
  have hT : T.card ≤ 3 := by
    dsimp [T]
    calc
      _ ≤ _ := Finset.card_le_card (Finset.erase_subset ..)
      _ ≤ _ := Finset.card_insert_le ..
      _ ≤ _ := Nat.add_le_add_right (Finset.card_insert_le ..) _
      _ = 3 := by simp
  calc
    _ ≤ (T.biUnion S).card := Finset.card_le_card (by
      intro j hj
      obtain ⟨hj,hh⟩ := Finset.mem_filter.mp hj
      rw [clean_iff ⟨(H i hi).fits,(H j hj).fits⟩] at hh
      push Not at hh
      obtain ⟨x,y,hx,hy,⟨hxi,hxj⟩,⟨hyi,hyj⟩,hxy⟩ := hh
      have memT (u : Pt K) (hu : u ≠ b) (hu' : Fits (a i) u (c i) (c' i)) : u∈T := by
        simpa [T,hu] using ((H i hi).choices (ac _ hi) (ac' _ hi) hu').resolve_left hu
      apply Finset.mem_biUnion.mpr
      by_cases hx' : x = c j + c' j - b
      · refine ⟨y, memT y hy hyi, Finset.mem_filter.mpr ⟨hj, ?_⟩⟩
        rcases ((H j hj).choices (ac _ hj) (ac' _ hj) hyj).resolve_left hy with h|h|h
        · exact Or.inl h
        · exact Or.inr h
        · exact (hxy (hx'.trans h.symm)).elim
      · refine ⟨x, memT x hx hxi, Finset.mem_filter.mpr ⟨hj, ?_⟩⟩
        rcases ((H j hj).choices (ac _ hj) (ac' _ hj) hxj).resolve_left hx with h|h|h
        · exact Or.inl h
        · exact Or.inr h
        · contradiction)
    _ ≤ ∑ x ∈ T, (S x).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ T, 4 := Finset.sum_le_sum (fun x hx => single_count s a c c' q r b x (Finset.ne_of_mem_erase hx).symm H hq hr)
    _ ≤ 12 := by simpa using Nat.mul_le_mul_right 4 hT
end Erdos104.TwinRows
