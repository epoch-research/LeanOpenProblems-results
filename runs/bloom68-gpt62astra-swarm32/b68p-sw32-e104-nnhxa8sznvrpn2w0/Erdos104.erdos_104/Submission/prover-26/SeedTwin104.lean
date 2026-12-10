import FormalConjecturesUtil
/-! The seven-pair twin bound via algebra and a binary-code argument. -/

namespace Erdos104.Twin

variable {K : Type*} [Field K]

def Inc (p o : K × K) : Prop := (p.1 - o.1) * (p.2 - o.2) = 1

theorem inc_symm {p o : K × K} : Inc p o ↔ Inc o p := by
  unfold Inc
  constructor <;> intro h <;> linear_combination h

private theorem edge_ne0 {u v : K} (h : u * v = 1) : u ≠ 0 ∧ v ≠ 0 := by
  constructor
  · rintro rfl; simp at h
  · rintro rfl; simp at h

theorem coords_ne_of_inc {p q o : K × K} (hpq : p ≠ q) (hp : Inc p o) (hq : Inc q o) :
    p.1 ≠ q.1 ∧ p.2 ≠ q.2 := by
  unfold Inc at hp hq
  obtain ⟨h1,h2⟩ := edge_ne0 hp
  constructor
  · intro h
    apply hpq; apply Prod.ext h
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp _).resolve_left h1
    rw [← h] at hq
    linear_combination hp - hq
  · intro h
    apply hpq; apply Prod.ext _ h
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp _).resolve_right h2
    rw [← h] at hq
    linear_combination hp - hq

private theorem inc_slope {p q o : K × K} (hp : Inc p o) (hq : Inc q o) :
    p.2 - q.2 = -(p.1 - q.1) * ((p.2 - o.2)*(q.2 - o.2)) := by
  unfold Inc at hp hq
  linear_combination (q.2-o.2)*hp - (p.2-o.2)*hq

theorem second_sum_eq {p q a b : K × K} (hpq : p ≠ q) (ha : Inc p a) (ha' : Inc q a)
    (hb : Inc p b) (hb' : Inc q b) (hab : a.2 ≠ b.2) : p.2 + q.2 = a.2 + b.2 := by
  have h1 := (coords_ne_of_inc hpq ha ha').1
  have hh := (inc_slope ha ha').symm.trans (inc_slope hb hb')
  have h := mul_left_cancel₀ (neg_ne_zero.mpr (sub_ne_zero.mpr h1)) hh
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp _).resolve_left (sub_ne_zero.mpr hab)
  linear_combination -h

theorem eq_of_three_inc {p q r a b : K × K} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (ha : Inc p a) (ha' : Inc q a) (ha'' : Inc r a)
    (hb : Inc p b) (hb' : Inc q b) (hb'' : Inc r b) : a=b := by
  by_contra hab
  have hb₂ : a.2 ≠ b.2 := (coords_ne_of_inc hab (inc_symm.mp ha) (inc_symm.mp hb)).2
  have h1 := second_sum_eq hpq ha ha' hb hb' hb₂
  have h2 := second_sum_eq hpr ha ha'' hb hb'' hb₂
  exact (coords_ne_of_inc hqr ha' ha'').2 (add_left_cancel (h1.trans h2.symm))

theorem seven_agreement {I V : Type*} (T : Finset I) (hT : 7 ≤ T.card) (x y z : I → V)
    (hh : ∀ i ∈ T, x i=y i ∨ x i=z i ∨ y i=z i) :
    ∃ a b c : I, a ∈ T ∧ b ∈ T ∧ c ∈ T ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    ((x a=y a ∧ x b=y b ∧ x c=y c) ∨
     (x a=z a ∧ x b=z b ∧ x c=z c) ∨
     (y a=z a ∧ y b=z b ∧ y c=z c)) := by
  classical
  let G (f g : I → V) := T.filter fun i => f i = g i
  have hsub : T ⊆ G x y ∪ G x z ∪ G y z := by
    intro i hi
    obtain H | H | H := hh i hi <;> simp [G, hi, H]
  have hsum := calc T.card ≤ (G x y ∪ G x z ∪ G y z).card := Finset.card_le_card hsub
                    _ ≤ (G x y ∪ G x z).card + (G y z).card := Finset.card_union_le ..
                    _ ≤ (G x y).card + (G x z).card + (G y z).card :=
                      Nat.add_le_add_right (Finset.card_union_le ..) _
  have pick (f g : I → V) (h : 2 < (G f g).card) :
      ∃ a b c, a ∈ T ∧ b ∈ T ∧ c ∈ T ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        f a = g a ∧ f b = g b ∧ f c = g c := by
    obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := Finset.two_lt_card_iff.1 h
    obtain ⟨ha, ea⟩ := Finset.mem_filter.1 ha
    obtain ⟨hb, eb⟩ := Finset.mem_filter.1 hb
    obtain ⟨hc, ec⟩ := Finset.mem_filter.1 hc
    exact ⟨a,b,c,ha,hb,hc,hab,hac,hbc,ea,eb,ec⟩
  have : 2 < (G x y).card ∨ 2 < (G x z).card ∨ 2 < (G y z).card := by omega
  rcases this with h|h|h
  · obtain ⟨a,b,c,ha,hb,hc,h1,h2,h3,h4⟩ := pick x y h
    exact ⟨a,b,c,ha,hb,hc,h1,h2,h3, Or.inl h4⟩
  · obtain ⟨a,b,c,ha,hb,hc,h1,h2,h3,h4⟩ := pick x z h
    exact ⟨a,b,c,ha,hb,hc,h1,h2,h3, Or.inr (Or.inl h4)⟩
  · obtain ⟨a,b,c,ha,hb,hc,h1,h2,h3,h4⟩ := pick y z h
    exact ⟨a,b,c,ha,hb,hc,h1,h2,h3, Or.inr (Or.inr h4)⟩

theorem no_three_guests {I : Type*} (T : Finset I) (hT : 7 ≤ T.card)
    (p q : I → K × K) (hpq : ∀ i ∈ T, p i ≠ q i)
    (x y z : I → K × K) (c d e : K × K)
    (hx : Set.InjOn x (↑T : Set I)) (hy : Set.InjOn y (↑T : Set I))
    (Hx : ∀ i ∈ T, Inc (x i) (p i) ∧ Inc (x i) (q i) ∧ Inc (x i) c)
    (Hy : ∀ i ∈ T, Inc (y i) (p i) ∧ Inc (y i) (q i) ∧ Inc (y i) d)
    (Hz : ∀ i ∈ T, Inc (z i) (p i) ∧ Inc (z i) (q i) ∧ Inc (z i) e) : c=d ∨ c=e ∨ d=e := by
  classical
  have hh i (hi : i ∈ T) : x i = y i ∨ x i = z i ∨ y i = z i := by
    by_contra! hn
    exact hpq i hi (eq_of_three_inc hn.1 hn.2.1 hn.2.2 (Hx i hi).1 (Hy i hi).1 (Hz i hi).1
      (Hx i hi).2.1 (Hy i hi).2.1 (Hz i hi).2.1)
  obtain ⟨i,j,k,hi,hj,hk,h1,h2,h3,hh⟩ := seven_agreement T hT x y z hh
  have close (f g : I → K × K) {a b : K × K}
      (hinj : Set.InjOn f (↑T : Set I)) (hA : ∀ l ∈ T, Inc (f l) a) (hB : ∀ l ∈ T, Inc (g l) b)
      (eqs : f i = g i ∧ f j = g j ∧ f k = g k) : a=b := by
    apply eq_of_three_inc (fun he => h1 (hinj hi hj he)) (fun he => h2 (hinj hi hk he))
      (fun he => h3 (hinj hj hk he)) (hA i hi) (hA j hj) (hA k hk)
    · simpa [eqs.1] using hB i hi
    · simpa [eqs.2.1] using hB j hj
    · simpa [eqs.2.2] using hB k hk
  rcases hh with h|h|h
  · exact .inl (close _ _ hx (fun l hl => (Hx l hl).2.2) (fun l hl => (Hy l hl).2.2) h)
  · exact .inr (.inl (close _ _ hx (fun l hl => (Hx l hl).2.2) (fun l hl => (Hz l hl).2.2) h))
  · exact .inr (.inr (close _ _ hy (fun l hl => (Hy l hl).2.2) (fun l hl => (Hz l hl).2.2) h))

variable {F L : Type*} [Field F] [Field L] [Algebra F K] [Algebra F L]

def pmap {R S : Type*} [Field R] [Field S] (f : R →+* S) (a : R × R) : S × S := (f a.1, f a.2)

theorem pmap_inj {R S : Type*} [Field R] [Field S] (f : R →+* S) :
    Function.Injective (pmap f) := by
  intro a b h
  exact Prod.ext (f.injective (congrArg Prod.fst h)) (f.injective (congrArg Prod.snd h))

theorem pmap_inc {R S : Type*} [Field R] [Field S] (f : R →+* S) {a b : R × R} (hab : Inc a b) :
    Inc (pmap f a) (pmap f b) := by
  simpa only [Inc,pmap,map_mul,map_sub,map_one] using congrArg f hab

@[simp] theorem pmap_comp_base (f : K →ₐ[F] L) (a : F × F) :
    pmap f.toRingHom (pmap (algebraMap F K) a) = pmap (algebraMap F L) a := by
  simp [pmap]

theorem conjugate_twins {I : Type*} (T : Finset I) (hT : 7 ≤ T.card)
    (p q : I → F × F) (hpq : ∀ i ∈ T, p i ≠ q i)
    (x : I → K × K) (c : K × K) (hx : Set.InjOn x (↑T : Set I))
    (Hw : ∀ i ∈ T, Inc (x i) (pmap (algebraMap F K) (p i)) ∧
      Inc (x i) (pmap (algebraMap F K) (q i)) ∧ Inc (x i) c)
    (f g h : K →ₐ[F] L) :
    pmap (f : K →+* L) c = pmap (g : K →+* L) c ∨
    pmap (f : K →+* L) c = pmap (h : K →+* L) c ∨
    pmap (g : K →+* L) c = pmap (h : K →+* L) c := by
  let A i := pmap (algebraMap F L) (p i)
  let B i := pmap (algebraMap F L) (q i)
  let R (j : K →ₐ[F] L) i := pmap j.toRingHom (x i)
  let C (j : K →ₐ[F] L) := pmap j.toRingHom c
  have H (j : K →ₐ[F] L) i (hi : i ∈ T) :
      Inc (R j i) (A i) ∧ Inc (R j i) (B i) ∧ Inc (R j i) (C j) := by
    obtain ⟨hp,hq,hc⟩ := Hw i hi
    exact ⟨by simpa only [R,A,pmap_comp_base] using pmap_inc j.toRingHom hp,
      by simpa only [R,B,pmap_comp_base] using pmap_inc j.toRingHom hq, pmap_inc j.toRingHom hc⟩
  exact no_three_guests T hT A B (fun i hi h' => hpq i hi (pmap_inj _ h')) (R f) (R g) (R h)
    (C f) (C g) (C h) (fun i hi j hj h' => hx hi hj (pmap_inj _ h'))
    (fun i hi j hj h' => hx hi hj (pmap_inj _ h')) (H f) (H g) (H h)

theorem finrank_le_two [FiniteDimensional F K] [Algebra.IsSeparable F K]
    {I : Type*} (T : Finset I) (hT : 7 ≤ T.card)
    (p q : I → F × F) (hpq : ∀ i ∈ T, p i ≠ q i)
    (x : I → K × K) (c : K × K) (hx : Set.InjOn x (↑T : Set I))
    (Hw : ∀ i ∈ T, Inc (x i) (pmap (algebraMap F K) (p i)) ∧
      Inc (x i) (pmap (algebraMap F K) (q i)) ∧ Inc (x i) c)
    (hgen : IntermediateField.adjoin F {c.1,c.2} = ⊤) : Module.finrank F K ≤ 2 := by
  classical
  rw [← Field.finSepDegree_eq_finrank_of_isSeparable F K, Field.finSepDegree]
  let _ := minpoly.AlgHom.fintype F K (AlgebraicClosure K)
  rw [Nat.card_eq_fintype_card]
  by_contra! bad
  obtain ⟨f,g,h,_,_,_,hfg,hfh,hgh⟩ := (Finset.two_lt_card_iff (s := Finset.univ)).1 bad
  have hinj (a b : Field.Emb F K) (hab : pmap a.toRingHom c = pmap b.toRingHom c) : a=b := by
    apply AlgHom.ext_of_adjoin_eq_top (s := {c.1,c.2})
    · rw [← IntermediateField.adjoin_toSubalgebra, hgen]; rfl
    · intro l hl
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hl
      obtain rfl|rfl := hl
      · exact congrArg Prod.fst hab
      · exact congrArg Prod.snd hab
  rcases conjugate_twins T hT p q hpq x c hx Hw f g h with h'|h'|h'
  · exact hfg (hinj _ _ h')
  · exact hfh (hinj _ _ h')
  · exact hgh (hinj _ _ h')

end Erdos104.Twin