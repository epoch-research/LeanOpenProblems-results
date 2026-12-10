import Submission.WedgeStar

/-! Rooted port subdivision. In the concentrated case we extract the dense heavy graph
*inside a port neighbourhood*; heavy mass need not give a dense graph on all flags. -/
namespace E713.Wedge
open Finset SimpleGraph Filter
open scoped Classical
noncomputable section
variable {X : Type*}

structure Rect (R : Finset (Edge X)) (Z : Edge X → Edge X → Finset X) (p q : ℕ) where
  root : Fin p ↪ Edge X
  inside : ∀ i, root i ∈ R
  cand : Fin q ↪ Edge X
  inside' : ∀ j, cand j ∈ R
  port : Fin q × Fin p ↪ X
  valid : ∀ j i, port (j,i) ∈ Z (cand j) (root i)

variable [Fintype X] {G : SimpleGraph X} {P : Edge X → X → Prop} {a m : ℕ} (A : Pool G P a m)

private theorem sparseRect {p q D : ℕ} (hp : 0 < p) (H : Fan A.F (shared G P) p)
    (deg : ∀ z, (nb G z).card ≤ D) (enough : q*p*D < H.Q.card) : Nonempty (Rect A.F (shared G P) p q) := by
  let V (c : H.Q) := univ.map (H.port c)
  obtain ⟨U,hU,hdis⟩ := blocks (I := Fin q) (fun _ U => ∃ c : H.Q, U = V c) p (by
    intro _ W hw
    have hhit := card_hits (T := A.F) (S := ports G P) (W := W) (fun z _ => (A.multiplicity z).trans (deg z))
    have hlt : W.card ≤ q*p := by simpa using hw.le
    obtain ⟨f,hf,hf'⟩ := outside ((hhit.trans (Nat.mul_le_mul_right _ hlt)).trans_lt enough)
    let c : H.Q := ⟨f,hf⟩
    refine ⟨V c,by simp [V],disjoint_left.mpr ?_,c,rfl⟩
    intro z hz hwz; obtain ⟨i,_,rfl⟩ := mem_map.mp hz
    exact hf' (mem_hits.mpr ⟨H.sub hf,_,hwz,(shared_spec (H.valid c i)).2.1⟩)) hp
  choose c hc using hU
  have mem (j i) : H.port (c j) i ∈ U j := by simp [hc,V]
  have diff {j j' : Fin q} (h : j ≠ j') (i i') : H.port (c j) i ≠ H.port (c j') i' :=
    fun e => disjoint_left.mp (hdis j j' h) (mem j i) (e ▸ mem j' i')
  let cand (j : Fin q) := (c j).val
  have inj : Function.Injective cand := fun j j' he => by
    by_contra hn; exact diff hn ⟨0,hp⟩ ⟨0,hp⟩ (by rw [show c j = c j' from Subtype.ext he])
  let port (b : Fin q × Fin p) := H.port (c b.1) b.2
  refine ⟨⟨H.root,H.inside,⟨cand,inj⟩,fun j => H.sub (c j).prop,⟨port,?_⟩,fun j i => H.valid _ _⟩⟩
  rintro ⟨j,i⟩ ⟨j',i'⟩ e
  obtain rfl : j = j' := by by_contra h; exact diff h i i' e
  exact Prod.ext rfl ((H.port _).injective e)

def heavy (Z : Edge X → Edge X → Finset X) (T : ℕ) (f g : Edge X) := if T ≤ (Z f g).card then Z f g else ∅

omit [Fintype X] in
private theorem insideHeavy {Z : Edge X → Edge X → Finset X} {T f g} (h : (heavy Z T f g).Nonempty) :
    T ≤ (Z f g).card ∧ heavy Z T f g = Z f g := by
  unfold heavy at *; split_ifs at * <;> simp_all

private theorem heavyRect {p q B d T} {R : Finset (Edge X)} (hR : R ⊆ A.F)
    (hm : 0 < m) (hB : 0 < B) (size : R.card ≤ B*m) (big : m^2 ≤ d*pairCount R (heavy (shared G P) T))
    (bud : 4*(B*d)*p ≤ m) (hT : p ≤ T) (hT' : q*p ≤ T) (enough : q*starFactor B d p ≤ m) :
    Nonempty (Rect A.F (shared G P) p q) := by
  let Z := heavy (shared G P) T
  obtain ⟨H,hH⟩ := denseFan (Z := Z) hm hB size big bud (by
    intro c _ U W hU hW
    have hsub : neighbors R Z c \ U ⊆ choices R Z c U W := by
      intro g hg; obtain ⟨h,hu⟩ := mem_sdiff.mp hg; obtain ⟨hg,he⟩ := mem_filter.mp h
      obtain ⟨ht,e⟩ := insideHeavy he
      refine mem_filter.mpr ⟨hg,hu,?_⟩
      obtain ⟨z,hz,hw⟩ := outside ((hW.trans_le hT).trans_le ht)
      exact ⟨z,mem_sdiff.mpr ⟨by change z ∈ heavy _ _ _ _; rwa [e],hw⟩⟩
    exact card_le_card_sdiff_add_card.trans (Nat.add_le_add (card_le_card hsub) hU.le))
  have pos : 0 < starFactor B d p := Nat.pos_of_mul_pos_right (hm.trans_le hH)
  have card : q ≤ H.Q.card := Nat.le_of_mul_le_mul_left (by simpa [mul_comm q] using enough.trans hH) pos
  obtain ⟨c : Fin q ↪ H.Q⟩ := (Function.Embedding.nonempty_iff_card_le (α := Fin q) (β := H.Q)).mpr (by simpa using card)
  obtain ⟨z,hz⟩ := sdr (fun b : Fin q × Fin p => shared G P (c b.1).val (H.root b.2)) (by
    intro b; simpa using hT'.trans (insideHeavy ⟨_,H.valid (c b.1) b.2⟩).1)
  exact ⟨⟨H.root,fun i => hR (H.inside i),c.trans (Function.Embedding.subtype _),fun j => hR (H.sub (c j).prop),z,fun j i => hz (j,i)⟩⟩

private theorem split_mass (T : ℕ) : (∑ f ∈ A.F, ∑ g ∈ A.F, (shared G P f g).card) ≤
    T*pairCount A.F (shared G P) + ∑ z, pairCount (A.F.filter (fun f => z ∈ ports G P f)) (heavy (shared G P) T) := by
  let S := ports G P; let Z := shared G P; let H := heavy Z T
  let bit (f g : Edge X) (z : X) := if z ∈ S f ∧ z ∈ S g ∧ (H f g).Nonempty then 1 else 0
  have loc (z : X) : pairCount (A.F.filter (fun f => z ∈ S f)) H = ∑ f ∈ A.F, ∑ g ∈ A.F, bit f g z := by
    unfold pairCount neighbors; rw [sum_filter]; apply sum_congr rfl; intro f _
    by_cases hf : z ∈ S f <;> simp [bit,hf,filter_filter]
  have point (f g : Edge X) : (Z f g).card ≤ (if (Z f g).Nonempty then T else 0) + ∑ z, bit f g z := by
    by_cases hn : (Z f g).Nonempty
    · simp only [hn,if_true]; by_cases ht : T ≤ (Z f g).card
      · have hhe : (H f g).Nonempty := by simpa [H,heavy,ht] using hn
        dsimp [bit]; simp only [hhe,and_true,sum_boole]; apply le_add_left
        exact card_le_card (fun z hz => mem_filter.mpr ⟨mem_univ _,(shared_spec hz).2⟩)
      · omega
    · simp [not_nonempty_iff_eq_empty.mp hn]
  change _ ≤ T*pairCount A.F Z + ∑ z, pairCount (A.F.filter (fun f => z ∈ S f)) H
  simp_rw [loc]; rw [sum_comm (f := fun z f => ∑ g ∈ A.F, bit f g z)]
  simp_rw [sum_comm (s := univ) (t := A.F) (f := fun z g => bit _ g z)]
  have h := sum_le_sum (s := A.F) fun f _ => sum_le_sum (s := A.F) fun g _ => point f g
  simp only [sum_add_distrib,sum_ite,sum_const,smul_eq_mul,mul_zero,add_zero,← sum_mul] at h
  unfold pairCount neighbors; rwa [mul_comm T]

theorem square_large (A B : ℕ) : ∀ᶠ m : ℕ in atTop, A+B*m < m^2 := by
  filter_upwards [eventually_ge_atTop (A+B+1)] with m hm
  nlinarith only [Nat.mul_le_mul_right m hm,hm,Nat.mul_le_mul_right A (show 1 ≤ m by omega)]

/-- For all sufficiently large scales, *some* `p` roots support an injectively port-labelled
biclique. Roots cannot in general be prescribed in advance. -/
theorem subdivision {p : ℕ} (hp : 0 < p) (q a C : ℕ) (hC : 0 < C) : ∀ᶠ m : ℕ in atTop,
    ∀ {X : Type} [Fintype X] {G : SimpleGraph X} {P : Edge X → X → Prop} (A : Pool G P a m),
      Fintype.card X ≤ m^2 → (∀ x, (nb G x).card ≤ C*m) → Nonempty (Rect A.F (shared G P) p q) := by
  let b := 2*a^4; let T := q*p+p+1; let d := 2*b*T; let e := 2*b
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (b*C),square_large (4*d*p) (4*d*p*C),
    square_large 0 (starFactor 1 d p * (q*p*C)),eventually_ge_atTop (4*(C*e)*p),
    eventually_ge_atTop (q*starFactor C e p)] with m hm hmass hlin hglob hbud hq X _ G P A hn hd
  have hm' : 0 < m := hm
  have mass := A.mass hm' hn hd hmass
  by_cases light : (m^2)^2 ≤ d*pairCount A.F (shared G P)
  · obtain ⟨H,hQ⟩ := A.lightFan hm' hn hd light (by nlinarith only [hlin])
    exact sparseRect A hp H hd (by by_contra! h; nlinarith only [Nat.mul_le_mul_left (starFactor 1 d p) h,hQ,hglob])
  let R z := A.F.filter fun f => z ∈ ports G P f
  let w z := pairCount (R z) (heavy (shared G P) T)
  have sm := split_mass A T
  change _ ≤ T * pairCount A.F (shared G P) + ∑ z, w z at sm
  change m^4 ≤ b*_ at mass
  have highMass : m^4 ≤ e*∑ z, w z := by dsimp [d,e] at *; nlinarith only [mass,light,Nat.mul_le_mul_left (2*b) sm]
  obtain ⟨z,hz⟩ : ∃ z, m^2 ≤ e*w z := by
    by_contra! no
    have hs := sum_le_sum (s := univ) fun z _ => (show e*w z ≤ m^2-1 by have := no z; omega)
    simp only [← mul_sum,sum_const,card_univ,smul_eq_mul] at hs
    have := hs.trans (Nat.mul_le_mul_right _ hn)
    have hlt : m^2-1 < m^2 := by have := Nat.pow_pos hm' (n := 2); omega
    nlinarith only [highMass,this,Nat.mul_lt_mul_of_pos_left hlt (show 0 < m^2 by positivity)]
  exact heavyRect A (R := R z) (filter_subset ..) hm' hC ((A.multiplicity z).trans (hd z)) hz hbud (by dsimp [T];omega) (by dsimp [T];omega) hq

end
end E713.Wedge
